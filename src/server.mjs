import { createHash, createHmac, randomBytes, randomInt, timingSafeEqual } from "node:crypto";
import { mkdir, writeFile } from "node:fs/promises";
import { existsSync } from "node:fs";
import net from "node:net";
import tls from "node:tls";
import dns from "node:dns/promises";
import path from "node:path";
import { fileURLToPath } from "node:url";
import dotenv from "dotenv";
import express from "express";
import cors from "cors";
import cookieParser from "cookie-parser";
import { Binary, MongoClient } from "mongodb";
import sharp from "sharp";
import { escapeEmailHtml, slugify, smtpDotStuff } from "./utils/text.mjs";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const BACKEND_DIR = path.resolve(__dirname, "..");
const ROOT_DIR = path.resolve(__dirname, "../..");

dotenv.config({ path: path.join(BACKEND_DIR, ".env") });
dotenv.config({ path: path.join(ROOT_DIR, ".env.local") });

const PORT = Number(process.env.PORT || 5000);
const MONGODB_URI = process.env.MONGODB_URI;
const SECRET = process.env.SESSION_SECRET || "meridian-local-dev-secret";
const CLIENT_URL = process.env.CLIENT_URL || "http://localhost:5173";
const IS_PROD = process.env.NODE_ENV === "production" || Boolean(process.env.RENDER);
const ALLOWED_ORIGINS = CLIENT_URL.split(",")
  .map((value) => value.trim().replace(/\/+$/, ""))
  .filter(Boolean);
const SESSION_COOKIE = "meridian_session";
const CSRF_COOKIE = "meridian_csrf";
const SESSION_IDLE_MS = 30 * 60 * 1000;
const MAX_AGE = 60 * 60 * 24 * 7;
const RESET_TTL_MS = 30 * 60 * 1000;
const EMAIL_RE = /^[^\s@]+@[^\s@]+\.[^\s@]+$/;

function sessionCookieOptions() {
  return {
    httpOnly: true,
    sameSite: "lax",
    secure: IS_PROD,
    path: "/",
    maxAge: SESSION_IDLE_MS,
  };
}

function csrfCookieOptions() {
  return {
    httpOnly: false,
    sameSite: "lax",
    secure: IS_PROD,
    path: "/",
    maxAge: MAX_AGE * 1000,
  };
}

function generateToken() {
  return randomBytes(32).toString("hex");
}

function hashToken(token) {
  return createHash("sha256").update(String(token)).digest("hex");
}

function createRateLimiter({ windowMs, max, message }) {
  const buckets = new Map();
  return (req, res, next) => {
    const key = `${req.ip || req.socket?.remoteAddress || "unknown"}:${req.path}`;
    const now = Date.now();
    const entry = buckets.get(key);
    if (!entry || entry.resetAt <= now) {
      buckets.set(key, { count: 1, resetAt: now + windowMs });
      if (buckets.size > 5000) {
        for (const [k, v] of buckets) {
          if (v.resetAt <= now) buckets.delete(k);
        }
      }
      return next();
    }
    entry.count += 1;
    if (entry.count > max) {
      const retrySec = Math.max(1, Math.ceil((entry.resetAt - now) / 1000));
      res.setHeader("Retry-After", String(retrySec));
      return res.status(429).json({ error: message });
    }
    return next();
  };
}

function getAppBaseUrl(req) {
  const configured =
    (process.env.SITE_URL || "").trim().replace(/\/+$/, "") ||
    ALLOWED_ORIGINS.find((o) => o.startsWith("https://") && !o.includes("*")) ||
    ALLOWED_ORIGINS.find((o) => !o.includes("*"));
  if (configured) return configured;
  if (req) return `${req.protocol}://${req.get("host")}`;
  return "http://localhost:5173";
}

function createSmtpReader(socket) {
  let buffer = "";
  const waiters = [];
  const onData = (chunk) => {
    buffer += chunk.toString("utf8");
    while (waiters.length) {
      const lines = buffer.split(/\r?\n/);
      let endIdx = -1;
      for (let i = 0; i < lines.length - 1; i++) {
        if (/^\d{3} /.test(lines[i])) {
          endIdx = i;
          break;
        }
      }
      if (endIdx === -1) break;
      const code = Number(lines[endIdx].slice(0, 3));
      const resp = lines.slice(0, endIdx + 1).join("\n");
      buffer = lines.slice(endIdx + 1).join("\n");
      const { resolve } = waiters.shift();
      resolve({ code, resp });
    }
  };
  const onError = (err) => {
    while (waiters.length) waiters.shift().reject(err);
  };
  const onClose = () => {
    onError(new Error("SMTP connection closed unexpectedly."));
  };
  socket.on("data", onData);
  socket.on("error", onError);
  socket.on("close", onClose);
  const waitLine = () => new Promise((resolve, reject) => waiters.push({ resolve, reject }));
  const detach = () => {
    socket.off("data", onData);
    socket.off("error", onError);
    socket.off("close", onClose);
  };
  return { waitLine, detach };
}

async function sendSmtpMail({ host, port, user, pass, from, to, subject, text, html }) {
  const cleanPass = String(pass ?? "").replace(/\s+/g, "");
  const cleanHost = String(host ?? "").trim();
  const useImplicitTls = port === 465;

  let socket = useImplicitTls
    ? tls.connect({ host: cleanHost, port, servername: cleanHost })
    : net.connect({ host: cleanHost, port });
  socket.setTimeout(15_000, () => {
    socket.destroy(new Error(`SMTP connection timed out after 15s (${cleanHost}:${port}).`));
  });

  await new Promise((resolve, reject) => {
    socket.once(useImplicitTls ? "secureConnect" : "connect", resolve);
    socket.once("error", reject);
  });

  let reader = createSmtpReader(socket);
  const cmd = async (line, expected) => {
    socket.write(`${line}\r\n`);
    const res = await reader.waitLine();
    if (expected && !expected.includes(res.code)) {
      throw new Error(`SMTP error (${res.code}): ${res.resp}`);
    }
    return res;
  };

  try {
    await reader.waitLine();
    await cmd(`EHLO meridian.press`, [250]);

    if (!useImplicitTls) {
      await cmd("STARTTLS", [220]);
      reader.detach();
      const plainSocket = socket;
      socket = tls.connect({ socket: plainSocket, servername: cleanHost });
      socket.setTimeout(15_000, () => {
        socket.destroy(new Error(`SMTP TLS connection timed out (${cleanHost}:${port}).`));
      });
      await new Promise((resolve, reject) => {
        socket.once("secureConnect", resolve);
        socket.once("error", reject);
      });
      reader = createSmtpReader(socket);
      await cmd(`EHLO meridian.press`, [250]);
    }

    if (user && cleanPass) {
      await cmd("AUTH LOGIN", [334]);
      await cmd(Buffer.from(String(user).trim()).toString("base64"), [334]);
      await cmd(Buffer.from(cleanPass).toString("base64"), [235]);
    }
    const cleanFrom = from.match(/<([^>]+)>/)?.[1] || from;
    const msgDomain = cleanFrom.split("@")[1] || "meridian.press";
    await cmd(`MAIL FROM:<${cleanFrom}>`, [250]);
    await cmd(`RCPT TO:<${to}>`, [250, 251]);
    await cmd("DATA", [354]);
    const boundary = `meridian-${randomBytes(8).toString("hex")}`;
    const body = [
      `From: ${from}`,
      `To: ${to}`,
      `Subject: ${subject}`,
      `Date: ${new Date().toUTCString()}`,
      `Message-ID: <${randomBytes(12).toString("hex")}@${msgDomain}>`,
      "MIME-Version: 1.0",
      `Content-Type: multipart/alternative; boundary="${boundary}"`,
      "",
      `--${boundary}`,
      "Content-Type: text/plain; charset=utf-8",
      "",
      smtpDotStuff(text),
      `--${boundary}`,
      "Content-Type: text/html; charset=utf-8",
      "",
      smtpDotStuff(html),
      `--${boundary}--`,
      ".",
    ].join("\r\n");
    await cmd(body, [250]);
    await cmd("QUIT", [221]).catch(() => {});
  } finally {
    reader.detach();
    socket.destroy();
  }
}

async function sendEmail({ to, subject, text, html }) {
  const configuredFrom = (process.env.EMAIL_FROM || "").trim();
  const smtpUser = (process.env.SMTP_USER || "").trim();
  const from = configuredFrom || (smtpUser ? `Meridian Press <${smtpUser}>` : "Meridian Press <no-reply@meridian.press>");

  if (process.env.EMAIL_WEBHOOK_URL) {
    const res = await fetch(process.env.EMAIL_WEBHOOK_URL.trim(), {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ to, subject, text, html, from }),
    });
    if (!res.ok) {
      throw new Error(`Email webhook error: ${res.status} ${await res.text()}`);
    }
    const payload = await res.json().catch(() => ({ ok: true }));
    if (payload && payload.ok === false) {
      throw new Error(`Email webhook rejected: ${payload.error || "unknown error"}`);
    }
    return { sent: true, provider: "webhook" };
  }

  if (process.env.RESEND_API_KEY) {
    const res = await fetch("https://api.resend.com/emails", {
      method: "POST",
      headers: {
        Authorization: `Bearer ${process.env.RESEND_API_KEY}`,
        "Content-Type": "application/json",
      },
      body: JSON.stringify({ from, to: [to], subject, text, html }),
    });
    if (!res.ok) {
      throw new Error(`Resend API error: ${res.status} ${await res.text()}`);
    }
    return { sent: true, provider: "resend" };
  }

  if (process.env.SMTP_HOST && smtpUser && process.env.SMTP_PASS) {
    await sendSmtpMail({
      host: process.env.SMTP_HOST,
      port: Number(process.env.SMTP_PORT || 587),
      user: smtpUser,
      pass: process.env.SMTP_PASS,
      from,
      to,
      subject,
      text,
      html,
    });
    return { sent: true, provider: "smtp" };
  }

  console.warn("[email] Email provider not configured (set EMAIL_WEBHOOK_URL, RESEND_API_KEY, or SMTP_* env vars).");
  return { sent: false, provider: "none" };
}

async function sendPasswordResetEmail({ to, name, resetUrl }) {
  const subject = "Reset your Meridian Press password";
  const text = `Hi ${name},\n\nWe received a request to reset your password. Use the link below within 30 minutes:\n\n${resetUrl}\n\nIf you did not request this, you can safely ignore this email.`;
  const html = `<div style="font-family:Arial,sans-serif;max-width:520px;margin:0 auto;color:#0f172a">
    <h2 style="margin:0 0 12px">Reset your password</h2>
    <p>Hi ${name},</p>
    <p>We received a request to reset your Meridian Press password. Click the button below within <strong>30 minutes</strong>:</p>
    <p style="margin:24px 0"><a href="${resetUrl}" style="background:#1d4ed8;color:#fff;padding:12px 20px;border-radius:8px;text-decoration:none;font-weight:600">Reset Password</a></p>
    <p style="font-size:13px;color:#475569">Or copy this link: ${resetUrl}</p>
    <p style="font-size:12px;color:#64748b">If you did not request this, you can safely ignore this email.</p>
  </div>`;
  return sendEmail({ to, subject, text, html });
}

function makeUnsubscribeToken(email) {
  const cleanEmail = String(email ?? "").trim().toLowerCase();
  const payload = Buffer.from(cleanEmail, "utf8").toString("base64url");
  return `${payload}.${sign(`unsub:${cleanEmail}`)}`;
}

function verifyUnsubscribeToken(token) {
  const parts = String(token ?? "").split(".");
  if (parts.length !== 2) return null;
  try {
    const email = Buffer.from(parts[0], "base64url").toString("utf8").trim().toLowerCase();
    if (!EMAIL_RE.test(email)) return null;
    const expected = sign(`unsub:${email}`);
    const a = Buffer.from(parts[1], "utf8");
    const b = Buffer.from(expected, "utf8");
    if (a.length !== b.length || !timingSafeEqual(a, b)) return null;
    return email;
  } catch {
    return null;
  }
}

async function sendNewsletterWelcomeEmail({ to, baseUrl }) {
  const unsubUrl = `${baseUrl}/api/public/unsubscribe?token=${encodeURIComponent(makeUnsubscribeToken(to))}`;
  const subject = "Welcome to The Sunday note — Meridian Press";
  const text = `Hi there,\n\nThanks for subscribing to The Sunday note from Meridian Press!\n\nEvery Sunday we send one calm, considered digest featuring our best articles and ideas worth keeping.\n\nRead the latest: ${baseUrl}\n\nUnsubscribe anytime: ${unsubUrl}`;
  const html = `<div style="font-family:Arial,sans-serif;max-width:560px;margin:0 auto;color:#0f172a;line-height:1.6">
    <div style="margin-bottom:20px">
      <span style="display:inline-block;background:#1d4ed8;color:#fff;font-weight:700;font-size:13px;padding:6px 10px;border-radius:8px">MP</span>
      <span style="font-size:18px;font-weight:700;margin-left:8px;vertical-align:middle">Meridian Press</span>
    </div>
    <h2 style="margin:0 0 10px;font-size:22px">Welcome to The Sunday note</h2>
    <p style="margin:0 0 14px;color:#334155">You&apos;re on the list! Every Sunday we send one carefully edited email with the best articles we published and one idea worth keeping. No noise, no spam.</p>
    <p style="margin:22px 0"><a href="${escapeEmailHtml(baseUrl)}" style="background:#1d4ed8;color:#fff;padding:11px 18px;border-radius:8px;text-decoration:none;font-weight:600;display:inline-block">Explore latest articles</a></p>
    <hr style="border:none;border-top:1px solid #e2e8f0;margin:24px 0" />
    <p style="font-size:12px;color:#64748b;margin:0">You received this because ${escapeEmailHtml(to)} subscribed at Meridian Press. <a href="${escapeEmailHtml(unsubUrl)}" style="color:#475569">Unsubscribe</a></p>
  </div>`;
  return sendEmail({ to, subject, text, html });
}

function buildSundayNoteEmail({ subject, intro, posts, baseUrl, to }) {
  const unsubUrl = `${baseUrl}/api/public/unsubscribe?token=${encodeURIComponent(makeUnsubscribeToken(to))}`;
  const safeIntro = escapeEmailHtml(intro || "Here are the best stories we published this week on Meridian Press.");
  const postTextLines = posts.map(
    (p, i) => `${i + 1}. ${p.title} (${p.category?.name ?? "Article"})\n   ${p.excerpt ?? ""}\n   Read: ${baseUrl}/blog/${p.slug}`,
  );
  const text = `${intro || "Here are the best stories we published this week on Meridian Press."}\n\n${postTextLines.join("\n\n")}\n\nVisit Meridian Press: ${baseUrl}\nUnsubscribe: ${unsubUrl}`;

  const postsHtml = posts
    .map(
      (p) => `<div style="padding:14px 0;border-bottom:1px solid #e2e8f0">
        <p style="margin:0 0 4px;font-size:11px;font-weight:700;text-transform:uppercase;letter-spacing:0.08em;color:#1d4ed8">${escapeEmailHtml(p.category?.name ?? "Article")}</p>
        <h3 style="margin:0 0 6px;font-size:17px"><a href="${escapeEmailHtml(`${baseUrl}/blog/${p.slug}`)}" style="color:#0f172a;text-decoration:none">${escapeEmailHtml(p.title)}</a></h3>
        <p style="margin:0 0 8px;font-size:13px;color:#475569">${escapeEmailHtml(p.excerpt ?? "")}</p>
        <a href="${escapeEmailHtml(`${baseUrl}/blog/${p.slug}`)}" style="font-size:12px;font-weight:600;color:#1d4ed8;text-decoration:none">Read article →</a>
      </div>`,
    )
    .join("");

  const html = `<div style="font-family:Arial,sans-serif;max-width:580px;margin:0 auto;color:#0f172a;line-height:1.6">
    <div style="margin-bottom:20px">
      <span style="display:inline-block;background:#1d4ed8;color:#fff;font-weight:700;font-size:13px;padding:6px 10px;border-radius:8px">MP</span>
      <span style="font-size:18px;font-weight:700;margin-left:8px;vertical-align:middle">The Sunday note</span>
    </div>
    <h2 style="margin:0 0 12px;font-size:22px">${escapeEmailHtml(subject)}</h2>
    <p style="margin:0 0 18px;color:#334155;white-space:pre-line">${safeIntro}</p>
    ${posts.length ? `<div style="border-top:1px solid #e2e8f0">${postsHtml}</div>` : ""}
    <p style="margin:24px 0"><a href="${escapeEmailHtml(baseUrl)}" style="background:#1d4ed8;color:#fff;padding:11px 18px;border-radius:8px;text-decoration:none;font-weight:600;display:inline-block">Read more on Meridian Press</a></p>
    <hr style="border:none;border-top:1px solid #e2e8f0;margin:24px 0" />
    <p style="font-size:12px;color:#64748b;margin:0">Sent by Meridian Press to ${escapeEmailHtml(to)}. <a href="${escapeEmailHtml(unsubUrl)}" style="color:#475569">Unsubscribe</a></p>
  </div>`;

  return { subject, text, html };
}

async function sendSundayNoteBroadcast({ subject, intro, includeLatest = true, baseUrl }) {
  const cols = await getCollections();
  const activeSubs = await cols.subscribers
    .find({ status: { $ne: "unsubscribed" } }, { projection: { _id: 0, email: 1 } })
    .toArray();
  let posts = [];
  if (includeLatest) {
    const catalog = await loadCatalog();
    posts = catalog.posts.filter((p) => p.status === "published").slice(0, 5);
  }
  let sent = 0;
  let failed = 0;
  for (const sub of activeSubs) {
    try {
      const payload = buildSundayNoteEmail({ subject, intro, posts, baseUrl, to: sub.email });
      const res = await sendEmail({ to: sub.email, ...payload });
      if (res?.sent) sent += 1;
      else failed += 1;
    } catch (err) {
      failed += 1;
      console.error("[newsletter] Failed sending Sunday note to", sub.email, err.message);
    }
  }
  const nowIso = new Date().toISOString();
  await cols.settings.updateOne(
    { key: "last_sunday_note_sent" },
    { $set: { key: "last_sunday_note_sent", value: nowIso.slice(0, 10) } },
    { upsert: true },
  );
  await cols.settings.updateOne(
    { key: "last_sunday_note_meta" },
    {
      $set: {
        key: "last_sunday_note_meta",
        value: JSON.stringify({ sentAt: nowIso, subject, sent, failed, total: activeSubs.length }),
      },
    },
    { upsert: true },
  );
  return { sent, failed, total: activeSubs.length };
}

let sundaySchedulerRunning = false;
async function runWeeklySundayNoteCheck() {
  if (sundaySchedulerRunning) return;
  sundaySchedulerRunning = true;
  try {
    const { settings } = await getCollections();
    const autoRow = await settings.findOne({ key: "sunday_note_auto_enabled" });
    if (autoRow?.value !== "true") return;
    const now = new Date();
    const targetHour = Number(process.env.SUNDAY_NOTE_HOUR_UTC ?? 9);
    if (now.getUTCDay() !== 0 || now.getUTCHours() < targetHour) return;
    const todayIso = now.toISOString().slice(0, 10);
    const lastRow = await settings.findOne({ key: "last_sunday_note_sent" });
    if (lastRow?.value === todayIso) return;

    const baseUrl = getAppBaseUrl();
    const subject = `The Sunday note — ${now.toLocaleDateString("en-US", { month: "long", day: "numeric", year: "numeric" })}`;
    const intro = "Happy Sunday! Here are our top stories from the week at Meridian Press.";
    const result = await sendSundayNoteBroadcast({ subject, intro, includeLatest: true, baseUrl });
    void recordNotification({
      audience: "admin",
      type: "newsletter",
      title: `Weekly Sunday note sent (${result.sent}/${result.total})`,
      description: result.failed > 0 ? `${result.failed} delivery error(s).` : "All active subscribers received this week's digest.",
      href: "/admin/subscribers",
      tone: result.failed > 0 ? "amber" : "emerald",
    });
    void recordActivity({
      userName: "System Scheduler",
      userRole: "admin",
      category: "public",
      action: "Auto-sent weekly Sunday note",
      description: `Sent to ${result.sent} of ${result.total} active subscriber(s).`,
      target: "/admin/subscribers",
    });
  } catch (err) {
    console.error("[newsletter] Weekly scheduler error:", err.message);
  } finally {
    sundaySchedulerRunning = false;
  }
}

const OTP_TTL_MS = 10 * 60 * 1000;
const OTP_COOLDOWN_MS = 60 * 1000;
const OTP_MAX_ATTEMPTS = 5;

async function sendOtpEmail({ to, name, otp, purpose = "verify" }) {
  const isReset = purpose === "reset";
  const subject = isReset
    ? "Your Meridian Press password reset OTP"
    : "Verify your Meridian Press email address";
  const text = isReset
    ? `Hi ${name},\n\nYour Meridian Press password reset code is: ${otp}\n\nThis code expires in 10 minutes. If you did not request a password reset, you can safely ignore this email.`
    : `Hi ${name},\n\nYour Meridian Press verification code is: ${otp}\n\nThis code expires in 10 minutes. If you did not create an account, you can ignore this email.`;
  const html = `<div style="font-family:Arial,sans-serif;max-width:520px;margin:0 auto;color:#0f172a">
    <h2 style="margin:0 0 12px">${isReset ? "Reset your password" : "Verify your email"}</h2>
    <p>Hi ${name},</p>
    <p>${isReset ? "Enter this 6-digit code to reset your Meridian Press password:" : "Enter this 6-digit verification code to activate your Meridian Press writer account:"}</p>
    <p style="margin:24px 0;font-size:32px;font-weight:700;letter-spacing:0.2em;color:#1d4ed8">${otp}</p>
    <p style="font-size:13px;color:#475569">This code expires in <strong>10 minutes</strong>.</p>
    <p style="font-size:12px;color:#64748b">If you did not request this, you can safely ignore this email.</p>
  </div>`;
  return sendEmail({ to, subject, text, html });
}

async function issueEmailOtp(user, purpose = "verify") {
  const { emailOtps } = await getCollections();
  await emailOtps.updateMany(
    { userId: user.id, purpose, verifiedAt: null },
    { $set: { expiresAt: new Date(0) } },
  );
  const otp = String(randomInt(100000, 1000000));
  const now = new Date();
  await emailOtps.insertOne({
    userId: user.id,
    email: user.email,
    purpose,
    otpHash: hashToken(`${user.id}:${purpose}:${otp}`),
    attempts: 0,
    maxAttempts: OTP_MAX_ATTEMPTS,
    expiresAt: new Date(now.getTime() + OTP_TTL_MS),
    lastSentAt: now,
    verifiedAt: null,
    createdAt: now,
  });
  return sendOtpEmail({ to: user.email, name: user.name, otp, purpose });
}

function isOriginAllowed(origin) {
  if (!origin) return true;
  if (ALLOWED_ORIGINS.includes("*")) return true;
  const normalized = origin.replace(/\/+$/, "");
  if (ALLOWED_ORIGINS.includes(normalized)) return true;
  if (/^http:\/\/(localhost|127\.0\.0\.1)(:\d+)?$/.test(normalized)) return true;
  return ALLOWED_ORIGINS.some((pattern) => {
    if (!pattern.includes("*")) return false;
    const regex = new RegExp(`^${pattern.replace(/[.+?^${}()|[\]\\]/g, "\\$&").replace(/\*/g, ".*")}$`);
    return regex.test(normalized);
  });
}

if (!MONGODB_URI) {
  throw new Error("MONGODB_URI is required in backend/.env or .env.local");
}

const client = new MongoClient(MONGODB_URI);
let dbPromise = null;

async function getDb() {
  if (!dbPromise) {
    dbPromise = client.connect().then((c) => {
      const db = c.db();
      if (db.databaseName === "test") {
        console.warn("[db] Connected to default 'test' database. Ensure MONGODB_URI includes '/blog_db' for persistent data.");
      }
      return db;
    });
  }
  return dbPromise;
}

async function getCollections() {
  const db = await getDb();
  return {
    db,
    users: db.collection("users"),
    categories: db.collection("categories"),
    tags: db.collection("tags"),
    posts: db.collection("posts"),
    postTags: db.collection("post_tags"),
    comments: db.collection("comments"),
    messages: db.collection("messages"),
    media: db.collection("media"),
    mediaBlobs: db.collection("media_blobs"),
    notifications: db.collection("notifications"),
    activityLogs: db.collection("activity_logs"),
    subscribers: db.collection("subscribers"),
    settings: db.collection("settings"),
    pages: db.collection("pages"),
    counters: db.collection("counters"),
    translations: db.collection("translations"),
    passwordResets: db.collection("password_resets"),
    emailOtps: db.collection("email_otps"),
    pendingSignups: db.collection("pending_signups"),
  };
}

async function saveUploadedWebp(fileName, webpBuffer, contentType = "image/webp") {
  const { mediaBlobs } = await getCollections();
  await mediaBlobs.updateOne(
    { fileName },
    {
      $set: {
        fileName,
        contentType,
        data: new Binary(webpBuffer),
        size: webpBuffer.length,
        updatedAt: new Date(),
      },
    },
    { upsert: true },
  );
  try {
    await mkdir(path.join(BACKEND_DIR, "uploads"), { recursive: true });
    await writeFile(path.join(BACKEND_DIR, "uploads", fileName), webpBuffer);
  } catch {
    // Ephemeral disk write failure is safe because MongoDB media_blobs is the source of truth.
  }
}

async function recordNotification({ audience = "admin", userId = null, type = "info", title, description = "", href = "/", tone = "blue" }) {
  try {
    const { notifications } = await getCollections();
    const id = `evt-${Date.now()}-${randomBytes(4).toString("hex")}`;
    await notifications.insertOne({
      id,
      audience,
      userId,
      type,
      title: String(title ?? "").slice(0, 200),
      description: String(description ?? "").slice(0, 400),
      href,
      tone,
      createdAt: new Date(),
    });
  } catch (err) {
    console.error("[notifications] Failed to save event:", err.message);
  }
}

function getReqIp(req) {
  if (!req) return null;
  const fwd = String(req.headers?.["x-forwarded-for"] ?? "").split(",")[0].trim();
  return (fwd || req.socket?.remoteAddress || req.ip || "").replace(/^::ffff:/, "").slice(0, 80) || null;
}

async function recordActivity({
  req = null,
  user = null,
  userName = null,
  userEmail = null,
  userRole = null,
  category = "system",
  action,
  description = "",
  target = null,
}) {
  try {
    const { activityLogs } = await getCollections();
    const id = `act-${Date.now()}-${randomBytes(4).toString("hex")}`;
    await activityLogs.insertOne({
      id,
      userId: user?.id ?? null,
      userName: String(user?.name ?? userName ?? "Guest").slice(0, 120),
      userEmail: user?.email ?? userEmail ?? null,
      userRole: user?.role ?? userRole ?? "public",
      category: String(category).slice(0, 40),
      action: String(action ?? "").slice(0, 120),
      description: String(description ?? "").slice(0, 500),
      target: target ? String(target).slice(0, 200) : null,
      ip: getReqIp(req),
      createdAt: new Date(),
    });
  } catch (err) {
    console.error("[activity] Failed to record activity log:", err.message);
  }
}

async function getNextSequence(name) {
  const { counters } = await getCollections();
  const result = await counters.findOneAndUpdate(
    { _id: name },
    { $inc: { seq: 1 } },
    { upsert: true, returnDocument: "after" },
  );
  return result?.seq ?? 1;
}

function hashPassword(password) {
  return createHash("sha256").update(password).digest("hex");
}

function sign(value) {
  return createHmac("sha256", SECRET).update(value).digest("base64url");
}

function createSessionToken(uid) {
  const payload = { uid, exp: Date.now() + SESSION_IDLE_MS };
  const body = Buffer.from(JSON.stringify(payload)).toString("base64url");
  return `${body}.${sign(body)}`;
}

function verifySessionToken(token) {
  if (!token) return null;
  const [body, signature] = token.split(".");
  if (!body || !signature) return null;
  const expected = sign(body);
  const a = Buffer.from(signature);
  const b = Buffer.from(expected);
  if (a.length !== b.length || !timingSafeEqual(a, b)) return null;
  try {
    const payload = JSON.parse(Buffer.from(body, "base64url").toString());
    if (!payload.uid || payload.exp < Date.now()) return null;
    return payload.uid;
  } catch {
    return null;
  }
}

function blocksToPlainText(blocks) {
  if (!Array.isArray(blocks)) return "";
  return blocks
    .map((block) => {
      if (block.type === "list" || block.type === "ul" || block.type === "ol") return (block.items || []).join(" ");
      if (block.type === "table") {
        return [...(block.head || block.headers || []), ...(block.rows || []).flat()].join(" ");
      }
      if (block.type === "code") return block.code || "";
      if (block.type === "image") return block.alt || block.caption || "";
      return block.text || "";
    })
    .join(" ");
}

function wordCount(blocks) {
  return blocksToPlainText(blocks).trim().split(/\s+/).filter(Boolean).length;
}

function markdownToBlocks(markdown) {
  const lines = String(markdown ?? "").replace(/\r\n/g, "\n").split("\n");
  const blocks = [];
  let paragraph = [];
  let listItems = [];
  let listOrdered = false;
  let inCode = false;
  let codeLines = [];
  let codeLang = "";

  const flushParagraph = () => {
    if (!paragraph.length) return;
    blocks.push({ type: "p", text: paragraph.join(" ").trim() });
    paragraph = [];
  };

  const flushList = () => {
    if (!listItems.length) return;
    blocks.push({ type: listOrdered ? "ol" : "ul", items: listItems });
    listItems = [];
  };

  const splitTableRow = (row) =>
    row
      .replace(/^\|/, "")
      .replace(/\|$/, "")
      .split("|")
      .map((cell) => cell.trim());
  const isTableSep = (row) => /^\|[\s:|-]+\|$/.test(row.trim()) && row.includes("-");

  for (let idx = 0; idx < lines.length; idx++) {
    const rawLine = lines[idx];
    const line = rawLine.replace(/\t/g, "  ").trimEnd();
    if (line.startsWith("```")) {
      flushParagraph();
      flushList();
      if (inCode) {
        blocks.push({ type: "code", language: codeLang || "ts", code: codeLines.join("\n") });
        inCode = false;
        codeLines = [];
        codeLang = "";
      } else {
        inCode = true;
        codeLang = line.slice(3).trim();
      }
      continue;
    }
    if (inCode) {
      codeLines.push(rawLine);
      continue;
    }
    const trimmed = line.trim();
    if (!trimmed) {
      flushParagraph();
      flushList();
      continue;
    }
    if (trimmed.startsWith("|")) {
      flushParagraph();
      flushList();
      const tableLines = [];
      while (idx < lines.length && lines[idx].trim().startsWith("|")) {
        tableLines.push(lines[idx].trim());
        idx++;
      }
      idx--;
      const dataRows = tableLines.filter((r) => !isTableSep(r));
      const head = dataRows[0] ? splitTableRow(dataRows[0]) : [];
      const rows = dataRows.slice(1).map(splitTableRow);
      blocks.push({ type: "table", head, rows });
      continue;
    }
    const ulMatch = line.match(/^(\s*)[-*]\s+(.*)$/);
    const olMatch = line.match(/^(\s*)\d+\.\s+(.*)$/);
    const imageMatch = trimmed.match(/^!\[(.*?)\]\((.*?)(?:\s+"(.*?)")?\)$/);
    if (/^<p align="(left|center|right|justify)">([\s\S]*?)<\/p>$/i.test(trimmed)) {
      flushParagraph();
      flushList();
      const alignMatch = trimmed.match(/^<p align="(left|center|right|justify)">([\s\S]*?)<\/p>$/i);
      if (alignMatch) {
        blocks.push({ type: "p", text: alignMatch[2].trim(), align: alignMatch[1].toLowerCase() });
      }
    } else if (trimmed === "[AD]") {
      flushParagraph();
      flushList();
      blocks.push({ type: "ad" });
    } else if (/^(-{3,}|\*{3,})$/.test(trimmed)) {
      flushParagraph();
      flushList();
      blocks.push({ type: "hr" });
    } else if (imageMatch) {
      flushParagraph();
      flushList();
      blocks.push({
        type: "image",
        alt: imageMatch[1] || "",
        src: imageMatch[2] || "",
        caption: imageMatch[3] || "",
      });
    } else if (trimmed.startsWith("#### ")) {
      flushParagraph();
      flushList();
      blocks.push({ type: "h4", text: trimmed.slice(5).trim() });
    } else if (trimmed.startsWith("### ")) {
      flushParagraph();
      flushList();
      blocks.push({ type: "h3", text: trimmed.slice(4).trim() });
    } else if (trimmed.startsWith("## ")) {
      flushParagraph();
      flushList();
      blocks.push({ type: "h2", text: trimmed.slice(3).trim() });
    } else if (trimmed.startsWith("> ")) {
      flushParagraph();
      flushList();
      blocks.push({ type: "quote", text: trimmed.slice(2).trim() });
    } else if (trimmed.startsWith("::: ")) {
      flushParagraph();
      flushList();
      const [title, ...rest] = trimmed.slice(4).split("|");
      blocks.push({ type: "callout", title: (title || "Note").trim(), text: rest.join("|").trim() });
    } else if (ulMatch) {
      flushParagraph();
      const indent = ulMatch[1].length;
      if (indent === 0) {
        if (listItems.length && listOrdered) flushList();
        listOrdered = false;
        listItems.push(ulMatch[2].trim());
      } else if (listItems.length) {
        listItems.push(`${" ".repeat(indent)}- ${ulMatch[2].trim()}`);
      } else {
        listOrdered = false;
        listItems.push(ulMatch[2].trim());
      }
    } else if (olMatch) {
      flushParagraph();
      const indent = olMatch[1].length;
      if (indent === 0) {
        if (listItems.length && !listOrdered) flushList();
        listOrdered = true;
        listItems.push(olMatch[2].trim());
      } else if (listItems.length) {
        listItems.push(`${" ".repeat(indent)}1. ${olMatch[2].trim()}`);
      } else {
        listOrdered = true;
        listItems.push(olMatch[2].trim());
      }
    } else {
      flushList();
      paragraph.push(trimmed);
    }
  }
  flushParagraph();
  flushList();
  return blocks;
}

const FALLBACK_AUTHOR = {
  id: 0,
  username: "editorial",
  email: "hello@meridian.press",
  name: "Meridian Editorial",
  avatar: null,
  bio: "",
  role: "writer",
  status: "active",
  website: null,
  twitter: null,
  linkedin: null,
  instagram: null,
  facebook: null,
  emailVerified: true,
  postCount: 0,
  createdAt: new Date().toISOString(),
};

const FALLBACK_CATEGORY = {
  id: 0,
  name: "Uncategorised",
  slug: "uncategorised",
  description: "",
  parentId: null,
};

function toIso(value) {
  if (!value) return new Date().toISOString();
  return value instanceof Date ? value.toISOString() : new Date(value).toISOString();
}

let seedPromise = null;

async function ensureSeeded() {
  if (seedPromise) return seedPromise;
  seedPromise = (async () => {
    const cols = await getCollections();
    const catCount = await cols.categories.countDocuments({}, { limit: 1 });
    if (catCount === 0) {
      await cols.categories.insertMany([
        { id: 1, name: "Technology", slug: "technology", description: "Deep dives into software, AI, and mobile ecosystems.", parentId: null, createdAt: new Date() },
        { id: 2, name: "AI & Automation", slug: "ai-automation", description: "Practical artificial intelligence tools and workflows.", parentId: 1, createdAt: new Date() },
        { id: 3, name: "Mobile & Web", slug: "mobile-web", description: "Modern web performance, Core Web Vitals, and mobile UX.", parentId: 1, createdAt: new Date() },
        { id: 4, name: "Personal Thoughts", slug: "personal-thoughts", description: "Reflective essays, life lessons, and multilingual perspectives.", parentId: null, createdAt: new Date() },
        { id: 5, name: "Lifestyle", slug: "lifestyle", description: "Intentional living, productivity, and digital minimalism.", parentId: null, createdAt: new Date() },
        { id: 6, name: "Business", slug: "business", description: "Creator economy, AdSense monetization, and digital strategy.", parentId: null, createdAt: new Date() },
      ]);
      await cols.counters.updateOne({ _id: "categories" }, { $max: { seq: 6 } }, { upsert: true });
    }

    const userCount = await cols.users.countDocuments({}, { limit: 1 });
    if (userCount === 0) {
      const demoHash = hashPassword("demo1234");
      await cols.users.insertMany([
        {
          id: 1,
          username: "elena",
          email: "elena@meridian.press",
          name: "Elena Marchetti",
          role: "admin",
          status: "active",
          avatar: "/images/author-elena.webp",
          bio: "Editor-in-chief covering technology, AI, and editorial strategy.",
          website: null,
          twitter: null,
          linkedin: null,
          passwordHash: demoHash,
          createdAt: new Date(),
        },
        {
          id: 2,
          username: "daniel",
          email: "daniel@meridian.press",
          name: "Daniel Okafor",
          role: "writer",
          status: "active",
          avatar: "/images/author-daniel.webp",
          bio: "Contributing writer covering business, creator economy, and lifestyle.",
          website: null,
          twitter: null,
          linkedin: null,
          passwordHash: demoHash,
          createdAt: new Date(),
        },
      ]);
      await cols.counters.updateOne({ _id: "users" }, { $max: { seq: 2 } }, { upsert: true });
    }

    const postCount = await cols.posts.countDocuments({}, { limit: 1 });
    if (postCount === 0) {
      const now = new Date();
      await cols.posts.insertMany([
        {
          id: 1,
          authorId: 1,
          categoryId: 2,
          title: "Why Small Software Teams Ship Faster Than Large Ones",
          slug: "why-small-software-teams-ship-faster",
          excerpt: "Clear ownership, fewer handoffs, and focused architecture beat bloated headcount in modern product engineering.",
          content: [
            { type: "p", text: "Small engineering teams succeed because communication overhead stays low and every contributor understands the full system." },
            { type: "h2", text: "Ownership over coordination" },
            { type: "p", text: "When three people own a feature end to end, decisions happen in minutes instead of waiting for weekly alignment meetings." },
          ],
          featuredImage: "/images/workspace.webp",
          featuredAlt: "Open laptop on a bright workspace desk",
          featuredCaption: "A clean desk is the beginning of a longer thought.",
          status: "published",
          feedback: null,
          isFeatured: true,
          views: 1420,
          readingTime: 4,
          metaTitle: "Why Small Software Teams Ship Faster",
          metaDescription: "Clear ownership and focused architecture in modern product engineering.",
          publishedAt: now,
          createdAt: now,
          updatedAt: now,
        },
        {
          id: 2,
          authorId: 2,
          categoryId: 6,
          title: "Building a Sustainable Independent Publication",
          slug: "building-sustainable-independent-publication",
          excerpt: "How thoughtful editorial standards, fast pages, and reader trust compound into durable media revenue.",
          content: [
            { type: "p", text: "Independent publications thrive when they respect reader attention and keep page performance fast." },
            { type: "h2", text: "Clarity and trust" },
            { type: "p", text: "Consistent publishing schedules and transparent editorial policies turn casual visitors into regular readers." },
          ],
          featuredImage: "/images/desk-coffee.webp",
          featuredAlt: "Black coffee mug beside a laptop",
          featuredCaption: "The first cup of the day, still warm.",
          status: "published",
          feedback: null,
          isFeatured: true,
          views: 980,
          readingTime: 5,
          metaTitle: "Building a Sustainable Independent Publication",
          metaDescription: "Editorial standards, fast pages, and reader trust.",
          publishedAt: now,
          createdAt: now,
          updatedAt: now,
        },
        {
          id: 3,
          authorId: 1,
          categoryId: 3,
          title: "Modern Web Performance and Core Web Vitals",
          slug: "modern-web-performance-core-web-vitals",
          excerpt: "Practical steps to eliminate layout shift, optimize WebP media, and keep interaction latency under 100ms.",
          content: [
            { type: "p", text: "Fast web pages are not an afterthought—they directly shape reader retention and search visibility." },
            { type: "h2", text: "Zero layout shift" },
            { type: "p", text: "Always set explicit width and height attributes on images and reserve space for dynamic slots." },
          ],
          featuredImage: "/images/ai-network.webp",
          featuredAlt: "Abstract neural network visualization",
          featuredCaption: "Connected data flows.",
          status: "published",
          feedback: null,
          isFeatured: true,
          views: 845,
          readingTime: 4,
          metaTitle: "Modern Web Performance and Core Web Vitals",
          metaDescription: "Eliminate layout shift and keep interaction latency low.",
          publishedAt: now,
          createdAt: now,
          updatedAt: now,
        },
        {
          id: 4,
          authorId: 2,
          categoryId: 5,
          title: "Intentional Living and Digital Minimalism",
          slug: "intentional-living-digital-minimalism",
          excerpt: "Quiet mornings, fewer notifications, and deliberate reading habits make room for deeper work.",
          content: [
            { type: "p", text: "Reducing digital noise starts with choosing which tools and publications deserve your daily attention." },
          ],
          featuredImage: "/images/swiss-lake.webp",
          featuredAlt: "Turquoise alpine lake surrounded by green mountains",
          featuredCaption: "Calm mornings at first light.",
          status: "published",
          feedback: null,
          isFeatured: false,
          views: 620,
          readingTime: 3,
          metaTitle: "Intentional Living and Digital Minimalism",
          metaDescription: "Deliberate habits for deeper focus.",
          publishedAt: now,
          createdAt: now,
          updatedAt: now,
        },
        {
          id: 5,
          authorId: 1,
          categoryId: 4,
          title: "Why Writing in Public Clarifies Your Thinking",
          slug: "why-writing-in-public-clarifies-thinking",
          excerpt: "Putting half-formed ideas into clear paragraphs forces you to test what you actually believe.",
          content: [
            { type: "p", text: "Writing is not just a way to share conclusions—it is how we discover whether an argument holds together." },
          ],
          featuredImage: "/images/code-face.webp",
          featuredAlt: "Person in low light reading code",
          featuredCaption: "Writing is a way of reading a problem carefully.",
          status: "published",
          feedback: null,
          isFeatured: false,
          views: 510,
          readingTime: 3,
          metaTitle: "Why Writing in Public Clarifies Your Thinking",
          metaDescription: "Testing ideas through clear writing.",
          publishedAt: now,
          createdAt: now,
          updatedAt: now,
        },
      ]);
      await cols.counters.updateOne({ _id: "posts" }, { $max: { seq: 5 } }, { upsert: true });
    }

    const requiredPages = [
      {
        slug: "privacy-policy",
        title: "Privacy Policy",
        description: "How Meridian Press collects, uses and protects your personal information when you read, subscribe or contribute.",
        content: [
          { type: "h2", text: "Information We Collect" },
          { type: "p", text: "When you browse Meridian Press, we do not require you to create an account. We only collect personal information you voluntarily provide—such as your email address when subscribing to The Sunday note, your name and email when submitting a comment or contact message, or account details when registering as a writer." },
          { type: "h2", text: "Cookies and Essential Storage" },
          { type: "p", text: "We use essential HTTP-only session cookies to keep signed-in writers and editors authenticated, a CSRF security cookie to protect form submissions, and browser localStorage to remember your preferred display language." },
          { type: "h2", text: "Data Retention and Your Rights" },
          { type: "p", text: "We retain personal information only for as long as needed to provide the services you requested or satisfy legal obligations. You may request access, correction or deletion of your personal data by emailing hello@meridian.press." },
        ],
      },
      {
        slug: "terms",
        title: "Terms of Service",
        description: "The terms and editorial rules that govern reading, commenting and publishing on Meridian Press.",
        content: [
          { type: "h2", text: "Acceptance of Terms" },
          { type: "p", text: "By accessing or using Meridian Press, you agree to these Terms of Service and all applicable laws." },
          { type: "h2", text: "Editorial Content and Submissions" },
          { type: "p", text: "Articles, essays and site design are protected by copyright. Contributors confirm their submissions are original and free of infringement, and all drafts undergo editorial review before publication." },
          { type: "h2", text: "Limitation of Liability" },
          { type: "p", text: "Meridian Press is provided as-is without warranties of any kind. We are not liable for indirect or consequential damages arising from use of the site." },
        ],
      },
      {
        slug: "disclaimer",
        title: "Disclaimer",
        description: "Important information about editorial opinions, accuracy, external links and advertising disclosures.",
        content: [
          { type: "h2", text: "General Information Only" },
          { type: "p", text: "Content published on Meridian Press is for informational and educational purposes only and should not be relied upon as legal, financial, medical or professional advice." },
          { type: "h2", text: "Accuracy and External Links" },
          { type: "p", text: "If you spot a factual error, please email hello@meridian.press. We are not responsible for the content or privacy practices of external websites linked from our articles." },
        ],
      },
      {
        slug: "about",
        title: "About Meridian Press",
        description: "An independent publication dedicated to clear, practical writing about technology, business, lifestyle and personal ideas.",
        content: [
          { type: "h2", text: "Our Editorial Mission" },
          { type: "p", text: "Meridian Press publishes thoughtful, readable articles for curious people who prefer depth over noise." },
          { type: "h2", text: "Write With Us" },
          { type: "p", text: "Create a writer account to draft and submit original articles for editorial review." },
        ],
      },
      {
        slug: "contact",
        title: "Get in touch",
        description: "Send pitches, corrections, advertising enquiries or general feedback directly to the editorial desk.",
        content: [
          { type: "h2", text: "Editorial Desk" },
          { type: "p", text: "Use the contact form to reach our editors. We aim to respond within two working days." },
        ],
      },
    ];
    for (const page of requiredPages) {
      const exists = await cols.pages.findOne({ slug: page.slug }, { projection: { _id: 1 } });
      if (!exists) {
        await cols.pages.insertOne({ ...page, updatedAt: new Date() });
      }
    }
  })().catch((err) => {
    seedPromise = null;
    throw err;
  });
  return seedPromise;
}

async function loadCatalog() {
  await ensureSeeded();
  const cols = await getCollections();
  const [
    userRows,
    categoryRows,
    tagRows,
    postRows,
    postTagRows,
    mediaRows,
    messageRows,
    pageRows,
    settingRows,
    commentRows,
    notificationRows,
  ] = await Promise.all([
    cols.users.find({}).sort({ id: 1 }).toArray(),
    cols.categories.find({}).sort({ id: 1 }).toArray(),
    cols.tags.find({}).sort({ id: 1 }).toArray(),
    cols.posts.find({}).sort({ updatedAt: -1, id: -1 }).toArray(),
    cols.postTags.find({}).toArray(),
    cols.media.find({}).sort({ id: -1 }).toArray(),
    cols.messages.find({}).sort({ createdAt: -1 }).toArray(),
    cols.pages.find({}).toArray(),
    cols.settings.find({}).toArray(),
    cols.comments.find({ status: "approved" }).sort({ createdAt: -1 }).toArray(),
    cols.notifications.find({}).sort({ createdAt: -1 }).limit(80).toArray(),
  ]);

  const categoryMap = new Map(
    categoryRows.map((row) => [
      row.id,
      {
        id: row.id,
        name: row.name,
        slug: row.slug,
        description: row.description ?? "",
        parentId: row.parentId ?? null,
      },
    ]),
  );

  const tagsById = new Map(
    tagRows.map((row) => [row.id, { id: row.id, name: row.name, slug: row.slug }]),
  );
  const tagsByPost = new Map();
  for (const relation of postTagRows) {
    const tag = tagsById.get(relation.tagId);
    if (!tag) continue;
    const list = tagsByPost.get(relation.postId) ?? [];
    list.push(tag);
    tagsByPost.set(relation.postId, list);
  }

  const commentsByPost = new Map();
  for (const row of commentRows) {
    const list = commentsByPost.get(row.postId) ?? [];
    list.push({
      id: row.id,
      name: row.name,
      body: row.body,
      createdAt: toIso(row.createdAt),
    });
    commentsByPost.set(row.postId, list);
  }

  const userItems = userRows.map((row) => ({
    id: row.id,
    username: row.username,
    email: row.email,
    name: row.name,
    avatar: row.avatar ?? null,
    bio: row.bio ?? null,
    role: row.role === "admin" ? "admin" : "writer",
    status: row.status,
    website: row.website ?? null,
    twitter: row.twitter ?? null,
    linkedin: row.linkedin ?? null,
    instagram: row.instagram ?? null,
    facebook: row.facebook ?? null,
    emailVerified: row.emailVerified !== false,
    postCount: postRows.filter((post) => post.authorId === row.id).length,
    createdAt: toIso(row.createdAt),
  }));
  const userMap = new Map(userItems.map((user) => [user.id, user]));

  const postItems = postRows.map((row) => {
    const author = userMap.get(row.authorId) ?? FALLBACK_AUTHOR;
    const category = categoryMap.get(row.categoryId) ?? FALLBACK_CATEGORY;
    const content = row.content ?? [];
    return {
      id: row.id,
      title: row.title,
      slug: row.slug,
      excerpt: row.excerpt ?? "",
      image: row.featuredImage ?? null,
      imageAlt: row.featuredAlt ?? null,
      imageCaption: row.featuredCaption ?? null,
      status: row.status,
      feedback: row.feedback ?? null,
      featured: Boolean(row.isFeatured),
      views: row.views ?? 0,
      readingTime: row.readingTime || Math.max(1, Math.round(wordCount(content) / 200)),
      metaTitle: row.metaTitle ?? "",
      metaDescription: row.metaDescription ?? "",
      publishedAt: row.publishedAt ? toIso(row.publishedAt) : null,
      updatedAt: toIso(row.updatedAt),
      author,
      category,
      parentCategory: category.parentId ? categoryMap.get(category.parentId) ?? null : null,
      content,
      tags: tagsByPost.get(row.id) ?? [],
      comments: commentsByPost.get(row.id) ?? [],
      wordCount: wordCount(content),
    };
  });

  return {
    users: userItems,
    categories: Array.from(categoryMap.values()),
    tags: tagRows.map((row) => ({ id: row.id, name: row.name, slug: row.slug })),
    posts: postItems,
    media: mediaRows.map((row) => ({
      id: row.id,
      ownerId: row.ownerId ?? null,
      uploaderName: row.ownerId
        ? (userMap.get(row.ownerId)?.name ?? "Unknown")
        : "Admin / Legacy",
      url: row.url,
      alt: row.alt ?? "",
      caption: row.caption ?? null,
      width: row.width ?? 1200,
      height: row.height ?? 800,
      format: row.format ?? "webp",
      status: row.status === "inactive" ? "inactive" : "active",
      createdAt: toIso(row.createdAt),
    })),
    messages: messageRows.map((row) => ({
      id: row.id,
      name: row.name,
      email: row.email,
      phone: row.phone ?? null,
      subject: row.subject,
      body: row.body,
      read: Boolean(row.read),
      createdAt: toIso(row.createdAt),
    })),
    pages: pageRows.map((row) => ({
      slug: row.slug,
      title: row.title,
      description: row.description ?? "",
      content: row.content ?? [],
      updatedAt: toIso(row.updatedAt),
    })),
    settings: Object.fromEntries(settingRows.map((row) => [row.key, row.value])),
    notifications: notificationRows.map((row) => ({
      id: row.id,
      audience: row.audience ?? "admin",
      userId: row.userId ?? null,
      type: row.type ?? "info",
      title: row.title,
      description: row.description ?? "",
      href: row.href ?? "/",
      tone: row.tone ?? "blue",
      createdAt: toIso(row.createdAt),
    })),
  };
}

async function uniqueSlug(collectionName, base, excludeId = null) {
  const cols = await getCollections();
  const col = cols[collectionName];
  const value = slugify(base) || "item";
  let candidate = value;
  let attempt = 2;
  while (true) {
    const query = excludeId ? { slug: candidate, id: { $ne: excludeId } } : { slug: candidate };
    const found = await col.findOne(query, { projection: { id: 1 } });
    if (!found) return candidate;
    candidate = `${value}-${attempt}`;
    attempt += 1;
  }
}

async function uniqueUsername(name) {
  const { users } = await getCollections();
  const base = slugify(name) || `writer-${Date.now()}`;
  let candidate = base;
  let attempt = 2;
  while (true) {
    const found = await users.findOne({ username: candidate }, { projection: { id: 1 } });
    if (!found) return candidate;
    candidate = `${base}-${attempt}`;
    attempt += 1;
  }
}

async function ensureTags(names) {
  const { tags } = await getCollections();
  const result = [];
  for (const raw of names) {
    const name = raw.trim().slice(0, 60);
    if (!name) continue;
    const slug = slugify(name);
    const existing = await tags.findOne({ slug }, { projection: { id: 1 } });
    if (existing) {
      result.push(existing.id);
      continue;
    }
    const id = await getNextSequence("tags");
    await tags.insertOne({ id, name, slug });
    result.push(id);
  }
  return result;
}

const app = express();
app.disable("x-powered-by");
app.set("trust proxy", 1);
app.use((_req, res, next) => {
  res.setHeader("X-Content-Type-Options", "nosniff");
  res.setHeader("X-Frame-Options", "DENY");
  res.setHeader("Referrer-Policy", "strict-origin-when-cross-origin");
  res.setHeader("Permissions-Policy", "camera=(), microphone=(), geolocation=()");
  res.setHeader("Cross-Origin-Resource-Policy", "cross-origin");
  res.setHeader(
    "Content-Security-Policy",
    "default-src 'self'; img-src 'self' data: https: blob:; style-src 'self' 'unsafe-inline' https://fonts.googleapis.com; font-src 'self' https://fonts.gstatic.com data:; script-src 'self' 'unsafe-inline' https://pagead2.googlesyndication.com https://www.googletagmanager.com; connect-src 'self' https://newsblog-backend-ulss.onrender.com https://pagead2.googlesyndication.com; frame-src 'self' https://googleads.g.doubleclick.net; object-src 'none'; base-uri 'self'; frame-ancestors 'none'",
  );
  if (IS_PROD) {
    res.setHeader("Strict-Transport-Security", "max-age=31536000; includeSubDomains");
  }
  next();
});
app.use(
  cors({
    origin(origin, callback) {
      if (isOriginAllowed(origin)) return callback(null, true);
      return callback(null, false);
    },
    credentials: true,
    allowedHeaders: ["Content-Type", "X-CSRF-Token"],
  }),
);
app.use(express.json({ limit: "15mb" }));
app.use(cookieParser());

// Issue CSRF token cookie for double-submit protection
app.use((req, res, next) => {
  let token = req.cookies?.[CSRF_COOKIE];
  if (!token || typeof token !== "string" || token.length < 32) {
    token = generateToken();
    res.cookie(CSRF_COOKIE, token, csrfCookieOptions());
  }
  req.csrfToken = token;
  next();
});

// CSRF enforcement on state-changing API routes (except stateless /api/translate and /api/views)
app.use("/api", (req, res, next) => {
  if (["GET", "HEAD", "OPTIONS"].includes(req.method)) return next();
  if (req.path === "/translate" || req.path === "/views") return next();

  const origin = req.get("origin");
  if (origin && !isOriginAllowed(origin)) {
    return res.status(403).json({ error: "Cross-origin request blocked." });
  }

  const cookieToken = String(req.cookies?.[CSRF_COOKIE] ?? "");
  const headerToken = String(req.get("x-csrf-token") ?? "");
  const a = Buffer.from(cookieToken);
  const b = Buffer.from(headerToken);
  if (!cookieToken || !headerToken || a.length !== b.length || !timingSafeEqual(a, b)) {
    return res.status(403).json({ error: "Invalid or missing CSRF token. Refresh the page and try again." });
  }
  return next();
});

app.get("/api/csrf", (req, res) => {
  res.json({ csrfToken: req.csrfToken });
});

const loginIpLimit = createRateLimiter({
  windowMs: 15 * 60 * 1000,
  max: 10,
  message: "Too many login attempts from this network. Please wait 15 minutes and try again.",
});
const signupIpLimit = createRateLimiter({
  windowMs: 15 * 60 * 1000,
  max: 5,
  message: "Too many signup attempts. Please wait 15 minutes before trying again.",
});
const otpIpLimit = createRateLimiter({
  windowMs: 15 * 60 * 1000,
  max: 8,
  message: "Too many OTP attempts. Please wait 15 minutes and try again.",
});
const otpSendIpLimit = createRateLimiter({
  windowMs: 15 * 60 * 1000,
  max: 5,
  message: "Too many OTP requests. Please wait 15 minutes before trying again.",
});
const captchaIpLimit = createRateLimiter({
  windowMs: 5 * 60 * 1000,
  max: 30,
  message: "Too many CAPTCHA requests. Please wait a few minutes and try again.",
});

const CAPTCHA_ALPHABET = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789";
const CAPTCHA_TTL_MS = 5 * 60 * 1000;
const captchaChallenges = new Map();

function pruneCaptchas() {
  const now = Date.now();
  for (const [id, entry] of captchaChallenges.entries()) {
    if (entry.expiresAt <= now) captchaChallenges.delete(id);
  }
  if (captchaChallenges.size > 5000) {
    const excess = captchaChallenges.size - 4000;
    let removed = 0;
    for (const key of captchaChallenges.keys()) {
      captchaChallenges.delete(key);
      removed += 1;
      if (removed >= excess) break;
    }
  }
}

function createCaptchaChallenge() {
  pruneCaptchas();
  let code = "";
  for (let i = 0; i < 5; i += 1) {
    code += CAPTCHA_ALPHABET[randomInt(0, CAPTCHA_ALPHABET.length)];
  }
  const captchaId = randomBytes(12).toString("hex");
  captchaChallenges.set(captchaId, {
    hash: hashToken(`captcha:${captchaId}:${code}`),
    expiresAt: Date.now() + CAPTCHA_TTL_MS,
  });

  const palette = ["#0f172a", "#1e3a8a", "#1d4ed8", "#334155", "#0369a1"];
  const charsSvg = code
    .split("")
    .map((ch, idx) => {
      const x = 22 + idx * 29 + randomInt(-2, 3);
      const y = 32 + randomInt(-3, 4);
      const rot = randomInt(-14, 15);
      const color = palette[randomInt(0, palette.length)];
      return `<text x="${x}" y="${y}" fill="${color}" font-family="ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace" font-size="26" font-weight="700" transform="rotate(${rot} ${x} ${y})">${ch}</text>`;
    })
    .join("");

  const linesSvg = Array.from({ length: 3 }, () => {
    const y1 = randomInt(8, 42);
    const y2 = randomInt(8, 42);
    const cy = randomInt(4, 44);
    const stroke = randomInt(0, 1) === 0 ? "#93c5fd" : "#cbd5e1";
    return `<path d="M 4 ${y1} Q 84 ${cy} 164 ${y2}" fill="none" stroke="${stroke}" stroke-width="1.5" opacity="0.65"/>`;
  }).join("");

  const dotsSvg = Array.from({ length: 16 }, () => {
    const cx = randomInt(6, 162);
    const cy = randomInt(5, 43);
    const r = randomInt(1, 2);
    return `<circle cx="${cx}" cy="${cy}" r="${r}" fill="#64748b" opacity="0.28"/>`;
  }).join("");

  const svg =
    `<svg xmlns="http://www.w3.org/2000/svg" width="168" height="48" viewBox="0 0 168 48" role="img" aria-label="Security verification code">` +
    `<defs><linearGradient id="bg" x1="0" y1="0" x2="1" y2="1"><stop offset="0%" stop-color="#f8fafc"/><stop offset="100%" stop-color="#eff6ff"/></linearGradient></defs>` +
    `<rect width="168" height="48" rx="8" fill="url(#bg)"/>` +
    dotsSvg +
    linesSvg +
    charsSvg +
    `</svg>`;

  return {
    captchaId,
    image: `data:image/svg+xml;base64,${Buffer.from(svg, "utf8").toString("base64")}`,
    expiresIn: Math.floor(CAPTCHA_TTL_MS / 1000),
  };
}

function verifyCaptchaChallenge(captchaId, captchaAnswer) {
  const id = String(captchaId ?? "").trim();
  const ans = String(captchaAnswer ?? "").trim().toUpperCase();
  if (!id || !ans) return false;
  const entry = captchaChallenges.get(id);
  captchaChallenges.delete(id); // single-use
  if (!entry || entry.expiresAt <= Date.now()) return false;
  return hashToken(`captcha:${id}:${ans}`) === entry.hash;
}

app.get("/api/auth/captcha", captchaIpLimit, (_req, res) => {
  res.setHeader("Cache-Control", "no-store");
  return res.json(createCaptchaChallenge());
});
const loginFailedByEmail = new Map();
const LOGIN_EMAIL_MAX_FAILS = 5;
const LOGIN_LOCK_MS = 15 * 60 * 1000;

function checkLoginEmailLock(email) {
  const rec = loginFailedByEmail.get(email);
  if (!rec) return null;
  if (rec.resetAt <= Date.now()) {
    loginFailedByEmail.delete(email);
    return null;
  }
  if (rec.count >= LOGIN_EMAIL_MAX_FAILS) {
    return Math.max(1, Math.ceil((rec.resetAt - Date.now()) / 1000));
  }
  return null;
}

function recordLoginFailure(email) {
  const now = Date.now();
  const rec = loginFailedByEmail.get(email);
  if (!rec || rec.resetAt <= now) {
    loginFailedByEmail.set(email, { count: 1, resetAt: now + LOGIN_LOCK_MS });
  } else {
    rec.count += 1;
  }
}

const otpFailedByEmail = new Map();
const OTP_EMAIL_MAX_FAILS = 5;
const OTP_LOCK_MS = 15 * 60 * 1000;

function checkOtpEmailLock(email) {
  const rec = otpFailedByEmail.get(email);
  if (!rec) return null;
  if (rec.resetAt <= Date.now()) {
    otpFailedByEmail.delete(email);
    return null;
  }
  if (rec.count >= OTP_EMAIL_MAX_FAILS) {
    return Math.max(1, Math.ceil((rec.resetAt - Date.now()) / 1000));
  }
  return null;
}

function recordOtpFailure(email) {
  const now = Date.now();
  const rec = otpFailedByEmail.get(email);
  if (!rec || rec.resetAt <= now) {
    otpFailedByEmail.set(email, { count: 1, resetAt: now + OTP_LOCK_MS });
    return 1;
  }
  rec.count += 1;
  return rec.count;
}

const publicFormRateLimit = createRateLimiter({
  windowMs: 10 * 60 * 1000,
  max: 5,
  message: "Too many submissions. Please wait a few minutes before trying again.",
});
const translateRateLimit = createRateLimiter({
  windowMs: 60 * 1000,
  max: 90,
  message: "Translation rate limit reached. Please wait a moment.",
});
const viewsRateLimit = createRateLimiter({
  windowMs: 60 * 1000,
  max: 120,
  message: "Too many view events.",
});

app.post("/api/views", viewsRateLimit, async (req, res) => {
  try {
    const slug = String(req.body?.slug ?? "").trim();
    if (!slug) return res.status(400).json({ error: "Slug is required." });
    const { posts } = await getCollections();
    const result = await posts.findOneAndUpdate(
      { slug, status: "published" },
      { $inc: { views: 1 } },
      { returnDocument: "after", projection: { _id: 0, views: 1 } },
    );
    if (!result) return res.status(404).json({ error: "Article not found." });
    return res.json({ views: result.views ?? 0 });
  } catch (error) {
    return res.status(500).json({ error: error.message });
  }
});

app.get("/uploads/:fileName", async (req, res) => {
  const rawName = String(req.params.fileName ?? "");
  const fileName = path.basename(rawName);
  if (!fileName || fileName !== rawName || fileName.includes("..")) {
    return res.status(400).end();
  }
  const diskPath = path.join(BACKEND_DIR, "uploads", fileName);
  if (existsSync(diskPath)) {
    res.setHeader("Cache-Control", "public, max-age=31536000, immutable");
    return res.sendFile(diskPath);
  }
  try {
    const { mediaBlobs } = await getCollections();
    const blob = await mediaBlobs.findOne({ fileName });
    if (!blob?.data) return res.status(404).send("Image not found.");
    const buffer = blob.data.buffer
      ? Buffer.from(blob.data.buffer, blob.data.offset || 0, blob.data.length || blob.data.byteLength)
      : Buffer.from(blob.data);
    res.setHeader("Content-Type", blob.contentType || "image/webp");
    res.setHeader("Cache-Control", "public, max-age=31536000, immutable");
    // Re-warm local disk cache asynchronously
    mkdir(path.join(BACKEND_DIR, "uploads"), { recursive: true })
      .then(() => writeFile(diskPath, buffer))
      .catch(() => {});
    return res.end(buffer);
  } catch (error) {
    console.error("[uploads] Failed to read blob:", error.message);
    return res.status(500).end();
  }
});

const translationMemoryCache = new Map();

const TRANSLATE_HEADERS = {
  "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36",
  Accept: "application/json, text/plain, */*",
};

function hasTargetScript(text, target) {
  if (target === "hi") return /[\u0900-\u097F]/.test(text);
  if (target === "gu") return /[\u0A80-\u0AFF]/.test(text);
  return true;
}

function isUsefulTranslation(source, translated, target) {
  const s = String(source ?? "").trim();
  const t = String(translated ?? "").trim();
  if (!t) return false;
  if (t.toLowerCase() === s.toLowerCase()) return false;
  // Reject clearly broken delimiter leaks
  if (t.includes("[[999]]")) return false;
  // Prefer responses containing target script for longer alphabetic text
  if (/[a-zA-Z]{4,}/.test(s) && !hasTargetScript(t, target)) return false;
  return true;
}

async function translateMyMemory(text, target) {
  try {
    const trimmed = String(text ?? "").trim();
    if (!trimmed || trimmed.length > 480) return null;
    const url = `https://api.mymemory.translated.net/get?q=${encodeURIComponent(
      trimmed,
    )}&langpair=en|${encodeURIComponent(target)}`;
    const response = await fetch(url, { headers: TRANSLATE_HEADERS });
    if (!response.ok) return null;
    const data = await response.json();
    const out = String(data?.responseData?.translatedText ?? "").trim();
    if (out && !data?.quotaFinished && isUsefulTranslation(trimmed, out, target)) {
      return out;
    }
  } catch {}
  return null;
}

async function translateSingle(text, target) {
  const trimmed = String(text ?? "").trim();
  if (!trimmed) return text;
  try {
    const url = `https://translate.googleapis.com/translate_a/single?client=gtx&sl=en&tl=${encodeURIComponent(
      target,
    )}&dt=t&q=${encodeURIComponent(trimmed)}`;
    const response = await fetch(url, { headers: TRANSLATE_HEADERS });
    if (response.ok) {
      const data = await response.json();
      if (Array.isArray(data) && Array.isArray(data[0])) {
        const joined = data[0].map((part) => (Array.isArray(part) ? part[0] ?? "" : "")).join("").trim();
        if (isUsefulTranslation(trimmed, joined, target)) return joined;
      }
    }
  } catch {}
  const fallback = await translateMyMemory(trimmed, target);
  return fallback || text;
}

async function translateBatch(texts, target) {
  if (!texts.length) return [];
  const SEP = "\n[[999]]\n";
  const joined = texts.join(SEP);
  const url = `https://translate.googleapis.com/translate_a/single?client=gtx&sl=en&tl=${encodeURIComponent(
    target,
  )}&dt=t&q=${encodeURIComponent(joined)}`;
  try {
    const response = await fetch(url, { headers: TRANSLATE_HEADERS });
    if (response.ok) {
      const data = await response.json();
      if (Array.isArray(data) && Array.isArray(data[0])) {
        const full = data[0].map((part) => (Array.isArray(part) ? part[0] ?? "" : "")).join("");
        const parts = full.split(/\s*\[\[\s*999\s*\]\]\s*/);
        if (parts.length === texts.length) {
          return Promise.all(
            parts.map(async (p, i) => {
              const candidate = p.trim();
              if (isUsefulTranslation(texts[i], candidate, target)) return candidate;
              return translateSingle(texts[i], target);
            }),
          );
        }
      }
    }
  } catch {}
  return Promise.all(texts.map((t) => translateSingle(t, target).catch(() => t)));
}

app.post("/api/translate", translateRateLimit, async (req, res) => {
  try {
    const target = String(req.body?.target ?? "").trim();
    if (target !== "hi" && target !== "gu") {
      return res.status(400).json({ error: "Unsupported target language." });
    }
    const rawTexts = Array.isArray(req.body?.texts) ? req.body.texts : [];
    const uniqueTexts = Array.from(
      new Set(rawTexts.map((t) => String(t ?? "").trim()).filter((t) => t.length > 0 && t.length <= 4000)),
    );
    if (!uniqueTexts.length) return res.json({ map: {} });

    const map = {};
    const missing = [];

    for (const text of uniqueTexts) {
      const key = `${target}:${createHash("sha1").update(text).digest("hex")}`;
      const mem = translationMemoryCache.get(key);
      if (mem && isUsefulTranslation(text, mem, target)) {
        map[text] = mem;
      } else {
        missing.push({ text, key });
      }
    }

    if (missing.length) {
      const { translations } = await getCollections();
      const dbRows = await translations
        .find({ key: { $in: missing.map((m) => m.key) } })
        .toArray();
      const dbByKey = new Map(dbRows.map((r) => [r.key, r.translated]));

      const stillMissing = [];
      for (const item of missing) {
        const cached = dbByKey.get(item.key);
        if (cached && isUsefulTranslation(item.text, cached, target)) {
          translationMemoryCache.set(item.key, cached);
          map[item.text] = cached;
        } else {
          stillMissing.push(item);
        }
      }

      // Group into ~1500-char batches for fast translation
      const chunks = [];
      let current = [];
      let currentLen = 0;
      for (const item of stillMissing) {
        if (current.length > 0 && (currentLen + item.text.length > 1500 || current.length >= 20)) {
          chunks.push(current);
          current = [];
          currentLen = 0;
        }
        current.push(item);
        currentLen += item.text.length + 12;
      }
      if (current.length) chunks.push(current);

      const translatedAll = [];
      await Promise.all(
        chunks.map(async (chunk) => {
          const out = await translateBatch(
            chunk.map((c) => c.text),
            target,
          );
          chunk.forEach((item, idx) => {
            const candidate = out[idx] || item.text;
            if (isUsefulTranslation(item.text, candidate, target)) {
              translationMemoryCache.set(item.key, candidate);
              map[item.text] = candidate;
              translatedAll.push({ ...item, translated: candidate });
            } else {
              // Do NOT persist untranslated fallback into cache
              map[item.text] = item.text;
            }
          });
        }),
      );

      if (translatedAll.length) {
        await translations.bulkWrite(
          translatedAll.map((r) => ({
            updateOne: {
              filter: { key: r.key },
              update: { $set: { key: r.key, target, source: r.text, translated: r.translated } },
              upsert: true,
            },
          })),
        );
      }
    }

    return res.json({ map });
  } catch (error) {
    return res.status(500).json({ error: error.message });
  }
});

app.get("/api/health", async (_req, res) => {
  try {
    const { db } = await getCollections();
    await db.command({ ping: 1 });
    res.json({ status: "ok", database: "connected" });
  } catch (error) {
    res.status(500).json({ status: "error", message: error.message });
  }
});

function toPublicAuthor(author) {
  return {
    id: author.id,
    username: author.username,
    name: author.name,
    avatar: author.avatar ?? null,
    bio: author.bio ?? null,
    website: author.website ?? null,
    twitter: author.twitter ?? null,
    linkedin: author.linkedin ?? null,
    instagram: author.instagram ?? null,
    facebook: author.facebook ?? null,
    postCount: author.postCount ?? 0,
    title: author.role === "admin" ? "Editor-in-chief" : "Contributing writer",
  };
}

function sanitizeCatalogForUser(catalog, user) {
  if (user?.role === "admin") return catalog;
  const safePostsRaw = user
    ? catalog.posts.filter((p) => p.status === "published" || p.author.id === user.id)
    : catalog.posts.filter((p) => p.status === "published");

  const publishedAuthorIds = new Set(
    catalog.posts.filter((p) => p.status === "published").map((p) => p.author.id),
  );
  const safeUsers = catalog.users
    .filter((u) => publishedAuthorIds.has(u.id) || (user && u.id === user.id))
    .map((u) => {
      if (user && u.id === user.id) return u;
      return toPublicAuthor(u);
    });

  const safePosts = safePostsRaw.map((p) => ({
    ...p,
    author: user && p.author.id === user.id ? p.author : toPublicAuthor(p.author),
  }));

  const safeMedia = user ? catalog.media.filter((m) => m.ownerId === user.id) : [];

  const safeSettings = Object.fromEntries(
    Object.entries(catalog.settings).filter(
      ([key]) => key.startsWith("ad_") || key.startsWith("site_"),
    ),
  );

  const safeNotifications = (catalog.notifications ?? []).filter(
    (n) =>
      n.audience === "all" ||
      (user && n.audience === "writer" && n.userId === user.id),
  );

  return {
    ...catalog,
    users: safeUsers,
    posts: safePosts,
    media: safeMedia,
    messages: [],
    notifications: safeNotifications,
    settings: safeSettings,
  };
}

app.get("/api/catalog", async (req, res) => {
  try {
    const catalog = await loadCatalog();
    const rawCookie = req.cookies?.[SESSION_COOKIE];
    const uid = verifySessionToken(rawCookie);
    const user = uid
      ? catalog.users.find((u) => u.id === uid && u.status === "active") ?? null
      : null;
    if (user) {
      if (req.query.passive !== "1") {
        res.cookie(SESSION_COOKIE, createSessionToken(user.id), sessionCookieOptions());
      }
    } else if (rawCookie) {
      res.clearCookie(SESSION_COOKIE, {
        path: "/",
        sameSite: "lax",
        secure: IS_PROD,
      });
    }
    res.json({ catalog: sanitizeCatalogForUser(catalog, user), user });
  } catch (error) {
    res.status(500).json({ error: error.message });
  }
});

async function getSessionUser(req, res = null) {
  const rawCookie = req.cookies?.[SESSION_COOKIE];
  const uid = verifySessionToken(rawCookie);
  if (!uid) {
    if (rawCookie && res) {
      res.clearCookie(SESSION_COOKIE, {
        path: "/",
        sameSite: "lax",
        secure: IS_PROD,
      });
    }
    return null;
  }
  const { users } = await getCollections();
  const row = await users.findOne(
    { id: uid, status: "active" },
    { projection: { _id: 0, passwordHash: 0 } },
  );
  if (!row) {
    if (res) {
      res.clearCookie(SESSION_COOKIE, {
        path: "/",
        sameSite: "lax",
        secure: IS_PROD,
      });
    }
    return null;
  }
  if (res) {
    res.cookie(SESSION_COOKIE, createSessionToken(row.id), sessionCookieOptions());
  }
  return row;
}

app.post("/api/auth/:action", async (req, res, next) => {
  const { action } = req.params;
  if (action === "login") return loginIpLimit(req, res, next);
  if (action === "signup") return signupIpLimit(req, res, next);
  if (action === "verify-otp" || action === "reset-password-otp" || action === "reset-password") {
    return otpIpLimit(req, res, next);
  }
  if (action === "resend-otp" || action === "forgot-password") {
    return otpSendIpLimit(req, res, next);
  }
  return next();
}, async (req, res) => {
  const { action } = req.params;
  const body = req.body || {};

  if (action === "logout") {
    const current = await getSessionUser(req, res).catch(() => null);
    if (current) {
      void recordActivity({
        req,
        user: current,
        category: "auth",
        action: "Signed out",
        description: `${current.name} (${current.role}) signed out.`,
      });
    }
    res.clearCookie(SESSION_COOKIE, {
      path: "/",
      sameSite: "lax",
      secure: IS_PROD,
    });
    return res.json({ ok: true });
  }

  if (action === "login") {
    const email = String(body.email ?? "").trim().toLowerCase();
    const password = String(body.password ?? "");
    if (!email || !password) {
      return res.status(400).json({ error: "Enter your email and password." });
    }
    const lockedSec = checkLoginEmailLock(email);
    if (lockedSec) {
      res.setHeader("Retry-After", String(lockedSec));
      return res.status(429).json({
        error: `Too many failed login attempts for this account. Try again in ${Math.ceil(lockedSec / 60)} minute(s).`,
      });
    }
    const { users } = await getCollections();
    const row = await users.findOne({ email }, { projection: { id: 1, passwordHash: 1 } });
    if (!row || row.passwordHash !== hashPassword(password)) {
      recordLoginFailure(email);
      void recordActivity({
        req,
        userName: email,
        userEmail: email,
        userRole: "public",
        category: "auth",
        action: "Failed sign-in attempt",
        description: `Invalid credentials used for ${email}.`,
      });
      return res.status(401).json({ error: "Those details do not match an active account." });
    }
    const catalog = await loadCatalog();
    const user = catalog.users.find((u) => u.id === row.id);
    if (!user || user.status !== "active") {
      recordLoginFailure(email);
      void recordActivity({
        req,
        user: user ?? null,
        userName: user?.name ?? email,
        userEmail: email,
        userRole: user?.role ?? "public",
        category: "auth",
        action: "Blocked sign-in attempt",
        description: `Inactive or unavailable account attempted sign-in (${email}).`,
      });
      return res.status(401).json({ error: "Those details do not match an active account." });
    }
    if (body.panel === "admin" && user.role !== "admin") {
      return res.status(403).json({
        error: "This account does not have admin access. Please sign in with an administrator account.",
      });
    }
    if (body.panel === "writer" && user.role !== "writer") {
      return res.status(403).json({
        error: "This is an administrator account. Please sign in through Admin Login.",
      });
    }
    loginFailedByEmail.delete(email);
    res.cookie(SESSION_COOKIE, createSessionToken(user.id), sessionCookieOptions());
    void recordNotification({
      audience: "admin",
      type: "login",
      title: `User signed in: ${user.name}`,
      description: `${user.email} (${user.role}) logged in.`,
      href: "/admin/users",
      tone: "blue",
    });
    void recordActivity({
      req,
      user,
      category: "auth",
      action: "Signed in",
      description: `Signed in to the ${user.role} panel.`,
    });
    return res.json({ user, message: `Welcome back, ${user.name.split(" ")[0]}.` });
  }

  if (action === "signup") {
    const name = String(body.name ?? "").trim();
    const email = String(body.email ?? "").trim().toLowerCase();
    const password = String(body.password ?? "");
    const captchaId = String(body.captchaId ?? "").trim();
    const captchaAnswer = String(body.captchaAnswer ?? "").trim();
    if (name.length < 2) return res.status(400).json({ error: "Please enter your full name." });
    if (!EMAIL_RE.test(email)) return res.status(400).json({ error: "Email address not found. Please enter a valid email and try again." });
    if (password.length < 8) return res.status(400).json({ error: "Use at least 8 characters for your password." });
    if (!verifyCaptchaChallenge(captchaId, captchaAnswer)) {
      return res.status(400).json({
        error: "Incorrect or expired CAPTCHA code. Please enter the new code shown and try again.",
        captchaInvalid: true,
      });
    }
    const emailDomain = email.split("@")[1]?.toLowerCase() ?? "";
    if (emailDomain) {
      let domainValid = true;
      try {
        const mx = await dns.resolveMx(emailDomain);
        if (!mx || mx.length === 0) domainValid = false;
      } catch (err) {
        if (err && ["ENOTFOUND", "ENODATA", "EBADNAME"].includes(err.code)) {
          domainValid = false;
        } else {
          // Fallback to OS resolver (fixes c-ares ECONNREFUSED on Windows/corporate DNS)
          try {
            await dns.lookup(emailDomain);
          } catch (lookupErr) {
            if (lookupErr && ["ENOTFOUND", "EAI_NONAME", "EBADNAME", "ENODATA"].includes(lookupErr.code)) {
              domainValid = false;
            }
          }
        }
      }
      if (!domainValid) {
        return res.status(400).json({
          error: "Email address not found. Please check your email and enter it again.",
        });
      }
    }

    const { users, pendingSignups } = await getCollections();
    const existing = await users.findOne({ email }, { projection: { id: 1 } });
    if (existing) return res.status(409).json({ error: "An account with that email already exists." });

    const existingPending = await pendingSignups.findOne({ email });
    if (existingPending?.lastSentAt) {
      const elapsed = Date.now() - new Date(existingPending.lastSentAt).getTime();
      if (elapsed < OTP_COOLDOWN_MS) {
        const retryAfter = Math.ceil((OTP_COOLDOWN_MS - elapsed) / 1000);
        res.setHeader("Retry-After", String(retryAfter));
        return res.status(429).json({
          error: `A verification code was already sent. Please wait ${retryAfter}s or verify your OTP.`,
          retryAfter,
        });
      }
    }

    let avatarUrl = existingPending?.avatar || "/images/author-theo.webp";
    const avatarDataUrl = String(body.avatarDataUrl ?? "").trim();
    if (avatarDataUrl.startsWith("data:image/")) {
      const base64 = avatarDataUrl.split(",")[1];
      if (base64) {
        try {
          const buffer = Buffer.from(base64, "base64");
          const webp = await sharp(buffer)
            .resize(400, 400, { fit: "cover" })
            .webp({ quality: 82 })
            .toBuffer();
          const fileName = `avatar-${Date.now()}-${Math.random().toString(36).slice(2, 7)}.webp`;
          await saveUploadedWebp(fileName, webp);
          avatarUrl = `/uploads/${fileName}`;
        } catch {
          return res.status(400).json({ error: "Profile image could not be processed." });
        }
      }
    }

    const cleanOptionalUrl = (v) => {
      const s = String(v ?? "").trim().slice(0, 300);
      if (!s) return null;
      return /^https?:\/\//i.test(s) ? s : `https://${s}`;
    };
    const bio = String(body.bio ?? "").trim().slice(0, 1000) || "New contributor to Meridian Press.";
    const otp = String(randomInt(100000, 1000000));
    const now = new Date();
    // Do NOT create account in `users` until the 6-digit OTP is verified!
    await pendingSignups.updateOne(
      { email },
      {
        $set: {
          email,
          name,
          bio,
          avatar: avatarUrl,
          website: cleanOptionalUrl(body.website),
          twitter: cleanOptionalUrl(body.twitter),
          linkedin: cleanOptionalUrl(body.linkedin),
          instagram: cleanOptionalUrl(body.instagram),
          facebook: cleanOptionalUrl(body.facebook),
          passwordHash: hashPassword(password),
          otpHash: hashToken(`pending:${email}:${otp}`),
          attempts: 0,
          maxAttempts: OTP_MAX_ATTEMPTS,
          expiresAt: new Date(now.getTime() + OTP_TTL_MS),
          lastSentAt: now,
          createdAt: now,
        },
      },
      { upsert: true },
    );

    const mailResult = await sendOtpEmail({ to: email, name, otp, purpose: "verify" }).catch((err) => {
      console.error("[otp] Failed to send signup verification email:", err.message);
      return { sent: false };
    });

    return res.json({
      ok: true,
      requiresVerification: true,
      pendingCreation: true,
      email,
      emailSent: Boolean(mailResult?.sent),
      message: mailResult?.sent
        ? "We sent a 6-digit OTP to your email. Verify it to finish creating your account (check Spam/Junk too)."
        : "Unable to send the verification email right now. Please try Resend OTP in a minute.",
    });
  }

  if (action === "verify-otp") {
    const email = String(body.email ?? "").trim().toLowerCase();
    const otp = String(body.otp ?? "").trim();
    if (!EMAIL_RE.test(email) || !/^\d{6}$/.test(otp)) {
      return res.status(400).json({ error: "Enter a valid 6-digit verification code." });
    }
    const otpLockedSec = checkOtpEmailLock(email);
    if (otpLockedSec) {
      res.setHeader("Retry-After", String(otpLockedSec));
      return res.status(429).json({
        error: `Too many incorrect verification attempts. Please wait ${Math.ceil(otpLockedSec / 60)} minute(s) and try again.`,
        retryAfter: otpLockedSec,
      });
    }
    const { users, emailOtps, pendingSignups } = await getCollections();

    // 1. Primary path: pending signup — create user account ONLY after OTP is verified!
    const pending = await pendingSignups.findOne({ email });
    if (pending) {
      if (new Date(pending.expiresAt).getTime() < Date.now()) {
        return res.status(400).json({ error: "Verification code expired. Please click Resend OTP." });
      }
      if ((pending.attempts ?? 0) >= (pending.maxAttempts ?? OTP_MAX_ATTEMPTS)) {
        return res.status(429).json({ error: "Too many incorrect attempts. Please request a new OTP." });
      }
      const expectedHash = hashToken(`pending:${email}:${otp}`);
      if (expectedHash !== pending.otpHash) {
        const nextAttempts = (pending.attempts ?? 0) + 1;
        const emailFails = recordOtpFailure(email);
        const maxAtt = pending.maxAttempts ?? OTP_MAX_ATTEMPTS;
        await pendingSignups.updateOne(
          { _id: pending._id },
          { $set: nextAttempts >= maxAtt ? { attempts: nextAttempts, expiresAt: new Date(0) } : { attempts: nextAttempts } },
        );
        if (emailFails >= OTP_EMAIL_MAX_FAILS || nextAttempts >= maxAtt) {
          const lockSec = checkOtpEmailLock(email) || Math.ceil(OTP_LOCK_MS / 1000);
          res.setHeader("Retry-After", String(lockSec));
          return res.status(429).json({
            error: `Too many incorrect attempts. OTP verification and resend are temporarily blocked for ${Math.ceil(lockSec / 60)} minute(s).`,
            retryAfter: lockSec,
          });
        }
        const remaining = Math.max(0, Math.min(maxAtt - nextAttempts, OTP_EMAIL_MAX_FAILS - emailFails));
        return res.status(400).json({
          error: `Incorrect code. ${remaining} attempt(s) remaining.`,
        });
      }

      const alreadyExists = await users.findOne({ email }, { projection: { id: 1 } });
      if (alreadyExists) {
        await pendingSignups.deleteOne({ _id: pending._id });
        return res.status(409).json({ error: "An account with that email already exists. Please sign in." });
      }

      const id = await getNextSequence("users");
      const username = await uniqueUsername(pending.name);
      const newUser = {
        id,
        username,
        email: pending.email,
        name: pending.name,
        role: "writer",
        status: "active",
        emailVerified: true,
        bio: pending.bio ?? "New contributor to Meridian Press.",
        avatar: pending.avatar ?? "/images/author-theo.webp",
        website: pending.website ?? null,
        twitter: pending.twitter ?? null,
        linkedin: pending.linkedin ?? null,
        instagram: pending.instagram ?? null,
        facebook: pending.facebook ?? null,
        passwordHash: pending.passwordHash,
        createdAt: new Date(),
      };
      await users.insertOne(newUser);
      await pendingSignups.deleteOne({ _id: pending._id });
      otpFailedByEmail.delete(email);

      void recordNotification({
        audience: "admin",
        type: "signup",
        title: `New verified writer joined: ${newUser.name}`,
        description: `${email} verified their email via OTP and created a writer account.`,
        href: "/admin/users",
        tone: "emerald",
      });
      void recordActivity({
        req,
        user: newUser,
        category: "auth",
        action: "Account created & verified",
        description: `${newUser.name} (${email}) verified OTP and created a writer account.`,
      });
      res.clearCookie(SESSION_COOKIE, {
        path: "/",
        sameSite: "lax",
        secure: IS_PROD,
      });
      return res.json({
        ok: true,
        pendingCreated: true,
        email: pending.email,
        message: "Account created and email verified! Please sign in to continue.",
      });
    }

    // 2. Legacy fallback for older unverified accounts created before OTP-first signup
    const user = await users.findOne({ email }, { projection: { id: 1, emailVerified: 1 } });
    if (!user) return res.status(404).json({ error: "No pending signup found for that email. Please sign up again." });
    if (user.emailVerified !== false) {
      return res.json({ ok: true, message: "Your email is already verified." });
    }
    const record = await emailOtps.findOne(
      { userId: user.id, verifiedAt: null, $or: [{ purpose: "verify" }, { purpose: { $exists: false } }] },
      { sort: { createdAt: -1 } },
    );
    if (!record || new Date(record.expiresAt).getTime() < Date.now()) {
      return res.status(400).json({ error: "Verification code expired. Please request a new code." });
    }
    if ((record.attempts ?? 0) >= (record.maxAttempts ?? OTP_MAX_ATTEMPTS)) {
      return res.status(429).json({ error: "Too many incorrect attempts. Please request a new verification code." });
    }
    const expectedHash = record.purpose
      ? hashToken(`${user.id}:verify:${otp}`)
      : hashToken(`${user.id}:${otp}`);
    if (expectedHash !== record.otpHash) {
      const nextAttempts = (record.attempts ?? 0) + 1;
      const emailFails = recordOtpFailure(email);
      const maxAtt = record.maxAttempts ?? OTP_MAX_ATTEMPTS;
      await emailOtps.updateOne(
        { _id: record._id },
        { $set: nextAttempts >= maxAtt ? { attempts: nextAttempts, expiresAt: new Date(0) } : { attempts: nextAttempts } },
      );
      if (emailFails >= OTP_EMAIL_MAX_FAILS || nextAttempts >= maxAtt) {
        const lockSec = checkOtpEmailLock(email) || Math.ceil(OTP_LOCK_MS / 1000);
        res.setHeader("Retry-After", String(lockSec));
        return res.status(429).json({
          error: `Too many incorrect attempts. OTP verification and resend are temporarily blocked for ${Math.ceil(lockSec / 60)} minute(s).`,
          retryAfter: lockSec,
        });
      }
      const remaining = Math.max(0, Math.min(maxAtt - nextAttempts, OTP_EMAIL_MAX_FAILS - emailFails));
      return res.status(400).json({
        error: `Incorrect code. ${remaining} attempt(s) remaining.`,
      });
    }
    otpFailedByEmail.delete(email);
    await Promise.all([
      emailOtps.updateOne({ _id: record._id }, { $set: { verifiedAt: new Date() } }),
      users.updateOne({ id: user.id }, { $set: { emailVerified: true } }),
    ]);
    void recordNotification({
      audience: "admin",
      type: "verified",
      title: `Writer verified email: ${email}`,
      description: "Their writer account is now verified and unlocked for publishing.",
      href: "/admin/users",
      tone: "emerald",
    });
    res.cookie(SESSION_COOKIE, createSessionToken(user.id), sessionCookieOptions());
    return res.json({ ok: true, message: "Email verified! Welcome to your writer dashboard." });
  }

  if (action === "resend-otp") {
    const email = String(body.email ?? "").trim().toLowerCase();
    if (!EMAIL_RE.test(email)) {
      return res.status(400).json({ error: "Please enter a valid email address." });
    }
    const otpLockedSec = checkOtpEmailLock(email);
    if (otpLockedSec) {
      res.setHeader("Retry-After", String(otpLockedSec));
      return res.status(429).json({
        error: `Too many incorrect attempts. Resend OTP is temporarily blocked for ${Math.ceil(otpLockedSec / 60)} minute(s).`,
        retryAfter: otpLockedSec,
      });
    }
    const { users, emailOtps, pendingSignups } = await getCollections();

    // 1. Resend for pending signup first
    const pending = await pendingSignups.findOne({ email });
    if (pending) {
      if (pending.lastSentAt) {
        const elapsed = Date.now() - new Date(pending.lastSentAt).getTime();
        if (elapsed < OTP_COOLDOWN_MS) {
          const retryAfter = Math.ceil((OTP_COOLDOWN_MS - elapsed) / 1000);
          res.setHeader("Retry-After", String(retryAfter));
          return res.status(429).json({
            error: `Please wait ${retryAfter}s before requesting a new code.`,
            retryAfter,
          });
        }
      }
      const otp = String(randomInt(100000, 1000000));
      const now = new Date();
      await pendingSignups.updateOne(
        { _id: pending._id },
        {
          $set: {
            otpHash: hashToken(`pending:${email}:${otp}`),
            attempts: 0,
            expiresAt: new Date(now.getTime() + OTP_TTL_MS),
            lastSentAt: now,
          },
        },
      );
      const mailResult = await sendOtpEmail({ to: email, name: pending.name, otp, purpose: "verify" }).catch((err) => {
        console.error("[otp] Failed to resend pending signup OTP:", err.message);
        return { sent: false };
      });
      return res.json({
        ok: true,
        emailSent: Boolean(mailResult?.sent),
        cooldownSeconds: 60,
        message: mailResult?.sent
          ? "A new 6-digit verification code has been sent to your email. Please check your Inbox and Spam/Junk folder."
          : "Unable to send the verification email right now. Please try again later.",
      });
    }

    // 2. Legacy fallback for older unverified accounts
    const user = await users.findOne(
      { email, status: "active" },
      { projection: { id: 1, name: 1, email: 1, emailVerified: 1 } },
    );
    if (!user || user.emailVerified !== false) {
      return res.json({ ok: true, cooldownSeconds: 60, message: "If your email requires verification, a new code has been sent." });
    }
    const latest = await emailOtps.findOne(
      { userId: user.id, verifiedAt: null, $or: [{ purpose: "verify" }, { purpose: { $exists: false } }] },
      { sort: { createdAt: -1 } },
    );
    if (latest?.lastSentAt) {
      const elapsed = Date.now() - new Date(latest.lastSentAt).getTime();
      if (elapsed < OTP_COOLDOWN_MS) {
        const retryAfter = Math.ceil((OTP_COOLDOWN_MS - elapsed) / 1000);
        res.setHeader("Retry-After", String(retryAfter));
        return res.status(429).json({
          error: `Please wait ${retryAfter}s before requesting a new code.`,
          retryAfter,
        });
      }
    }
    const mailResult = await issueEmailOtp(user, "verify").catch((err) => {
      console.error("[otp] Failed to resend verification email:", err.message);
      return { sent: false, error: err.message };
    });
    return res.json({
      ok: true,
      emailSent: Boolean(mailResult?.sent),
      cooldownSeconds: 60,
      message: mailResult?.sent
        ? "A new 6-digit verification code has been sent to your email. Please check your Inbox and Spam/Junk folder."
        : "Unable to send the verification email right now. Please try again later.",
    });
  }

  if (action === "forgot-password") {
    const email = String(body.email ?? "").trim().toLowerCase();
    const genericMsg = "If an active account matches that email, we sent a 6-digit password reset OTP. Please check your Inbox and Spam/Junk folder.";
    if (!EMAIL_RE.test(email)) {
      return res.status(400).json({ error: "Please enter a valid email address." });
    }
    const otpLockedSec = checkOtpEmailLock(email);
    if (otpLockedSec) {
      res.setHeader("Retry-After", String(otpLockedSec));
      return res.status(429).json({
        error: `Too many incorrect OTP attempts. Resend OTP is temporarily blocked for ${Math.ceil(otpLockedSec / 60)} minute(s).`,
        retryAfter: otpLockedSec,
      });
    }
    try {
      const { users, emailOtps } = await getCollections();
      const user = await users.findOne(
        { email, status: "active" },
        { projection: { id: 1, name: 1, email: 1 } },
      );
      let emailSent = true;
      if (user) {
        const latest = await emailOtps.findOne(
          { userId: user.id, purpose: "reset", verifiedAt: null },
          { sort: { createdAt: -1 } },
        );
        if (latest?.lastSentAt) {
          const elapsed = Date.now() - new Date(latest.lastSentAt).getTime();
          if (elapsed < OTP_COOLDOWN_MS) {
            const retryAfter = Math.ceil((OTP_COOLDOWN_MS - elapsed) / 1000);
            res.setHeader("Retry-After", String(retryAfter));
            return res.status(429).json({
              error: `Please wait ${retryAfter}s before requesting another reset OTP.`,
              retryAfter,
            });
          }
        }
        const mailResult = await issueEmailOtp(user, "reset").catch((err) => {
          console.error("[password-reset] Failed to send OTP email:", err.message);
          return { sent: false, error: err.message };
        });
        emailSent = Boolean(mailResult?.sent);
      }
      return res.json({
        ok: true,
        emailSent,
        cooldownSeconds: 60,
        message: emailSent
          ? genericMsg
          : "Unable to send the reset code right now. Please try again later.",
      });
    } catch (error) {
      console.error("[forgot-password]", error.message);
      return res.status(500).json({ error: "Could not process reset request. Please try again." });
    }
  }

  if (action === "reset-password-otp") {
    const email = String(body.email ?? "").trim().toLowerCase();
    const otp = String(body.otp ?? "").trim();
    const password = String(body.password ?? "");
    if (!EMAIL_RE.test(email) || !/^\d{6}$/.test(otp)) {
      return res.status(400).json({ error: "Enter a valid email and 6-digit OTP code." });
    }
    if (password.length < 8) {
      return res.status(400).json({ error: "Use at least 8 characters for your new password." });
    }
    try {
      const otpLockedSec = checkOtpEmailLock(email);
      if (otpLockedSec) {
        res.setHeader("Retry-After", String(otpLockedSec));
        return res.status(429).json({
          error: `Too many incorrect OTP attempts. Please wait ${Math.ceil(otpLockedSec / 60)} minute(s) and try again.`,
          retryAfter: otpLockedSec,
        });
      }
      const { users, emailOtps } = await getCollections();
      const user = await users.findOne(
        { email, status: "active" },
        { projection: { id: 1, name: 1, email: 1 } },
      );
      if (!user) return res.status(400).json({ error: "Invalid email or OTP code." });

      const record = await emailOtps.findOne(
        { userId: user.id, purpose: "reset", verifiedAt: null },
        { sort: { createdAt: -1 } },
      );
      if (!record || new Date(record.expiresAt).getTime() < Date.now()) {
        return res.status(400).json({ error: "Reset OTP expired. Please request a new code." });
      }
      if ((record.attempts ?? 0) >= (record.maxAttempts ?? OTP_MAX_ATTEMPTS)) {
        return res.status(429).json({ error: "Too many incorrect attempts. Please request a new OTP." });
      }
      const expectedHash = hashToken(`${user.id}:reset:${otp}`);
      if (expectedHash !== record.otpHash) {
        const nextAttempts = (record.attempts ?? 0) + 1;
        const emailFails = recordOtpFailure(email);
        const maxAtt = record.maxAttempts ?? OTP_MAX_ATTEMPTS;
        await emailOtps.updateOne(
          { _id: record._id },
          { $set: nextAttempts >= maxAtt ? { attempts: nextAttempts, expiresAt: new Date(0) } : { attempts: nextAttempts } },
        );
        if (emailFails >= OTP_EMAIL_MAX_FAILS || nextAttempts >= maxAtt) {
          const lockSec = checkOtpEmailLock(email) || Math.ceil(OTP_LOCK_MS / 1000);
          res.setHeader("Retry-After", String(lockSec));
          return res.status(429).json({
            error: `Too many incorrect OTP attempts. OTP verification and resend are temporarily blocked for ${Math.ceil(lockSec / 60)} minute(s).`,
            retryAfter: lockSec,
          });
        }
        const remaining = Math.max(0, Math.min(maxAtt - nextAttempts, OTP_EMAIL_MAX_FAILS - emailFails));
        return res.status(400).json({
          error: `Incorrect OTP. ${remaining} attempt(s) remaining.`,
        });
      }
      otpFailedByEmail.delete(email);

      await Promise.all([
        emailOtps.updateOne({ _id: record._id }, { $set: { verifiedAt: new Date() } }),
        users.updateOne({ id: user.id }, { $set: { passwordHash: hashPassword(password) } }),
      ]);
      loginFailedByEmail.delete(email);
      res.clearCookie(SESSION_COOKIE, {
        path: "/",
        sameSite: "lax",
        secure: IS_PROD,
      });
      return res.json({ ok: true, message: "Your password has been updated. You can now sign in." });
    } catch (error) {
      console.error("[reset-password-otp]", error.message);
      return res.status(500).json({ error: "Could not reset password. Please try again." });
    }
  }

  if (action === "reset-password") {
    const rawToken = String(body.token ?? "").trim();
    const password = String(body.password ?? "");
    if (!rawToken || rawToken.length < 32) {
      return res.status(400).json({ error: "Invalid or expired reset link." });
    }
    if (password.length < 8) {
      return res.status(400).json({ error: "Use at least 8 characters for your new password." });
    }
    try {
      const { users, passwordResets } = await getCollections();
      const tokenHash = hashToken(rawToken);
      const record = await passwordResets.findOne({ tokenHash });
      if (!record || record.usedAt || new Date(record.expiresAt).getTime() < Date.now()) {
        return res.status(400).json({ error: "This reset link is invalid or has expired. Please request a new one." });
      }
      await users.updateOne(
        { id: record.userId },
        { $set: { passwordHash: hashPassword(password) } },
      );
      await passwordResets.updateMany(
        { userId: record.userId, usedAt: null },
        { $set: { usedAt: new Date() } },
      );
      return res.json({ message: "Your password has been updated. You can now sign in." });
    } catch (error) {
      return res.status(500).json({ error: "Could not reset password. Please try again." });
    }
  }

  return res.status(404).json({ error: "Unknown action." });
});

app.post("/api/public/:action", publicFormRateLimit, async (req, res) => {
  const { action } = req.params;
  const body = req.body || {};
  const cols = await getCollections();
  const clean = (v, max) => String(v ?? "").trim().slice(0, max);

  // Honeypot anti-spam check for all public forms
  if (String(body.website_url ?? "").trim() !== "") {
    return res.status(400).json({ error: "Submission rejected." });
  }

  if (action === "newsletter") {
    const email = clean(body.email, 200).toLowerCase();
    if (!EMAIL_RE.test(email)) return res.status(400).json({ error: "Enter a valid email address." });
    const existing = await cols.subscribers.findOne({ email }, { projection: { id: 1, status: 1 } });
    const isNew = !existing;
    const wasUnsubscribed = existing?.status === "unsubscribed";
    let subId = existing?.id;
    const createdAt = new Date();
    if (isNew) {
      subId = await getNextSequence("subscribers");
      await cols.subscribers.insertOne({ id: subId, email, status: "active", createdAt, unsubscribedAt: null });
    } else if (wasUnsubscribed) {
      await cols.subscribers.updateOne({ email }, { $set: { status: "active", unsubscribedAt: null, updatedAt: createdAt } });
    }

    if (isNew || wasUnsubscribed) {
      const baseUrl = getAppBaseUrl(req);
      void sendNewsletterWelcomeEmail({ to: email, baseUrl }).catch((err) => {
        console.error("[newsletter] Failed to send welcome email:", err.message);
      });
      void recordNotification({
        audience: "admin",
        type: "newsletter",
        title: wasUnsubscribed ? `Subscriber re-joined: ${email}` : `New Sunday note subscriber: ${email}`,
        description: "They were added to The Sunday note list and sent a confirmation email.",
        href: "/admin/subscribers",
        tone: "emerald",
      });
      void recordActivity({
        req,
        userName: email,
        userEmail: email,
        userRole: "public",
        category: "public",
        action: wasUnsubscribed ? "Re-subscribed to Sunday note" : "Subscribed to Sunday note",
        description: `${email} subscribed to The Sunday note newsletter.`,
        target: "/admin/subscribers",
      });
      const newsletterSheetUrl = (process.env.NEWSLETTER_SHEET_WEBHOOK_URL || "").trim();
      if (newsletterSheetUrl) {
        fetch(newsletterSheetUrl, {
          method: "POST",
          redirect: "follow",
          headers: { "Content-Type": "application/json" },
          signal: AbortSignal.timeout(12000),
          body: JSON.stringify({
            action: "newsletter",
            id: subId,
            email,
            status: "active",
            createdAt: createdAt.toISOString(),
          }),
        }).catch((err) => {
          console.error("[sheets] Failed to sync newsletter subscriber:", err.message);
        });
      }
    }

    return res.json({
      message: isNew || wasUnsubscribed
        ? "You are on the list! We sent a welcome email and the next Sunday note arrives on Sunday."
        : "You are already subscribed to The Sunday note.",
    });
  }

  if (action === "message") {
    const name = clean(body.name, 120);
    const email = clean(body.email, 200).toLowerCase();
    const phone = clean(body.phone, 40);
    const phoneDigits = phone.replace(/\D/g, "");
    const subject = clean(body.subject, 200);
    const message = clean(body.body, 4000);
    if (name.length < 2) return res.status(400).json({ error: "Please tell us your name." });
    if (!EMAIL_RE.test(email)) return res.status(400).json({ error: "Enter a valid email address." });
    if (phoneDigits.length < 7 || phoneDigits.length > 15) {
      return res.status(400).json({ error: "Enter a valid contact number (7–15 digits)." });
    }
    if (subject.length < 3 || message.length < 10) {
      return res.status(400).json({ error: "Add a subject and a message of at least 10 characters." });
    }
    const id = await getNextSequence("messages");
    const createdAt = new Date();
    await cols.messages.insertOne({ id, name, email, phone, subject, body: message, read: false, createdAt });
    void recordNotification({
      audience: "admin",
      type: "message",
      title: `New message: ${subject}`,
      description: `From ${name} (${email}${phone ? ` · ${phone}` : ""}).`,
      href: "/admin/messages",
      tone: "blue",
    });
    void recordActivity({
      req,
      userName: name,
      userEmail: email,
      userRole: "public",
      category: "public",
      action: "Contact message sent",
      description: `Subject: "${subject}"${phone ? ` · Phone: ${phone}` : ""}`,
      target: `/admin/messages`,
    });

    const sheetWebhook = (process.env.GOOGLE_SHEET_WEBHOOK_URL || "").trim();
    if (sheetWebhook) {
      void (async () => {
        try {
          const sheetRes = await fetch(sheetWebhook, {
            method: "POST",
            redirect: "follow",
            headers: { "Content-Type": "application/json" },
            signal: AbortSignal.timeout(12000),
            body: JSON.stringify({
              action: "contact",
              id,
              name,
              email,
              phone,
              subject,
              message,
              createdAt: createdAt.toISOString(),
            }),
          });
          const rawText = await sheetRes.text().catch(() => "");
          if (!sheetRes.ok) {
            console.error("[sheets] Google Sheet webhook returned HTTP", sheetRes.status, rawText.slice(0, 200));
            return;
          }
          try {
            const parsed = rawText ? JSON.parse(rawText) : { ok: true };
            if (parsed && parsed.ok === false) {
              console.error("[sheets] Google Sheet webhook rejected row:", parsed.error || rawText.slice(0, 200));
            }
          } catch {
            // Non-JSON 200 response from Apps Script is fine
          }
        } catch (err) {
          console.error("[sheets] Failed to sync contact message to Google Sheet:", err.message);
        }
      })();
    }

    return res.json({ message: "Thanks — your message is with the editorial desk. We reply within two working days." });
  }

  if (action === "comment") {
    const postSlug = clean(body.postSlug, 200);
    const name = clean(body.name, 120);
    const email = clean(body.email, 200).toLowerCase();
    const text = clean(body.body, 2000);
    const postRow = await cols.posts.findOne(
      { slug: postSlug },
      { projection: { id: 1, title: 1, slug: 1, authorId: 1 } },
    );
    if (!postRow) return res.status(404).json({ error: "That article could not be found." });
    if (name.length < 2 || !EMAIL_RE.test(email) || text.length < 3) {
      return res.status(400).json({ error: "Add your name, a valid email and a comment." });
    }
    const id = await getNextSequence("comments");
    await cols.comments.insertOne({
      id,
      postId: postRow.id,
      name,
      email,
      body: text,
      status: "pending",
      createdAt: new Date(),
    });
    if (postRow.authorId) {
      void recordNotification({
        audience: "writer",
        userId: postRow.authorId,
        type: "comment",
        title: `New comment on: ${postRow.title}`,
        description: `${name} commented: "${text.slice(0, 120)}${text.length > 120 ? "…" : ""}"`,
        href: `/blog/${postRow.slug}`,
        tone: "blue",
      });
    }
    void recordNotification({
      audience: "admin",
      type: "comment",
      title: `New comment awaiting moderation`,
      description: `${name} commented on "${postRow.title}".`,
      href: `/blog/${postRow.slug}`,
      tone: "amber",
    });
    void recordActivity({
      req,
      userName: name,
      userEmail: email,
      userRole: "public",
      category: "public",
      action: "Comment submitted",
      description: `Commented on "${postRow.title}".`,
      target: `/blog/${postRow.slug}`,
    });
    return res.json({ message: "Thanks — your comment is awaiting moderation and will appear shortly." });
  }

  return res.status(404).json({ error: "Unknown action." });
});

app.get("/api/public/unsubscribe", async (req, res) => {
  const email = verifyUnsubscribeToken(req.query.token);
  if (!email) {
    return res
      .status(400)
      .type("html")
      .send(`<!doctype html><html><head><title>Invalid link — Meridian Press</title><meta name="viewport" content="width=device-width,initial-scale=1"/></head><body style="font-family:Arial,sans-serif;background:#faf9f6;color:#0f172a;display:grid;place-items:center;min-height:100vh;margin:0;padding:16px"><div style="max-width:440px;background:#fff;border:1px solid #e5e2dc;border-radius:12px;padding:28px;text-align:center"><h1 style="margin:0 0 8px;font-size:22px">Invalid unsubscribe link</h1><p style="color:#475569;font-size:14px">This link is invalid or corrupted.</p><a href="${escapeEmailHtml(getAppBaseUrl(req))}" style="display:inline-block;margin-top:16px;background:#1d4ed8;color:#fff;padding:10px 18px;border-radius:8px;text-decoration:none;font-size:13px;font-weight:600">Back to Meridian Press</a></div></body></html>`);
  }
  const { subscribers } = await getCollections();
  await subscribers.updateOne(
    { email },
    { $set: { status: "unsubscribed", unsubscribedAt: new Date() } },
  );
  void recordActivity({
    req,
    userName: email,
    userEmail: email,
    userRole: "public",
    category: "public",
    action: "Unsubscribed from Sunday note",
    description: `${email} unsubscribed via email link.`,
    target: "/admin/subscribers",
  });
  return res
    .type("html")
    .send(`<!doctype html><html><head><title>Unsubscribed — Meridian Press</title><meta name="viewport" content="width=device-width,initial-scale=1"/></head><body style="font-family:Arial,sans-serif;background:#faf9f6;color:#0f172a;display:grid;place-items:center;min-height:100vh;margin:0;padding:16px"><div style="max-width:440px;background:#fff;border:1px solid #e5e2dc;border-radius:12px;padding:28px;text-align:center"><h1 style="margin:0 0 8px;font-size:22px">You&apos;ve been unsubscribed</h1><p style="color:#475569;font-size:14px"><strong>${escapeEmailHtml(email)}</strong> will no longer receive The Sunday note.</p><a href="${escapeEmailHtml(getAppBaseUrl(req))}" style="display:inline-block;margin-top:16px;background:#1d4ed8;color:#fff;padding:10px 18px;border-radius:8px;text-decoration:none;font-size:13px;font-weight:600">Back to Meridian Press</a></div></body></html>`);
});

app.get("/api/admin/:resource", async (req, res) => {
  const sessionUser = await getSessionUser(req, res);
  if (!sessionUser) return res.status(401).json({ error: "Authentication required." });
  const { resource } = req.params;
  const isAdmin = sessionUser.role === "admin";
  if (!isAdmin && ["users", "messages", "settings", "pages", "activity", "subscribers"].includes(resource)) {
    return res.status(403).json({ error: "Admin access required." });
  }
  const cols = await getCollections();
  try {
    if (resource === "subscribers") {
      const q = String(req.query.q ?? "").trim().toLowerCase();
      const statusFilter = String(req.query.status ?? "all").trim().toLowerCase();
      const allRows = await cols.subscribers.find({}, { projection: { _id: 0 } }).sort({ createdAt: -1 }).toArray();
      const now = Date.now();
      const weekAgo = now - 7 * 24 * 60 * 60 * 1000;
      const startOfToday = new Date();
      startOfToday.setHours(0, 0, 0, 0);

      const normalized = allRows.map((row) => ({
        id: row.id,
        email: row.email,
        status: row.status === "unsubscribed" ? "unsubscribed" : "active",
        createdAt: toIso(row.createdAt),
        unsubscribedAt: row.unsubscribedAt ? toIso(row.unsubscribedAt) : null,
      }));
      const items = normalized.filter((item) => {
        if (statusFilter !== "all" && item.status !== statusFilter) return false;
        if (q && !item.email.toLowerCase().includes(q)) return false;
        return true;
      });
      const stats = {
        total: normalized.length,
        active: normalized.filter((s) => s.status === "active").length,
        unsubscribed: normalized.filter((s) => s.status === "unsubscribed").length,
        thisWeek: normalized.filter((s) => new Date(s.createdAt).getTime() >= weekAgo).length,
        today: normalized.filter((s) => new Date(s.createdAt).getTime() >= startOfToday.getTime()).length,
      };
      const [autoRow, metaRow] = await Promise.all([
        cols.settings.findOne({ key: "sunday_note_auto_enabled" }),
        cols.settings.findOne({ key: "last_sunday_note_meta" }),
      ]);
      let lastSentMeta = null;
      if (metaRow?.value) {
        try {
          lastSentMeta = JSON.parse(metaRow.value);
        } catch {}
      }
      return res.json({
        items,
        stats,
        autoEnabled: autoRow?.value === "true",
        lastSentMeta,
      });
    }
    if (resource === "activity") {
      const q = String(req.query.q ?? "").trim();
      const category = String(req.query.category ?? "all").trim().toLowerCase();
      const role = String(req.query.role ?? "all").trim().toLowerCase();
      const userEmailFilter = String(req.query.userEmail ?? "").trim().toLowerCase();
      const dateFrom = String(req.query.dateFrom ?? "").trim();
      const dateTo = String(req.query.dateTo ?? "").trim();
      const format = String(req.query.format ?? "json").trim().toLowerCase();
      const page = Math.max(1, Number(req.query.page ?? 1) || 1);
      const limit = Math.min(200, Math.max(10, Number(req.query.limit ?? 50) || 50));

      const filter = {};
      if (category && category !== "all") filter.category = category;
      if (role && role !== "all") filter.userRole = role;
      if (userEmailFilter) {
        const escEmail = userEmailFilter.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
        filter.userEmail = new RegExp(escEmail, "i");
      }
      if (dateFrom || dateTo) {
        const range = {};
        if (dateFrom && Number.isFinite(Date.parse(dateFrom))) {
          range.$gte = new Date(`${dateFrom}T00:00:00.000Z`);
        }
        if (dateTo && Number.isFinite(Date.parse(dateTo))) {
          range.$lte = new Date(`${dateTo}T23:59:59.999Z`);
        }
        if (Object.keys(range).length) filter.createdAt = range;
      }
      if (q) {
        const escaped = q.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
        const re = new RegExp(escaped, "i");
        filter.$or = [
          { userName: re },
          { userEmail: re },
          { action: re },
          { description: re },
          { ip: re },
          { category: re },
        ];
      }

      if (format === "csv") {
        const maxRows = Math.min(10000, Math.max(1, Number(req.query.limit ?? 5000) || 5000));
        const exportRows = await cols.activityLogs
          .find(filter, { projection: { _id: 0 } })
          .sort({ createdAt: -1 })
          .limit(maxRows)
          .toArray();

        const safeCsvCell = (val) => {
          let s = String(val ?? "");
          if (/^[=+\-@\t\r]/.test(s)) s = `'${s}`;
          return `"${s.replace(/"/g, '""')}"`;
        };
        const header = ["Date & Time (ISO)", "Date & Time (Readable)", "User", "Email", "Role", "Category", "Action", "Description", "IP"];
        const lines = exportRows.map((row) => {
          const iso = toIso(row.createdAt);
          const readable = new Date(iso).toLocaleString("en-US", {
            year: "numeric",
            month: "short",
            day: "numeric",
            hour: "numeric",
            minute: "2-digit",
            second: "2-digit",
          });
          return [
            safeCsvCell(iso),
            safeCsvCell(readable),
            safeCsvCell(row.userName),
            safeCsvCell(row.userEmail),
            safeCsvCell(row.userRole),
            safeCsvCell(row.category),
            safeCsvCell(row.action),
            safeCsvCell(row.description),
            safeCsvCell(row.ip),
          ].join(",");
        });

        const parts = ["meridian-activity-log"];
        if (category && category !== "all") parts.push(category.replace(/[^a-z0-9-]/g, ""));
        if (role && role !== "all") parts.push(role.replace(/[^a-z0-9-]/g, ""));
        if (dateFrom) parts.push(`from-${dateFrom}`);
        if (dateTo) parts.push(`to-${dateTo}`);
        const fileName = `${parts.join("-")}.csv`;

        void recordActivity({
          req,
          user: sessionUser,
          category: "settings",
          action: "Exported activity log CSV",
          description: `Downloaded ${exportRows.length} row(s) (${category}/${role}${dateFrom || dateTo ? `, ${dateFrom || "start"} to ${dateTo || "now"}` : ""}).`,
          target: "/admin/activity",
        });

        res.setHeader("Content-Type", "text/csv; charset=utf-8");
        res.setHeader("Content-Disposition", `attachment; filename="${fileName}"`);
        res.setHeader("X-Export-Count", String(exportRows.length));
        return res.send(`\uFEFF${header.join(",")}\n${lines.join("\n")}`);
      }

      const startOfToday = new Date();
      startOfToday.setHours(0, 0, 0, 0);

      const [rows, total, todayCount, authCount, postsCount, mediaCount, usersCount] = await Promise.all([
        cols.activityLogs
          .find(filter, { projection: { _id: 0 } })
          .sort({ createdAt: -1 })
          .skip((page - 1) * limit)
          .limit(limit)
          .toArray(),
        cols.activityLogs.countDocuments(filter),
        cols.activityLogs.countDocuments({ createdAt: { $gte: startOfToday } }),
        cols.activityLogs.countDocuments({ category: "auth" }),
        cols.activityLogs.countDocuments({ category: "posts" }),
        cols.activityLogs.countDocuments({ category: "media" }),
        cols.activityLogs.countDocuments({ category: "users" }),
      ]);

      return res.json({
        items: rows.map((row) => ({ ...row, createdAt: toIso(row.createdAt) })),
        total,
        page,
        limit,
        stats: {
          today: todayCount,
          auth: authCount,
          posts: postsCount,
          media: mediaCount,
          users: usersCount,
        },
      });
    }
    if (resource === "posts") {
      const filter = isAdmin ? {} : { authorId: sessionUser.id };
      return res.json(await cols.posts.find(filter, { projection: { _id: 0 } }).toArray());
    }
    if (resource === "users") return res.json(await cols.users.find({}, { projection: { _id: 0, passwordHash: 0 } }).toArray());
    if (resource === "categories") return res.json(await cols.categories.find({}, { projection: { _id: 0 } }).toArray());
    if (resource === "tags") return res.json(await cols.tags.find({}, { projection: { _id: 0 } }).toArray());
    if (resource === "media") {
      const filter = isAdmin ? {} : { ownerId: sessionUser.id };
      return res.json(await cols.media.find(filter, { projection: { _id: 0 } }).toArray());
    }
    if (resource === "messages") return res.json(await cols.messages.find({}, { projection: { _id: 0 } }).toArray());
    if (resource === "pages") return res.json(await cols.pages.find({}, { projection: { _id: 0 } }).toArray());
    if (resource === "settings") return res.json(await cols.settings.find({}, { projection: { _id: 0 } }).toArray());
    return res.status(404).json({ error: "Unknown resource." });
  } catch (error) {
    return res.status(500).json({ error: error.message });
  }
});

app.post("/api/admin/:resource", async (req, res) => {
  const sessionUser = await getSessionUser(req, res);
  if (!sessionUser) return res.status(401).json({ error: "Authentication required." });
  const isAdmin = sessionUser.role === "admin";
  if (!isAdmin && sessionUser.emailVerified === false) {
    return res.status(403).json({ error: "Please verify your email address first." });
  }
  const { resource } = req.params;
  if (!isAdmin && !["posts", "media"].includes(resource)) {
    return res.status(403).json({ error: "Admin access required." });
  }
  const cols = await getCollections();
  const body = req.body || {};

  try {
    if (resource === "posts") {
      const title = String(body.title ?? "").trim();
      if (!title) return res.status(400).json({ error: "A title is required." });
      const rawTags = Array.isArray(body.tags)
        ? body.tags.map((t) => String(t ?? "").trim()).filter((t) => t.length >= 2)
        : [];
      if (body.action === "submit" && rawTags.length === 0) {
        return res.status(400).json({
          error: "Add at least one tag (keyword for search) — tags are required to submit for review.",
        });
      }
      const content = markdownToBlocks(String(body.content ?? body.body ?? ""));
      const excerpt = String(body.excerpt ?? "").trim() || content.find((b) => b.type === "p")?.text.slice(0, 180) || "";
      const authorId = isAdmin ? (Number(body.authorId) || sessionUser.id) : sessionUser.id;
      const categoryId = Number(body.categoryId) || 1;
      const slug = await uniqueSlug("posts", title);
      const id = await getNextSequence("posts");
      const now = new Date();
      await cols.posts.insertOne({
        id,
        authorId,
        categoryId,
        title,
        slug,
        excerpt,
        content,
        featuredImage: String(body.featuredImage ?? "") || null,
        featuredAlt: String(body.featuredAlt ?? "") || null,
        featuredCaption: String(body.featuredCaption ?? "") || null,
        metaTitle: String(body.metaTitle ?? "").trim() || title.slice(0, 60),
        metaDescription: String(body.metaDescription ?? "").trim() || excerpt.slice(0, 160),
        readingTime: Math.max(1, Math.round(wordCount(content) / 200)),
        status: body.action === "submit" ? "pending" : "draft",
        feedback: null,
        isFeatured: false,
        views: 0,
        publishedAt: null,
        createdAt: now,
        updatedAt: now,
      });
      if (rawTags.length) {
        const tagIds = await ensureTags(rawTags);
        if (tagIds.length) {
          await cols.postTags.insertMany(tagIds.map((tagId) => ({ postId: id, tagId })));
        }
      }
      if (body.action === "submit") {
        void recordNotification({
          audience: "admin",
          type: "post-submitted",
          title: `New blog uploaded: ${title}`,
          description: `Submitted by ${sessionUser.name} for review.`,
          href: "/admin/posts",
          tone: "amber",
        });
      }
      void recordActivity({
        req,
        user: sessionUser,
        category: "posts",
        action: body.action === "submit" ? "Created & submitted post" : "Created draft post",
        description: `Created "${title}".`,
        target: `/admin/posts`,
      });
      return res.status(201).json({
        post: { id, slug },
        message: body.action === "submit" ? "Submitted for review." : "Draft created.",
      });
    }

    if (resource === "categories") {
      const name = String(body.name ?? "").trim();
      if (!name) return res.status(400).json({ error: "A category name is required." });
      const slug = await uniqueSlug("categories", name);
      const parentId = body.parentId ? Number(body.parentId) : null;
      const id = await getNextSequence("categories");
      await cols.categories.insertOne({
        id,
        name,
        slug,
        description: String(body.description ?? "").trim(),
        parentId: parentId && Number.isFinite(parentId) ? parentId : null,
        createdAt: new Date(),
      });
      return res.status(201).json({ category: { id, slug }, message: "Category created." });
    }

    if (resource === "tags") {
      const name = String(body.name ?? "").trim();
      if (!name) return res.status(400).json({ error: "A tag name is required." });
      const slug = await uniqueSlug("tags", name);
      const id = await getNextSequence("tags");
      await cols.tags.insertOne({ id, name, slug });
      return res.status(201).json({ tag: { id, name, slug } });
    }

    if (resource === "users") {
      const name = String(body.name ?? "").trim();
      const email = String(body.email ?? "").trim().toLowerCase();
      const password = String(body.password ?? "");
      if (name.length < 2 || !email.includes("@") || password.length < 8) {
        return res.status(400).json({ error: "Name, a valid email and an 8+ character password are required." });
      }
      const id = await getNextSequence("users");
      await cols.users.insertOne({
        id,
        username: await uniqueUsername(name),
        name,
        email,
        role: "writer",
        status: "active",
        bio: String(body.bio ?? "").trim(),
        avatar: String(body.avatar ?? "") || "/images/author-theo.webp",
        website: null,
        twitter: null,
        linkedin: null,
        passwordHash: hashPassword(password),
        createdAt: new Date(),
      });
      return res.status(201).json({ user: { id, name, email } });
    }

    if (resource === "media") {
      let url = String(body.url ?? "").trim();
      let width = Number(body.width) || 1200;
      let height = Number(body.height) || 800;
      const dataUrl = String(body.dataUrl ?? "").trim();

      if (dataUrl) {
        const base64 = dataUrl.split(",")[1];
        if (!base64) return res.status(400).json({ error: "Invalid image data." });
        const buffer = Buffer.from(base64, "base64");
        try {
          const metadata = await sharp(buffer).metadata();
          const webp = await sharp(buffer)
            .resize({ width: 1600, withoutEnlargement: true })
            .webp({ quality: 82 })
            .toBuffer();
          const fileName = `${Date.now()}-${Math.random().toString(36).slice(2, 7)}.webp`;
          await saveUploadedWebp(fileName, webp);
          url = `/uploads/${fileName}`;
          width = metadata.width ?? width;
          height = metadata.height ?? height;
        } catch {
          return res.status(400).json({ error: "That file could not be converted to WebP." });
        }
      }

      if (!url) return res.status(400).json({ error: "An image URL or upload is required." });
      const id = await getNextSequence("media");
      await cols.media.insertOne({
        id,
        ownerId: sessionUser.id,
        url,
        alt: String(body.alt ?? "").trim(),
        caption: String(body.caption ?? "").trim() || null,
        width,
        height,
        format: dataUrl ? "webp" : String(body.format ?? "webp").toLowerCase(),
        status: body.status === "inactive" ? "inactive" : "active",
        createdAt: new Date(),
      });
      void recordActivity({
        req,
        user: sessionUser,
        category: "media",
        action: "Uploaded image",
        description: `Uploaded "${String(body.alt ?? "").trim() || url}" to media library.`,
        target: url,
      });
      return res.status(201).json({
        media: {
          id,
          ownerId: sessionUser.id,
          url,
          status: body.status === "inactive" ? "inactive" : "active",
        },
      });
    }

    if (resource === "subscribers") {
      const action = String(body.action ?? "");
      if (action === "toggle-auto") {
        const enabled = Boolean(body.enabled);
        await cols.settings.updateOne(
          { key: "sunday_note_auto_enabled" },
          { $set: { key: "sunday_note_auto_enabled", value: enabled ? "true" : "false" } },
          { upsert: true },
        );
        void recordActivity({
          req,
          user: sessionUser,
          category: "settings",
          action: enabled ? "Enabled auto Sunday note" : "Disabled auto Sunday note",
          description: `Weekly automatic Sunday note sending set to ${enabled ? "ON" : "OFF"}.`,
          target: "/admin/subscribers",
        });
        return res.json({ ok: true, autoEnabled: enabled, message: enabled ? "Weekly Sunday note auto-send enabled." : "Weekly Sunday note auto-send paused." });
      }
      if (action === "send-now") {
        const subject = String(body.subject ?? "").trim().slice(0, 180) || "The Sunday note — Meridian Press";
        const intro = String(body.intro ?? "").trim().slice(0, 2000);
        const includeLatest = body.includeLatest !== false;
        const baseUrl = getAppBaseUrl(req);
        const result = await sendSundayNoteBroadcast({ subject, intro, includeLatest, baseUrl });
        void recordNotification({
          audience: "admin",
          type: "newsletter",
          title: `Sunday note sent (${result.sent}/${result.total})`,
          description: result.failed > 0 ? `${result.failed} failed.` : "Delivered to all active subscribers.",
          href: "/admin/subscribers",
          tone: result.failed > 0 ? "amber" : "emerald",
        });
        void recordActivity({
          req,
          user: sessionUser,
          category: "public",
          action: "Sent Sunday note broadcast",
          description: `Subject: "${subject}" — sent to ${result.sent}/${result.total} subscriber(s).`,
          target: "/admin/subscribers",
        });
        return res.json({
          ok: true,
          ...result,
          message:
            result.total === 0
              ? "There are no active subscribers to email yet."
              : `Sunday note sent to ${result.sent} of ${result.total} active subscriber(s)${result.failed ? ` (${result.failed} failed)` : ""}.`,
        });
      }
      return res.status(400).json({ error: "Unknown subscriber action." });
    }

    return res.status(404).json({ error: "Unknown resource." });
  } catch (error) {
    return res.status(500).json({ error: error.message });
  }
});

app.patch("/api/admin/:resource", async (req, res) => {
  const sessionUser = await getSessionUser(req, res);
  if (!sessionUser) return res.status(401).json({ error: "Authentication required." });
  const isAdmin = sessionUser.role === "admin";
  const { resource } = req.params;
  if (!isAdmin && !["posts", "users", "media"].includes(resource)) {
    return res.status(403).json({ error: "Admin access required." });
  }
  const cols = await getCollections();
  const id = String(req.query.id ?? "");
  const body = req.body || {};
  const numericId = Number(id);

  try {
    if (resource === "posts") {
      if (!Number.isFinite(numericId)) return res.status(400).json({ error: "A valid post id is required." });
      const current = await cols.posts.findOne({ id: numericId });
      if (!current) return res.status(404).json({ error: "Post not found." });
      if (!isAdmin && current.authorId !== sessionUser.id) {
        return res.status(403).json({ error: "You can only edit your own posts." });
      }
      const action = String(body.action ?? "");
      if (!isAdmin && ["approve", "reject", "toggle-featured", "move-to-draft"].includes(action)) {
        return res.status(403).json({ error: "Admin access required for this action." });
      }

      if (action === "delete") {
        await cols.postTags.deleteMany({ postId: numericId });
        await cols.comments.deleteMany({ postId: numericId });
        await cols.posts.deleteOne({ id: numericId });
        return res.json({ message: "Post deleted." });
      }
      if (action === "approve") {
        await cols.posts.updateOne({ id: numericId }, { $set: { status: "published", publishedAt: new Date(), updatedAt: new Date(), feedback: null } });
        void recordActivity({
          req,
          user: sessionUser,
          category: "posts",
          action: "Approved & published post",
          description: `Published "${current.title}".`,
          target: `/blog/${current.slug}`,
        });
        void recordNotification({
          audience: "writer",
          userId: current.authorId,
          type: "post-approved",
          title: `Article published: ${current.title}`,
          description: "Your article has been approved and is now live.",
          href: `/blog/${current.slug}`,
          tone: "emerald",
        });
        void recordNotification({
          audience: "all",
          type: "new-blog",
          title: `New blog: ${current.title}`,
          description: current.excerpt ? String(current.excerpt).slice(0, 160) : "A new article is now live on Meridian Press.",
          href: `/blog/${current.slug}`,
          tone: "emerald",
        });
        return res.json({ message: "Post approved and published." });
      }
      if (action === "reject") {
        const feedback = String(body.feedback ?? "").trim() || "Please revise the article and resubmit.";
        await cols.posts.updateOne({ id: numericId }, { $set: { status: "rejected", feedback, updatedAt: new Date() } });
        void recordActivity({
          req,
          user: sessionUser,
          category: "posts",
          action: "Rejected post",
          description: `Rejected "${current.title}" with feedback.`,
          target: `/admin/posts`,
        });
        void recordNotification({
          audience: "writer",
          userId: current.authorId,
          type: "post-rejected",
          title: `Changes requested: ${current.title}`,
          description: feedback,
          href: `/writer/editor?post=${numericId}`,
          tone: "red",
        });
        return res.json({ message: "Post rejected with feedback." });
      }
      if (action === "submit" && body.title === undefined && body.content === undefined) {
        await cols.posts.updateOne({ id: numericId }, { $set: { status: "pending", feedback: null, updatedAt: new Date() } });
        void recordNotification({
          audience: "admin",
          type: "post-submitted",
          title: `Blog uploaded for review: ${current.title}`,
          description: `Submitted by ${sessionUser.name}.`,
          href: "/admin/posts",
          tone: "amber",
        });
        return res.json({ message: "Submitted for review." });
      }
      if (action === "toggle-featured") {
        await cols.posts.updateOne({ id: numericId }, { $set: { isFeatured: !current.isFeatured, updatedAt: new Date() } });
        return res.json({ message: "Featured flag updated." });
      }
      if (action === "move-to-draft") {
        await cols.posts.updateOne({ id: numericId }, { $set: { status: "draft", publishedAt: null, updatedAt: new Date() } });
        void recordActivity({
          req,
          user: sessionUser,
          category: "posts",
          action: "Moved post to draft",
          description: `Moved "${current.title}" back to drafts.`,
          target: `/admin/posts`,
        });
        void recordNotification({
          audience: "writer",
          userId: current.authorId,
          type: "post-draft",
          title: `Moved to draft: ${current.title}`,
          description: "An admin moved this article back to drafts.",
          href: `/writer/editor?post=${numericId}`,
          tone: "amber",
        });
        return res.json({ message: "Moved back to drafts." });
      }

      const contentInput = body.content !== undefined ? String(body.content) : null;
      const content = contentInput !== null ? markdownToBlocks(contentInput) : current.content;
      const title = String(body.title ?? current.title).trim() || current.title;
      const slug = body.slug !== undefined ? await uniqueSlug("posts", String(body.slug), numericId) : current.slug;
      const rawTags = Array.isArray(body.tags)
        ? body.tags.map((t) => String(t ?? "").trim()).filter((t) => t.length >= 2)
        : null;
      if (action === "submit" && rawTags !== null && rawTags.length === 0) {
        return res.status(400).json({
          error: "Add at least one tag (keyword for search) — tags are required to submit for review.",
        });
      }
      const tagIds = rawTags && rawTags.length ? await ensureTags(rawTags) : null;

      await cols.posts.updateOne(
        { id: numericId },
        {
          $set: {
            title,
            slug,
            excerpt: String(body.excerpt ?? current.excerpt).trim(),
            content,
            categoryId: body.categoryId ? Number(body.categoryId) : current.categoryId,
            featuredImage: body.featuredImage !== undefined ? String(body.featuredImage).trim() || null : current.featuredImage,
            featuredAlt: body.featuredAlt !== undefined ? String(body.featuredAlt).trim() : current.featuredAlt ?? "",
            featuredCaption: body.featuredCaption !== undefined ? String(body.featuredCaption).trim() : current.featuredCaption ?? "",
            metaTitle: String(body.metaTitle ?? current.metaTitle).trim(),
            metaDescription: String(body.metaDescription ?? current.metaDescription).trim(),
            status: action === "submit" ? "pending" : (isAdmin && body.status ? String(body.status) : (!isAdmin && body.status === "draft" ? "draft" : current.status)),
            feedback: action === "submit" ? null : current.feedback,
            isFeatured: isAdmin && body.isFeatured !== undefined ? Boolean(body.isFeatured) : current.isFeatured,
            readingTime: Math.max(1, Math.round(wordCount(content) / 200)),
            updatedAt: new Date(),
          },
        },
      );

      if (tagIds) {
        await cols.postTags.deleteMany({ postId: numericId });
        if (tagIds.length) {
          await cols.postTags.insertMany(tagIds.map((tagId) => ({ postId: numericId, tagId })));
        }
      }
      if (action === "submit") {
        void recordNotification({
          audience: "admin",
          type: "post-submitted",
          title: `Blog uploaded for review: ${title}`,
          description: `Submitted by ${sessionUser.name}.`,
          href: "/admin/posts",
          tone: "amber",
        });
      }
      void recordActivity({
        req,
        user: sessionUser,
        category: "posts",
        action: action === "submit" ? "Submitted post for review" : "Updated post",
        description: `${action === "submit" ? "Submitted" : "Edited"} "${title}".`,
        target: `/admin/posts`,
      });
      return res.json({ message: "Post updated." });
    }

    if (resource === "users") {
      if (!Number.isFinite(numericId)) return res.status(400).json({ error: "A valid user id is required." });
      if (!isAdmin && numericId !== sessionUser.id) {
        return res.status(403).json({ error: "You can only edit your own profile." });
      }
      const action = String(body.action ?? "");
      if (!isAdmin && action) {
        return res.status(403).json({ error: "Admin access required for this action." });
      }
      if (action === "block") {
        const target = await cols.users.findOne({ id: numericId }, { projection: { role: 1 } });
        if (target?.role === "admin") {
          return res.status(400).json({ error: "Admin accounts cannot be blocked or set inactive." });
        }
        await cols.users.updateOne({ id: numericId }, { $set: { status: "blocked" } });
        return res.json({ message: "Writer blocked." });
      }
      if (action === "deactivate") {
        const target = await cols.users.findOne({ id: numericId }, { projection: { role: 1 } });
        if (target?.role === "admin") {
          return res.status(400).json({ error: "Admin accounts cannot be set inactive." });
        }
        await cols.users.updateOne({ id: numericId }, { $set: { status: "inactive" } });
        void recordActivity({
          req,
          user: sessionUser,
          category: "users",
          action: "Deactivated writer",
          description: `Set user #${numericId} to inactive.`,
          target: `/admin/users`,
        });
        void recordNotification({
          audience: "writer",
          userId: numericId,
          type: "account",
          title: "Account set to inactive",
          description: "Your writer account was set to inactive by an administrator.",
          href: "/writer/login",
          tone: "red",
        });
        return res.json({ message: "Writer set to inactive." });
      }
      if (action === "activate" || action === "approve") {
        await cols.users.updateOne({ id: numericId }, { $set: { status: "active" } });
        void recordActivity({
          req,
          user: sessionUser,
          category: "users",
          action: "Activated writer",
          description: `Set user #${numericId} to active.`,
          target: `/admin/users`,
        });
        void recordNotification({
          audience: "writer",
          userId: numericId,
          type: "account",
          title: "Account activated",
          description: "Your writer account is now active. Welcome back!",
          href: "/writer/dashboard",
          tone: "emerald",
        });
        return res.json({ message: "Writer set to active." });
      }
      if (action === "make-admin") {
        return res.status(403).json({ error: "Promoting writers to admin is disabled." });
      }
      if (action === "delete") {
        const postRows = await cols.posts.find({ authorId: numericId }, { projection: { id: 1 } }).toArray();
        const postIds = postRows.map((r) => r.id);
        if (postIds.length) {
          await cols.postTags.deleteMany({ postId: { $in: postIds } });
          await cols.comments.deleteMany({ postId: { $in: postIds } });
          await cols.posts.deleteMany({ id: { $in: postIds } });
        }
        await cols.users.deleteOne({ id: numericId });
        return res.json({ message: "Writer and their posts were deleted." });
      }
      const updates = {};
      if (body.name !== undefined) updates.name = String(body.name);
      if (body.bio !== undefined) updates.bio = String(body.bio);
      if (body.website !== undefined) updates.website = String(body.website).trim() || null;
      if (body.twitter !== undefined) updates.twitter = String(body.twitter).trim() || null;
      if (body.linkedin !== undefined) updates.linkedin = String(body.linkedin).trim() || null;
      if (body.instagram !== undefined) updates.instagram = String(body.instagram).trim() || null;
      if (body.facebook !== undefined) updates.facebook = String(body.facebook).trim() || null;
      if (body.avatar !== undefined) updates.avatar = String(body.avatar);
      const avatarDataUrl = String(body.avatarDataUrl ?? "").trim();
      if (avatarDataUrl.startsWith("data:image/")) {
        const base64 = avatarDataUrl.split(",")[1];
        if (base64) {
          try {
            const buffer = Buffer.from(base64, "base64");
            const webp = await sharp(buffer)
              .resize(400, 400, { fit: "cover" })
              .webp({ quality: 82 })
              .toBuffer();
            const fileName = `avatar-${Date.now()}-${Math.random().toString(36).slice(2, 7)}.webp`;
            await saveUploadedWebp(fileName, webp);
            updates.avatar = `/uploads/${fileName}`;
          } catch {
            return res.status(400).json({ error: "Profile image could not be processed." });
          }
        }
      }
      if (body.email !== undefined) updates.email = String(body.email).toLowerCase();
      if (body.password) updates.passwordHash = hashPassword(String(body.password));
      if (Object.keys(updates).length) await cols.users.updateOne({ id: numericId }, { $set: updates });
      return res.json({ message: "Profile updated.", avatar: updates.avatar });
    }

    if (resource === "categories") {
      if (!Number.isFinite(numericId)) return res.status(400).json({ error: "A valid category id is required." });
      if (String(body.action ?? "") === "delete") {
        const current = await cols.categories.findOne({ id: numericId });
        if (!current) return res.status(404).json({ error: "Category not found." });
        await cols.categories.updateMany({ parentId: numericId }, { $set: { parentId: current.parentId } });
        const fallback = current.parentId
          ? await cols.categories.findOne({ parentId: current.parentId }, { projection: { id: 1 } })
          : await cols.categories.findOne({ parentId: null }, { projection: { id: 1 } });
        await cols.posts.updateMany({ categoryId: numericId }, { $set: { categoryId: current.parentId ?? fallback?.id ?? 1 } });
        await cols.categories.deleteOne({ id: numericId });
        return res.json({ message: "Category deleted. Its articles were moved." });
      }
      const updates = {};
      if (body.name !== undefined) updates.name = String(body.name).trim();
      if (body.description !== undefined) updates.description = String(body.description).trim();
      if (body.parentId !== undefined) updates.parentId = body.parentId ? Number(body.parentId) : null;
      if (Object.keys(updates).length) await cols.categories.updateOne({ id: numericId }, { $set: updates });
      return res.json({ message: "Category updated." });
    }

    if (resource === "tags") {
      if (!Number.isFinite(numericId)) return res.status(400).json({ error: "A valid tag id is required." });
      if (String(body.action ?? "") === "delete") {
        await cols.postTags.deleteMany({ tagId: numericId });
        await cols.tags.deleteOne({ id: numericId });
        return res.json({ message: "Tag deleted." });
      }
      await cols.tags.updateOne({ id: numericId }, { $set: { name: String(body.name ?? "").trim() } });
      return res.json({ message: "Tag updated." });
    }

    if (resource === "media") {
      if (!Number.isFinite(numericId)) return res.status(400).json({ error: "A valid media id is required." });
      const current = await cols.media.findOne({ id: numericId });
      if (!current) return res.status(404).json({ error: "Media not found." });
      if (!isAdmin && current.ownerId !== sessionUser.id) {
        return res.status(403).json({ error: "You can only manage your own uploads." });
      }
      if (String(body.action ?? "") === "delete") {
        await cols.media.deleteOne({ id: numericId });
        if (String(current.url || "").startsWith("/uploads/")) {
          await cols.mediaBlobs.deleteOne({ fileName: path.basename(current.url) });
        }
        return res.json({ message: "Media deleted." });
      }
      const updates = {};
      if (body.url !== undefined) updates.url = String(body.url).trim();
      if (body.alt !== undefined) updates.alt = String(body.alt).trim();
      if (body.caption !== undefined) updates.caption = String(body.caption).trim();
      if (body.status !== undefined) {
        if (!["active", "inactive"].includes(body.status)) {
          return res.status(400).json({ error: "Status must be active or inactive." });
        }
        updates.status = body.status;
      }
      if (Object.keys(updates).length) {
        await cols.media.updateOne({ id: numericId }, { $set: updates });
        void recordActivity({
          req,
          user: sessionUser,
          category: "media",
          action:
            updates.status === "inactive"
              ? "Deactivated image"
              : updates.status === "active" && Object.keys(updates).length === 1
                ? "Activated image"
                : "Updated image",
          description: `Media #${numericId} (${updates.alt ?? current.alt ?? current.url}).`,
          target: current.url,
        });
      }
      return res.json({
        message:
          updates.status === "inactive"
            ? "Image set to inactive."
            : updates.status === "active" && Object.keys(updates).length === 1
              ? "Image set to active."
              : "Media updated.",
      });
    }

    if (resource === "messages") {
      if (!Number.isFinite(numericId)) return res.status(400).json({ error: "A valid message id is required." });
      if (String(body.action ?? "") === "delete") {
        await cols.messages.deleteOne({ id: numericId });
        return res.json({ message: "Message deleted." });
      }
      await cols.messages.updateOne({ id: numericId }, { $set: { read: body.read !== undefined ? Boolean(body.read) : true } });
      return res.json({ message: "Message updated." });
    }

    if (resource === "subscribers") {
      if (!Number.isFinite(numericId)) return res.status(400).json({ error: "A valid subscriber id is required." });
      const nextStatus = body.status === "unsubscribed" ? "unsubscribed" : "active";
      const target = await cols.subscribers.findOne({ id: numericId }, { projection: { email: 1 } });
      if (!target) return res.status(404).json({ error: "Subscriber not found." });
      await cols.subscribers.updateOne(
        { id: numericId },
        {
          $set: {
            status: nextStatus,
            unsubscribedAt: nextStatus === "unsubscribed" ? new Date() : null,
          },
        },
      );
      void recordActivity({
        req,
        user: sessionUser,
        category: "public",
        action: nextStatus === "active" ? "Reactivated subscriber" : "Unsubscribed subscriber",
        description: `Updated ${target.email} status to ${nextStatus}.`,
        target: "/admin/subscribers",
      });
      return res.json({ message: `Subscriber set to ${nextStatus}.` });
    }

    if (resource === "pages") {
      const updates = { updatedAt: new Date() };
      if (body.title !== undefined) updates.title = String(body.title).trim();
      if (body.description !== undefined) updates.description = String(body.description).trim();
      if (body.content !== undefined) updates.content = markdownToBlocks(String(body.content));
      await cols.pages.updateOne({ slug: id }, { $set: updates });
      void recordActivity({
        req,
        user: sessionUser,
        category: "settings",
        action: "Updated page",
        description: `Updated static page "${id}".`,
        target: `/admin/pages`,
      });
      return res.json({ message: "Page updated." });
    }

    if (resource === "settings") {
      const updates = body.settings ?? body;
      const normalizeSlot = (raw) => {
        if (!raw || typeof raw !== "object") return null;
        const postId = Number(raw.postId);
        if (!Number.isFinite(postId) || postId <= 0) return null;
        const timeless = Boolean(raw.timeless);
        const startRaw = typeof raw.startAt === "string" && raw.startAt.trim() ? raw.startAt.trim() : null;
        const endRaw = !timeless && typeof raw.endAt === "string" && raw.endAt.trim() ? raw.endAt.trim() : null;
        const startAt = startRaw && Number.isFinite(Date.parse(startRaw)) ? new Date(startRaw).toISOString() : null;
        const endAt = endRaw && Number.isFinite(Date.parse(endRaw)) ? new Date(endRaw).toISOString() : null;
        return { postId, startAt, endAt, timeless };
      };
      for (const [key, value] of Object.entries(updates)) {
        if (key === "site_curation") {
          try {
            const parsed = typeof value === "string" ? JSON.parse(value) : value;
            if (!parsed || typeof parsed !== "object") {
              return res.status(400).json({ error: "Invalid site_curation payload." });
            }
            const categories = {};
            if (parsed.categories && typeof parsed.categories === "object") {
              for (const [catKey, slotsRaw] of Object.entries(parsed.categories)) {
                if (!Array.isArray(slotsRaw)) continue;
                const clean = slotsRaw.map(normalizeSlot).filter(Boolean).slice(0, 3);
                if (clean.length) categories[String(catKey)] = clean;
              }
            }
            const sanitized = {
              hero: normalizeSlot(parsed.hero),
              categories,
              homeCategoryOrder: Array.isArray(parsed.homeCategoryOrder)
                ? parsed.homeCategoryOrder.map(Number).filter((id) => Number.isFinite(id) && id > 0)
                : [],
              updatedAt: new Date().toISOString(),
            };
            await cols.settings.updateOne(
              { key: "site_curation" },
              { $set: { key: "site_curation", value: JSON.stringify(sanitized) } },
              { upsert: true },
            );
          } catch {
            return res.status(400).json({ error: "Invalid site_curation JSON." });
          }
          continue;
        }
        if (typeof value === "boolean" || typeof value === "string" || typeof value === "number") {
          await cols.settings.updateOne({ key }, { $set: { key, value: String(value) } }, { upsert: true });
        }
      }
      void recordActivity({
        req,
        user: sessionUser,
        category: "settings",
        action: Object.keys(updates).includes("site_curation") ? "Updated homepage schedule" : "Updated site settings",
        description: `Updated keys: ${Object.keys(updates).slice(0, 6).join(", ")}.`,
        target: Object.keys(updates).includes("site_curation") ? `/admin/featured` : `/admin/settings`,
      });
      return res.json({ message: "Settings saved." });
    }

    return res.status(404).json({ error: "Unknown resource." });
  } catch (error) {
    return res.status(500).json({ error: error.message });
  }
});

app.delete("/api/admin/:resource", async (req, res) => {
  const sessionUser = await getSessionUser(req, res);
  if (!sessionUser) return res.status(401).json({ error: "Authentication required." });
  const isAdmin = sessionUser.role === "admin";
  const { resource } = req.params;
  if (!isAdmin && !["posts", "media"].includes(resource)) {
    return res.status(403).json({ error: "Admin access required." });
  }
  const cols = await getCollections();
  const numeric = Number(req.query.id ?? "");
  if (!Number.isFinite(numeric)) return res.status(400).json({ error: "A valid id is required." });

  try {
    if (resource === "posts") {
      const current = await cols.posts.findOne({ id: numeric }, { projection: { authorId: 1, title: 1 } });
      if (!current) return res.status(404).json({ error: "Post not found." });
      if (!isAdmin && current.authorId !== sessionUser.id) {
        return res.status(403).json({ error: "You can only delete your own posts." });
      }
      await cols.postTags.deleteMany({ postId: numeric });
      await cols.comments.deleteMany({ postId: numeric });
      await cols.posts.deleteOne({ id: numeric });
      void recordActivity({
        req,
        user: sessionUser,
        category: "posts",
        action: "Deleted post",
        description: `Deleted "${current.title ?? `#${numeric}`}".`,
      });
      return res.json({ message: "Post deleted." });
    }
    if (resource === "users") {
      const targetUser = await cols.users.findOne({ id: numeric }, { projection: { name: 1, email: 1 } });
      await cols.users.deleteOne({ id: numeric });
      void recordActivity({
        req,
        user: sessionUser,
        category: "users",
        action: "Deleted account",
        description: `Deleted account ${targetUser?.name ? `"${targetUser.name}" (${targetUser.email})` : `#${numeric}`}.`,
      });
      return res.json({ message: "Writer deleted." });
    }
    if (resource === "categories") {
      await cols.categories.deleteOne({ id: numeric });
      return res.json({ message: "Category deleted." });
    }
    if (resource === "tags") {
      await cols.postTags.deleteMany({ tagId: numeric });
      await cols.tags.deleteOne({ id: numeric });
      return res.json({ message: "Tag deleted." });
    }
    if (resource === "media") {
      const current = await cols.media.findOne({ id: numeric }, { projection: { ownerId: 1 } });
      if (!current) return res.status(404).json({ error: "Media not found." });
      if (!isAdmin && current.ownerId !== sessionUser.id) {
        return res.status(403).json({ error: "You can only delete your own uploads." });
      }
      await cols.media.deleteOne({ id: numeric });
      if (String(current.url || "").startsWith("/uploads/")) {
        await cols.mediaBlobs.deleteOne({ fileName: path.basename(current.url) });
      }
      void recordActivity({
        req,
        user: sessionUser,
        category: "media",
        action: "Deleted image",
        description: `Deleted media #${numeric}.`,
      });
      return res.json({ message: "Media deleted." });
    }
    if (resource === "messages") {
      await cols.messages.deleteOne({ id: numeric });
      return res.json({ message: "Message deleted." });
    }
    if (resource === "subscribers") {
      const target = await cols.subscribers.findOne({ id: numeric }, { projection: { email: 1 } });
      await cols.subscribers.deleteOne({ id: numeric });
      void recordActivity({
        req,
        user: sessionUser,
        category: "public",
        action: "Deleted subscriber",
        description: `Removed subscriber ${target?.email ?? `#${numeric}`}.`,
        target: "/admin/subscribers",
      });
      return res.json({ message: "Subscriber deleted." });
    }
    return res.status(404).json({ error: "Unknown resource." });
  } catch (error) {
    return res.status(500).json({ error: error.message });
  }
});

app.get("/ads.txt", async (_req, res) => {
  const { settings } = await getCollections();
  const row = await settings.findOne({ key: "ads_txt" });
  res.type("text/plain").send(row?.value ?? "google.com, pub-0000000000000000, DIRECT, f08c47fec0942fa0");
});

app.get("/robots.txt", (req, res) => {
  const baseUrl = getAppBaseUrl(req);
  res
    .type("text/plain")
    .send(`User-agent: *\nAllow: /\nDisallow: /admin/\nDisallow: /writer/\nSitemap: ${baseUrl}/sitemap.xml\n`);
});

app.get("/sitemap.xml", async (req, res) => {
  const catalog = await loadCatalog();
  const configuredSite =
    (process.env.SITE_URL || "").trim().replace(/\/+$/, "") ||
    ALLOWED_ORIGINS.find((o) => o.startsWith("https://") && !o.includes("*")) ||
    "";
  const forwardedHost = String(req.get("x-forwarded-host") || "").split(",")[0].trim();
  const origin =
    configuredSite ||
    (forwardedHost && !forwardedHost.includes("onrender.com")
      ? `${req.protocol}://${forwardedHost}`
      : `${req.protocol}://${req.get("host")}`);
  const urls = [
    `${origin}/`,
    `${origin}/about`,
    `${origin}/contact`,
    `${origin}/privacy-policy`,
    `${origin}/terms`,
    `${origin}/disclaimer`,
    ...catalog.categories.map((c) => `${origin}/category/${c.slug}`),
    ...catalog.posts.filter((p) => p.status === "published").map((p) => `${origin}/blog/${p.slug}`),
  ];
  const xml = `<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n${urls
    .map((u) => `  <url><loc>${u}</loc></url>`)
    .join("\n")}\n</urlset>`;
  res.type("application/xml").send(xml);
});

const distDir = path.join(ROOT_DIR, "frontend", "dist");
if (existsSync(path.join(distDir, "index.html"))) {
  app.use(express.static(distDir));
  app.get(/^(?!\/api).*/, (_req, res) => {
    res.sendFile(path.join(distDir, "index.html"));
  });
} else {
  app.get("/", (_req, res) => {
    res.json({
      status: "ok",
      service: "meridian-press-api",
      health: "/api/health",
    });
  });
}

app.listen(PORT, () => {
  console.log(`Meridian Press API server running on http://localhost:${PORT}`);
  // Check weekly Sunday note scheduler once after startup, then hourly
  setTimeout(() => void runWeeklySundayNoteCheck(), 60_000).unref?.();
  setInterval(() => void runWeeklySundayNoteCheck(), 60 * 60 * 1000).unref?.();
});
