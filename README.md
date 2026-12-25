# Meridian Press Backend

Express + MongoDB Atlas API server deployed on Render.

## Structure
- `src/server.mjs` — API entrypoint (auth, OTP-before-signup, SVG CAPTCHA, posts, media blobs, curation, notifications, activity logs, newsletter/Sunday note, SEO endpoints).
- `src/utils/text.mjs` — Pure text/HTML escaping, slugify, and SMTP dot-stuffing helpers.
- `uploads/` — Local disk cache for WebP uploads (MongoDB `media_blobs` is the persistent source of truth).
- `.env.example` — Required and optional environment variables.

## Scripts
- `npm start` — Run production server (`node src/server.mjs`)
- `npm run dev` — Run with watch mode (`node --watch src/server.mjs`)
