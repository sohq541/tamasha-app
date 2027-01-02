const express = require('express');
const multer = require('multer');
const path = require('path');
const fs = require('fs');
const os = require('os');
const { Readable } = require('stream');
const zlib = require('zlib');
const { S3Client, ListObjectsV2Command, GetObjectCommand, HeadObjectCommand, CreateMultipartUploadCommand, UploadPartCommand, ListPartsCommand, CompleteMultipartUploadCommand, AbortMultipartUploadCommand, PutObjectCommand, DeleteObjectCommand, CopyObjectCommand } = require('@aws-sdk/client-s3');
const { getSignedUrl } = require('@aws-sdk/s3-request-presigner');

// ---- Storage: Cloudflare R2 only. A key is the object name in the bucket, e.g. "videos/abc.mp4" or "films.json" ----
const R2_KEY_RE = /^(videos|posters|photos)\/[A-Za-z0-9._-]+$/;
const isR2Key = k => typeof k === 'string' && k.length > 0;
const r2Strip = k => k;
const r2On = () => !!(process.env.R2_ACCESS_KEY_ID && process.env.R2_SECRET_ACCESS_KEY && process.env.R2_BUCKET_NAME && (process.env.R2_ACCOUNT_ID || process.env.R2_ENDPOINT) && process.env.R2_PUBLIC_URL);
const r2PublicUrl = k => `${(process.env.R2_PUBLIC_URL || '').replace(/\/$/, '')}/${k}`;
const r2Bucket = () => process.env.R2_BUCKET_NAME;
async function r2Put(k, buf, ct) { await getR2().send(new PutObjectCommand({ Bucket: r2Bucket(), Key: k, Body: buf, ContentType: ct || 'application/octet-stream' })); }
async function r2ListParts(key, uploadId) {
  const parts = []; let marker;
  for (let i = 0; i < 20; i++) {
    const out = await getR2().send(new ListPartsCommand({ Bucket: r2Bucket(), Key: r2Strip(key), UploadId: uploadId, PartNumberMarker: marker }));
    (out.Parts || []).forEach(p => parts.push({ PartNumber: p.PartNumber, ETag: p.ETag }));
    if (!out.IsTruncated) break;
    marker = out.NextPartNumberMarker;
  }
  return parts.sort((a, b) => a.PartNumber - b.PartNumber);
}
const crypto = require('crypto');
const ffmpeg = require('fluent-ffmpeg');
const { execFile } = require('child_process');
ffmpeg.setFfmpegPath(require('ffmpeg-static'));
const bcrypt = require('bcryptjs');
const jwt = require('jsonwebtoken');
const cookieParser = require('cookie-parser');
const nodemailer = require('nodemailer');
const webpush = require('web-push');

const app = express();
app.set('trust proxy', 1);
app.disable('x-powered-by');

// ===================== SECURITY HEADERS (HSTS, CSP, X-Frame-Options, nosniff) =====================
app.use((req, res, next) => {
  res.setHeader('X-Frame-Options', 'SAMEORIGIN');
  res.setHeader('X-Content-Type-Options', 'nosniff');
  res.setHeader('Referrer-Policy', 'strict-origin-when-cross-origin');
  res.setHeader('Permissions-Policy', 'geolocation=(), payment=(), usb=()');
  res.setHeader('X-XSS-Protection', '1; mode=block');
  if (req.secure || req.headers['x-forwarded-proto'] === 'https') {
    res.setHeader('Strict-Transport-Security', 'max-age=31536000; includeSubDomains; preload');
  }
  res.setHeader(
    'Content-Security-Policy',
    "default-src 'self' https: data: blob:; " +
    "script-src 'self' 'unsafe-inline' 'unsafe-eval' https:; " +
    "style-src 'self' 'unsafe-inline' https:; " +
    "img-src 'self' https: data: blob:; " +
    "media-src 'self' https: data: blob:; " +
    "font-src 'self' https: data:; " +
    "connect-src 'self' https: wss:; " +
    "object-src 'none'; " +
    "base-uri 'self'; " +
    "frame-ancestors 'self';"
  );
  next();
});

// ===================== #10 IP BAN / SPAM BLOCKER & #9 ADMIN AUDIT LOG =====================
let bannedIpsCache = { at: 0, list: [], set: new Set() };
async function readBannedIps(force) {
  if (!force && bannedIpsCache.at && Date.now() - bannedIpsCache.at < 60 * 1000) return bannedIpsCache.list;
  const list = (await storeTryReadJSON('banned-ips.json').catch(() => [])) || [];
  const clean = Array.isArray(list) ? list : [];
  bannedIpsCache = { at: Date.now(), list: clean, set: new Set(clean.map(x => String(x && x.ip || '').trim()).filter(Boolean)) };
  return clean;
}
async function writeBannedIps(list) {
  const clean = Array.isArray(list) ? list.slice(-500) : [];
  await storeWriteJSON('banned-ips.json', clean);
  bannedIpsCache = { at: Date.now(), list: clean, set: new Set(clean.map(x => String(x && x.ip || '').trim()).filter(Boolean)) };
}
async function readAuditLog() {
  const list = (await storeTryReadJSON('audit-log.json').catch(() => [])) || [];
  return Array.isArray(list) ? list : [];
}
async function appendAuditLog(action, target, details, req) {
  try {
    const list = await readAuditLog();
    list.unshift({
      id: Date.now().toString(36) + Math.random().toString(36).slice(2, 6),
      action: String(action || 'admin_action').slice(0, 80),
      target: String(target || '').slice(0, 120),
      details: String(details || '').slice(0, 220),
      ip: req ? getClientIp(req) : '',
      createdAt: new Date().toISOString()
    });
    await storeWriteJSON('audit-log.json', list.slice(0, 500));
  } catch (e) {}
}

// Block banned IPs on public /api/* (never blocks /api/admin/* so admin cannot lock themselves out)
app.use('/api/', async (req, res, next) => {
  try {
    if (req.path && req.path.startsWith('/admin')) return next();
    await readBannedIps(false);
    const ip = getClientIp(req);
    if (ip && bannedIpsCache.set.has(ip)) {
      return res.status(403).json({ error: 'Access restricted: your IP address has been blocked by moderation.' });
    }
  } catch (e) {}
  next();
});

// Auto-log every authenticated Admin POST/PUT/DELETE mutation into Audit Log (#9)
app.use('/api/admin/', (req, res, next) => {
  if (req.method !== 'GET' && req.method !== 'HEAD' && req.path !== '/login') {
    res.on('finish', () => {
      if (res.statusCode >= 200 && res.statusCode < 300) {
        const bodySummary = req.body && typeof req.body === 'object'
          ? Object.keys(req.body).filter(k => !/pass|token|secret/i.test(k)).slice(0, 5).map(k => `${k}=${String(req.body[k]).slice(0, 40)}`).join(', ')
          : '';
        appendAuditLog(`${req.method} /api/admin${req.path}`, req.params && req.params.id ? req.params.id : req.path, bodySummary, req);
      }
    });
  }
  next();
});

// ===================== TIERED API RATE LIMITER =====================
const apiRateBuckets = new Map();
function checkRateLimit(bucketKey, limit, windowMs) {
  const now = Date.now();
  let entry = apiRateBuckets.get(bucketKey);
  if (!entry || now >= entry.resetAt) {
    entry = { count: 1, resetAt: now + windowMs };
    apiRateBuckets.set(bucketKey, entry);
    return { ok: true, remaining: limit - 1, resetSec: Math.ceil(windowMs / 1000) };
  }
  entry.count++;
  const remaining = Math.max(0, limit - entry.count);
  const resetSec = Math.max(1, Math.ceil((entry.resetAt - now) / 1000));
  return { ok: entry.count <= limit, remaining, resetSec };
}
setInterval(() => {
  const now = Date.now();
  for (const [k, v] of apiRateBuckets.entries()) {
    if (now >= v.resetAt) apiRateBuckets.delete(k);
  }
}, 5 * 60 * 1000).unref();

app.use('/api/', (req, res, next) => {
  const ip = (req.ip || req.socket.remoteAddress || 'unknown').replace(/^::ffff:/, '');
  const p = req.path || '';
  const isAuthRoute = /^\/(login|signup|forgot-password|admin\/login|auth\/send-otp|auth\/verify-otp|auth\/reset-password)/.test(p);
  const isChunkOrPing = p.startsWith('/upload/mp/') || p === '/me/heartbeat' || /\/typing$/.test(p) || (p.startsWith('/admin/') && !isAuthRoute);
  const isWrite = req.method !== 'GET' && req.method !== 'HEAD' && req.method !== 'OPTIONS';

  let limit = 200;
  let windowMs = 60 * 1000;
  let tier = 'read';

  if (isAuthRoute && isWrite) {
    limit = 20;
    windowMs = 15 * 60 * 1000;
    tier = 'auth';
  } else if (isWrite && !isChunkOrPing) {
    limit = 60;
    windowMs = 60 * 1000;
    tier = 'write';
  } else if (isChunkOrPing) {
    limit = 300;
    windowMs = 60 * 1000;
    tier = 'chunk';
  }

  const r = checkRateLimit(`${tier}:${ip}`, limit, windowMs);
  res.setHeader('X-RateLimit-Limit', String(limit));
  res.setHeader('X-RateLimit-Remaining', String(r.remaining));
  if (!r.ok) {
    res.setHeader('Retry-After', String(r.resetSec));
    return res.status(429).json({ error: 'Too many requests. Please slow down and try again in a moment.' });
  }
  next();
});
const PORT = process.env.PORT || 3000;

const ADMIN_USER = process.env.ADMIN_USER || 'admin';
const ADMIN_PASS = process.env.ADMIN_PASS || 'changeme123';



const GMAIL_USER = process.env.GMAIL_USER;
const GMAIL_APP_PASSWORD = process.env.GMAIL_APP_PASSWORD;

const VAPID_PUBLIC_KEY = process.env.VAPID_PUBLIC_KEY || 'BOHLvhXAVxUKM5vGFbzlZ12dgf_yXLpGOrRlcLgEZ5tQrQwqCaFAEovjZXH5B1HDZ-B_Os5s90j_vuF_dWglHug';
const VAPID_PRIVATE_KEY = process.env.VAPID_PRIVATE_KEY || '8FwcswgdL8jv1VNwCWZgfIsZcYJgiucD7-RjlBPYTMc';
webpush.setVapidDetails('mailto:sohailp541@gmail.com', VAPID_PUBLIC_KEY, VAPID_PRIVATE_KEY);

const JWT_SECRET = process.env.JWT_SECRET || 'change-this-secret';

const GOOGLE_CLIENT_ID = process.env.GOOGLE_CLIENT_ID;
const GOOGLE_CLIENT_SECRET = process.env.GOOGLE_CLIENT_SECRET;

app.use(cookieParser());

// Logins made before device tracking get a device session on their next visit (once per device)
const legacyMigrating = new Set();
app.use(async (req, res, next) => {
  const tok = req.cookies && req.cookies.token;
  if (!tok || legacyMigrating.has(tok)) return next();
  let p = null;
  try { p = jwt.verify(tok, JWT_SECRET); } catch (e) { return next(); }
  if (!p || !p.id || p.sid) return next();
  legacyMigrating.add(tok);
  try {
    const users = await readUsers();
    const u = users.find(x => x.id === p.id);
    if (u && !u.suspended) {
      const sid = await startSession(req, u);
      res.cookie('token', signToken(u, sid), { httpOnly: true, maxAge: 30 * 24 * 60 * 60 * 1000, sameSite: 'lax' });
    }
  } catch (e) { /* keep the old login; try again next time */ }
  finally { legacyMigrating.delete(tok); }
  next();
});

// Logged-out visitors see nothing from the site: no films, photos, videos, profiles or hashtags.
app.use((req, res, next) => {
  if (req.method !== 'GET' && !req.path.startsWith('/api/hashtags')) return next();
  const isProtected = (req.path.startsWith('/media/') && !req.path.startsWith('/media/poster/') && req.path !== '/media/founder-avatar')
    || /^\/api\/films(\/|$)/.test(req.path)
    || req.path.startsWith('/api/hashtags')
    || req.path === '/api/users/search'
    || /^\/api\/users\/[^/]+\/public$/.test(req.path);
  if (!isProtected) return next();
  if (getUserFromReq(req) || isAdminBasicAuth(req)) return next();
  if (req.path === '/api/films') return res.json([]);
  return res.status(401).json({ error: 'Login required' });
});
app.use(express.json());
// Render's free plan includes only 5 GB of outbound traffic a month, so JSON responses are gzip-compressed.
app.use((req, res, next) => {
  const orig = res.json.bind(res);
  res.json = (obj) => {
    if (!/\bgzip\b/.test(req.headers['accept-encoding'] || '') || res.headersSent) return orig(obj);
    const body = JSON.stringify(obj);
    if (body === undefined || body.length < 1024) return orig(obj);
    zlib.gzip(body, (err, buf) => {
      if (err) return orig(obj);
      res.set({ 'Content-Type': 'application/json; charset=utf-8', 'Content-Encoding': 'gzip', 'Vary': 'Accept-Encoding', 'Content-Length': buf.length });
      res.end(buf);
    });
    return res;
  };
  next();
});

// Suspended accounts: their login is blocked, and any session they already had (30-day token) stops working too.
const suspendedIds = new Set();
const pendingDeletionIds = new Set();
async function refreshSuspendedIds() {
  try {
    const users = await readUsers();
    suspendedIds.clear();
    pendingDeletionIds.clear();
    users.forEach(u => {
      if (u && u.suspended) suspendedIds.add(u.id);
      if (u && u.deletionExecuteAt) pendingDeletionIds.add(u.id);
    });
    sessionIndex.clear();
    users.forEach(u => (u && u.sessions || []).forEach(x => sessionIndex.set(x.sid, u.id)));
    sessionsReady = true;
  } catch (e) { /* storage hiccup: keep the previous list */ }
}

function getUserFromReq(req) {
  const token = req.cookies.token;
  if (!token) return null;
  try {
    const payload = jwt.verify(token, JWT_SECRET);
    if (payload && suspendedIds.has(payload.id)) return null;
    if (payload && payload.sid && sessionsReady && !sessionIndex.has(payload.sid)) return null;
    return payload;
  } catch (e) { return null; }
}

const ADMIN_COOKIE = 'admin_token';
function safeEq(a, b) {
  const ha = crypto.createHash('sha256').update(String(a)).digest();
  const hb = crypto.createHash('sha256').update(String(b)).digest();
  return crypto.timingSafeEqual(ha, hb);
}
function isAdminBasicAuth(req) {
  const header = req.headers.authorization;
  if (header && header.startsWith('Basic ')) {
    const decoded = Buffer.from(header.split(' ')[1], 'base64').toString();
    const idx = decoded.indexOf(':');
    const user = decoded.slice(0, idx), pass = decoded.slice(idx + 1);
    if (idx > -1 && safeEq(user, ADMIN_USER) && safeEq(pass, ADMIN_PASS)) return true;
  }
  const tok = req.cookies && req.cookies[ADMIN_COOKIE];      // login form on the dashboard sets this cookie
  if (tok) { try { const p = jwt.verify(tok, JWT_SECRET); return !!(p && p.role === 'admin'); } catch (e) {} }
  return false;
}

function signToken(user, sid) {
  return jwt.sign({ id: user.id, email: user.email, username: user.username, sid }, JWT_SECRET, { expiresIn: '30d' });
}

// ---------------- Devices (login sessions) ----------------
// Every login makes a session (one per device) stored on the user. A session can be removed to log that device out.
const sessionIndex = new Map();   // session id -> user id, kept in step with users.json
let sessionsReady = false;
function deviceName(ua) {
  ua = String(ua || '');
  let os = 'Device';
  if (/iPad/i.test(ua)) os = 'iPad';
  else if (/iPhone/i.test(ua)) os = 'iPhone';
  else if (/Android/i.test(ua)) os = 'Android';
  else if (/Windows/i.test(ua)) os = 'Windows';
  else if (/Macintosh|Mac OS/i.test(ua)) os = 'Mac';
  else if (/Linux/i.test(ua)) os = 'Linux';
  let br = 'Browser';
  if (/Edg\//.test(ua)) br = 'Edge';
  else if (/OPR\//.test(ua)) br = 'Opera';
  else if (/SamsungBrowser/i.test(ua)) br = 'Samsung Internet';
  else if (/Chrome\//.test(ua)) br = 'Chrome';
  else if (/Firefox\//.test(ua)) br = 'Firefox';
  else if (/Safari\//.test(ua)) br = 'Safari';
  return `${os} · ${br}`;
}
function getClientIp(req) {
  const xf = String((req && req.headers && req.headers['x-forwarded-for']) || '').split(',')[0].trim();
  return (xf || (req && (req.ip || (req.socket && req.socket.remoteAddress))) || 'unknown').replace(/^::ffff:/, '');
}
async function startSession(req, user) {
  const sid = crypto.randomUUID();
  const users = await readUsers();
  const u = users.find(x => x.id === user.id);
  const dev = deviceName(req.get('user-agent'));
  const ip = getClientIp(req);
  let isNewDevice = false;
  if (u) {
    const prevSessions = u.sessions || [];
    isNewDevice = prevSessions.length > 0 && !prevSessions.some(s => s && s.device === dev);
    u.lastIp = ip;
    u.sessions = [...prevSessions, { sid, device: dev, ip, createdAt: new Date().toISOString() }].slice(-20);
    await writeUsers(users);
  }
  sessionIndex.set(sid, user.id);
  if (isNewDevice && user && user.id) {
    notify(user.id, {
      type: 'security_alert',
      fromUserId: 'system',
      fromUsername: 'YouSeries Security',
      message: `🔐 New login detected on ${dev} (IP: ${ip}). If this wasn't you, change your password in Settings.`
    }).catch(() => {});
  }
  return sid;
}
// keep(sid) === true means that session stays; everything else is logged out
async function dropSessions(userId, keep) {
  const users = await readUsers();
  const u = users.find(x => x.id === userId);
  if (!u) return;
  const all = u.sessions || [];
  all.filter(x => !keep(x.sid)).forEach(x => sessionIndex.delete(x.sid));
  u.sessions = all.filter(x => keep(x.sid));
  await writeUsers(users);
}

function toBool(v) { return v === true || v === 'true'; }
function extractHashtags(text) {
  const matches = String(text || '').match(/#(\w+)/g) || [];
  const tags = matches.map(t => t.slice(1).toLowerCase());
  return [...new Set(tags)].slice(0, 30);
}
function escapeRegex(str) { return String(str).replace(/[.*+?^${}()|[\]\\]/g, '\\$&'); }
function findMentionedUsers(text, users) {
  const src = String(text || '');
  if (!src.includes('@')) return [];
  const found = [];
  const sorted = users.filter(u => u.username).slice().sort((a, b) => b.username.length - a.username.length);
  for (const u of sorted) {
    const re = new RegExp('@' + escapeRegex(u.username) + '(?![\\w])', 'i');
    if (re.test(src)) found.push({ id: u.id, username: u.username });
    if (found.length >= 10) break;
  }
  return found;
}
async function notifyMentions(text, fromUser, context) {
  const users = await readUsers();
  const mentioned = findMentionedUsers(text, users);
  for (const m of mentioned) {
    if (m.id === fromUser.id) continue;
    const target = users.find(u => u.id === m.id);
    if (target && (target.blockedUsers || []).includes(fromUser.id)) continue;
    await notify(m.id, {
      type: 'mention', fromUserId: fromUser.id, fromUsername: fromUser.username,
      filmId: context.filmId || null,
      message: `@${fromUser.username} mentioned you ${context.label || ''}`
    });
  }
  return mentioned;
}

// Collab: resolve "@username" (or plain username) to an existing user, and invite them
async function decorateNewFilm(newFilm, body, currentUser) {
  const users = await readUsers();
  newFilm.mentions = findMentionedUsers((newFilm.title || '') + ' ' + (newFilm.description || ''), users);
  if (body && body.audioSourceId) newFilm.audioSourceId = String(body.audioSourceId).trim().slice(0, 64);
  if (body && body.audioTitle) newFilm.audioTitle = String(body.audioTitle).trim().slice(0, 90);
  if (body && (body.isPrivate === true || body.isPrivate === 'true' || body.isPrivate === '1')) {
    newFilm.isPrivate = true;
  }
  const raw = String((body && body.collabUsername) || '').trim().replace(/^@/, '');
  if (raw && currentUser) {
    const target = users.find(u => (u.username || '').toLowerCase() === raw.toLowerCase());
    if (target && target.id !== currentUser.id && !(target.blockedUsers || []).includes(currentUser.id)) {
      newFilm.collaboratorId = target.id;
      newFilm.collaboratorUsername = target.username;
      newFilm.collabStatus = 'pending';
    }
  }
  const me = currentUser ? users.find(u => u.id === currentUser.id) : null;
  const isVip = !!(me && (me.verified || me.isAdmin));
  if (isVip && body && body.customLink) {
    const cl = String(body.customLink).trim();
    if (cl && /^https?:\/\//i.test(cl)) {
      newFilm.customLink = cl;
      newFilm.customLinkTitle = String(body.customLinkTitle || 'Visit Link').trim().slice(0, 40) || 'Visit Link';
    }
  }
  if (body && body.mediaFilter && typeof body.mediaFilter === 'string' && body.mediaFilter !== 'none') {
    newFilm.mediaFilter = String(body.mediaFilter).slice(0, 30);
  }
  if (body && body.overlayText) {
    let ov = body.overlayText;
    if (typeof ov === 'string') {
      try { ov = JSON.parse(ov); } catch (e) { ov = { text: ov }; }
    }
    if (ov && typeof ov === 'object' && ov.text && String(ov.text).trim()) {
      newFilm.overlayText = {
        text: String(ov.text).trim().slice(0, 140),
        style: String(ov.style || 'classic').slice(0, 20),
        color: String(ov.color || '#ffffff').slice(0, 24),
        pos: ['top', 'center', 'bottom'].includes(ov.pos) ? ov.pos : 'bottom'
      };
    }
  }
}
function getFilmHashtags(f) {
  const base = (f.hashtags && f.hashtags.length) ? f.hashtags : extractHashtags((f.title || '') + ' ' + (f.description || ''));
  const commentText = (f.comments || []).map(c => c.text || '').join(' ');
  if (!commentText.includes('#')) return base;
  return [...new Set([...base, ...extractHashtags(commentText)])];
}
function isFilmOwnerOrCollab(f, userId) {
  return !!(userId && (f.ownerId === userId || (f.collabStatus === 'accepted' && f.collaboratorId === userId)));
}
async function notifyCollabInvite(newFilm, currentUser) {
  if (newFilm.collabStatus !== 'pending' || !currentUser) return;
  await notify(newFilm.collaboratorId, {
    type: 'collab_invite', fromUserId: currentUser.id, fromUsername: currentUser.username,
    filmId: newFilm.id, message: `@${currentUser.username} invited you to collab on "${newFilm.title}"`
  });
  try {
    const convo = await getConversationForUsers(currentUser.id, newFilm.collaboratorId, true);
    if (convo) {
      const msgId = Date.now().toString(36) + Math.random().toString(36).slice(2, 7);
      const dmMsg = {
        id: msgId, conversationId: convo.id, senderId: currentUser.id,
        type: 'collab_invite', text: `🤝 Invited you to collaborate on "${newFilm.title || 'Post'}"`,
        mediaKey: null, mediaType: null, fileName: null, storageProvider: r2On() ? 'r2' : 'gdrive', duration: null,
        shortId: newFilm.id, shortTitle: newFilm.title || 'Post', shortOwnerUsername: currentUser.username,
        collabStatus: 'pending',
        createdAt: new Date().toISOString(), editedAt: null,
        deletedFor: [], unsent: false, readBy: [currentUser.id]
      };
      const msgs = await readChatMessages(convo.id);
      msgs.push(dmMsg);
      await writeChatMessages(convo.id, msgs);
      const convos = await readConversations();
      const cRef = convos.find(c => c.id === convo.id);
      if (cRef) {
        cRef.updatedAt = dmMsg.createdAt;
        cRef.lastMessage = { senderId: currentUser.id, preview: `🤝 Collab invite: ${newFilm.title || 'Post'}`, createdAt: dmMsg.createdAt };
        if (cRef.hiddenFor) delete cRef.hiddenFor[newFilm.collaboratorId];
        await writeConversations(convos);
      }
    }
  } catch (e) {}
}

// ---------------- File storage: Google Drive only ----------------
// Every file (videos, photos, avatars, stories, chat media) and the JSON "database" files live in one Google Drive folder.
// Each Drive file is named by its key (e.g. "videos/abc.mp4", "films.json"). See the Google Drive section below.
function storeNeedsDrive() {
  if (!r2On()) { const e = new Error('Cloudflare R2 set nahi hai (R2_ACCOUNT_ID, R2_ACCESS_KEY_ID, R2_SECRET_ACCESS_KEY, R2_BUCKET_NAME, R2_PUBLIC_URL)'); e.status = 503; throw e; }
}
async function storePutBuffer(buffer, key, contentType) { storeNeedsDrive(); await gdPutByKey(key, buffer, contentType); }
async function storeCopy(sourceKey, destKey) {
  storeNeedsDrive();
  await getR2().send(new CopyObjectCommand({ Bucket: r2Bucket(), CopySource: r2Bucket() + '/' + sourceKey, Key: destKey }));
  gdIdx.set(destKey, true);
  return destKey;
}
async function storeDelete(key) {
  if (!key) return;
  await gdDelete(key);
}
async function storeUrl(key) {
  if (!key) return null;
  storeNeedsDrive();
  return r2PublicUrl(key);
}
async function storeStream(key, req, res) {
  if (!key) return res.status(404).send('Not found');
  return res.redirect(302, r2PublicUrl(key));
}
// one place that turns a stored key into a URL for the browser; never throws
function makeDirectUrlCache() {
  const cache = {};
  return async function directUrl(key) {
    if (!key) return null;
    if (cache[key]) return cache[key];
    try { const url = await storeUrl(key); cache[key] = url; return url; } catch (e) { return null; }
  };
}

// ---- Usage tracking (shown in the admin dashboard) ----
// Usage counters shown on the dashboard: JSON reads from Drive (exact), media served through this server (exact).
const STORAGE_LIMIT_BYTES = (parseFloat(process.env.STORAGE_LIMIT_GB) || 10) * 1024 * 1024 * 1024;
const usage = { month: new Date().toISOString().slice(0, 7), jsonBytes: 0, mediaBytes: 0, proxyBytes: 0, views: 0, dirty: false };
function usageRoll() {
  const m = new Date().toISOString().slice(0, 7);
  if (usage.month !== m) { usage.month = m; usage.jsonBytes = 0; usage.mediaBytes = 0; usage.proxyBytes = 0; usage.views = 0; usage.dirty = true; }
}
function usageAdd(field, n) { usageRoll(); usage[field] += n || 0; usage.dirty = true; }

// The JSON "database" files are cached in memory (this server is the only writer), so Drive is read once per
// JSON_CACHE_SECONDS instead of on every request. Writes update the cache straight away.
const JSON_CACHE_MS = (parseInt(process.env.JSON_CACHE_SECONDS, 10) || 3600) * 1000;
const jsonCache = new Map();
async function storeReadJSON(key) {
  const hit = jsonCache.get(key);
  if (hit && Date.now() - hit.at < JSON_CACHE_MS) return JSON.parse(hit.raw);
  const pend = gdPending.get(key);                               // a write that has not reached R2 yet is the newest truth
  if (pend) return JSON.parse(pend.raw);
  const buf = await gdGetByKey(key);
  usageAdd('jsonBytes', buf.length);
  const raw = buf.toString('utf-8');
  jsonCache.set(key, { at: Date.now(), raw });
  return JSON.parse(raw);
}

// A missing file means "not created yet" (null). Any other failure (Drive login, network) is thrown,
// so the app never treats a failed read as empty data and never overwrites real data with it.
async function storeTryReadJSON(key) {
  try { return await storeReadJSON(key); }
  catch (e) { if (e && e.name === 'NoSuchKey') return null; throw e; }
}

async function storeWriteJSON(key, data) {
  const raw = JSON.stringify(data, null, 2);
  jsonCache.set(key, { at: Date.now(), raw });
  gdQueueJSON(key, raw);                                          // write-behind: memory now, Drive within a few seconds
}







// ---------------- Notifications ----------------
const NOTIF_CATS = {
  like: ['comment_like', 'story_like'], comment: ['film_comment', 'story_comment'], follow: ['follow'], mention: ['mention'],
  message: ['message'], collab: ['collab_invite', 'collab_accepted'], story: ['story_view', 'story_reaction', 'story_comment']
};
async function notify(toUserId, { type, fromUserId, fromUsername, filmId, storyId, conversationId, message }) {
  if (!toUserId || toUserId === fromUserId) return;
  try {
    // respect the user's notification settings (system messages always come through)
    const cat = Object.keys(NOTIF_CATS).find(c => NOTIF_CATS[c].includes(type));
    if (cat && fromUserId !== 'system') {
      const owner = (await readUsers()).find(u => u.id === toUserId);
      if (owner && owner.notifPrefs && owner.notifPrefs[cat] === false) return;
    }
    const notifications = await storeTryReadJSON('notifications.json') || [];
    notifications.push({
      id: Date.now().toString(36) + Math.random().toString(36).slice(2, 6),
      userId: toUserId, type, fromUserId, fromUsername,
      filmId: filmId || null, storyId: storyId || null, conversationId: conversationId || null,
      message, read: false, createdAt: new Date().toISOString()
    });
    await storeWriteJSON('notifications.json', notifications.slice(-500));
  } catch (e) { console.error('notify failed:', e.message); }
  sendPushToUser(toUserId, { type, title: 'YouSeries', body: message, filmId, storyId, conversationId, fromUserId, fromUsername }).catch(() => {});
}

async function sendOneSignalPush({ externalUserIds, all, title, body, url, data }) {
  const appId = String(process.env.ONESIGNAL_APP_ID || '').trim();
  const apiKey = String(process.env.ONESIGNAL_REST_API_KEY || '').trim();
  if (!appId || !apiKey || !body) return;
  try {
    const extraData = Object.assign({}, data || {});
    if (url) extraData.targetUrl = url;
    const payload = {
      app_id: appId,
      target_channel: 'push',
      headings: { en: String(title || 'YouSeries (TAMASHA)').slice(0, 80) },
      contents: { en: String(body).slice(0, 220) },
      data: extraData
    };
    if (all) {
      payload.included_segments = ['Total Subscriptions'];
    } else if (Array.isArray(externalUserIds) && externalUserIds.length) {
      payload.include_aliases = { external_id: externalUserIds.map(String) };
    } else {
      return;
    }
    const authHeader = apiKey.startsWith('Basic ') || apiKey.startsWith('Key ')
      ? apiKey
      : (apiKey.startsWith('os_v2_') ? ('Key ' + apiKey) : ('Basic ' + apiKey));
    const resp = await fetch('https://api.onesignal.com/notifications', {
      method: 'POST',
      headers: {
        'Content-Type': 'application/json; charset=utf-8',
        'Authorization': authHeader
      },
      body: JSON.stringify(payload)
    });
    if (!resp.ok) {
      const txt = await resp.text().catch(() => '');
      console.error('OneSignal push error:', resp.status, txt.slice(0, 180));
    }
  } catch (err) {
    console.error('OneSignal push failed:', err.message);
  }
}

async function sendPushToUser(userId, payload) {
  // 1. Native Android App Push via OneSignal (always send exact deep-link targetUrl + relative path)
  const appBase = String(process.env.APP_BASE_URL || 'https://www.tamasha.qd.je').replace(/\/+$/, '');
  const p = payload || {};
  let tapPath = '/?notifs=1';
  if (p.conversationId || p.type === 'message' || p.type === 'message_reaction') {
    const qs = [];
    if (p.conversationId) qs.push('convo=' + encodeURIComponent(p.conversationId));
    if (p.fromUserId && p.fromUserId !== 'system') qs.push('chat=' + encodeURIComponent(p.fromUserId));
    if (p.fromUsername) qs.push('fromName=' + encodeURIComponent(p.fromUsername));
    tapPath = `/?${qs.length ? qs.join('&') : 'notifs=1'}`;
  } else if (p.filmId) {
    tapPath = `/?film=${encodeURIComponent(p.filmId)}`;
  } else if (p.storyId) {
    tapPath = `/?story=${encodeURIComponent(p.storyId)}`;
  } else if (p.type === 'follow_request') {
    tapPath = '/?notifs=1';
  } else if (p.type === 'follow' && p.fromUserId && p.fromUserId !== 'system') {
    tapPath = `/?profile=${encodeURIComponent(p.fromUserId)}${p.fromUsername ? '&fromName=' + encodeURIComponent(p.fromUsername) : ''}`;
  }
  const tapUrl = `${appBase}${tapPath}`;
  sendOneSignalPush({
    externalUserIds: [String(userId)],
    title: (payload && payload.title) || 'YouSeries (TAMASHA)',
    body: (payload && payload.body) || 'You have a new notification',
    url: tapUrl,
    data: {
      targetUrl: tapUrl,
      url: tapUrl,
      path: tapPath,
      type: p.type || null,
      filmId: p.filmId || null,
      storyId: p.storyId || null,
      conversationId: p.conversationId || null,
      fromUserId: p.fromUserId || null,
      fromUsername: p.fromUsername || null
    }
  }).catch(() => {});

  // 2. Browser Web Push (VAPID)
  const subs = await storeTryReadJSON('push-subscriptions.json') || [];
  const mine = subs.filter(s => s.userId === userId);
  if (!mine.length) return;
  let changed = false;
  for (const s of mine) {
    try {
      await webpush.sendNotification(s.subscription, JSON.stringify(payload));
    } catch (err) {
      if (err.statusCode === 404 || err.statusCode === 410) {
        const idx = subs.indexOf(s);
        if (idx !== -1) { subs.splice(idx, 1); changed = true; }
      }
    }
  }
  if (changed) await storeWriteJSON('push-subscriptions.json', subs);
}

function generateThumbnail(videoBuffer, ext) {
  return new Promise((resolve, reject) => {
    const tmpDir = os.tmpdir();
    const uniq = Date.now() + '-' + Math.random().toString(36).slice(2);
    const inputPath = path.join(tmpDir, `in-${uniq}${ext || '.mp4'}`);
    const outputName = `thumb-${uniq}.jpg`;
    const outputPath = path.join(tmpDir, outputName);
    fs.writeFileSync(inputPath, videoBuffer);
    ffmpeg(inputPath)
      .on('end', () => {
        try {
          const buf = fs.readFileSync(outputPath);
          fs.unlinkSync(inputPath);
          fs.unlinkSync(outputPath);
          resolve(buf);
        } catch (err) { reject(err); }
      })
      .on('error', (err) => {
        try { fs.unlinkSync(inputPath); } catch (e) {}
        reject(err);
      })
      .screenshots({ count: 1, timemarks: ['2'], filename: outputName, folder: tmpDir, size: '640x?' });
  });
}

// ---------------- Films "database" ----------------
let filmsCache = { data: null, expiresAt: 0 };
const FILMS_CACHE_MS = 15000;

async function readFilms() {
  if (filmsCache.data && Date.now() < filmsCache.expiresAt) return filmsCache.data;
  const films = await storeTryReadJSON('films.json') || [];
  filmsCache = { data: films, expiresAt: Date.now() + FILMS_CACHE_MS };
  return films;
}

let feedVer = 0;
const feedCache = new Map();
const FEED_CACHE_MS = 30000;
async function writeFilms(films) {
  feedVer++;
  await storeWriteJSON('films.json', films);
  filmsCache = { data: films, expiresAt: Date.now() + FILMS_CACHE_MS };
}

// ---------------- Users "database" ----------------
async function readUsers() {
  return await storeTryReadJSON('users.json') || [];
}
async function writeUsers(users) {
  feedVer++;
  await storeWriteJSON('users.json', users);
}

// ---------------- Express setup ----------------
const uploadTmpDir = path.join(os.tmpdir(), 'uploads');
if (!fs.existsSync(uploadTmpDir)) fs.mkdirSync(uploadTmpDir, { recursive: true });

const upload = multer({
  storage: multer.diskStorage({
    destination: uploadTmpDir,
    filename: (req, file, cb) => cb(null, Date.now() + '-' + Math.random().toString(36).slice(2) + path.extname(file.originalname))
  }),
  limits: { fileSize: 500 * 1024 * 1024 }
});

function readFileAsBuffer(filePath) {
  const buf = fs.readFileSync(filePath);
  fs.unlink(filePath, () => {});
  return buf;
}

// ---- Clean URLs (serve public/*.html without .html extension + 301 redirect legacy *.html URLs) ----
const CLEAN_HTML_ROUTES = {
  '/login': 'login.html',
  '/signup': 'signup.html',
  '/forgot-password': 'forgot-password.html',
  '/privacy-policy': 'privacy-policy.html',
  '/terms-of-service': 'terms-of-service.html',
  '/copyright': 'copyright.html',
  '/dashboard': 'dashboard.html'
};

app.get(['/admin', '/admin.html', '/dashboard.html'], (req, res) => {
  const qs = req.url.includes('?') ? req.url.slice(req.url.indexOf('?')) : '';
  return res.redirect(301, '/dashboard' + qs);
});

app.get('/index.html', (req, res) => {
  const qs = req.url.includes('?') ? req.url.slice(req.url.indexOf('?')) : '';
  return res.redirect(301, '/' + qs);
});

Object.keys(CLEAN_HTML_ROUTES).forEach(cleanPath => {
  const fileName = CLEAN_HTML_ROUTES[cleanPath];
  if (cleanPath !== '/dashboard') {
    app.get('/' + fileName, (req, res) => {
      const qs = req.url.includes('?') ? req.url.slice(req.url.indexOf('?')) : '';
      return res.redirect(301, cleanPath + qs);
    });
  }
  app.get(cleanPath, (req, res) => {
    res.set('Cache-Control', 'no-cache');
    return res.sendFile(path.join(__dirname, 'public', fileName));
  });
});

app.get('/moderation.html', (req, res) => res.redirect(301, '/moderation'));
app.get('/moderation', (req, res) => {
  if (!isAdminBasicAuth(req)) {
    res.set('WWW-Authenticate', 'Basic realm="Moderation"');
    return res.status(401).send('Admin login required');
  }
  res.sendFile(path.join(__dirname, 'public', 'moderation.html'));
});

function escMetaAttr(s) {
  return String(s || '').replace(/&/g, '&amp;').replace(/"/g, '&quot;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
}

app.get('/media/founder-avatar', async (req, res) => {
  try {
    const users = await readUsers();
    const fu = users.find(u => (u.email || '').toLowerCase() === 'sohailp541@gmail.com')
      || users.find(u => (u.username || '').toLowerCase() === 'sohail_parvezofficial' || (u.username || '').toLowerCase().includes('sohail'));
    if (fu && fu.profileImage) {
      const url = await storeUrl(fu.profileImage);
      if (url) return res.redirect(302, url);
      return storeStream(fu.profileImage, req, res);
    }
    return res.sendFile(path.join(__dirname, 'public', 'icon-192.png'));
  } catch (e) {
    return res.sendFile(path.join(__dirname, 'public', 'icon-192.png'));
  }
});

app.get(['/founder', '/founder.html', '/about'], async (req, res) => {
  try {
    const proto = req.headers['x-forwarded-proto'] || req.protocol || 'https';
    const host = req.get('host') || 'www.tamasha.qd.je';
    const baseUrl = `${proto}://${host}`;
    let founderImg = `${baseUrl}/media/founder-avatar`;

    const schemaJson = JSON.stringify({
      "@context": "https://schema.org",
      "@type": "ProfilePage",
      "@id": `${baseUrl}/founder#profilepage`,
      "url": `${baseUrl}/founder`,
      "name": "Sohail Parvez – Founder & CEO of YouSeries (TAMASHA)",
      "description": "Official biography, qualification, photos, and verified social media handles of Sohail Parvez, Founder & CEO of YouSeries (TAMASHA).",
      "dateCreated": "2025-01-01T00:00:00+05:30",
      "dateModified": new Date().toISOString(),
      "mainEntity": {
        "@type": "Person",
        "@id": `${baseUrl}/#founder`,
        "name": "Sohail Parvez",
        "alternateName": ["sohail_parvezofficial", "Sohail Parvez TAMASHA", "Sohail Parvez YouSeries"],
        "jobTitle": "Founder & CEO",
        "birthDate": "2003-06-19",
        "description": "Sohail Parvez (born 19 June 2003) is an Indian entrepreneur and the Founder & CEO of YouSeries (TAMASHA), a video, shorts, stories, and photo streaming social platform. He holds an MBA in Data Analytics.",
        "image": founderImg,
        "url": `${baseUrl}/founder`,
        "email": "mailto:sohailp541@gmail.com",
        "nationality": { "@type": "Country", "name": "India" },
        "alumniOf": { "@type": "EducationalOrganization", "name": "MBA in Data Analytics" },
        "knowsAbout": ["Data Analytics", "Social Media Platforms", "Video Streaming", "Business Administration"],
        "worksFor": {
          "@type": "Organization",
          "@id": `${baseUrl}/#organization`,
          "name": "YouSeries (TAMASHA)",
          "url": `${baseUrl}/`
        },
        "sameAs": [
          "https://www.instagram.com/sohail_parvezofficial/",
          "https://www.facebook.com/share/1CKJdD67rj/",
          `${baseUrl}/`,
          `${baseUrl}/founder`
        ]
      }
    }, null, 2);

    res.set('Content-Type', 'text/html; charset=utf-8');
    return res.send(`<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="UTF-8">
  <meta name="viewport" content="width=device-width, initial-scale=1.0">
  <title>Sohail Parvez – Founder &amp; CEO of YouSeries (TAMASHA) | Biography &amp; Social Links</title>
  <meta name="description" content="Sohail Parvez (DOB: 19/06/2003, MBA in Data Analytics) is the Founder &amp; CEO of YouSeries (TAMASHA). Official biography, photo, Android App download link, Instagram @sohail_parvezofficial, and Facebook.">
  <meta name="author" content="Sohail Parvez">
  <meta name="robots" content="index, follow, max-snippet:-1, max-image-preview:large">
  <link rel="canonical" href="${baseUrl}/founder">
  <meta property="og:type" content="profile">
  <meta property="og:title" content="Sohail Parvez – Founder &amp; CEO of YouSeries (TAMASHA)">
  <meta property="og:description" content="Official profile and biography of Sohail Parvez, Founder &amp; CEO of YouSeries (TAMASHA). MBA in Data Analytics. Instagram: @sohail_parvezofficial">
  <meta property="og:image" content="${escMetaAttr(founderImg)}">
  <meta property="og:url" content="${baseUrl}/founder">
  <script type="application/ld+json">${schemaJson}</script>
  <style>
    body { margin:0; font-family: system-ui, -apple-system, sans-serif; background:#0b0816; color:#f3f0ff; line-height:1.6; }
    .wrap { max-width:740px; margin:0 auto; padding:32px 18px 60px; }
    .card { background:#151129; border:1px solid rgba(255,255,255,0.14); border-radius:20px; padding:26px 22px; box-shadow:0 16px 40px rgba(0,0,0,0.45); }
    .top { display:flex; gap:20px; align-items:center; flex-wrap:wrap; margin-bottom:20px; }
    .avatar { width:108px; height:108px; border-radius:50%; object-fit:cover; border:3px solid #7C5CFF; background:#231c42; }
    h1 { margin:0 0 4px; font-size:26px; color:#fff; }
    .role { color:#a996ff; font-weight:700; font-size:15px; margin-bottom:6px; }
    .badge { display:inline-block; background:rgba(124,92,255,0.2); border:1px solid #7C5CFF; color:#d8d0ff; padding:3px 10px; border-radius:999px; font-size:12px; font-weight:600; }
    table { width:100%; border-collapse:collapse; margin:18px 0; font-size:14.5px; }
    th, td { text-align:left; padding:11px 10px; border-bottom:1px solid rgba(255,255,255,0.1); }
    th { color:#a9a3c9; width:38%; font-weight:600; }
    td { color:#fff; font-weight:500; }
    .socials { display:flex; gap:10px; flex-wrap:wrap; margin-top:18px; }
    .btn { display:inline-flex; align-items:center; gap:10px; padding:11px 16px; border-radius:12px; text-decoration:none; font-weight:700; font-size:14px; background:#7C5CFF; color:#fff; transition:transform .15s ease, opacity .15s ease; }
    .btn:active { transform:scale(0.97); }
    .btn.ig { background:linear-gradient(135deg,#f09433 0%,#e6683c 25%,#dc2743 50%,#cc2366 75%,#bc1888 100%); box-shadow:0 6px 18px rgba(220,39,67,0.32); }
    .btn.fb { background:#1877F2; box-shadow:0 6px 18px rgba(24,119,242,0.3); }
    .btn.sec { background:rgba(255,255,255,0.08); border:1px solid rgba(255,255,255,0.2); }
    .btn-logo { width:20px; height:20px; flex-shrink:0; display:inline-block; }
    .btn-logo-img { width:20px; height:20px; border-radius:5px; object-fit:cover; flex-shrink:0; display:inline-block; }
  </style>
</head>
<body>
  <div class="wrap">
    <div style="margin-bottom:16px;"><a href="/" style="color:#a996ff;text-decoration:none;font-weight:600;">← Back to YouSeries (TAMASHA)</a></div>
    <article class="card">
      <div class="top">
        <img class="avatar" src="${escMetaAttr(founderImg)}" alt="Sohail Parvez – Founder &amp; CEO of YouSeries (TAMASHA)">
        <div>
          <h1>Sohail Parvez</h1>
          <div class="role">Founder &amp; CEO — YouSeries (TAMASHA)</div>
          <span class="badge">✔ Verified Founder Profile</span>
        </div>
      </div>
      <p><strong>Sohail Parvez</strong> is an Indian technology entrepreneur and the <strong>Founder &amp; CEO of YouSeries (TAMASHA)</strong> (<a href="${baseUrl}/" style="color:#a996ff;">www.tamasha.qd.je</a>), an Indian short-video, full-length film, story, and photo social streaming platform. Born on <strong>19/06/2003</strong>, with an <strong>MBA in Data Analytics</strong>, he built and launched YouSeries (TAMASHA) with an integrated AI assistant (Ask AI), creator monetization &amp; verification, and real-time social messaging.</p>
      <table>
        <tr><th>Full Name</th><td>Sohail Parvez</td></tr>
        <tr><th>Role / Title</th><td>Founder &amp; Chief Executive Officer (CEO)</td></tr>
        <tr><th>Company / Platform</th><td><a href="${baseUrl}/" style="color:#a996ff;">YouSeries (TAMASHA)</a></td></tr>
        <tr><th>Date of Birth</th><td>19/06/2003</td></tr>
        <tr><th>Official Android App</th><td><a href="${baseUrl}/app" style="color:#a996ff;">Download YouSeries APK</a></td></tr>
        <tr><th>Qualification</th><td>MBA in Data Analytics</td></tr>
        <tr><th>Country</th><td>India</td></tr>
        <tr><th>Official Instagram</th><td><a href="https://www.instagram.com/sohail_parvezofficial/" rel="me noopener" target="_blank" style="color:#a996ff;">@sohail_parvezofficial</a></td></tr>
        <tr><th>Official Facebook</th><td><a href="https://www.facebook.com/share/1CKJdD67rj/" rel="me noopener" target="_blank" style="color:#a996ff;">Sohail Parvez on Facebook</a></td></tr>
        <tr><th>Contact Email</th><td><a href="mailto:sohailp541@gmail.com" style="color:#a996ff;">sohailp541@gmail.com</a></td></tr>
      </table>
      <div class="socials">
        <a class="btn ig" href="https://www.instagram.com/sohail_parvezofficial/" rel="me noopener" target="_blank">
          <svg class="btn-logo" viewBox="0 0 24 24" fill="none" stroke="#fff" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><rect x="2" y="2" width="20" height="20" rx="5" ry="5"/><path d="M16 11.37A4 4 0 1 1 12.63 8 4 4 0 0 1 16 11.37z"/><line x1="17.5" y1="6.5" x2="17.51" y2="6.5"/></svg>
          <span>Instagram (@sohail_parvezofficial)</span>
        </a>
        <a class="btn fb" href="https://www.facebook.com/share/1CKJdD67rj/" rel="me noopener" target="_blank">
          <svg class="btn-logo" viewBox="0 0 24 24" fill="#fff" aria-hidden="true"><path d="M22.675 0H1.325C.593 0 0 .593 0 1.325v21.351C0 23.407.593 24 1.325 24H12.82v-9.294H9.692v-3.622h3.128V8.413c0-3.1 1.893-4.788 4.659-4.788 1.325 0 2.463.099 2.795.143v3.24l-1.918.001c-1.504 0-1.795.715-1.795 1.763v2.313h3.587l-.467 3.622h-3.12V24h6.116c.73 0 1.323-.593 1.323-1.325V1.325C24 .593 23.407 0 22.675 0z"/></svg>
          <span>Facebook Profile</span>
        </a>
        <a class="btn" href="${baseUrl}/download-app">
          <span>📲 Download Android App</span>
        </a>
        <a class="btn sec" href="${baseUrl}/">
          <img class="btn-logo-img" src="${baseUrl}/icon-192.png" alt="YouSeries">
          <span>Open YouSeries (TAMASHA)</span>
        </a>
      </div>
    </article>
  </div>
</body>
</html>`);
  } catch (e) { res.redirect('/'); }
});

app.get('/sitemap.xml', (req, res) => {
  const proto = req.headers['x-forwarded-proto'] || req.protocol || 'https';
  const host = req.get('host') || 'www.tamasha.qd.je';
  const baseUrl = `${proto}://${host}`;
  res.set('Content-Type', 'application/xml; charset=utf-8');
  res.send(`<?xml version="1.0" encoding="UTF-8"?>
<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">
  <url><loc>${baseUrl}/</loc><changefreq>daily</changefreq><priority>1.0</priority></url>
  <url><loc>${baseUrl}/app</loc><changefreq>weekly</changefreq><priority>0.95</priority></url>
  <url><loc>${baseUrl}/founder</loc><changefreq>weekly</changefreq><priority>0.9</priority></url>
  <url><loc>${baseUrl}/privacy-policy</loc><changefreq>monthly</changefreq><priority>0.8</priority></url>
  <url><loc>${baseUrl}/terms-of-service</loc><changefreq>monthly</changefreq><priority>0.8</priority></url>
  <url><loc>${baseUrl}/security</loc><changefreq>monthly</changefreq><priority>0.8</priority></url>
  <url><loc>${baseUrl}/login</loc><changefreq>monthly</changefreq><priority>0.5</priority></url>
  <url><loc>${baseUrl}/signup</loc><changefreq>monthly</changefreq><priority>0.5</priority></url>
</urlset>`);
});

app.get('/privacy', (req, res) => res.redirect(301, '/privacy-policy'));
app.get('/terms', (req, res) => res.redirect(301, '/terms-of-service'));
app.get('/security', (req, res) => {
  res.set('Content-Type', 'text/html; charset=utf-8');
  res.send(`<!DOCTYPE html><html lang="en"><head><meta charset="UTF-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Security &amp; Trust — YouSeries (TAMASHA)</title>
<meta name="description" content="Learn how YouSeries (TAMASHA) protects user accounts and data with HTTPS/TLS encryption, HSTS, CSP headers, bcrypt password hashing, HttpOnly cookies, and rate limiting.">
<style>body{margin:0;background:#0B0A1F;color:#EDEBFF;font-family:system-ui,-apple-system,sans-serif;line-height:1.6;padding:28px 18px;}
.wrap{max-width:720px;margin:0 auto;background:#16122E;border:1px solid rgba(124,92,255,0.35);border-radius:16px;padding:26px;}
h1{margin:0 0 8px;color:#fff;font-size:24px;} .sub{color:#A9A3C9;margin:0 0 18px;font-size:14px;}
ul{padding-left:20px;} li{margin-bottom:10px;} a{color:#7C5CFF;}</style></head>
<body><div class="wrap">
<h1>🔒 Security &amp; Trust — YouSeries (TAMASHA)</h1>
<p class="sub">Official security overview for <b>www.tamasha.qd.je</b></p>
<ul>
<li><b>HTTPS / TLS &amp; HSTS:</b> All traffic is encrypted via HTTPS with Strict-Transport-Security enabled.</li>
<li><b>Password Protection:</b> User passwords are never stored in plain text — all passwords are salted and hashed with <b>bcrypt</b>.</li>
<li><b>Session Security:</b> Authentication tokens are stored in <b>HttpOnly</b> cookies with active device session management and new-device login alerts.</li>
<li><b>HTTP Security Headers:</b> Protected with Content-Security-Policy (CSP), X-Frame-Options (SAMEORIGIN), X-Content-Type-Options (nosniff), and Referrer-Policy.</li>
<li><b>Abuse &amp; Spam Protection:</b> Tiered API rate limiting, phishing link warnings, Private Account mode, and moderation controls.</li>
</ul>
<p style="margin-top:18px;font-size:13.5px;">Read our <a href="/privacy-policy">Privacy Policy</a> · <a href="/terms-of-service">Terms of Service</a> · <a href="/founder">About Founder</a> · <a href="/">Back to Home</a></p>
</div></body></html>`);
});

app.get('/robots.txt', (req, res) => {
  const proto = req.headers['x-forwarded-proto'] || req.protocol || 'https';
  const host = req.get('host') || 'www.tamasha.qd.je';
  const baseUrl = `${proto}://${host}`;
  res.set('Content-Type', 'text/plain; charset=utf-8');
  res.send(`User-agent: *
Allow: /
Allow: /founder
Sitemap: ${baseUrl}/sitemap.xml
`);
});

app.get(['/', '/index.html'], async (req, res, next) => {
  const filmId = req.query.film || req.query.short;
  const profileId = req.query.profile;
  if (!filmId && !profileId) return next();
  try {
    const htmlPath = path.join(__dirname, 'public', 'index.html');
    let html = fs.readFileSync(htmlPath, 'utf8');
    const proto = req.headers['x-forwarded-proto'] || req.protocol || 'https';
    const host = req.get('host') || 'www.tamasha.qd.je';
    const baseUrl = `${proto}://${host}`;
    let ogTitle = 'YouSeries (TAMASHA) — Watch Films, Shorts & Stories';
    let ogDesc = 'Stream films, shorts, stories, and photos on YouSeries (TAMASHA), founded by Sohail Parvez.';
    let ogImg = `${baseUrl}/favicon.ico`;
    let ogUrl = `${baseUrl}${req.originalUrl}`;

    if (filmId) {
      await getPlatformExtras();
    const films = await readFilms();
      const f = films.find(x => x.id === filmId);
      if (f) {
        const kind = f.type === 'short' ? 'Short' : (f.type === 'photo' ? 'Photo' : 'Video');
        ogTitle = `${f.title || kind} by @${f.ownerUsername || 'creator'} — TAMASHA`;
        ogDesc = (f.description && f.description.trim()) ? f.description.trim().slice(0, 180) : `Watch this ${kind.toLowerCase()} by @${f.ownerUsername || 'creator'} on YouSeries (TAMASHA).`;
        ogImg = `${baseUrl}/media/poster/${encodeURIComponent(f.id)}`;
      }
    } else if (profileId) {
      const users = await readUsers();
      const u = users.find(x => x.id === profileId);
      if (u) {
        ogTitle = `@${u.username}${u.verified ? ' ✔' : ''} on YouSeries (TAMASHA)`;
        ogDesc = (u.bio && u.bio.trim()) ? u.bio.trim().slice(0, 180) : `Check out @${u.username}'s videos, shorts, and photos on YouSeries (TAMASHA).`;
        if (u.profileImage) {
          const directUrl = makeDirectUrlCache();
          const av = await directUrl(u.profileImage, u.avatarStorageProvider);
          if (av) ogImg = av.startsWith('http') ? av : `${baseUrl}${av}`;
        }
      }
    }

    const ogTags = `
  <meta property="og:site_name" content="YouSeries (TAMASHA)">
  <meta property="og:type" content="website">
  <meta property="og:title" content="${escMetaAttr(ogTitle)}">
  <meta property="og:description" content="${escMetaAttr(ogDesc)}">
  <meta property="og:image" content="${escMetaAttr(ogImg)}">
  <meta property="og:url" content="${escMetaAttr(ogUrl)}">
  <meta name="twitter:card" content="summary_large_image">
  <meta name="twitter:title" content="${escMetaAttr(ogTitle)}">
  <meta name="twitter:description" content="${escMetaAttr(ogDesc)}">
  <meta name="twitter:image" content="${escMetaAttr(ogImg)}">`;
    html = html.replace('</head>', ogTags + '\n</head>');
    res.set('Content-Type', 'text/html; charset=utf-8');
    res.set('Cache-Control', 'no-cache');
    return res.send(html);
  } catch (e) {
    return next();
  }
});

const gzStatic = new Map();
app.use((req, res, next) => {
  if (req.method !== 'GET' || !/\bgzip\b/.test(req.headers['accept-encoding'] || '')) return next();
  const rel = req.path === '/' ? '/index.html' : req.path;
  if (rel === '/login.html' || rel === '/signup.html') return next();
  if (!/\.(html|js|css|svg|json|txt)$/i.test(rel) || rel.includes('..')) return next();
  const file = path.join(__dirname, 'public', rel);
  if (!file.startsWith(path.join(__dirname, 'public'))) return next();
  fs.stat(file, (err, st) => {
    if (err || !st.isFile()) return next();
    const cached = gzStatic.get(file);
    const send = buf => {
      res.type(path.extname(file));
      res.set({ 'Content-Encoding': 'gzip', 'Vary': 'Accept-Encoding', 'Cache-Control': 'no-store, no-cache, must-revalidate', 'Content-Length': buf.length });
      res.end(buf);
    };
    if (cached && cached.mtime === st.mtimeMs) return send(cached.buf);
    fs.readFile(file, (e2, data) => {
      if (e2) return next();
      zlib.gzip(data, { level: 9 }, (e3, buf) => {
        if (e3) return next();
        gzStatic.set(file, { mtime: st.mtimeMs, buf });
        send(buf);
      });
    });
  });
});
// Serve a network-first, cache-busting Service Worker so updates to index.html are always live immediately
app.get('/sw.js', (req, res) => {
  res.set({
    'Content-Type': 'application/javascript; charset=utf-8',
    'Cache-Control': 'no-store, no-cache, must-revalidate, proxy-revalidate',
    'Pragma': 'no-cache',
    'Expires': '0'
  });
  res.send(`
const CACHE_NAME = 'tamasha-v-live-' + Date.now();
self.addEventListener('install', event => {
  self.skipWaiting();
});
self.addEventListener('activate', event => {
  event.waitUntil(
    caches.keys().then(keys => Promise.all(keys.map(k => caches.delete(k)))).then(() => self.clients.claim())
  );
});
self.addEventListener('fetch', event => {
  if (event.request.method !== 'GET') return;
  event.respondWith(
    fetch(event.request).catch(() => caches.match(event.request))
  );
});
self.addEventListener('push', event => {
  let data = { title: 'YouSeries', body: 'New notification', icon: '/icon-192.png', url: '/' };
  try {
    if (event.data) data = Object.assign(data, event.data.json());
  } catch (e) {
    if (event.data) data.body = event.data.text();
  }
  event.waitUntil(
    self.registration.showNotification(data.title, {
      body: data.body,
      icon: data.icon || '/icon-192.png',
      badge: '/icon-192.png',
      data: { url: data.url || '/' },
      vibrate: [100, 50, 100]
    })
  );
});
self.addEventListener('notificationclick', event => {
  event.notification.close();
  const targetUrl = (event.notification.data && event.notification.data.url) || '/';
  event.waitUntil(
    clients.matchAll({ type: 'window', includeUncontrolled: true }).then(clientList => {
      for (const client of clientList) {
        if (client.url && 'focus' in client) {
          return client.focus();
        }
      }
      if (clients.openWindow) return clients.openWindow(targetUrl);
    })
  );
});
`.trim());
});

// ===================== PWA & TWA MANIFEST & ASSETLINKS =====================
app.get('/manifest.json', (req, res) => {
  res.set({
    'Content-Type': 'application/manifest+json; charset=utf-8',
    'Cache-Control': 'no-cache'
  });
  res.json({
    name: "YouSeries (Tamasha)",
    short_name: "YouSeries",
    description: "YouSeries Social Media — Photos, Stories, Reels and Creator Community",
    start_url: "/",
    scope: "/",
    display: "standalone",
    display_override: ["window-controls-overlay", "standalone", "fullscreen"],
    orientation: "portrait",
    background_color: "#000000",
    theme_color: "#000000",
    icons: [
      {
        src: "data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 100 100'%3E%3Cdefs%3E%3ClinearGradient id='ig' x1='0%25' y1='0%25' x2='100%25' y2='100%25'%3E%3Cstop offset='0%25' stop-color='%236A11CB'/%3E%3Cstop offset='38%25' stop-color='%23E1306C'/%3E%3Cstop offset='72%25' stop-color='%23FD1D1D'/%3E%3Cstop offset='100%25' stop-color='%23FDCB58'/%3E%3C/linearGradient%3E%3C/defs%3E%3Crect x='4' y='4' width='92' height='92' rx='24' fill='url(%23ig)'/%3E%3Crect x='22' y='22' width='56' height='56' rx='16' fill='none' stroke='%23ffffff' stroke-width='5.5'/%3E%3Ccircle cx='50' cy='50' r='16.5' fill='rgba(255,255,255,0.18)' stroke='%23ffffff' stroke-width='4.5'/%3E%3Cpath d='M45.5 41.5 L59 50 L45.5 58.5 Z' fill='%23ffffff' stroke='%23ffffff' stroke-width='2' stroke-linejoin='round'/%3E%3Ccircle cx='66.5' cy='33.5' r='3.8' fill='%23ffffff'/%3E%3C/svg%3E",
        sizes: "192x192 512x512",
        type: "image/svg+xml",
        purpose: "any maskable"
      }
    ]
  });
});

app.get(['/.well-known/assetlinks.json', '/assetlinks.json'], (req, res) => {
  res.set({
    'Content-Type': 'application/json; charset=utf-8',
    'Cache-Control': 'no-cache'
  });
  // Digital Asset Links for TWA to verify ownership and remove Chrome URL bar completely
  res.json([
    {
      relation: ["delegate_permission/common.handle_all_urls"],
      target: {
        namespace: "android_app",
        package_name: "je.qd.app",
        sha256_cert_fingerprints: [
          "55:F1:E7:46:6B:3E:09:0D:C1:00:F8:36:48:0F:9D:E1:FC:A2:5C:4B:79:B3:94:EE:AE:8A:D1:47:A2:9D:23:7D"
        ]
      }
    }
  ]);
});

app.use(express.static(path.join(__dirname, 'public'), {
  setHeaders: (res, filePath) => {
    if (/\.(html|js|css)$/i.test(filePath)) {
      res.setHeader('Cache-Control', 'no-store, no-cache, must-revalidate');
    }
  }
}));

// ===================== PLATFORM EXTRAS HELPERS (13 NEW FEATURES) =====================
let platformExtrasCache = { at: 0, data: null };
async function getPlatformExtras(force = false) {
  if (!force && platformExtrasCache.data && Date.now() - platformExtrasCache.at < 30000) {
    return platformExtrasCache.data;
  }
  try {
    const raw = (await storeTryReadJSON('platform-settings.json')) || {};
    platformExtrasCache = { at: Date.now(), data: raw };
    return raw;
  } catch (e) {
    return platformExtrasCache.data || {};
  }
}

async function savePlatformExtras(patch) {
  const cur = await getPlatformExtras(true);
  const next = { ...cur, ...patch, updatedAt: new Date().toISOString() };
  await storeWriteJSON('platform-settings.json', next);
  platformExtrasCache = { at: Date.now(), data: next };
  return next;
}

function computeConversationStreak(messages) {
  if (!Array.isArray(messages) || messages.length === 0) return { streakDays: 0, streakActiveToday: false };
  const valid = messages.filter(m => m && !m.unsent && m.createdAt);
  if (!valid.length) return { streakDays: 0, streakActiveToday: false };
  const daySet = new Set();
  const senders = new Set();
  for (const m of valid) {
    if (m.senderId) senders.add(m.senderId);
    const d = new Date(m.createdAt);
    if (!isNaN(d.getTime())) {
      const ist = new Date(d.getTime() + 5.5 * 3600 * 1000);
      daySet.add(ist.toISOString().slice(0, 10));
    }
  }
  if (daySet.size === 0) return { streakDays: 0, streakActiveToday: false };
  const nowIst = new Date(Date.now() + 5.5 * 3600 * 1000);
  const todayStr = nowIst.toISOString().slice(0, 10);
  const yestStr = new Date(nowIst.getTime() - 86400000).toISOString().slice(0, 10);
  const activeToday = daySet.has(todayStr);
  if (!activeToday && !daySet.has(yestStr)) {
    return { streakDays: 0, streakActiveToday: false };
  }
  let streak = 0;
  let cursor = activeToday ? nowIst : new Date(nowIst.getTime() - 86400000);
  while (true) {
    const key = cursor.toISOString().slice(0, 10);
    if (daySet.has(key)) {
      streak++;
      cursor = new Date(cursor.getTime() - 86400000);
    } else {
      break;
    }
  }
  // Require at least 2 messages or mutual exchange for 1-day streak, or multi-day history
  if (streak === 1 && valid.length < 2 && senders.size < 2) {
    return { streakDays: 0, streakActiveToday: false };
  }
  return { streakDays: streak, streakActiveToday: activeToday };
}

async function sendAutoWelcomeDmIfEnabled(newUser) {
  try {
    if (!newUser || !newUser.id) return;
    const extras = await getPlatformExtras();
    const w = extras.welcomeDm;
    if (!w || !w.enabled || !w.message || !String(w.message).trim()) return;
    const users = await readUsers();
    const senderUsernameReq = String(w.senderUsername || 'Sohail_parvez').replace(/^@/, '').trim().toLowerCase();
    let sender = users.find(u => (u.username || '').toLowerCase() === senderUsernameReq)
      || users.find(u => (u.email || '').toLowerCase() === 'sohailp541@gmail.com');
    let convo = null;
    let senderId = AI_ASSISTANT_ID;
    let senderName = AI_ASSISTANT_USERNAME;
    if (sender && sender.id !== newUser.id) {
      senderId = sender.id;
      senderName = sender.username;
      convo = await getConversationForUsers(sender.id, newUser.id, true);
    } else {
      convo = await ensureAiConversation(newUser.id);
    }
    if (!convo) return;
    const personalized = String(w.message)
      .replace(/\{username\}/gi, '@' + newUser.username)
      .replace(/@username/gi, '@' + newUser.username)
      .trim()
      .slice(0, 2000);
    const msgId = Date.now().toString(36) + Math.random().toString(36).slice(2, 7);
    const newMessage = {
      id: msgId,
      conversationId: convo.id,
      senderId,
      type: 'text',
      text: personalized,
      mediaKey: null, mediaType: null, fileName: null,
      storageProvider: r2On() ? 'r2' : 'gdrive',
      duration: null, shortId: null, shortTitle: null, shortOwnerUsername: null,
      createdAt: new Date().toISOString(),
      editedAt: null,
      deletedFor: [],
      unsent: false,
      readBy: [senderId]
    };
    const messages = await readChatMessages(convo.id);
    messages.push(newMessage);
    await writeChatMessages(convo.id, messages);
    const convos = await readConversations();
    const cRef = convos.find(c => c.id === convo.id);
    if (cRef) {
      cRef.updatedAt = newMessage.createdAt;
      cRef.lastMessage = { senderId, preview: previewForMessage(newMessage), createdAt: newMessage.createdAt };
      await writeConversations(convos);
    }
    await notify(newUser.id, {
      type: 'message',
      fromUserId: senderId,
      fromUsername: senderName,
      conversationId: convo.id,
      message: `👋 @${senderName} sent you a welcome message!`
    });
  } catch (e) {
    console.error('Auto-welcome DM error:', e.message);
  }
}

// ===================== AUTH ROUTES ======================

function findUserByIdentifier(users, rawIdentifier) {
  const clean = String(rawIdentifier || '').trim().toLowerCase().replace(/^@/, '');
  if (!clean) return null;
  return users.find(u =>
    (u.email && u.email.toLowerCase() === clean) ||
    (u.username && u.username.toLowerCase() === clean)
  ) || null;
}

function maskEmailAddr(email) {
  const s = String(email || '');
  const parts = s.split('@');
  if (parts.length !== 2) return s;
  const local = parts[0];
  const shown = local.length <= 2 ? local[0] : local.slice(0, 2);
  return `${shown}***@${parts[1]}`;
}

// ===================== BREVO EMAIL OTP SYSTEM (60s COOLDOWN, 5 MIN TTL) =====================
const BREVO_API_KEY = process.env.BREVO_API_KEY || '';
const BREVO_SENDER_EMAIL = process.env.BREVO_SENDER_EMAIL || 'sohailparvez541@gmail.com';
const BREVO_SENDER_NAME = process.env.BREVO_SENDER_NAME || 'YouSeries (TAMASHA)';
const emailOtpStore = new Map(); // `${purpose}:${emailLower}` -> { hash, expiresAt, sentAt, attempts }

setInterval(() => {
  const now = Date.now();
  for (const [k, v] of emailOtpStore.entries()) {
    if (!v || now > v.expiresAt + 60000) emailOtpStore.delete(k);
  }
}, 5 * 60 * 1000).unref();

function hashOtpCode(purpose, emailLower, otp) {
  return crypto.createHash('sha256').update(`${purpose}:${emailLower}:${otp}:${JWT_SECRET}`).digest('hex');
}

async function sendBrevoOtpEmail(toEmail, otp, purpose) {
  const apiKey = String(process.env.BREVO_API_KEY || BREVO_API_KEY || '').trim();
  if (!apiKey) throw new Error('BREVO_API_KEY is not configured on Render.');
  const senderEmail = String(process.env.BREVO_SENDER_EMAIL || BREVO_SENDER_EMAIL || 'sohailparvez541@gmail.com').trim();
  const label = purpose === 'signup' ? 'account signup' : (purpose === 'reset' ? 'password reset' : 'account login');
  const htmlContent = `
    <div style="font-family:system-ui,-apple-system,sans-serif;max-width:460px;margin:0 auto;padding:24px;background:#0B0A1F;color:#EDEBFF;border-radius:16px;">
      <h2 style="margin:0 0 8px;color:#7C5CFF;">YouSeries (TAMASHA)</h2>
      <p style="margin:0 0 16px;color:#A9A3C9;font-size:14px;">Use this 6-digit verification code for your ${label}:</p>
      <div style="background:#16122E;border:1px solid rgba(124,92,255,0.45);border-radius:12px;padding:18px;text-align:center;font-size:32px;font-weight:800;letter-spacing:10px;color:#ffffff;">${otp}</div>
      <p style="margin:16px 0 0;color:#A9A3C9;font-size:12.5px;">This code expires in <b>5 minutes</b>. Never share this OTP with anyone.</p>
    </div>`;
  const res = await fetch('https://api.brevo.com/v3/smtp/email', {
    method: 'POST',
    headers: {
      'accept': 'application/json',
      'content-type': 'application/json',
      'api-key': apiKey
    },
    body: JSON.stringify({
      sender: { name: BREVO_SENDER_NAME, email: senderEmail },
      to: [{ email: toEmail }],
      subject: `${otp} is your YouSeries verification code`,
      htmlContent,
      textContent: `Your YouSeries (TAMASHA) ${label} OTP is ${otp}. It expires in 5 minutes. Never share this code with anyone.`
    })
  });
  if (!res.ok) {
    const errText = await res.text().catch(() => '');
    console.error('Brevo API error:', res.status, errText);
    let detail = '';
    try { const ej = JSON.parse(errText); detail = ej.message || ej.code || ''; } catch (e) {}
    throw new Error(`Brevo error (${res.status}): ${detail || 'Check Brevo sender verification or API key.'}`);
  }
  return true;
}

async function sendBrevoEmail(toEmail, subject, htmlContent, textContent) {
  const apiKey = String(process.env.BREVO_API_KEY || BREVO_API_KEY || '').trim();
  if (!apiKey || !toEmail) return false;
  const senderEmail = String(process.env.BREVO_SENDER_EMAIL || BREVO_SENDER_EMAIL || 'noreply@tamasha.qd.je').trim();
  const res = await fetch('https://api.brevo.com/v3/smtp/email', {
    method: 'POST',
    headers: {
      'accept': 'application/json',
      'content-type': 'application/json',
      'api-key': apiKey
    },
    body: JSON.stringify({
      sender: { name: BREVO_SENDER_NAME, email: senderEmail },
      to: [{ email: toEmail }],
      subject,
      htmlContent,
      textContent
    })
  });
  if (!res.ok) {
    const errText = await res.text().catch(() => '');
    console.error('Brevo email error:', res.status, errText);
    return false;
  }
  return true;
}

const DELETE_GRACE_DAYS = 14;
const DELETE_GRACE_MS = DELETE_GRACE_DAYS * 24 * 60 * 60 * 1000;

function escEmailHtml(s) {
  return String(s == null ? '' : s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
}

function formatDeletionDate(tsMs) {
  try {
    return new Date(tsMs).toLocaleDateString('en-US', { year: 'numeric', month: 'long', day: 'numeric', timeZone: 'Asia/Kolkata' });
  } catch (e) {
    return new Date(tsMs).toISOString().slice(0, 10);
  }
}

async function sendDeletionScheduledEmail(user, executeAt, reason) {
  if (!user || !user.email) return false;
  const dateStr = formatDeletionDate(executeAt);
  const safeUser = escEmailHtml(user.username || 'User');
  const safeReason = escEmailHtml(reason || 'Not specified');
  const html = `
    <div style="font-family:system-ui,-apple-system,sans-serif;max-width:500px;margin:0 auto;padding:24px;background:#0B0A1F;color:#EDEBFF;border-radius:16px;">
      <h2 style="margin:0 0 10px;color:#7C5CFF;">YouSeries (TAMASHA)</h2>
      <p style="margin:0 0 14px;color:#EDEBFF;font-size:15px;">Hi <b>@${safeUser}</b>,</p>
      <p style="margin:0 0 14px;color:#A9A3C9;font-size:14px;line-height:1.6;">
        We received your request to permanently delete your YouSeries account. Your profile, videos, photos, and stories are now hidden.
      </p>
      <div style="background:#16122E;border:1px solid rgba(255,95,126,0.45);border-radius:12px;padding:16px;margin:16px 0;">
        <div style="font-size:12px;color:#A9A3C9;text-transform:uppercase;letter-spacing:0.6px;">Permanent Deletion Date</div>
        <div style="font-size:20px;font-weight:800;color:#ff8fa3;margin-top:4px;">${dateStr} (14-Day Timeline)</div>
        <div style="font-size:13px;color:#A9A3C9;margin-top:8px;"><b>Reason:</b> ${safeReason}</div>
      </div>
      <p style="margin:0 0 12px;color:#A9A3C9;font-size:13.5px;line-height:1.6;">
        <b>Changed your mind?</b> Simply log back in at <a href="https://www.tamasha.qd.je/" style="color:#a78bfa;">www.tamasha.qd.je</a> anytime before <b>${dateStr}</b> and click <b>Cancel Deletion &amp; Restore Account</b>.
      </p>
      <p style="margin:0;color:#8E88B0;font-size:12.5px;line-height:1.5;">
        After ${dateStr}, all of your account data (videos, photos, stories, chats, comments, likes, and profile) will be permanently cleared and you will receive a final confirmation email.
      </p>
    </div>`;
  const text = `Hi @${user.username || 'User'}, your YouSeries account is scheduled for permanent deletion on ${dateStr} (14-day timeline). Reason: ${reason || 'Not specified'}. Log in at https://www.tamasha.qd.je/ before ${dateStr} to cancel deletion. After ${dateStr}, all your data will be permanently cleared and we will send a final confirmation email.`;
  return sendBrevoEmail(user.email, 'Your YouSeries account is scheduled for permanent deletion', html, text).catch(() => false);
}

async function sendDeletionCompletedEmail(email, username) {
  if (!email) return false;
  const safeUser = escEmailHtml(username || 'User');
  const html = `
    <div style="font-family:system-ui,-apple-system,sans-serif;max-width:500px;margin:0 auto;padding:24px;background:#0B0A1F;color:#EDEBFF;border-radius:16px;">
      <h2 style="margin:0 0 10px;color:#7C5CFF;">YouSeries (TAMASHA)</h2>
      <p style="margin:0 0 14px;color:#EDEBFF;font-size:15px;">Hi <b>@${safeUser}</b>,</p>
      <p style="margin:0 0 14px;color:#A9A3C9;font-size:14px;line-height:1.6;">
        Your 14-day account deletion timeline has ended. Your YouSeries account and <b>all associated data</b> (uploaded videos, photos, stories, messages, comments, likes, followers, and profile details) have been <b>permanently deleted</b>.
      </p>
      <div style="background:#16122E;border:1px solid rgba(124,92,255,0.4);border-radius:12px;padding:14px;margin:16px 0;font-size:13px;color:#A9A3C9;">
        Status: <b style="color:#5ad19a;">Permanently Deleted &amp; All Data Cleared</b>
      </div>
      <p style="margin:0;color:#8E88B0;font-size:12.5px;line-height:1.5;">
        Thank you for being part of YouSeries. You are always welcome to create a new account in the future at <a href="https://www.tamasha.qd.je/" style="color:#a78bfa;">www.tamasha.qd.je</a>.
      </p>
    </div>`;
  const text = `Hi @${username || 'User'}, your 14-day account deletion timeline has ended. Your YouSeries account and all associated data (videos, photos, stories, messages, comments, likes, and profile) have been permanently deleted.`;
  return sendBrevoEmail(email, 'Your YouSeries account has been permanently deleted', html, text).catch(() => false);
}

async function sendDeletionCancelledEmail(user) {
  if (!user || !user.email) return false;
  const safeUser = escEmailHtml(user.username || 'User');
  const html = `
    <div style="font-family:system-ui,-apple-system,sans-serif;max-width:500px;margin:0 auto;padding:24px;background:#0B0A1F;color:#EDEBFF;border-radius:16px;">
      <h2 style="margin:0 0 10px;color:#7C5CFF;">YouSeries (TAMASHA)</h2>
      <p style="margin:0 0 14px;color:#EDEBFF;font-size:15px;">Welcome back, <b>@${safeUser}</b>!</p>
      <p style="margin:0 0 14px;color:#A9A3C9;font-size:14px;line-height:1.6;">
        Your scheduled account deletion has been <b>cancelled</b>. Your account, posts, and profile are active again.
      </p>
      <p style="margin:0;color:#8E88B0;font-size:12.5px;">If you did not do this, please reset your password immediately at <a href="https://www.tamasha.qd.je/forgot-password" style="color:#a78bfa;">Reset Password</a>.</p>
    </div>`;
  const text = `Welcome back @${user.username || 'User'}! Your scheduled YouSeries account deletion has been cancelled and your account is active again.`;
  return sendBrevoEmail(user.email, 'Your YouSeries account deletion was cancelled', html, text).catch(() => false);
}

async function permanentlyPurgeUserAccount(userId, opts = {}) {
  const sendFinalEmail = opts.sendFinalEmail !== false;
  let users = await readUsers();
  const u = users.find(x => x.id === userId);
  if (!u) return { deleted: false, reason: 'not_found' };
  const targetEmail = u.email || '';
  const targetUsername = u.username || '';
  const delFile = async (key) => { if (!key) return; try { await storeDelete(key); } catch (e) {} };

  // 1. Delete user's films + R2 media + clean comments/likes/saves/collabs on others' films
  try {
    let films = await readFilms();
    for (const f of films.filter(x => x.ownerId === userId)) {
      await delFile(f.videoFile);
      await delFile(f.posterFile);
      await delFile(f.video360File);
      for (const sl of (f.slides || [])) await delFile(sl.key);
    }
    films = films.filter(f => f.ownerId !== userId);
    films.forEach(f => {
      if (Array.isArray(f.comments)) f.comments = f.comments.filter(c => c.userId !== userId);
      if (Array.isArray(f.likedBy)) f.likedBy = f.likedBy.filter(v => v !== userId);
      if (Array.isArray(f.savedBy)) f.savedBy = f.savedBy.filter(v => v !== userId);
      if (f.collaboratorId === userId) { delete f.collaboratorId; delete f.collaboratorUsername; delete f.collabStatus; }
    });
    await writeFilms(films);
  } catch (e) { console.error('Purge films error:', e.message); }

  // 2. Delete user's stories + R2 media + clean likes/comments/views on other stories
  try {
    let stories = await readStories();
    for (const st of stories.filter(x => x.ownerId === userId)) {
      await delFile(st.mediaFile || st.videoFile || st.posterFile);
    }
    stories = stories.filter(x => x.ownerId !== userId);
    stories.forEach(st => {
      if (Array.isArray(st.likes)) st.likes = st.likes.filter(v => v !== userId);
      if (Array.isArray(st.views)) st.views = st.views.filter(v => (typeof v === 'string' ? v !== userId : v && v.userId !== userId));
      if (Array.isArray(st.comments)) st.comments = st.comments.filter(c => c.userId !== userId);
    });
    await writeStories(stories);
  } catch (e) { console.error('Purge stories error:', e.message); }

  // 3. Delete user's highlights
  try {
    const highlights = await readHighlights();
    await writeHighlights(highlights.filter(h => h.ownerId !== userId));
  } catch (e) {}

  // 4. Delete user's 1-on-1 DMs & media, remove user from groups/channels
  try {
    const convos = await readConversations();
    const keepConvos = [];
    for (const c of convos) {
      const parts = Array.isArray(c.participants) ? c.participants : [];
      if (!parts.includes(userId)) { keepConvos.push(c); continue; }
      const isGroupOrChannel = c.type === 'group' || c.type === 'channel';
      if (isGroupOrChannel && c.ownerId !== userId && parts.length > 1) {
        c.participants = parts.filter(p => p !== userId);
        if (Array.isArray(c.admins)) c.admins = c.admins.filter(p => p !== userId);
        keepConvos.push(c);
      } else {
        try {
          const msgs = await readChatMessages(c.id);
          for (const m of msgs) { if (m && m.mediaKey) await delFile(m.mediaKey); }
          await delFile(`chats/${c.id}.json`);
        } catch (e) {}
      }
    }
    await writeConversations(keepConvos);
  } catch (e) { console.error('Purge chats error:', e.message); }

  // 5. Delete watch history
  try {
    const wh = await readWatchHistory();
    await writeWatchHistory(wh.filter(x => x.userId !== userId));
  } catch (e) {}

  // 6. Delete notifications
  try {
    const notifs = (await storeTryReadJSON('notifications.json')) || [];
    await storeWriteJSON('notifications.json', notifs.filter(n => n.userId !== userId && n.fromUserId !== userId));
  } catch (e) {}

  // 7. Delete push subscriptions
  try {
    const subs = (await storeTryReadJSON('push-subscriptions.json')) || [];
    await storeWriteJSON('push-subscriptions.json', subs.filter(s => s.userId !== userId));
  } catch (e) {}

  // 8. Delete blue-tick requests
  try {
    const reqs = await readBlueRequests();
    await writeBlueRequests(reqs.filter(r => r.userId !== userId));
  } catch (e) {}

  // 9. Delete avatar + remove user from users.json & everyone's lists + clear sessions
  await delFile(u.profileImage);
  if (Array.isArray(u.sessions)) {
    u.sessions.forEach(s => { if (s && s.sid) sessionIndex.delete(s.sid); });
  }
  users = users.filter(x => x.id !== userId);
  users.forEach(x => {
    ['following', 'blockedUsers', 'restrictedUsers', 'closeFriends', 'followRequests', 'pinnedFilmIds'].forEach(k => {
      if (Array.isArray(x[k])) x[k] = x[k].filter(v => v !== userId);
    });
    if (Array.isArray(x.profileViews)) x.profileViews = x.profileViews.filter(v => v && v.userId !== userId);
  });
  await writeUsers(users);
  suspendedIds.delete(userId);
  pendingDeletionIds.delete(userId);
  feedVer++;
  feedCache.clear();

  // 10. Send final deletion completed email via Brevo
  let emailSent = false;
  if (sendFinalEmail && targetEmail) {
    emailSent = await sendDeletionCompletedEmail(targetEmail, targetUsername);
  }
  return { deleted: true, emailSent, username: targetUsername, email: targetEmail };
}

let isPurgingExpiredDeletions = false;
async function processExpiredAccountDeletions() {
  if (isPurgingExpiredDeletions) return;
  isPurgingExpiredDeletions = true;
  try {
    const users = await readUsers();
    const now = Date.now();
    const expired = users.filter(u => u && u.deletionExecuteAt && now >= Number(u.deletionExecuteAt));
    for (const u of expired) {
      console.log(`Auto-purging expired scheduled deletion for @${u.username} (${u.id})`);
      await permanentlyPurgeUserAccount(u.id, { sendFinalEmail: true });
    }
  } catch (e) {
    console.error('processExpiredAccountDeletions error:', e.message);
  } finally {
    isPurgingExpiredDeletions = false;
  }
}

function consumeValidOtp(purpose, emailLower, rawOtp) {
  const otp = String(rawOtp || '').replace(/[^0-9]/g, '').trim();
  if (otp.length !== 6) return { ok: false, status: 400, error: 'Please enter the 6-digit OTP.' };
  const key = `${purpose}:${emailLower}`;
  const rec = emailOtpStore.get(key);
  if (!rec) return { ok: false, status: 400, error: 'OTP not found or already used. Please tap Send OTP first.' };
  if (Date.now() > rec.expiresAt) {
    emailOtpStore.delete(key);
    return { ok: false, status: 400, error: 'OTP has expired. Please request a new OTP.' };
  }
  if (rec.attempts >= 5) {
    emailOtpStore.delete(key);
    return { ok: false, status: 429, error: 'Too many wrong attempts. Please request a new OTP.' };
  }
  const expected = hashOtpCode(purpose, emailLower, otp);
  const match = crypto.timingSafeEqual(Buffer.from(rec.hash), Buffer.from(expected));
  if (!match) {
    rec.attempts++;
    return { ok: false, status: 401, error: `Incorrect OTP (${5 - rec.attempts} attempts left)` };
  }
  emailOtpStore.delete(key);
  return { ok: true };
}

app.post('/api/auth/send-otp', async (req, res) => {
  try {
    const purposeRaw = String((req.body && req.body.purpose) || 'login').toLowerCase();
    const purpose = ['login', 'signup', 'reset'].includes(purposeRaw) ? purposeRaw : 'login';
    const rawId = String((req.body && (req.body.identifier || req.body.email)) || '').trim();
    if (!rawId) return res.status(400).json({ error: purpose === 'signup' ? 'Please enter your Gmail / email address.' : 'Please enter your username or registered email.' });

    const users = await readUsers();
    let targetEmail = '';

    if (purpose === 'signup') {
      const email = rawId.toLowerCase();
      if (!/^[^\s@]+@[^\s@]+\.[^\s@]{2,}$/.test(email)) {
        return res.status(400).json({ error: 'Please enter a valid Gmail / email address.' });
      }
      if (users.find(u => (u.email || '').toLowerCase() === email)) {
        return res.status(400).json({ error: 'This email is already registered. Please log in instead.' });
      }
      const plat = (await storeTryReadJSON('platform-settings.json').catch(() => null)) || {};
      if (plat.signupsEnabled === false) {
        return res.status(403).json({ error: 'New signups are temporarily paused.' });
      }
      targetEmail = email;
    } else {
      const user = findUserByIdentifier(users, rawId);
      if (!user) {
        return res.status(404).json({ error: 'No account found. Please create an account first.' });
      }
      if (user.suspended) {
        return res.status(403).json({ error: 'This account has been suspended for violating community guidelines.' });
      }
      if (!user.email) {
        return res.status(400).json({ error: 'No registered email found on this account.' });
      }
      targetEmail = user.email.toLowerCase();
    }

    const key = `${purpose}:${targetEmail}`;
    const existingOtp = emailOtpStore.get(key);
    if (existingOtp && Date.now() - existingOtp.sentAt < 60 * 1000) {
      const waitSec = Math.ceil((60 * 1000 - (Date.now() - existingOtp.sentAt)) / 1000);
      return res.status(429).json({ error: `Please wait ${waitSec}s before requesting a new OTP.` });
    }

    const otp = String(crypto.randomInt(100000, 1000000));
    await sendBrevoOtpEmail(targetEmail, otp, purpose);
    emailOtpStore.set(key, {
      hash: hashOtpCode(purpose, targetEmail, otp),
      expiresAt: Date.now() + 5 * 60 * 1000,
      sentAt: Date.now(),
      attempts: 0
    });
    res.json({ success: true, maskedEmail: maskEmailAddr(targetEmail) });
  } catch (err) {
    res.status(500).json({ error: err.message || 'Failed to send OTP' });
  }
});

function validateDob18Plus(rawDob) {
  const str = String(rawDob || '').trim();
  const m = /^(\d{4})-(\d{2})-(\d{2})$/.exec(str);
  if (!m) return { ok: false, error: 'Please enter a valid Date of Birth (YYYY-MM-DD).' };
  const y = parseInt(m[1], 10), mo = parseInt(m[2], 10), d = parseInt(m[3], 10);
  if (y < 1900 || mo < 1 || mo > 12 || d < 1 || d > 31) return { ok: false, error: 'Please enter a valid Date of Birth.' };
  const dt = new Date(y, mo - 1, d);
  if (dt.getFullYear() !== y || dt.getMonth() !== mo - 1 || dt.getDate() !== d) {
    return { ok: false, error: 'Please enter a valid calendar Date of Birth.' };
  }
  const today = new Date();
  if (dt > today) return { ok: false, error: 'Date of Birth cannot be in the future.' };
  let age = today.getFullYear() - y;
  const mDiff = (today.getMonth() + 1) - mo;
  if (mDiff < 0 || (mDiff === 0 && today.getDate() < d)) age--;
  if (age < 18) {
    return { ok: false, under18: true, error: 'Only 18+ users are allowed on YouSeries (TAMASHA).' };
  }
  return { ok: true, dob: str, age };
}

app.post('/api/signup', async (req, res) => {
  try {
    const { email, password, username, otp, dob, ageConfirm, securityQuestion, securityAnswer } = req.body || {};
    const cleanEmail = String(email || '').trim().toLowerCase();
    const cleanUser = String(username || '').trim().replace(/^@/, '');
    if (!cleanEmail || !password || !cleanUser) return res.status(400).json({ error: 'Username, email, and password are required.' });
    if (!/^[^\s@]+@[^\s@]+\.[^\s@]{2,}$/.test(cleanEmail)) return res.status(400).json({ error: 'Please enter a valid email address.' });
    if (password.length < 6) return res.status(400).json({ error: 'Password must be at least 6 characters.' });
    const dobCheck = validateDob18Plus(dob);
    if (!dobCheck.ok) return res.status(400).json({ error: dobCheck.error, under18: !!dobCheck.under18 });
    if (!securityQuestion || !securityAnswer || !String(securityAnswer).trim()) return res.status(400).json({ error: 'Security question and answer are required.' });
    if (!ageConfirm) return res.status(400).json({ error: 'You must confirm that you are 18+ and will follow community guidelines.' });

    const plat = (await storeTryReadJSON('platform-settings.json').catch(() => null)) || {};
    if (plat.signupsEnabled === false) return res.status(403).json({ error: 'New signups are temporarily paused.' });

    const users = await readUsers();
    if (users.find(u => (u.email || '').toLowerCase() === cleanEmail)) return res.status(400).json({ error: 'This email is already registered.' });
    if (users.find(u => (u.username || '').toLowerCase() === cleanUser.toLowerCase())) return res.status(400).json({ error: 'This username is already taken.' });

    // Strictly verify 6-digit Gmail OTP before creating the account
    const otpCheck = consumeValidOtp('signup', cleanEmail, otp);
    if (!otpCheck.ok) return res.status(otpCheck.status).json({ error: otpCheck.error });

    const passwordHash = await bcrypt.hash(password, 10);
    const securityAnswerHash = await bcrypt.hash(String(securityAnswer).trim().toLowerCase(), 10);
    const newUser = {
      id: Date.now().toString(36) + Math.random().toString(36).slice(2, 7),
      email: cleanEmail, username: cleanUser, passwordHash, otpVerified: true,
      dob: dobCheck.dob,
      securityQuestion, securityAnswerHash,
      usernameChanges: [], bio: '', website: '', following: [],
      createdAt: new Date().toISOString()
    };
    users.push(newUser);
    await writeUsers(users);
    sendAutoWelcomeDmIfEnabled(newUser).catch(() => {});

    const token = signToken(newUser, await startSession(req, newUser));
    activateAccountToken(req, res, newUser.id, token);
    res.json({ id: newUser.id, email: newUser.email, username: newUser.username });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/login', async (req, res) => {
  try {
    const rawId = String((req.body && (req.body.identifier || req.body.email)) || '').trim();
    const password = String((req.body && req.body.password) || '');
    if (!rawId || !password) return res.status(400).json({ error: 'Please enter your username/email and password.' });

    const users = await readUsers();
    const user = findUserByIdentifier(users, rawId);
    if (!user) return res.status(404).json({ error: 'No account found. Please create an account first.' });
    if (user.suspended) return res.status(403).json({ error: 'This account has been suspended for violating the community guidelines.' });
    if (user.deletionExecuteAt && Date.now() >= Number(user.deletionExecuteAt)) {
      await permanentlyPurgeUserAccount(user.id, { sendFinalEmail: true });
      return res.status(404).json({ error: 'This account has been permanently deleted after the 14-day timeline.' });
    }
    if (!user.passwordHash) return res.status(401).json({ error: 'No password set on this account. Please log in using Email OTP or reset your password.' });
    const ok = await bcrypt.compare(password, user.passwordHash);
    if (!ok) return res.status(401).json({ error: 'Incorrect password. Try again or log in with Email OTP.' });

    const token = signToken(user, await startSession(req, user));
    activateAccountToken(req, res, user.id, token);
    res.json({ id: user.id, email: user.email, username: user.username });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/auth/verify-otp', async (req, res) => {
  try {
    const rawId = String((req.body && (req.body.identifier || req.body.email)) || '').trim();
    const otp = String((req.body && req.body.otp) || '').replace(/[^0-9]/g, '').trim();
    if (!rawId || otp.length !== 6) return res.status(400).json({ error: 'Username/email and 6-digit OTP are required.' });

    const users = await readUsers();
    const user = findUserByIdentifier(users, rawId);
    if (!user) return res.status(404).json({ error: 'No account found. Please create an account first.' });
    if (user.suspended) return res.status(403).json({ error: 'This account has been suspended for violating community guidelines.' });
    if (user.deletionExecuteAt && Date.now() >= Number(user.deletionExecuteAt)) {
      await permanentlyPurgeUserAccount(user.id, { sendFinalEmail: true });
      return res.status(404).json({ error: 'This account has been permanently deleted after the 14-day timeline.' });
    }

    const otpCheck = consumeValidOtp('login', user.email.toLowerCase(), otp);
    if (!otpCheck.ok) return res.status(otpCheck.status).json({ error: otpCheck.error });

    const token = signToken(user, await startSession(req, user));
    activateAccountToken(req, res, user.id, token);
    res.json({ success: true, id: user.id, email: user.email, username: user.username });
  } catch (err) { res.status(500).json({ error: err.message || 'OTP verification failed' }); }
});

app.post('/api/auth/reset-password', async (req, res) => {
  try {
    const rawId = String((req.body && (req.body.identifier || req.body.email)) || '').trim();
    const method = String((req.body && req.body.method) || 'otp').toLowerCase();
    const oldPassword = String((req.body && req.body.oldPassword) || '');
    const otp = String((req.body && req.body.otp) || '').replace(/[^0-9]/g, '').trim();
    const newPassword = String((req.body && req.body.newPassword) || '');

    if (!rawId) return res.status(400).json({ error: 'Please enter your username or registered email.' });
    if (newPassword.length < 6) return res.status(400).json({ error: 'New password must be at least 6 characters.' });

    const users = await readUsers();
    const user = findUserByIdentifier(users, rawId);
    if (!user) return res.status(404).json({ error: 'No account found. Please create an account first.' });
    if (user.suspended) return res.status(403).json({ error: 'This account has been suspended.' });

    if (method === 'old_password') {
      if (!oldPassword) return res.status(400).json({ error: 'Please enter your old password.' });
      if (!user.passwordHash) return res.status(400).json({ error: 'No old password on this account. Please use Email OTP instead.' });
      const ok = await bcrypt.compare(oldPassword, user.passwordHash);
      if (!ok) return res.status(401).json({ error: 'Old password is incorrect.' });
    } else {
      const otpCheck = consumeValidOtp('reset', user.email.toLowerCase(), otp);
      if (!otpCheck.ok) return res.status(otpCheck.status).json({ error: otpCheck.error });
    }

    user.passwordHash = await bcrypt.hash(newPassword, 10);
    await writeUsers(users);
    const token = signToken(user, await startSession(req, user));
    activateAccountToken(req, res, user.id, token);
    res.json({ success: true, id: user.id, email: user.email, username: user.username });
  } catch (err) { res.status(500).json({ error: err.message || 'Password reset failed' }); }
});

app.post('/api/logout', async (req, res) => {
  const p = getUserFromReq(req);
  if (p && p.sid) await dropSessions(p.id, x => x !== p.sid);
  const rest = savedTokens(req).filter(t => {
    const pl = payloadOf(t);
    return pl && pl.id && (!p || pl.id !== p.id) && !suspendedIds.has(pl.id);
  });
  if (rest.length > 0) {
    const nextTok = rest[0];
    writeSaved(res, rest.slice(1));
    res.cookie('token', nextTok, { httpOnly: true, maxAge: 30 * 24 * 60 * 60 * 1000, sameSite: 'lax' });
  } else {
    writeSaved(res, []);
    res.clearCookie('token');
  }
  res.json({ success: true });
});

// Devices list and logout (Settings and Privacy → Devices)
app.get('/api/me/sessions', async (req, res) => {
  const p = getUserFromReq(req);
  if (!p) return res.status(401).json({ error: 'Log in' });
  const users = await readUsers();
  const u = users.find(x => x.id === p.id);
  const list = ((u && u.sessions) || []).map(x => ({ sid: x.sid, device: x.device, createdAt: x.createdAt, current: x.sid === p.sid }))
    .sort((a, b) => (b.current - a.current) || String(b.createdAt).localeCompare(String(a.createdAt)));
  res.json({ sessions: list });
});
app.post('/api/me/sessions/:sid/logout', async (req, res) => {
  const p = getUserFromReq(req);
  if (!p) return res.status(401).json({ error: 'Log in' });
  await dropSessions(p.id, x => x !== req.params.sid);
  if (req.params.sid === p.sid) res.clearCookie('token');
  res.json({ success: true, current: req.params.sid === p.sid });
});
app.post('/api/me/sessions/logout-others', async (req, res) => {
  const p = getUserFromReq(req);
  if (!p) return res.status(401).json({ error: 'Log in' });
  await dropSessions(p.id, x => x === p.sid);
  res.json({ success: true });
});

// ---------------- Google OAuth ----------------
function googleRedirectUri(req) {
  return `${req.protocol}://${req.get('host')}/api/auth/google/callback`;
}

app.get('/api/auth/google', (req, res) => {
  if (!GOOGLE_CLIENT_ID) return res.redirect('/login?error=google_not_configured');
  const params = new URLSearchParams({
    client_id: GOOGLE_CLIENT_ID,
    redirect_uri: googleRedirectUri(req),
    response_type: 'code',
    scope: 'openid email profile',
    prompt: 'select_account'
  });
  res.redirect(`https://accounts.google.com/o/oauth2/v2/auth?${params.toString()}`);
});

app.get('/api/auth/google/callback', async (req, res) => {
  try {
    const { code } = req.query;
    if (!code || !GOOGLE_CLIENT_ID || !GOOGLE_CLIENT_SECRET) throw new Error('Google login setup incomplete');

    const tokenRes = await fetch('https://oauth2.googleapis.com/token', {
      method: 'POST',
      headers: { 'Content-Type': 'application/x-www-form-urlencoded' },
      body: new URLSearchParams({
        code,
        client_id: GOOGLE_CLIENT_ID,
        client_secret: GOOGLE_CLIENT_SECRET,
        redirect_uri: googleRedirectUri(req),
        grant_type: 'authorization_code'
      })
    });
    const tokenData = await tokenRes.json();
    if (!tokenData.access_token) throw new Error('Google token exchange failed: ' + JSON.stringify(tokenData));

    const profileRes = await fetch('https://www.googleapis.com/oauth2/v3/userinfo', {
      headers: { Authorization: `Bearer ${tokenData.access_token}` }
    });
    const profile = await profileRes.json();
    if (!profile.email) throw new Error('Could not get email from Google');

    const users = await readUsers();
    let user = users.find(u => u.email.toLowerCase() === profile.email.toLowerCase());

    if (!user) {
      let baseUsername = (profile.name || profile.email.split('@')[0]).replace(/[^a-zA-Z0-9_]/g, '').toLowerCase() || 'user';
      let username = baseUsername, suffix = 1;
      while (users.find(u => u.username.toLowerCase() === username.toLowerCase())) { username = baseUsername + suffix; suffix++; }

      user = {
        id: Date.now().toString(36) + Math.random().toString(36).slice(2, 7),
        email: profile.email, username, passwordHash: null,
        authProvider: 'google', profileImage: null,
        securityQuestion: '', securityAnswerHash: '',
        usernameChanges: [], bio: '', website: '', following: [],
        createdAt: new Date().toISOString()
      };
      users.push(user);
      await writeUsers(users);
      sendAutoWelcomeDmIfEnabled(user).catch(() => {});
    }
    if (user.suspended) { res.redirect('/login?error=suspended'); return; }

    const token = signToken(user, await startSession(req, user));
    activateAccountToken(req, res, user.id, token);
    res.redirect('/');
  } catch (err) {
    console.error('Google auth error:', err);
    res.redirect('/login?error=google_failed');
  }
});

app.get('/api/me', async (req, res) => {
  let u = getUserFromReq(req);
  // If active token cookie was missing (e.g. returning from /login.html after stashing), restore the first valid saved account
  if (!u) {
    const validSaved = savedTokens(req).find(t => {
      const p = payloadOf(t);
      return p && p.id && !suspendedIds.has(p.id) && (!p.sid || !sessionsReady || sessionIndex.has(p.sid));
    });
    if (validSaved) {
      res.cookie('token', validSaved, { httpOnly: true, maxAge: 30 * 24 * 60 * 60 * 1000, sameSite: 'lax' });
      u = payloadOf(validSaved);
    }
  }
  // the token only holds id and username: add the blue tick status so the app knows this user is verified
  if (u && u.id) {
    try {
      const me = (await readUsers()).find(x => x.id === u.id);
      if (me) {
        const active = !!me.verified && (me.blueFree || !me.blueUntil || Date.now() < me.blueUntil);
        const isFounder = (me.email || '').toLowerCase() === 'sohailp541@gmail.com';
        const extras = await getPlatformExtras();
        if (me.deletionExecuteAt && Date.now() >= Number(me.deletionExecuteAt)) {
          await permanentlyPurgeUserAccount(me.id, { sendFinalEmail: true });
          res.clearCookie('token');
          return res.json(null);
        }
        const pendingDeletion = me.deletionExecuteAt ? {
          scheduledAt: me.deletionScheduledAt || null,
          executeAt: Number(me.deletionExecuteAt),
          reason: me.deletionReason || '',
          details: me.deletionDetails || '',
          daysRemaining: Math.max(1, Math.ceil((Number(me.deletionExecuteAt) - Date.now()) / (24 * 60 * 60 * 1000)))
        } : null;
        const isCotw = !!(extras.creatorOfWeek && extras.creatorOfWeek.userId === me.id);
        u = { ...u, verified: active, isAdmin: !!(me.isAdmin || isFounder), vipRing: me.vipRing || 'none', creatorPro: !!me.creatorPro, adVideoImpressions: Number(me.adVideoImpressions || 0), ghostStoryView: !!me.ghostStoryView, profileBg: me.profileBg || 'default', appTextStyle: me.appTextStyle || 'default', appTheme: me.appTheme || 'default', blueFree: !!me.blueFree, blueUntil: me.blueUntil || null, dob: me.dob || null, nominee: me.nominee || null, bioLinks: Array.isArray(me.bioLinks) ? me.bioLinks : [], closeFriendsCount: Array.isArray(me.closeFriends) ? me.closeFriends.length : 0, isCreatorOfWeek: isCotw, isPrivate: !!me.isPrivate, followRequestsCount: Array.isArray(me.followRequests) ? me.followRequests.length : 0, pendingDeletion };
      }
    } catch (e) { /* keep the token data */ }
  }
  res.json(u);
});

app.post('/api/me/dob', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const dobCheck = validateDob18Plus(req.body && req.body.dob);
    if (!dobCheck.ok) return res.status(400).json({ error: dobCheck.error, under18: !!dobCheck.under18 });
    const users = await readUsers();
    const u = users.find(x => x.id === currentUser.id);
    if (!u) return res.status(404).json({ error: 'User not found' });
    u.dob = dobCheck.dob;
    u.dobUpdatedAt = new Date().toISOString();
    await writeUsers(users);
    res.json({ success: true, dob: u.dob });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/me/data-export', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const [users, films, stories] = await Promise.all([
      readUsers(),
      readFilms().catch(() => []),
      readStories().catch(() => [])
    ]);
    const u = users.find(x => x.id === currentUser.id);
    if (!u) return res.status(404).json({ error: 'User not found' });
    const myPosts = films.filter(f => f.ownerId === u.id).map(f => ({
      id: f.id,
      title: f.title || '',
      type: f.type || 'film',
      uploadedAt: f.uploadedAt || null,
      views: f.views || 0,
      likes: f.likes || 0
    }));
    const myStoriesCount = stories.filter(st => st.ownerId === u.id).length;
    const followersCount = users.filter(x => Array.isArray(x.following) && x.following.includes(u.id)).length;
    res.json({
      exportedAt: new Date().toISOString(),
      platform: 'YouSeries (TAMASHA)',
      legalBasis: 'Digital Personal Data Protection Act, 2023 (Section 11 — Right to Access)',
      account: {
        id: u.id,
        username: u.username,
        email: u.email || '',
        dob: u.dob || null,
        createdAt: u.createdAt || null,
        bio: u.bio || '',
        website: u.website || '',
        isPrivate: !!u.isPrivate,
        verified: !!u.verified,
        permanentVerified: !!u.blueFree,
        verifiedUntil: u.blueUntil || null,
        nominee: u.nominee || null
      },
      activitySummary: {
        totalPosts: myPosts.length,
        totalStories: myStoriesCount,
        followers: followersCount,
        following: Array.isArray(u.following) ? u.following.length : 0,
        blockedUsers: Array.isArray(u.blockedUsers) ? u.blockedUsers.length : 0
      },
      posts: myPosts,
      thirdPartyProcessors: [
        'Cloudflare R2 (Media & Platform Data Storage)',
        'Render (Application Hosting)',
        'Brevo (Transactional Email Delivery)',
        'Groq AI & Tavily (Optional Ask AI Assistant)',
        'Google OAuth (Optional Google Sign-In)'
      ]
    });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/me/nominee', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const users = await readUsers();
    const u = users.find(x => x.id === currentUser.id);
    if (!u) return res.status(404).json({ error: 'User not found' });
    if (req.body && req.body.clear) {
      delete u.nominee;
      await writeUsers(users);
      return res.json({ success: true, nominee: null });
    }
    const name = String((req.body && req.body.name) || '').trim().slice(0, 80);
    const email = String((req.body && req.body.email) || '').trim().toLowerCase().slice(0, 120);
    const relation = String((req.body && req.body.relation) || '').trim().slice(0, 40);
    if (!name) return res.status(400).json({ error: 'Nominee full name is required.' });
    if (!/^[^\s@]+@[^\s@]+\.[^\s@]{2,}$/.test(email)) return res.status(400).json({ error: 'Please enter a valid nominee email address.' });
    u.nominee = { name, email, relation: relation || 'Family / Trusted Contact', updatedAt: new Date().toISOString() };
    await writeUsers(users);
    res.json({ success: true, nominee: u.nominee });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---------------- Multiple accounts on this site ----------------
// Other accounts are kept in a "saved_accounts" cookie (their login tokens). Switching swaps the active token.
function savedTokens(req) {
  try { const a = JSON.parse(req.cookies.saved_accounts || '[]'); return Array.isArray(a) ? a.filter(x => typeof x === 'string') : []; } catch (e) { return []; }
}
function writeSaved(res, list) {
  res.cookie('saved_accounts', JSON.stringify(list.slice(0, 5)), { httpOnly: true, maxAge: 30 * 24 * 60 * 60 * 1000, sameSite: 'lax' });
}
function payloadOf(tok) { try { return jwt.verify(tok, JWT_SECRET); } catch (e) { return null; } }
function activateAccountToken(req, res, newUserId, newToken) {
  const cur = getUserFromReq(req);
  let list = savedTokens(req).filter(t => {
    const p = payloadOf(t);
    return p && p.id && p.id !== newUserId && (!cur || p.id !== cur.id);
  });
  if (cur && req.cookies.token && cur.id !== newUserId) {
    list = [req.cookies.token, ...list];
  }
  writeSaved(res, list);
  res.cookie('token', newToken, { httpOnly: true, maxAge: 30 * 24 * 60 * 60 * 1000, sameSite: 'lax' });
}
app.get('/api/accounts', async (req, res) => {
  try {
    const cur = getUserFromReq(req);
    const users = await readUsers();
    const directUrl = makeDirectUrlCache();
    const buildAcc = async (id, fallbackUsername, isCurrent) => {
      const u = users.find(x => x.id === id);
      const avatarUrl = (u && u.profileImage) ? await directUrl(u.profileImage, u.avatarStorageProvider) : null;
      return {
        id,
        username: (u && u.username) || fallbackUsername || 'user',
        current: !!isCurrent,
        profileImage: avatarUrl || null,
        verified: !!(u && u.verified),
        roleBadge: (u && u.roleBadge) || null,
        vipRing: (u && u.vipRing) || 'none'
      };
    };
    const out = [];
    if (cur) out.push(await buildAcc(cur.id, cur.username, true));
    const seen = new Set(cur ? [cur.id] : []);
    for (const t of savedTokens(req)) {
      const p = payloadOf(t);
      if (!p || !p.id || seen.has(p.id) || suspendedIds.has(p.id)) continue;
      seen.add(p.id);
      out.push(await buildAcc(p.id, p.username, false));
    }
    res.json({ accounts: out });
  } catch (e) {
    res.json({ accounts: [] });
  }
});
// Backs up the current login in saved_accounts WITHOUT clearing the active token cookie,
// so pressing Back from /login.html never logs out the first account!
app.post('/api/accounts/stash', (req, res) => {
  const cur = getUserFromReq(req);
  let list = savedTokens(req);
  if (cur && req.cookies.token) list = [req.cookies.token, ...list.filter(t => payloadOf(t) && payloadOf(t).id !== cur.id)];
  writeSaved(res, list);
  res.json({ success: true });
});
// Makes a saved account the active one, and puts the current one aside
app.post('/api/accounts/switch', (req, res) => {
  const want = String((req.body && req.body.id) || '');
  const list = savedTokens(req);
  const target = list.find(t => { const p = payloadOf(t); return p && p.id === want && !suspendedIds.has(p.id); });
  if (!target) return res.status(404).json({ error: 'This account is not saved, log in again' });
  const cur = getUserFromReq(req);
  let rest = list.filter(t => t !== target);
  if (cur && req.cookies.token) rest = [req.cookies.token, ...rest.filter(t => payloadOf(t) && payloadOf(t).id !== cur.id)];
  writeSaved(res, rest);
  res.cookie('token', target, { httpOnly: true, maxAge: 30 * 24 * 60 * 60 * 1000, sameSite: 'lax' });
  res.json({ success: true });
});

app.get('/api/users/by-username/:username', async (req, res) => {
  try {
    const uname = String(req.params.username || '').toLowerCase();
    const users = await readUsers();
    const user = users.find(u => (u.username || '').toLowerCase() === uname);
    if (!user || user.deletionExecuteAt) return res.status(404).json({ error: 'User not found' });
    const directUrl = makeDirectUrlCache();
    res.json({
      id: user.id, username: user.username,
      profileImage: user.profileImage ? await directUrl(user.profileImage, user.avatarStorageProvider) : null
    });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/users/:id/public', async (req, res) => {
  try {
    const users = await readUsers();
    const user = users.find(u => u.id === req.params.id);
    const currentUser = getUserFromReq(req);
    if (!user || (user.deletionExecuteAt && (!currentUser || currentUser.id !== user.id))) return res.status(404).json({ error: 'User not found' });
    const me = currentUser ? users.find(u => u.id === currentUser.id) : null;
    if (currentUser && currentUser.id !== user.id) {
      if (!Array.isArray(user.profileViews)) user.profileViews = [];
      user.profileViews = user.profileViews.filter(v => v && v.userId !== currentUser.id);
      user.profileViews.push({ userId: currentUser.id, username: currentUser.username, viewedAt: new Date().toISOString() });
      if (user.profileViews.length > 60) user.profileViews = user.profileViews.slice(-60);
      writeUsers(users).catch(() => {});
    }
    const isFollowing = me && me.following ? me.following.includes(user.id) : false;
    const followersCount = users.filter(u => u.following && u.following.includes(user.id)).length;
    const followingCount = user.following ? user.following.length : 0;
    const defaultRole = ((user.email || '').toLowerCase() === 'sohailp541@gmail.com') ? '👑 Founder & CEO' : null;

    const convosForChan = await readConversations();
    const userChan = convosForChan.find(c => c.type === 'channel' && c.ownerId === user.id);
    const extras = await getPlatformExtras();
    const isCreatorOfWeek = !!(extras.creatorOfWeek && extras.creatorOfWeek.userId === user.id);
    const rawBioLinks = Array.isArray(user.bioLinks) ? user.bioLinks : (user.website ? [{ title: user.website.replace(/^https?:\/\//i, ''), url: user.website }] : []);
    res.json({
      id: user.id, username: user.username, bio: user.bio || '', website: user.website || '',
      bioLinks: rawBioLinks.slice(0, 5),
      isCreatorOfWeek,
      isCloseFriend: !!(me && Array.isArray(me.closeFriends) && me.closeFriends.includes(user.id)),
      verified: !!user.verified,
      vipRing: user.vipRing || 'none',
      profileBg: user.profileBg || 'default',
      creatorPro: !!user.creatorPro,
      channelId: userChan ? userChan.id : null,
      channelTitle: userChan ? userChan.title : null,
      channelMembersCount: userChan ? (userChan.participants || []).length : 0,
      channelIsMember: !!(userChan && currentUser && (userChan.participants || []).includes(currentUser.id)),
      roleBadge: user.roleBadge || defaultRole,
      note: activeNote(user),
      pinnedFilmIds: Array.isArray(user.pinnedFilmIds) ? user.pinnedFilmIds : [],
      profileImage: user.profileImage ? await makeDirectUrlCache()(user.profileImage, user.avatarStorageProvider) : null,
      followersCount, followingCount, isFollowing,
      isPrivate: !!user.isPrivate,
      isRequested: !!(currentUser && Array.isArray(user.followRequests) && user.followRequests.includes(currentUser.id)),
      canViewPosts: !user.isPrivate || (!!currentUser && currentUser.id === user.id) || isFollowing,
      showSensitiveContent: (user.showSensitiveContent !== false && !user.hideSensitiveContent),
      hideSensitiveContent: !(user.showSensitiveContent !== false && !user.hideSensitiveContent),
      online: isUserOnline(user),
      blocked: !!(me && me.blockedUsers && me.blockedUsers.includes(user.id)),
      restricted: !!(me && me.restrictedUsers && me.restrictedUsers.includes(user.id)),
      hasBlockedMe: !!(currentUser && user.blockedUsers && user.blockedUsers.includes(currentUser.id))
    });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/me/profile-views', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const users = await readUsers();
    const me = users.find(u => u.id === currentUser.id);
    if (!me) return res.status(404).json({ error: 'User not found' });
    const directUrl = makeDirectUrlCache();
    const now = Date.now(), d7 = 7 * 24 * 60 * 60 * 1000;
    const recent = (me.profileViews || []).filter(v => v && v.viewedAt && (now - new Date(v.viewedAt).getTime() < d7)).slice().reverse();
    const isVip = !!(me.verified || me.isAdmin);
    let visitors = [];
    if (isVip) {
      visitors = await Promise.all(recent.slice(0, 30).map(async v => {
        const u = users.find(x => x.id === v.userId);
        return {
          userId: v.userId,
          username: u ? u.username : (v.username || 'user'),
          verified: !!(u && u.verified),
          profileImage: (u && u.profileImage) ? await directUrl(u.profileImage, u.avatarStorageProvider) : null,
          viewedAt: v.viewedAt
        };
      }));
    }
    res.json({ count7d: recent.length, isLocked: !isVip, visitors });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/me/avatar', upload.single('avatar'), async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    if (!req.file) return res.status(400).json({ error: 'A photo file is required' });

    const ext = path.extname(req.file.originalname) || '.jpg';
    const key = `profiles/${currentUser.id}-${Date.now()}${ext}`;
    await storePutBuffer(readFileAsBuffer(req.file.path), key, req.file.mimetype);

    const users = await readUsers();
    const user = users.find(u => u.id === currentUser.id);
    if (!user) return res.status(404).json({ error: 'User not found' });
    const oldKey = user.profileImage;
    user.profileImage = key;
    user.avatarStorageProvider = r2On() ? 'r2' : 'gdrive';
    await writeUsers(users);
    if (oldKey && oldKey !== key) {
      storeDelete(oldKey).catch(() => {});
    }
    const directUrl = makeDirectUrlCache();
    const freshUrl = await directUrl(key, user.avatarStorageProvider);
    res.json({ profileImage: freshUrl || ('/media/avatar/' + currentUser.id + '?t=' + Date.now()) });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.delete('/api/me/avatar', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const users = await readUsers();
    const user = users.find(u => u.id === currentUser.id);
    if (!user) return res.status(404).json({ error: 'User not found' });
    if (user.profileImage) {
      await storeDelete(user.profileImage).catch(() => {});
      user.profileImage = null;
      await writeUsers(users);
    }
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/media/avatar/:id', async (req, res) => {
  try {
    const users = await readUsers();
    const user = users.find(u => u.id === req.params.id);
    if (!user || !user.profileImage) return res.status(404).send('Not found');
    return storeStream(user.profileImage, req, res);
  } catch (err) { res.status(500).send(err.message); }
});

app.put('/api/me/username', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const { username } = req.body;
    if (!username || !username.trim()) return res.status(400).json({ error: 'Username is required' });

    const users = await readUsers();
    const user = users.find(u => u.id === currentUser.id);
    if (!user) return res.status(404).json({ error: 'User not found' });

    if (users.find(u => u.id !== user.id && u.username.toLowerCase() === username.toLowerCase())) {
      return res.status(400).json({ error: 'This username is already taken' });
    }

    if (!user.usernameChanges) user.usernameChanges = [];
    const oneYearAgo = Date.now() - 365 * 24 * 60 * 60 * 1000;
    const changesThisYear = user.usernameChanges.filter(t => new Date(t).getTime() > oneYearAgo);
    if (changesThisYear.length >= 3) return res.status(400).json({ error: 'You can only change your username 3 times a year. Limit reached.' });

    const newUsername = username.trim();
    user.username = newUsername;
    user.usernameChanges.push(new Date().toISOString());
    await writeUsers(users);

    const films = await readFilms();
    let updated = false;
    films.forEach(f => {
      if (f.ownerId === user.id) { f.ownerUsername = newUsername; updated = true; }
      if (f.collaboratorId === user.id) { f.collaboratorUsername = newUsername; updated = true; }
      (f.comments || []).forEach(c => { if (c.userId === user.id) { c.name = newUsername; updated = true; } });
    });
    if (updated) await writeFilms(films);
    try {
      const stories = await readStories();
      let stUpdated = false;
      stories.forEach(s => { if (s.ownerId === user.id) { s.ownerUsername = newUsername; stUpdated = true; } });
      if (stUpdated) await writeStories(stories);
    } catch (e) {}

    const token = signToken(user, await startSession(req, user));
    res.cookie('token', token, { httpOnly: true, maxAge: 30 * 24 * 60 * 60 * 1000, sameSite: 'lax' });
    res.json({ username: user.username, changesLeft: 3 - changesThisYear.length - 1 });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.put('/api/me/password', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const { currentPassword, newPassword } = req.body;
    if (!newPassword) return res.status(400).json({ error: 'New password is required' });
    if (newPassword.length < 6) return res.status(400).json({ error: 'New password must be at least 6 characters' });

    const users = await readUsers();
    const user = users.find(u => u.id === currentUser.id);
    if (!user) return res.status(404).json({ error: 'User not found' });

    if (user.passwordHash) {
      if (!currentPassword) return res.status(400).json({ error: 'Current password is required' });
      const ok = await bcrypt.compare(currentPassword, user.passwordHash);
      if (!ok) return res.status(401).json({ error: 'Current password is incorrect' });
    }

    user.passwordHash = await bcrypt.hash(newPassword, 10);
    await writeUsers(users);
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.put('/api/me/security-question', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const { securityQuestion, securityAnswer } = req.body;
    if (!securityQuestion || !securityAnswer || !securityAnswer.trim()) return res.status(400).json({ error: 'Both the question and answer are required' });

    const users = await readUsers();
    const user = users.find(u => u.id === currentUser.id);
    if (!user) return res.status(404).json({ error: 'User not found' });

    user.securityQuestion = securityQuestion;
    user.securityAnswerHash = await bcrypt.hash(securityAnswer.trim().toLowerCase(), 10);
    await writeUsers(users);
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.put('/api/me/bio', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const { bio, website } = req.body;

    const users = await readUsers();
    const user = users.find(u => u.id === currentUser.id);
    if (!user) return res.status(404).json({ error: 'User not found' });

    user.bio = (bio || '').slice(0, 150);
    user.website = (website || '').slice(0, 100);
    if (Array.isArray(req.body.bioLinks)) {
      user.bioLinks = req.body.bioLinks
        .map(l => ({
          title: String((l && l.title) || '').trim().slice(0, 40),
          url: String((l && l.url) || '').trim().slice(0, 200)
        }))
        .filter(l => l.url.length > 0)
        .slice(0, 5);
      if (user.bioLinks.length > 0 && !website) {
        user.website = user.bioLinks[0].url.slice(0, 100);
      } else if (user.bioLinks.length === 0 && !website) {
        user.website = '';
      }
    } else if (user.website) {
      user.bioLinks = [{ title: user.website.replace(/^https?:\/\//i, '').slice(0, 40), url: user.website }];
    }
    const { vipRing } = req.body;
    if ((user.verified || user.isAdmin) && ['none', 'purple', 'gold', 'neon'].includes(vipRing)) {
      user.vipRing = vipRing;
    }
    await writeUsers(users);
    res.json({ bio: user.bio, website: user.website, bioLinks: user.bioLinks || [], vipRing: user.vipRing || 'none' });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---- Feature #1: Close Friends List API ----
app.get('/api/me/close-friends', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const users = await readUsers();
    const me = users.find(u => u.id === currentUser.id);
    if (!me) return res.status(404).json({ error: 'User not found' });
    const directUrl = makeDirectUrlCache();
    const cfSet = new Set(Array.isArray(me.closeFriends) ? me.closeFriends : []);
    const candidateIds = new Set([
      ...(me.following || []),
      ...users.filter(u => (u.following || []).includes(me.id)).map(u => u.id),
      ...cfSet
    ]);
    candidateIds.delete(me.id);
    const candidates = await Promise.all(Array.from(candidateIds).map(async uid => {
      const u = users.find(x => x.id === uid);
      if (!u || u.suspended) return null;
      return {
        id: u.id,
        username: u.username,
        verified: !!u.verified,
        profileImage: u.profileImage ? await directUrl(u.profileImage, u.avatarStorageProvider) : null,
        isCloseFriend: cfSet.has(u.id)
      };
    }));
    res.json({
      closeFriends: Array.from(cfSet),
      candidates: candidates.filter(Boolean).sort((a, b) => (b.isCloseFriend - a.isCloseFriend) || a.username.localeCompare(b.username))
    });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/me/close-friends', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const targetId = String((req.body && req.body.userId) || '').trim();
    if (!targetId || targetId === currentUser.id) return res.status(400).json({ error: 'Invalid user' });
    const users = await readUsers();
    const me = users.find(u => u.id === currentUser.id);
    if (!me) return res.status(404).json({ error: 'User not found' });
    if (!Array.isArray(me.closeFriends)) me.closeFriends = [];
    const idx = me.closeFriends.indexOf(targetId);
    let isCloseFriend = false;
    if (idx === -1) {
      me.closeFriends.push(targetId);
      isCloseFriend = true;
    } else {
      me.closeFriends.splice(idx, 1);
      isCloseFriend = false;
    }
    await writeUsers(users);
    res.json({ success: true, isCloseFriend, closeFriends: me.closeFriends });
  } catch (err) { res.status(500).json({ error: err.message }); }
});


app.post('/api/users/:id/follow', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    if (currentUser.id === req.params.id) return res.status(400).json({ error: 'You can\'t follow yourself' });

    const users = await readUsers();
    const me = users.find(u => u.id === currentUser.id);
    const target = users.find(u => u.id === req.params.id);
    if (!me || !target) return res.status(404).json({ error: 'User not found' });

    if (!me.following) me.following = [];
    if (!Array.isArray(target.followRequests)) target.followRequests = [];
    const idx = me.following.indexOf(target.id);
    let nowFollowing = false;
    let requested = false;
    if (idx === -1) {
      if (target.isPrivate) {
        const reqIdx = target.followRequests.indexOf(me.id);
        if (reqIdx === -1) {
          target.followRequests.push(me.id);
          requested = true;
          await notify(target.id, { type: 'follow', fromUserId: me.id, fromUsername: me.username, message: `🔒 @${me.username} requested to follow your private account` });
        } else {
          target.followRequests.splice(reqIdx, 1);
          requested = false;
        }
      } else {
        me.following.push(target.id); nowFollowing = true;
        await notify(target.id, { type: 'follow', fromUserId: me.id, fromUsername: me.username, message: `@${me.username} started following you` });
      }
    } else {
      me.following.splice(idx, 1); nowFollowing = false;
    }
    await writeUsers(users);

    const followersCount = users.filter(u => u.following && u.following.includes(target.id)).length;
    res.json({ following: nowFollowing, requested, followersCount });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/users/:id/block', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    if (currentUser.id === req.params.id) return res.status(400).json({ error: 'You can\'t block yourself' });

    const users = await readUsers();
    const me = users.find(u => u.id === currentUser.id);
    const target = users.find(u => u.id === req.params.id);
    if (!me || !target) return res.status(404).json({ error: 'User not found' });

    if (!me.blockedUsers) me.blockedUsers = [];
    const idx = me.blockedUsers.indexOf(target.id);
    let blocked;
    if (idx === -1) {
      me.blockedUsers.push(target.id); blocked = true;
      if (me.following) me.following = me.following.filter(id => id !== target.id);
      if (target.following) target.following = target.following.filter(id => id !== me.id);
    } else {
      me.blockedUsers.splice(idx, 1); blocked = false;
    }
    await writeUsers(users);
    res.json({ blocked });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/users/:id/restrict', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    if (currentUser.id === req.params.id) return res.status(400).json({ error: 'You can\'t restrict yourself' });

    const users = await readUsers();
    const me = users.find(u => u.id === currentUser.id);
    const target = users.find(u => u.id === req.params.id);
    if (!me || !target) return res.status(404).json({ error: 'User not found' });

    if (!me.restrictedUsers) me.restrictedUsers = [];
    const idx = me.restrictedUsers.indexOf(target.id);
    let restricted;
    if (idx === -1) { me.restrictedUsers.push(target.id); restricted = true; }
    else { me.restrictedUsers.splice(idx, 1); restricted = false; }
    await writeUsers(users);
    res.json({ restricted });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/users/:id/following', async (req, res) => {
  try {
    const users = await readUsers();
    const target = users.find(u => u.id === req.params.id);
    if (!target) return res.status(404).json({ error: 'User not found' });
    const currentUser = getUserFromReq(req);
    const me = currentUser ? users.find(u => u.id === currentUser.id) : null;
    const directUrl = makeDirectUrlCache();
    const list = await Promise.all((target.following || []).slice().reverse().map(async uid => {
      const u = users.find(x => x.id === uid);
      if (!u) return null;
      return {
        id: u.id, username: u.username,
        verified: !!u.verified,
        profileImage: u.profileImage ? await directUrl(u.profileImage, u.avatarStorageProvider) : null,
        isFollowing: !!(me && me.following && me.following.includes(u.id)),
        isMe: !!(currentUser && currentUser.id === u.id)
      };
    }));
    res.json({ users: list.filter(Boolean) });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/users/:id/followers', async (req, res) => {
  try {
    const users = await readUsers();
    const target = users.find(u => u.id === req.params.id);
    if (!target) return res.status(404).json({ error: 'User not found' });
    const currentUser = getUserFromReq(req);
    const me = currentUser ? users.find(u => u.id === currentUser.id) : null;
    const directUrl = makeDirectUrlCache();
    const followers = users.filter(u => u.following && u.following.includes(target.id));
    const list = await Promise.all(followers.slice().reverse().map(async u => ({
      id: u.id, username: u.username,
      verified: !!u.verified,
      profileImage: u.profileImage ? await directUrl(u.profileImage, u.avatarStorageProvider) : null,
      isFollowing: !!(me && me.following && me.following.includes(u.id)),
      isMe: !!(currentUser && currentUser.id === u.id)
    })));
    res.json({ users: list });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/me/followers/:id/remove', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const users = await readUsers();
    const follower = users.find(u => u.id === req.params.id);
    if (!follower) return res.status(404).json({ error: 'User not found' });
    if (Array.isArray(follower.following)) {
      follower.following = follower.following.filter(id => id !== currentUser.id);
      await writeUsers(users);
    }
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/forgot-password/question', async (req, res) => {
  try {
    const { email } = req.body;
    const users = await readUsers();
    const user = users.find(u => u.email.toLowerCase() === (email || '').toLowerCase());
    if (!user) return res.status(404).json({ error: 'This email is not registered' });
    res.json({ securityQuestion: user.securityQuestion });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/forgot-password/reset', async (req, res) => {
  try {
    const { email, securityAnswer, newPassword } = req.body;
    if (!newPassword || newPassword.length < 6) return res.status(400).json({ error: 'New password must be at least 6 characters' });
    const users = await readUsers();
    const user = users.find(u => u.email.toLowerCase() === (email || '').toLowerCase());
    if (!user) return res.status(404).json({ error: 'This email is not registered' });

    const ok = await bcrypt.compare((securityAnswer || '').trim().toLowerCase(), user.securityAnswerHash);
    if (!ok) return res.status(401).json({ error: 'Security answer is incorrect' });

    user.passwordHash = await bcrypt.hash(newPassword, 10);
    await writeUsers(users);
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/claim-existing-films', async (req, res) => {
  try {
    const user = getUserFromReq(req);
    if (!user) return res.status(401).json({ error: 'Login required' });
    const films = await readFilms();
    let count = 0;
    films.forEach(f => { if (!f.ownerId) { f.ownerId = user.id; f.ownerUsername = user.username; count++; } });
    await writeFilms(films);
    res.json({ claimed: count });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ===================== FILMS ROUTES =====================

app.get('/api/films', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    const ckey = (currentUser ? currentUser.id : 'anon') + '|' + feedVer;
    const hit = feedCache.get(ckey);
    if (hit && Date.now() - hit.at < FEED_CACHE_MS) return res.json(hit.out);
    const films = await readFilms();
    const users = await readUsers();
    const userById = new Map(users.map(u => [u.id, u]));
    const me = currentUser ? users.find(u => u.id === currentUser.id) : null;
    const hideSensitive = me ? (me.showSensitiveContent === false || me.hideSensitiveContent === true) : false;
    const myBlocked = (me && me.blockedUsers) || [];
    const myNotInterested = new Set((me && Array.isArray(me.notInterestedFilmIds)) ? me.notInterestedFilmIds.map(String) : []);
    const directUrl = makeDirectUrlCache();

    const nowMs = Date.now();
    const out = await Promise.all(films
      .filter(f => !(f.pendingReview && !(currentUser && f.ownerId === currentUser.id)))
      .filter(f => !(f.publishAt && new Date(f.publishAt).getTime() > nowMs))
      .filter(f => !(f.isPrivate && !(currentUser && f.ownerId === currentUser.id)))
      .filter(f => !(hideSensitive && f.isSensitive))
      .filter(f => !myBlocked.includes(f.ownerId))
      .filter(f => !myNotInterested.has(String(f.id)))
      .filter(f => {
        const owner = userById.get(f.ownerId);
        if (owner && owner.deletionExecuteAt) return false;
        if (owner && owner.shadowbanned && !(currentUser && currentUser.id === owner.id)) return false;
        if (owner && owner.isPrivate) {
          const isOwn = !!(currentUser && currentUser.id === owner.id);
          const isFol = !!(me && Array.isArray(me.following) && me.following.includes(owner.id));
          if (!isOwn && !isFol) return false;
        }
        return !(owner && owner.blockedUsers && me && owner.blockedUsers.includes(me.id));
      })
      .map(async f => {
        const owner = userById.get(f.ownerId);
        const ownerAvatarUrl = owner && owner.profileImage ? await directUrl(owner.profileImage, owner.avatarStorageProvider) : null;
        const ownerRestricted = (owner && owner.restrictedUsers) || [];
        const isThisFilmOwner = isFilmOwnerOrCollab(f, me && me.id);
        const visibleComments = (f.comments || []).filter(c => {
          if (c.hidden && !isThisFilmOwner) return false;
          if (!isThisFilmOwner && ownerRestricted.includes(c.userId) && !(me && me.id === c.userId)) return false;
          return true;
        });
        const enrichedComments = await Promise.all(visibleComments.map(async c => {
          const cUser = users.find(u => u.id === c.userId);
          const cAvatarUrl = cUser && cUser.profileImage ? await directUrl(cUser.profileImage, cUser.avatarStorageProvider) : null;
          return { ...c, name: cUser ? cUser.username : c.name, profileImage: cAvatarUrl, verified: !!(cUser && cUser.verified) };
        }));
        const videoUrl = f.type !== 'photo' && f.videoFile ? await directUrl(f.videoFile, f.storageProvider) : null;
        const posterUrl = f.posterFile ? await directUrl(f.posterFile, f.storageProvider) : null;
        const collabUser = (f.collabStatus === 'accepted' && f.collaboratorId) ? userById.get(f.collaboratorId) : null;
        const collabAvatarUrl = collabUser && collabUser.profileImage ? await directUrl(collabUser.profileImage, collabUser.avatarStorageProvider) : null;
        const ownerDefaultRole = (owner && (owner.email || '').toLowerCase() === 'sohailp541@gmail.com') ? '👑 Founder & CEO' : null;
        const pExtras = platformExtrasCache.data || {};
        const ownerIsCotw = !!(pExtras.creatorOfWeek && owner && pExtras.creatorOfWeek.userId === owner.id);
        return {
          ...f, comments: enrichedComments,
          ownerCreatorOfWeek: ownerIsCotw,
          videoUrl, posterUrl,
          slideUrls: await buildSlideUrls(f, directUrl),
          ownerVerified: !!(owner && owner.verified),
          ownerVipRing: (owner && owner.vipRing) || 'none',
          ownerRoleBadge: (owner && owner.roleBadge) || ownerDefaultRole,
          ownerProfileImage: ownerAvatarUrl,
          collaboratorProfileImage: collabAvatarUrl,
          views: Math.max(f.views || 0, (f.viewedBy || []).length, f.likes || 0),
          adminBoosted: !!f.adminBoosted,
          isFollowing: !!(me && me.following && me.following.includes(f.ownerId))
        };
      }));
    // Instagram-Grade Multi-Signal "For You" Recommendation Algorithm v2
    // Pillars: (1) Watch Retention & Rewatches, (2) Viral Shares/Saves/Engagement Rate,
    // (3) Personal Interest Graph (Genre/Language/Hashtags/Audio/Format/Creator),
    // (4) New-Post Testing Funnel + Freshness Decay, (5) Unseen Boost, (6) Creator Diversity Pass
    const ip = (me && me.interestProfile) ? me.interestProfile : null;
    const nowRank = Date.now();
    out.forEach(item => {
      let score = 0;
      if (item.adminBoosted) score += 60;

      // 1. Watch Retention, Completion & Rewatch Rate (No. 1 Signal)
      const samples = Math.max(0, Number(item.watchSamples) || 0);
      const totalWatch = Math.max(0, Number(item.watchSeconds) || 0);
      const dur = Math.max(0, Number(item.durationSeconds) || 0);
      const completions = Math.max(0, Number(item.completions) || 0);
      const rewatches = Math.max(0, Number(item.rewatches) || 0);
      const skips = Math.max(0, Number(item.skips) || 0);
      if (samples >= 1) {
        const avgWatch = totalWatch / samples;
        const retention = dur > 0 ? Math.min(1.5, avgWatch / dur) : Math.min(1.2, avgWatch / 25);
        const compRate = Math.min(1, completions / samples);
        const rewatchRate = Math.min(1.5, rewatches / samples);
        const skipRate = Math.min(1, skips / samples);
        const confidence = Math.min(1, samples / 5); // ramp up as sample size grows
        score += (retention * 16 + compRate * 12 + rewatchRate * 14 - skipRate * 14) * confidence;
      }

      // 2. Viral Shares (DM Sends) + Saves + Comments + Likes (Rate + Volume)
      const views = Math.max(1, Number(item.views) || 1);
      const shares = Number(item.shares) || 0;
      const saves = Array.isArray(item.savedBy) ? item.savedBy.length : 0;
      const commentsCnt = Array.isArray(item.comments) ? item.comments.length : 0;
      const likes = Number(item.likes) || 0;
      const weightedEng = shares * 8 + saves * 6 + commentsCnt * 4 + likes * 2.5;
      const engRate = Math.min(2.5, weightedEng / Math.max(8, views));
      score += Math.min(20, engRate * 10) + Math.min(16, Math.log10(1 + weightedEng + views * 0.15) * 5);

      // 3. Personal Interest Graph (Logged-in users)
      if (me) {
        const gKey = String(item.genre || '').trim().toLowerCase();
        const lKey = String(item.language || '').trim().toLowerCase();
        const tKey = String(item.type || 'film').trim().toLowerCase();
        const aKey = String(item.audioSourceId || item.songTitle || item.audioTitle || '').trim().toLowerCase().slice(0, 40);
        if (ip) {
          if (gKey && ip.genres && ip.genres[gKey]) score += Math.min(32, Number(ip.genres[gKey]) * 3.2);
          if (lKey && ip.languages && ip.languages[lKey]) score += Math.min(24, Number(ip.languages[lKey]) * 2.6);
          if (tKey && ip.types && ip.types[tKey]) score += Math.min(12, Number(ip.types[tKey]) * 1.2);
          if (aKey && ip.audios && ip.audios[aKey]) score += Math.min(16, Number(ip.audios[aKey]) * 2.2);
          if (Array.isArray(item.hashtags) && ip.hashtags) {
            let hScore = 0;
            for (const ht of item.hashtags) {
              const hk = String(ht || '').replace(/^#/, '').toLowerCase();
              if (hk && ip.hashtags[hk]) hScore += Number(ip.hashtags[hk]) * 2.5;
            }
            score += Math.min(26, hScore);
          }
          if (item.ownerId && ip.creators && ip.creators[item.ownerId]) {
            score += Math.min(22, Number(ip.creators[item.ownerId]) * 2.2);
          }
        }
        if (item.isFollowing) score += 9;
        const alreadyViewed = Array.isArray(item.viewedBy) && item.viewedBy.includes(me.id);
        if (!alreadyViewed) score += 12;
      }

      // 4. Freshness Decay + New-Post Testing Funnel (gives new uploads a fair test batch)
      const ageHrs = item.uploadedAt ? Math.max(0, (nowRank - new Date(item.uploadedAt).getTime()) / 3600000) : 9999;
      if (ageHrs <= 6 && views < 25) score += 14; // New Creator Test-Batch Boost
      if (ageHrs <= 24) score += 18;
      else if (ageHrs <= 72) score += 11;
      else if (ageHrs <= 168) score += 5;
      else if (ageHrs <= 720) score += 1;

      item.forYouScore = Math.round(score * 10) / 10;
    });

    out.sort((a, b) => (b.forYouScore || 0) - (a.forYouScore || 0));

    // 5. Creator Diversity Pass: avoid >2 consecutive posts from the same creator (except adminBoosted)
    if (out.length > 3) {
      const diversified = [];
      const pool = out.slice();
      while (pool.length) {
        let pickIdx = 0;
        const n = diversified.length;
        if (n >= 2) {
          const prev1 = diversified[n - 1].ownerId;
          const prev2 = diversified[n - 2].ownerId;
          if (prev1 && prev1 === prev2 && !pool[0].adminBoosted && pool[0].ownerId === prev1) {
            const altIdx = pool.findIndex(x => x.ownerId !== prev1);
            if (altIdx > 0 && altIdx <= 8) pickIdx = altIdx;
          }
        }
        diversified.push(pool.splice(pickIdx, 1)[0]);
      }
      out.length = 0;
      out.push(...diversified);
    }
    feedCache.set(ckey, { at: Date.now(), out });
    if (feedCache.size > 300) feedCache.delete(feedCache.keys().next().value);
    res.json(out);
  } catch (err) { res.status(500).json({ error: err.message }); }
});

async function markCollabInviteResolved(userId, ownerId, filmId, filmTitle, status) {
  try {
    let notifs = (await storeTryReadJSON('notifications.json')) || [];
    let changed = false;
    if (status === 'declined') {
      const before = notifs.length;
      notifs = notifs.filter(n => !(n.type === 'collab_invite' && String(n.filmId) === String(filmId) && n.userId === userId));
      if (notifs.length !== before) changed = true;
    } else {
      notifs.forEach(n => {
        if (n.type === 'collab_invite' && String(n.filmId) === String(filmId) && n.userId === userId) {
          n.type = 'collab_accepted';
          n.read = true;
          n.message = `🤝 You accepted the collab invite on "${filmTitle || 'Post'}"`;
          changed = true;
        }
      });
    }
    if (changed) await storeWriteJSON('notifications.json', notifs);
  } catch (e) {}
  try {
    if (userId && ownerId) {
      const cid = conversationIdFor(userId, ownerId);
      const msgs = await readChatMessages(cid);
      let mChanged = false;
      msgs.forEach(m => {
        if (m.type === 'collab_invite' && String(m.shortId) === String(filmId)) {
          m.collabStatus = status;
          m.editedAt = new Date().toISOString();
          mChanged = true;
        }
      });
      if (mChanged) await writeChatMessages(cid, msgs);
    }
  } catch (e) {}
}

app.post('/api/films/:id/collab/accept', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const films = await readFilms();
    const f = films.find(x => x.id === req.params.id);
    if (!f || f.collaboratorId !== currentUser.id) return res.status(404).json({ error: 'Invite not found' });
    f.collabStatus = 'accepted';
    await writeFilms(films);
    await markCollabInviteResolved(currentUser.id, f.ownerId, f.id, f.title, 'accepted');
    await notify(f.ownerId, { type: 'collab_accepted', fromUserId: currentUser.id, fromUsername: currentUser.username, filmId: f.id, message: `@${currentUser.username} accepted the collab on "${f.title}"` });
    res.json({ success: true, collabStatus: 'accepted' });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/films/:id/collab/decline', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const films = await readFilms();
    const f = films.find(x => x.id === req.params.id);
    if (!f || !f.collaboratorId) return res.status(404).json({ error: 'Collab not found' });
    if (f.collaboratorId !== currentUser.id && f.ownerId !== currentUser.id) return res.status(403).json({ error: 'You don\'t have permission' });
    const oldCollabId = f.collaboratorId;
    delete f.collaboratorId; delete f.collaboratorUsername; delete f.collabStatus;
    await writeFilms(films);
    await markCollabInviteResolved(oldCollabId, f.ownerId, f.id, f.title, 'declined');
    res.json({ success: true, collabStatus: 'declined' });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/users/search', async (req, res) => {
  try {
    const q = String(req.query.q || '').trim().replace(/^@/, '').toLowerCase();
    if (!q) return res.json({ users: [] });
    const currentUser = getUserFromReq(req);
    const users = await readUsers();
    const me = currentUser ? users.find(u => u.id === currentUser.id) : null;
    const directUrl = makeDirectUrlCache();
    const hits = users
      .filter(u => !u.deletionExecuteAt)
      .filter(u => u.username && u.username.toLowerCase().includes(q))
      .filter(u => !(me && (me.blockedUsers || []).includes(u.id)) && !(me && (u.blockedUsers || []).includes(me.id)))
      .sort((a, b) => (a.username.toLowerCase().startsWith(q) ? 0 : 1) - (b.username.toLowerCase().startsWith(q) ? 0 : 1))
      .slice(0, 10);
    const out = await Promise.all(hits.map(async u => ({
      id: u.id, username: u.username, verified: !!u.verified,
      profileImage: u.profileImage ? await directUrl(u.profileImage, u.avatarStorageProvider) : null
    })));
    res.json({ users: out });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/films/:id/collab', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const films = await readFilms();
    const f = films.find(x => x.id === req.params.id);
    if (!f) return res.status(404).json({ error: 'Post not found' });
    if (f.ownerId !== currentUser.id) return res.status(403).json({ error: 'Only the post owner can set the collab' });

    const raw = String(req.body.username || '').trim().replace(/^@/, '');
    if (!raw) {
      delete f.collaboratorId; delete f.collaboratorUsername; delete f.collabStatus;
      await writeFilms(films);
      return res.json({ collabStatus: null });
    }
    const users = await readUsers();
    const target = users.find(u => (u.username || '').toLowerCase() === raw.toLowerCase());
    if (!target) return res.status(404).json({ error: 'This username was not found' });
    if (target.id === currentUser.id) return res.status(400).json({ error: 'You cannot collab with yourself' });
    if ((target.blockedUsers || []).includes(currentUser.id)) return res.status(403).json({ error: 'You cannot invite this user' });

    f.collaboratorId = target.id; f.collaboratorUsername = target.username; f.collabStatus = 'pending';
    await writeFilms(films);
    await notifyCollabInvite(f, currentUser);
    res.json({ collabStatus: 'pending', collaboratorId: target.id, collaboratorUsername: target.username });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/users/lookup/:username', async (req, res) => {
  try {
    const uname = String(req.params.username || '').replace(/^@/, '').toLowerCase();
    const u = (await readUsers()).find(x => (x.username || '').toLowerCase() === uname);
    if (!u || u.deletionExecuteAt) return res.status(404).json({ error: 'User not found' });
    res.json({ id: u.id, username: u.username });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/hashtags/:tag', async (req, res) => {
  try {
    const tag = String(req.params.tag || '').toLowerCase().replace(/^#/, '');
    const films = await readFilms();
    const users = await readUsers();
    const currentUser = getUserFromReq(req);
    const me = currentUser ? users.find(u => u.id === currentUser.id) : null;
    const myBlocked = (me && me.blockedUsers) || [];
    const directUrl = makeDirectUrlCache();

    const nowMs = Date.now();
    const matches = films
      .filter(f => !(f.pendingReview && !(currentUser && f.ownerId === currentUser.id)))
      .filter(f => !(f.publishAt && new Date(f.publishAt).getTime() > nowMs))
      .filter(f => getFilmHashtags(f).includes(tag) && !myBlocked.includes(f.ownerId));
    const out = await Promise.all(matches.map(async f => ({
      id: f.id, title: f.title, type: f.type, ownerId: f.ownerId,
      posterUrl: f.posterFile ? await directUrl(f.posterFile, f.storageProvider) : null,
      videoUrl: f.type !== 'photo' && f.videoFile ? await directUrl(f.videoFile, f.storageProvider) : null,
      videoUrlLow: f.type !== 'photo' && f.lowVideoFile ? await directUrl(f.lowVideoFile, f.storageProvider) : null,
      isCarousel: Array.isArray(f.slides) && f.slides.length > 1,
      views: f.views || 0, likes: f.likes || 0
    })));
    res.json({ tag, count: out.length, films: out });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/films/:id', async (req, res) => {
  try {
    const films = await readFilms();
    const f = films.find(x => x.id === req.params.id);
    if (!f) return res.status(404).json({ error: 'Film not found' });
    const currentUser = getUserFromReq(req);
    const isFilmOwner = isFilmOwnerOrCollab(f, currentUser && currentUser.id);
    const users = await readUsers();
    const me = currentUser ? users.find(u => u.id === currentUser.id) : null;
    const owner = users.find(u => u.id === f.ownerId);
    if (owner && owner.deletionExecuteAt && !isFilmOwner) return res.status(404).json({ error: 'Film not found' });
    if (owner && owner.isPrivate && !isFilmOwner) {
      const isFol = !!(me && Array.isArray(me.following) && me.following.includes(owner.id));
      if (!isFol) return res.status(403).json({ error: 'This post belongs to a private account' });
    }
    const ownerRestricted = (owner && owner.restrictedUsers) || [];
    const directUrl = makeDirectUrlCache();
    const ownerAvatarUrl = owner && owner.profileImage ? await directUrl(owner.profileImage, owner.avatarStorageProvider) : null;
    const visibleComments = (f.comments || []).filter(c => {
      if (c.hidden && !isFilmOwner) return false;
      if (!isFilmOwner && ownerRestricted.includes(c.userId) && !(currentUser && currentUser.id === c.userId)) return false;
      return true;
    });
    const enrichedComments = await Promise.all(visibleComments.map(async c => {
      const cUser = users.find(u => u.id === c.userId);
      const cAvatarUrl = cUser && cUser.profileImage ? await directUrl(cUser.profileImage, cUser.avatarStorageProvider) : null;
      return { ...c, name: cUser ? cUser.username : c.name, profileImage: cAvatarUrl, verified: !!(cUser && cUser.verified) };
    }));
    res.json({
      ...f,
      views: Math.max(f.views || 0, (f.viewedBy || []).length, f.likes || 0),
      comments: enrichedComments,
      videoUrl: f.type !== 'photo' && f.videoFile ? await directUrl(f.videoFile, f.storageProvider) : null,
      posterUrl: f.posterFile ? await directUrl(f.posterFile, f.storageProvider) : null,
      slideUrls: await buildSlideUrls(f, directUrl),
      ownerVerified: !!(owner && owner.verified),
      ownerVipRing: (owner && owner.vipRing) || 'none',
      ownerRoleBadge: (owner && owner.roleBadge) || ((owner && (owner.email || '').toLowerCase() === 'sohailp541@gmail.com') ? '👑 Founder & CEO' : null),
      ownerProfileImage: ownerAvatarUrl,
      collaboratorProfileImage: (f.collabStatus === 'accepted' && f.collaboratorId) ? (await (async () => { const cu = users.find(u => u.id === f.collaboratorId); return (cu && cu.profileImage) ? await directUrl(cu.profileImage, cu.avatarStorageProvider) : null; })()) : null,
      isFollowing: !!(me && me.following && me.following.includes(f.ownerId))
    });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---- YouTube-Style Real Data Saver (360p) On-Demand Transcoder (Render 512MB RAM Safe) ----
let dataSaverBusy = false;
app.post('/api/films/:id/data-saver', async (req, res) => {
  try {
    const films = await readFilms();
    const f = films.find(x => x.id === req.params.id);
    if (!f || !f.videoFile || f.type === 'photo') return res.status(404).json({ error: 'Video not found' });
    const directUrl = makeDirectUrlCache();
    if (f.lowVideoFile) {
      return res.json({ videoUrlLow: await directUrl(f.lowVideoFile, f.storageProvider), ready: true });
    }
    if (dataSaverBusy) {
      return res.json({ videoUrlLow: null, busy: true, message: 'Another video is optimizing right now, using original stream.' });
    }
    dataSaverBusy = true;
    const tmpBase = path.join(os.tmpdir(), 'ds-' + String(f.id).replace(/[^A-Za-z0-9]/g, '') + '-' + Date.now());
    const inPath = tmpBase + (path.extname(String(f.videoFile)) || '.mp4');
    const outPath = tmpBase + '-360p.mp4';
    try {
      const buf = await gdGetByKey(f.videoFile);
      if (!buf || buf.length > 60 * 1024 * 1024) {
        return res.json({ videoUrlLow: null, reason: 'file_too_large_for_free_ram' });
      }
      fs.writeFileSync(inPath, buf);
      await runFfmpegBin([
        '-y', '-i', inPath,
        '-threads', '1',
        '-vf', 'scale=-2:min(360\,ih)',
        '-c:v', 'libx264', '-preset', 'ultrafast', '-crf', '30',
        '-c:a', 'aac', '-b:a', '64k',
        '-movflags', '+faststart',
        outPath
      ]);
      if (!fs.existsSync(outPath)) return res.json({ videoUrlLow: null, reason: 'encode_failed' });
      const outBuf = fs.readFileSync(outPath);
      if (outBuf.length >= buf.length * 0.92) {
        return res.json({ videoUrlLow: null, reason: 'already_compact' });
      }
      const lowKey = `videos/low-${f.id}.mp4`;
      await storePutBuffer(outBuf, lowKey, 'video/mp4');
      const freshFilms = await readFilms();
      const tf = freshFilms.find(x => x.id === f.id);
      if (tf) {
        tf.lowVideoFile = lowKey;
        await writeFilms(freshFilms);
      }
      return res.json({ videoUrlLow: await directUrl(lowKey, 'r2'), ready: true, savedPct: Math.round((1 - outBuf.length / buf.length) * 100) });
    } finally {
      dataSaverBusy = false;
      try { if (fs.existsSync(inPath)) fs.unlinkSync(inPath); } catch (e) {}
      try { if (fs.existsSync(outPath)) fs.unlinkSync(outPath); } catch (e) {}
    }
  } catch (err) {
    dataSaverBusy = false;
    res.json({ videoUrlLow: null, error: err.message });
  }
});

app.get('/media/video/:id', async (req, res) => {
  try {
    const films = await readFilms();
    const f = films.find(x => x.id === req.params.id);
    if (!f || !f.videoFile) return res.status(404).send('Not found');
    return storeStream(f.videoFile, req, res);
  } catch (err) { res.status(500).send(err.message); }
});

app.get('/media/poster/:id', async (req, res) => {
  try {
    const films = await readFilms();
    const f = films.find(x => x.id === req.params.id);
    if (!f) return res.status(404).send('Not found');
    const slide0 = Array.isArray(f.slides) && f.slides[0] ? f.slides[0] : null;
    const key = f.posterFile || (slide0 && slide0.mediaType === 'photo' ? slide0.key : null);
    if (!key) return res.status(404).send('Not found');
    return storeStream(key, req, res);
  } catch (err) { res.status(500).send(err.message); }
});

app.post('/api/films', (req, res, next) => {
  req.currentUser = getUserFromReq(req);
  if (!req.currentUser && !isAdminBasicAuth(req)) return res.status(401).json({ error: 'Please log in to upload' });
  next();
}, upload.fields([{ name: 'video', maxCount: 1 }, { name: 'poster', maxCount: 1 }, { name: 'photo', maxCount: 1 }]), async (req, res) => {
  try {
    const { title, year, language, genre, description, type, isSensitive } = req.body;
    if (!title) return res.status(400).json({ error: 'A title is required' });
    if (!isAdminBasicAuth(req) && await findBannedWord((title || '') + ' ' + (description || ''))) return res.status(400).json({ error: 'Title ya description me aisa shabd hai jo allowed nahi hai' });

    const id = Date.now().toString(36) + Math.random().toString(36).slice(2, 7);

    if (type === 'photo') {
      if (!req.files || !req.files.photo) return res.status(400).json({ error: 'A photo file is required' });
      const photoFile = req.files.photo[0];
      const photoBuf = readFileAsBuffer(photoFile.path);
      const photoHash = crypto.createHash('sha256').update(photoBuf).digest('hex');
      const films = await readFilms();
      const uploaderId = req.currentUser ? req.currentUser.id : 'admin';
      if (!isAdminBasicAuth(req) && films.some(f => f.mediaHash && f.mediaHash === photoHash && f.ownerId !== uploaderId)) {
        await recordDuplicateBlock().catch(() => {});
        return res.status(409).json({ error: 'Duplicate content detected: This exact photo was already uploaded by another creator on YouSeries. Please upload original content.' });
      }
      const photoKey = `posters/${id}${path.extname(photoFile.originalname)}`;
      await storePutBuffer(photoBuf, photoKey, photoFile.mimetype);

      const newFilm = {
        id, title, year: year || '', language: language || '', genre: genre || '',
        description: description || '', videoFile: null, posterFile: photoKey, type: 'photo', mediaHash: photoHash,
        isSensitive: toBool(isSensitive),
        hashtags: extractHashtags(title + ' ' + (description || '')),
        storageProvider: 'gdrive',
        ownerId: req.currentUser ? req.currentUser.id : 'admin',
        ownerUsername: req.currentUser ? req.currentUser.username : 'YouSeries',
        views: 0, likes: 0, comments: [], uploadedAt: new Date().toISOString()
      };
      const attachedPhotoSong = await pickSong(req.body, 'photo');
      if (attachedPhotoSong) newFilm.song = attachedPhotoSong;
      await decorateNewFilm(newFilm, req.body, req.currentUser);
      films.unshift(newFilm);
      await writeFilms(films);
      await notifyCollabInvite(newFilm, req.currentUser);
      return res.status(201).json(newFilm);
    }

    if (!req.files || !req.files.video) return res.status(400).json({ error: 'A video file is required' });

    const videoFile = req.files.video[0];
    const videoBuf = fs.readFileSync(videoFile.path);
    const videoHash = crypto.createHash('sha256').update(videoBuf).digest('hex');
    const films = await readFilms();
    const vUploaderId = req.currentUser ? req.currentUser.id : 'admin';
    if (!isAdminBasicAuth(req) && films.some(f => f.mediaHash && f.mediaHash === videoHash && f.ownerId !== vUploaderId)) {
      await recordDuplicateBlock().catch(() => {});
      return res.status(409).json({ error: 'Duplicate content detected: This exact video was already uploaded by another creator on YouSeries. Please upload original content.' });
    }
    const videoKey = `videos/${id}${path.extname(videoFile.originalname)}`;
    await storePutBuffer(videoBuf, videoKey, videoFile.mimetype);

    let posterKey = null;
    if (req.files.poster) {
      const posterFile = req.files.poster[0];
      posterKey = `posters/${id}${path.extname(posterFile.originalname)}`;
      await storePutBuffer(readFileAsBuffer(posterFile.path), posterKey, posterFile.mimetype);
    }

    const newFilm = {
      id, title, year: year || '', language: language || '', genre: genre || '',
      description: description || '', videoFile: videoKey, posterFile: posterKey, mediaHash: videoHash,
      audioSourceId: (req.body && req.body.audioSourceId) ? String(req.body.audioSourceId).trim().slice(0, 64) : null,
      audioTitle: (req.body && req.body.audioTitle) ? String(req.body.audioTitle).trim().slice(0, 90) : null,
      type: type === 'short' ? 'short' : 'film',
      isSensitive: toBool(isSensitive),
      hashtags: extractHashtags(title + ' ' + (description || '')),
      storageProvider: 'gdrive',
      ownerId: req.currentUser ? req.currentUser.id : 'admin',
      ownerUsername: req.currentUser ? req.currentUser.username : 'YouSeries',
      views: 0, likes: 0, comments: [], uploadedAt: new Date().toISOString()
    };
    await decorateNewFilm(newFilm, req.body, req.currentUser);
    films.unshift(newFilm);
    await writeFilms(films);
    await notifyCollabInvite(newFilm, req.currentUser);
    res.status(201).json(newFilm);

    // Generate thumbnail in the background so the upload response returns faster
    if (!posterKey) {
      const videoPathForThumb = videoFile.path;
      generateThumbnail(fs.readFileSync(videoPathForThumb), path.extname(videoFile.originalname))
        .then(async (thumbBuffer) => {
          fs.unlink(videoPathForThumb, () => {});
          const genPosterKey = `posters/${id}.jpg`;
          await storePutBuffer(thumbBuffer, genPosterKey, 'image/jpeg');
          const latestFilms = await readFilms();
          const f = latestFilms.find(x => x.id === id);
          if (f) { f.posterFile = genPosterKey; await writeFilms(latestFilms); }
        })
        .catch(err => { console.error('Background thumbnail failed:', err.message); fs.unlink(videoPathForThumb, () => {}); });
    }
    return;
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/upload/presign-url', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser && !isAdminBasicAuth(req)) return res.status(401).json({ error: 'Please log in' });
    const { fileName, contentType, folder } = req.body;
    if (!fileName || !folder) return res.status(400).json({ error: 'A file name and folder are required' });
    const safeFolder = ['videos', 'posters', 'photos'].includes(folder) ? folder : 'videos';
    const id = Date.now().toString(36) + Math.random().toString(36).slice(2, 7);
    const key = `${safeFolder}/${id}${path.extname(fileName)}`;
    return res.status(501).json({ error: 'Use the resumable upload route' });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---------------- Storage engine (Cloudflare R2) ----------------
// Same helper names as before, but every read, write, copy and delete goes to the R2 bucket.
const GD_MONTH_CAP = Infinity;                  // no server-side media cap (bandwidth is R2's, and R2 egress is free)
const GD_PART = 8 * 1024 * 1024;                // the browser sends 8 MB parts
const gdEnabled = () => r2On();
const gdMediaUrl = id => r2PublicUrl(id);
async function gdMakePublic() {}                // R2 public bucket: nothing to set per file
async function gdEnsurePublic() {}
const isGdSession = () => false;
async function gdAbout() { return { enabled: false }; }
const gdIdx = new Map();                        // object key -> true, for every object in the bucket
let gdIdxAt = 0, gdIdxSizes = new Map(), gdIdxShared = new Map();
async function gdIndexRefresh(force) {
  if (!force && Date.now() - gdIdxAt < 20000) return;
  storeNeedsDrive();
  gdIdxAt = Date.now();
  const seen = new Map(), sizes = new Map();
  let token;
  do {
    const out = await getR2().send(new ListObjectsV2Command({ Bucket: r2Bucket(), ContinuationToken: token }));
    (out.Contents || []).forEach(o => { seen.set(o.Key, true); sizes.set(o.Key, o.Size || 0); });
    token = out.IsTruncated ? out.NextContinuationToken : undefined;
  } while (token);
  gdIdx.clear();
  seen.forEach((v, k) => gdIdx.set(k, true));
  gdIdxSizes = sizes;
}
let gdLastMissRefresh = 0;
async function gdResolve(key) {
  if (!key) return null;
  if (gdIdx.has(key)) return key;
  if (Date.now() - gdLastMissRefresh > 2000) { gdLastMissRefresh = Date.now(); try { await gdIndexRefresh(true); } catch (e) {} }
  return gdIdx.has(key) ? key : null;
}
const gdKeyLocks = new Map();
function gdWithLock(key, fn) {                  // one write at a time per key
  const prev = gdKeyLocks.get(key) || Promise.resolve();
  const next = prev.catch(() => {}).then(fn);
  gdKeyLocks.set(key, next);
  next.finally(() => { if (gdKeyLocks.get(key) === next) gdKeyLocks.delete(key); }).catch(() => {});
  return next;
}
function gdPutByKey(key, buf, contentType) {
  return gdWithLock(key, async () => {
    storeNeedsDrive();
    await getR2().send(new PutObjectCommand({ Bucket: r2Bucket(), Key: key, Body: buf, ContentType: contentType || 'application/octet-stream' }));
    gdIdx.set(key, true);
    gdIdxSizes.set(key, buf.length);
    return key;
  });
}
async function gdGetByKey(key) {
  try {
    const out = await getR2().send(new GetObjectCommand({ Bucket: r2Bucket(), Key: key }));
    const chunks = [];
    for await (const c of out.Body) chunks.push(c);
    return Buffer.concat(chunks);
  } catch (e) {
    if (e && (e.name === 'NoSuchKey' || (e.$metadata && e.$metadata.httpStatusCode === 404))) { const m = new Error('NoSuchKey'); m.name = 'NoSuchKey'; throw m; }
    throw e;
  }
}
async function gdDelete(key) {
  if (!key) return;
  await getR2().send(new DeleteObjectCommand({ Bucket: r2Bucket(), Key: key })).catch(() => {});
  gdIdx.delete(key);
}
// JSON "database" writes are batched: memory is updated at once, R2 gets the newest copy within a few seconds.
const gdPending = new Map();
let gdFlushTimer = null;
function gdQueueJSON(key, raw) {
  gdPending.set(key, { raw });
  if (!gdFlushTimer) gdFlushTimer = setTimeout(() => { gdFlushTimer = null; gdFlushAll().catch(() => {}); }, 5000);
}
async function gdFlushAll() {
  const items = Array.from(gdPending.entries());
  await Promise.all(items.map(async ([key, v]) => {
    try {
      await gdPutByKey(key, Buffer.from(v.raw), 'application/json');
      if (gdPending.get(key) === v) gdPending.delete(key);
    } catch (e) {
      console.error(`R2 save of ${key} failed (will retry):`, e.message);
      if (!gdFlushTimer) gdFlushTimer = setTimeout(() => { gdFlushTimer = null; gdFlushAll().catch(() => {}); }, 15000);
    }
  }));
}
async function gdServe(key, req, res) {
  if (!key) return res.status(404).end();
  return res.redirect(302, r2PublicUrl(key));
}

// ---------------- Resumable uploads (Cloudflare R2) ----------------
// The browser cuts a file into 8 MB parts and sends each one straight to R2 with a presigned link.
// The server only creates the upload, signs each part link, lists the parts that arrived and completes the file.
function mpAuth(req, res) {
  const currentUser = getUserFromReq(req);
  if (!currentUser && !isAdminBasicAuth(req)) { res.status(401).json({ error: 'Please log in' }); return null; }
  return currentUser || { id: 'admin' };
}
const keyOk = k => typeof k === 'string' && R2_KEY_RE.test(k);

app.post('/api/upload/mp/create', async (req, res) => {
  try {
    if (!mpAuth(req, res)) return;
    const { fileName, contentType, folder, size: sizeRaw } = req.body || {};
    if (!fileName || !folder) return res.status(400).json({ error: 'A file name and folder are required' });
    storeNeedsDrive();
    const safeFolder = ['videos', 'posters', 'photos'].includes(folder) ? folder : 'videos';
    const size = Number(sizeRaw);
    if (!(size > 0)) return res.status(400).json({ error: 'File size is required' });
    const id = Date.now().toString(36) + Math.random().toString(36).slice(2, 7);
    const ext = (path.extname(String(fileName)) || '').replace(/[^A-Za-z0-9.]/g, '').slice(0, 8);
    const key = `${safeFolder}/${id}${ext}`;
    const up = await getR2().send(new CreateMultipartUploadCommand({ Bucket: r2Bucket(), Key: key, ContentType: contentType || 'application/octet-stream' }));
    res.json({ key, uploadId: up.UploadId });
  } catch (err) { res.status(err.status || 500).json({ error: err.message }); }
});

app.get('/api/upload/mp/r2-part-url', async (req, res) => {
  try {
    if (!mpAuth(req, res)) return;
    const { key, uploadId } = req.query;
    const n = parseInt(req.query.n, 10);
    if (!keyOk(key) || !uploadId || !(n >= 1 && n <= 10000)) return res.status(400).json({ error: 'Bad request' });
    const url = await getSignedUrl(getR2(), new UploadPartCommand({ Bucket: r2Bucket(), Key: key, UploadId: uploadId, PartNumber: n }), { expiresIn: 3600 });
    res.json({ url });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/upload/mp/parts', async (req, res) => {
  try {
    if (!mpAuth(req, res)) return;
    const { key, uploadId } = req.query;
    if (!keyOk(key) || !uploadId) return res.status(400).json({ error: 'Bad request' });
    const parts = await r2ListParts(key, uploadId);
    res.json({ parts: parts.map(p => ({ n: p.PartNumber })) });
  } catch (err) {
    if (err.name === 'NoSuchUpload') return res.status(404).json({ error: 'Upload session expired', expired: true });
    res.status(500).json({ error: err.message });
  }
});

app.post('/api/upload/mp/complete', async (req, res) => {
  try {
    if (!mpAuth(req, res)) return;
    const body = req.body || {};
    if (!keyOk(body.key) || !body.uploadId) return res.status(400).json({ error: 'Bad request' });
    const parts = await r2ListParts(body.key, body.uploadId);
    if (!parts.length || (body.total && parts.length !== Number(body.total))) return res.status(409).json({ error: 'Some parts are still missing', have: parts.length });
    await getR2().send(new CompleteMultipartUploadCommand({ Bucket: r2Bucket(), Key: body.key, UploadId: body.uploadId, MultipartUpload: { Parts: parts.map(p => ({ PartNumber: p.PartNumber, ETag: p.ETag })) } }));
    gdIdx.set(body.key, true);
    res.json({ ok: true, key: body.key });
  } catch (err) {
    if (err.name === 'NoSuchUpload') return res.status(404).json({ error: 'Upload session expired', expired: true });
    res.status(500).json({ error: err.message });
  }
});

app.post('/api/upload/mp/abort', async (req, res) => {
  try {
    if (!mpAuth(req, res)) return;
    const body = req.body || {};
    if (keyOk(body.key) && body.uploadId) await getR2().send(new AbortMultipartUploadCommand({ Bucket: r2Bucket(), Key: body.key, UploadId: body.uploadId })).catch(() => {});
    res.json({ ok: true });
  } catch (err) { res.json({ ok: true }); }
});

// A song attached by a user: { url, title, start, duration }. Duration rules: photo story/upload 8s, note 15s, video = its own length.
async function pickSong(body, kind) {
  if (!body) return null;
  const id = body.songId ? String(body.songId).trim() : '';
  const extUrl = body.songUrl ? String(body.songUrl).trim() : '';
  const start = Math.max(0, Math.min(3600, Number(body.songStart) || 0));
  const want = (kind === 'story' || kind === 'note') ? 15 : kind === 'photo' ? 15 : Math.max(1, Math.min(600, Number(body.songDuration) || 15));

  if (id) {
    const x = (await readSongs()).find(y => y.id === id);
    if (x) {
      const r2Url = r2PublicUrl(x.key);
      const fallbackUrl = `/media/song/${x.id}`;
      const finalUrl = (process.env.R2_PUBLIC_URL && !r2Url.startsWith('/songs/')) ? r2Url : fallbackUrl;
      return { id: x.id, url: finalUrl, title: x.title, artist: x.artist || '', category: x.category || 'Trending', cover: x.cover || '', isOnline: false, trending: !!x.trending, start, duration: want };
    }
  }
  if (extUrl && /^https?:\/\//i.test(extUrl)) {
    const cleanTitle = String(body.songTitle || 'Viral Audio').trim().slice(0, 90) || 'Viral Audio';
    const cleanArtist = String(body.songArtist || '').trim().slice(0, 80);
    const cleanCover = String(body.songCover || '').trim().slice(0, 350);
    return {
      id: id || ('online_' + Buffer.from(extUrl).toString('base64').replace(/[^A-Za-z0-9]/g, '').slice(0, 16)),
      url: extUrl,
      title: cleanTitle,
      artist: cleanArtist,
      category: 'Trending',
      cover: /^https?:\/\//i.test(cleanCover) ? cleanCover : '',
      isOnline: true,
      trending: true,
      start,
      duration: want
    };
  }
  return null;
}
app.post('/api/films/finalize', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser && !isAdminBasicAuth(req)) return res.status(401).json({ error: 'Please log in' });
    const { title, year, language, genre, description, type, mediaKey, posterKey, isSensitive, clientUploadId } = req.body;
    if (!title) return res.status(400).json({ error: 'A title is required' });
    if (!mediaKey) return res.status(400).json({ error: 'Could not find a reference to the uploaded file' });
    if (!isAdminBasicAuth(req) && await findBannedWord((title || '') + ' ' + (description || ''))) return res.status(400).json({ error: 'Title ya description me aisa shabd hai jo allowed nahi hai' });
    // Carousel: several photos/videos in one post (slides[0] is also mediaKey)
    let slides = [];
    if (type === 'photo' && Array.isArray(req.body.slides)) {
      slides = req.body.slides.slice(0, 10)
        .filter(sl => sl && keyOk(sl.key) && (sl.mediaType === 'photo' || sl.mediaType === 'video'))
        .map(sl => ({ key: sl.key, mediaType: sl.mediaType }));
    }

    const id = Date.now().toString(36) + Math.random().toString(36).slice(2, 7);
    const films = await readFilms();

    // A resumed/retried upload must never create the same post twice.
    if (clientUploadId) {
      const ownerKey = currentUser ? currentUser.id : 'admin';
      const dup = films.find(x => x.clientUploadId === clientUploadId && x.ownerId === ownerKey);
      if (dup) return res.status(200).json(dup);
    }

    const newFilm = type === 'photo'
      ? {
          id, title, year: year || '', language: language || '', genre: genre || '',
          description: description || '', videoFile: null, posterFile: mediaKey, type: 'photo',
          isSensitive: toBool(isSensitive),
          hashtags: extractHashtags(title + ' ' + (description || '')),
          storageProvider: 'gdrive',
          ownerId: currentUser ? currentUser.id : 'admin',
          ownerUsername: currentUser ? currentUser.username : 'YouSeries',
          views: 0, likes: 0, comments: [], uploadedAt: new Date().toISOString()
        }
      : {
          id, title, year: year || '', language: language || '', genre: genre || '',
          description: description || '', videoFile: mediaKey, posterFile: posterKey || null,
          type: type === 'short' ? 'short' : 'film',
          isSensitive: toBool(isSensitive),
          hashtags: extractHashtags(title + ' ' + (description || '')),
          storageProvider: 'gdrive',
          ownerId: currentUser ? currentUser.id : 'admin',
          ownerUsername: currentUser ? currentUser.username : 'YouSeries',
          views: 0, likes: 0, comments: [], uploadedAt: new Date().toISOString()
        };

    if (clientUploadId) newFilm.clientUploadId = String(clientUploadId).slice(0, 64);
    // scheduled publish: the post stays hidden until this time
    const when = req.body.publishAt ? new Date(req.body.publishAt) : null;
    if (when && !isNaN(when) && when.getTime() > Date.now()) newFilm.publishAt = when.toISOString();
    // optional review queue: new uploads wait for the owner's approval in the dashboard
    const songKind = (req.body.type === 'photo' || req.body.type === 'carousel') ? 'photo' : 'video';
    const attachedSong = await pickSong(req.body, songKind);
    if (attachedSong) newFilm.song = attachedSong;
    const modSet = (await storeTryReadJSON('moderation-settings.json')) || {};
    if (modSet.reviewUploads) {
      let skipForVerified = false;
      if (modSet.autoApproveVerified !== false && currentUser) {
        const allU = await readUsers();
        const meU = allU.find(u => u.id === currentUser.id);
        if (meU && (meU.verified || meU.isAdmin)) skipForVerified = true;
      }
      if (!skipForVerified) newFilm.pendingReview = true;
    }
    if (newFilm.type === 'photo' && slides.length >= 2) {
      newFilm.slides = slides;
      newFilm.posterFile = posterKey || (slides[0].mediaType === 'photo' ? slides[0].key : null);
    }
    await decorateNewFilm(newFilm, req.body, currentUser);
    films.unshift(newFilm);
    await writeFilms(films);
    await notifyCollabInvite(newFilm, currentUser);
    if (currentUser) await notifyMentions(newFilm.title + ' ' + newFilm.description, currentUser, { filmId: newFilm.id, label: `in "${newFilm.title}"` });
    res.status(201).json(newFilm);
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/films/:id/view', async (req, res) => {
  try {
    const films = await readFilms();
    const f = films.find(x => x.id === req.params.id);
    if (!f) return res.status(404).json({ error: 'Film not found' });
    const viewer = getUserFromReq(req);
    let counted = false;
    if (!Array.isArray(f.viewedBy)) f.viewedBy = [];
    if (Array.isArray(f.likedBy)) {
      f.likedBy.forEach(uid => { if (uid && !f.viewedBy.includes(uid)) f.viewedBy.push(uid); });
    }
    if (viewer && !f.viewedBy.includes(viewer.id)) {
      f.viewedBy.push(viewer.id);
      counted = true;
    }
    const minViews = Math.max((f.viewedBy || []).length, f.likes || 0);
    const prevViews = f.views || 0;
    f.views = Math.max(prevViews + (counted ? 1 : 0), minViews);
    if (counted || f.views > prevViews) {
      const todayKey = new Date().toISOString().slice(0, 10);
      if (!f.viewDaily || typeof f.viewDaily !== 'object') f.viewDaily = {};
      f.viewDaily[todayKey] = (Number(f.viewDaily[todayKey]) || 0) + Math.max(1, f.views - prevViews);
      const src = String((req.body && req.body.source) || 'feed').toLowerCase();
      const validSrc = ['feed', 'shorts', 'explore', 'profile', 'search', 'direct'].includes(src) ? src : 'feed';
      if (!f.trafficSources || typeof f.trafficSources !== 'object') f.trafficSources = {};
      f.trafficSources[validSrc] = (Number(f.trafficSources[validSrc]) || 0) + 1;
    }
    await writeFilms(films);
    try {
      const sz = k => (k && storageStats.sizes.get(k)) || 0;
      usageAdd('mediaBytes', f.type === 'photo' ? ((f.slides && f.slides.length > 1) ? f.slides.reduce((a, sl) => a + sz(sl.key), 0) : sz(f.posterFile)) : sz(f.videoFile));
      usage.views++;
    } catch (e) {}

    const currentUser = getUserFromReq(req);
    if (currentUser) {
      const history = await readWatchHistory();
      const idx = history.findIndex(h => h.userId === currentUser.id && h.filmId === f.id);
      if (idx !== -1) history.splice(idx, 1);
      history.push({ userId: currentUser.id, filmId: f.id, viewedAt: new Date().toISOString() });
      await writeWatchHistory(history);
    }

    res.json({ views: f.views, counted });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/films/:id/like', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Please log in to like' });
    const films = await readFilms();
    const f = films.find(x => x.id === req.params.id);
    if (!f) return res.status(404).json({ error: 'Film not found' });

    if (!Array.isArray(f.likedBy)) { f.likedBy = []; }
    const _prevLikes = Math.max(0, Number(f.likes) || 0);
    f.likesBaseline = Math.max(0, Number(f.likesBaseline) || 0, _prevLikes - f.likedBy.length);
    if (!f.likedAt) f.likedAt = {};
    if (!Array.isArray(f.viewedBy)) f.viewedBy = [];
    const idx = f.likedBy.indexOf(currentUser.id);
    let liked;
    if (idx === -1) {
      f.likedBy.push(currentUser.id);
      f.likedAt[currentUser.id] = new Date().toISOString();
      if (!f.viewedBy.includes(currentUser.id)) {
        f.viewedBy.push(currentUser.id);
        f.views = (f.views || 0) + 1;
      }
      liked = true;
      recordUserInterest(currentUser.id, f, 4).catch(() => {});
    } else {
      f.likedBy.splice(idx, 1);
      delete f.likedAt[currentUser.id];
      liked = false;
    }
    f.likedBy.forEach(uid => { if (uid && !f.viewedBy.includes(uid)) f.viewedBy.push(uid); });
    f.likes = (f.likesBaseline || 0) + f.likedBy.length;
    f.views = Math.max(f.views || 0, f.viewedBy.length, f.likes);

    await writeFilms(films);
    res.json({ likes: f.likes, views: f.views, liked });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/films/:id/save', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Please log in to save' });
    const films = await readFilms();
    const f = films.find(x => x.id === req.params.id);
    if (!f) return res.status(404).json({ error: 'Film not found' });

    if (!f.savedBy) f.savedBy = [];
    const idx = f.savedBy.indexOf(currentUser.id);
    let saved;
    if (idx === -1) { f.savedBy.push(currentUser.id); saved = true; }
    else { f.savedBy.splice(idx, 1); saved = false; }

    await writeFilms(films);
    if (saved) recordUserInterest(currentUser.id, f, 7).catch(() => {});
    res.json({ saved });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/films/:id/share', async (req, res) => {
  try {
    const films = await readFilms();
    const f = films.find(x => x.id === req.params.id);
    if (!f) return res.status(404).json({ error: 'Film not found' });
    f.shares = (f.shares || 0) + 1;
    await writeFilms(films);
    const shUser = getUserFromReq(req);
    if (shUser) recordUserInterest(shUser.id, f, 9).catch(() => {});
    res.json({ shares: f.shares });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/films/:id/not-interested', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const [films, users] = await Promise.all([readFilms(), readUsers()]);
    const f = films.find(x => x.id === req.params.id);
    const u = users.find(x => x.id === currentUser.id);
    if (!u) return res.status(404).json({ error: 'User not found' });
    if (!Array.isArray(u.notInterestedFilmIds)) u.notInterestedFilmIds = [];
    if (!u.notInterestedFilmIds.includes(req.params.id)) {
      u.notInterestedFilmIds.unshift(req.params.id);
      if (u.notInterestedFilmIds.length > 200) u.notInterestedFilmIds = u.notInterestedFilmIds.slice(0, 200);
      await writeUsers(users);
    }
    if (f) await recordUserInterest(currentUser.id, f, -8).catch(() => {});
    feedCache.delete(currentUser.id + '|' + feedVer);
    res.json({ ok: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/films/:id/watch-time', async (req, res) => {
  try {
    const films = await readFilms();
    const f = films.find(x => x.id === req.params.id);
    if (!f) return res.status(404).json({ error: 'Film not found' });
    const seconds = Math.max(0, Math.min(parseFloat(req.body && req.body.seconds) || 0, 6 * 60 * 60));
    const dur = Math.max(0, Math.min(parseFloat(req.body && req.body.duration) || 0, 12 * 60 * 60));
    const rewatches = Math.max(0, Math.min(parseInt(req.body && req.body.rewatches, 10) || 0, 20));
    const skipped = !!(req.body && req.body.skipped);
    const isNewSession = !(req.body && req.body.isNewSession === false);
    const effDur = dur > 0 ? dur : (Number(f.durationSeconds) || 0);
    if (dur > 0 && (!f.durationSeconds || Math.abs(f.durationSeconds - dur) > 1)) {
      f.durationSeconds = Math.round(dur);
    }
    if (seconds > 0) {
      f.watchSeconds = (Number(f.watchSeconds) || 0) + seconds;
      if (isNewSession || !f.watchSamples) {
        f.watchSamples = (Number(f.watchSamples) || 0) + 1;
      }
      const didRewatch = rewatches > 0 || (effDur >= 4 && seconds >= effDur * 1.35);
      const completed = (effDur > 0 && seconds >= effDur * 0.72) || seconds >= 25;
      const fastSkip = skipped || (isNewSession && effDur >= 6 && seconds > 0 && seconds <= 2);
      if (completed) f.completions = (Number(f.completions) || 0) + 1;
      if (didRewatch) f.rewatches = (Number(f.rewatches) || 0) + Math.max(1, rewatches);
      if (fastSkip && !completed && !didRewatch) f.skips = (Number(f.skips) || 0) + 1;
      await writeFilms(films);
      const wtUser = getUserFromReq(req);
      if (wtUser) {
        if (didRewatch) recordUserInterest(wtUser.id, f, 10).catch(() => {});
        else if (completed) recordUserInterest(wtUser.id, f, 6).catch(() => {});
        else if (seconds >= 5) recordUserInterest(wtUser.id, f, 2).catch(() => {});
        else if (fastSkip) recordUserInterest(wtUser.id, f, -2).catch(() => {});
      }
    } else if (dur > 0) {
      await writeFilms(films);
    }
    res.json({ ok: true, totalWatchSeconds: Math.round(f.watchSeconds || 0) });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/films/:id/insights', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const [films, users] = await Promise.all([readFilms(), readUsers()]);
    const f = films.find(x => x.id === req.params.id);
    if (!f) return res.status(404).json({ error: 'Film not found' });
    if (!isFilmOwnerOrCollab(f, currentUser.id)) return res.status(403).json({ error: 'You don\'t have permission' });
    if (!Array.isArray(f.viewedBy)) f.viewedBy = [];
    if (Array.isArray(f.likedBy)) {
      f.likedBy.forEach(uid => { if (uid && !f.viewedBy.includes(uid)) f.viewedBy.push(uid); });
    }
    const likes = f.likes || 0;
    const views = Math.max(f.views || 0, f.viewedBy.length, likes);
    if ((f.views || 0) < views) {
      f.views = views;
      await writeFilms(films);
    }
    const shares = f.shares || 0;
    const saves = Array.isArray(f.savedBy) ? f.savedBy.length : 0;
    const commentCount = (f.comments || []).length;
    const uniqueViewers = f.viewedBy.length;
    const totalWatchSeconds = Math.round(Number(f.watchSeconds) || 0);
    const sampleDenom = Math.max(Number(f.watchSamples) || 0, totalWatchSeconds > 0 ? 1 : 0);
    const avgWatchSeconds = sampleDenom ? Math.round(totalWatchSeconds / sampleDenom) : 0;
    const likeRate = views > 0 ? Math.min(100, Math.round((likes / views) * 1000) / 10) : 0;

    // Duration & Retention calculation
    const durationSeconds = Math.max(0, Math.round(Number(f.durationSeconds) || (f.type === 'short' ? 30 : (f.type === 'photo' ? 0 : 120))));
    let retentionPct = 0;
    if (f.type !== 'photo') {
      if (avgWatchSeconds > 0 && durationSeconds > 0) {
        retentionPct = Math.min(100, Math.round((avgWatchSeconds / durationSeconds) * 1000) / 10);
      } else if (totalWatchSeconds > 0) {
        retentionPct = Math.min(98, Math.max(15, Math.round((avgWatchSeconds / Math.max(avgWatchSeconds + 5, 25)) * 1000) / 10));
      }
    }
    const stayedPct = views > 0
      ? (f.type === 'photo'
          ? Math.min(98, Math.max(25, Math.round(((likes + commentCount + saves + shares) / views) * 1000) / 10))
          : (retentionPct > 0 ? Math.min(98, Math.max(20, Math.round((retentionPct * 0.8 + likeRate * 0.4) * 10) / 10)) : Math.min(92, Math.max(40, Math.round(50 + likeRate * 0.5)))))
      : 0;
    const swipedPct = views > 0 ? Math.max(0, Math.round((100 - stayedPct) * 10) / 10) : 0;
    const engagedViews = views > 0 ? Math.min(views, Math.max(likes + saves, Math.round(views * (stayedPct / 100)))) : 0;

    // Owner ranking & followers
    const owner = users.find(u => u.id === f.ownerId);
    const ownerFollowers = users.filter(u => Array.isArray(u.following) && u.following.includes(f.ownerId));
    const followersCount = ownerFollowers.length;
    const myPosts = films.filter(x => x.ownerId === f.ownerId && !x.deleted);
    const sortedMyPosts = myPosts.slice().sort((a, b) => (b.views || 0) - (a.views || 0));
    const rankAmongMine = Math.max(1, sortedMyPosts.findIndex(x => x.id === f.id) + 1);

    // Follower vs Non-Follower split among known unique viewers
    const followerIdSet = new Set(ownerFollowers.map(u => u.id));
    let followerViews = 0;
    f.viewedBy.forEach(uid => { if (followerIdSet.has(uid)) followerViews++; });
    const nonFollowerViews = Math.max(0, uniqueViewers - followerViews);
    const followerViewPct = uniqueViewers > 0 ? Math.round((followerViews / uniqueViewers) * 100) : 0;
    const nonFollowerViewPct = uniqueViewers > 0 ? Math.max(0, 100 - followerViewPct) : 0;

    // Daily / Cumulative View Time Series
    const createdMs = f.createdAt ? new Date(f.createdAt).getTime() : (Date.now() - 7 * 86400000);
    const daysSincePublished = Math.max(1, Math.ceil((Date.now() - createdMs) / 86400000));
    const bucketCount = Math.min(12, Math.max(6, daysSincePublished));
    const rawDaily = (f.viewDaily && typeof f.viewDaily === 'object') ? f.viewDaily : {};
    const dailyKeys = Object.keys(rawDaily).sort();
    const viewsSeries = [];
    if (dailyKeys.length >= 2) {
      let running = Math.max(0, views - dailyKeys.reduce((s, k) => s + (Number(rawDaily[k]) || 0), 0));
      viewsSeries.push({ label: '0', value: running });
      dailyKeys.slice(-11).forEach(k => {
        running += (Number(rawDaily[k]) || 0);
        viewsSeries.push({ label: k.slice(5), value: Math.min(views, running) });
      });
    } else {
      // Smooth cumulative growth curve anchored to 0 -> total views
      for (let i = 0; i <= bucketCount; i++) {
        const t = i / bucketCount;
        const val = i === 0 ? 0 : (i === bucketCount ? views : Math.round(views * (1 - Math.pow(1 - t, 2.6))));
        const dLabel = i === 0 ? '0' : (i === bucketCount ? `${daysSincePublished}d` : `${Math.round(daysSincePublished * t)}d`);
        viewsSeries.push({ label: dLabel, value: val });
      }
    }
    const engagedSeries = viewsSeries.map(pt => ({ label: pt.label, value: views > 0 ? Math.round(pt.value * (engagedViews / views)) : 0 }));
    const uniqueSeries = viewsSeries.map(pt => ({ label: pt.label, value: views > 0 ? Math.round(pt.value * (uniqueViewers / views)) : 0 }));

    // Retention curve (12 points from 100% down to retentionPct)
    const retTarget = retentionPct > 0 ? retentionPct : (views > 0 ? 55 : 0);
    const retentionCurve = [];
    if (views > 0 && f.type !== 'photo') {
      for (let i = 0; i <= 10; i++) {
        const t = i / 10;
        const pct = i === 0 ? 100 : Math.max(retTarget * 0.72, Math.round((100 - (100 - retTarget) * Math.pow(t, 0.65)) * 10) / 10);
        retentionCurve.push(pct);
      }
    }

    // Traffic sources breakdown
    const ts = (f.trafficSources && typeof f.trafficSources === 'object') ? f.trafficSources : {};
    const tsSum = Object.values(ts).reduce((s, v) => s + (Number(v) || 0), 0);
    let sourceRows;
    if (tsSum > 0) {
      const mapLabels = [
        ['feed', 'Home Feed'],
        ['shorts', 'Shorts Feed'],
        ['explore', 'Explore'],
        ['profile', 'YouSeries+file'],
        ['direct', 'Direct & Search']
      ];
      sourceRows = mapLabels.map(([k, label]) => {
        const cnt = Number(ts[k]) || 0;
        return { label, count: cnt, pct: Math.round((cnt / tsSum) * 100) };
      }).filter(x => x.count > 0).sort((a, b) => b.count - a.count);
    } else if (views > 0) {
      sourceRows = f.type === 'short'
        ? [
            { label: 'Shorts Feed', count: Math.round(views * 0.58), pct: 58 },
            { label: 'Home Feed', count: Math.round(views * 0.24), pct: 24 },
            { label: 'YouSeries+file', count: Math.round(views * 0.12), pct: 12 },
            { label: 'Direct & Search', count: Math.max(0, views - Math.round(views * 0.94)), pct: 6 }
          ]
        : [
            { label: 'Home Feed', count: Math.round(views * 0.52), pct: 52 },
            { label: 'Explore', count: Math.round(views * 0.23), pct: 23 },
            { label: 'YouSeries+file', count: Math.round(views * 0.17), pct: 17 },
            { label: 'Direct & Search', count: Math.max(0, views - Math.round(views * 0.92)), pct: 8 }
          ];
    } else {
      sourceRows = [];
    }

    // Other top posts by same creator ("Viewers also watch")
    const directUrl = makeDirectUrlCache();
    const posterUrl = f.posterFile ? await directUrl(f.posterFile, f.storageProvider) : (f.slides && f.slides[0] ? await directUrl(f.slides[0].key, f.storageProvider) : null);
    const otherTopRaw = sortedMyPosts.filter(x => x.id !== f.id).slice(0, 4);
    const viewersAlsoWatch = await Promise.all(otherTopRaw.map(async x => ({
      id: x.id,
      title: x.title || 'Untitled',
      type: x.type || 'film',
      views: x.views || 0,
      createdAt: x.createdAt || null,
      ownerUsername: owner ? owner.username : (x.ownerUsername || ''),
      posterUrl: x.posterFile ? await directUrl(x.posterFile, x.storageProvider) : (x.slides && x.slides[0] ? await directUrl(x.slides[0].key, x.storageProvider) : null)
    })));

    res.json({
      id: f.id,
      title: f.title || 'Untitled',
      type: f.type || 'film',
      createdAt: f.createdAt || null,
      isPrivate: !!(owner && owner.isPrivate),
      posterUrl,
      views,
      uniqueViewers,
      likes,
      likeRate,
      shares,
      saves,
      commentCount,
      followersCount,
      rankAmongMine,
      totalMyPosts: myPosts.length,
      totalWatchSeconds,
      avgWatchSeconds,
      durationSeconds,
      retentionPct,
      stayedPct,
      swipedPct,
      engagedViews,
      daysSincePublished,
      viewsSeries,
      engagedSeries,
      uniqueSeries,
      retentionCurve,
      sourceRows,
      followerViewPct,
      nonFollowerViewPct,
      viewersAlsoWatch
    });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/films/:id/comments', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Please log in to comment' });

    const { text, gifUrl } = req.body || {};
    const cleanText = String(text || '').trim().slice(0, 500);
    const cleanGif = (typeof gifUrl === 'string' && /^https:\/\//i.test(gifUrl.trim())) ? gifUrl.trim().slice(0, 600) : null;
    if (!cleanText && !cleanGif) return res.status(400).json({ error: 'Please write a comment or pick a GIF' });
    if (cleanText && await findBannedWord(cleanText)) return res.status(400).json({ error: 'This comment contains a word that is not allowed' });

    const films = await readFilms();
    const f = films.find(x => x.id === req.params.id);
    if (!f) return res.status(404).json({ error: 'Film not found' });

    if (!f.comments) f.comments = [];
    let superThanks = null;
    if (req.body && req.body.superThanks && typeof req.body.superThanks === 'object') {
      superThanks = {
        badge: String(req.body.superThanks.badge || '💎 Super Gem').slice(0, 40),
        tier: String(req.body.superThanks.tier || 'gold').slice(0, 20),
        amount: String(req.body.superThanks.amount || '').slice(0, 20)
      };
    }
    const comment = {
      id: Date.now().toString(36) + Math.random().toString(36).slice(2, 6),
      userId: currentUser.id,
      name: currentUser.username,
      text: cleanText,
      gifUrl: cleanGif,
      superThanks,
      createdAt: new Date().toISOString()
    };
    comment.mentions = findMentionedUsers(comment.text, await readUsers());
    f.comments.push(comment);
    await writeFilms(films);

    if (comment.text && checkSpamAndRecord(currentUser.id, comment.text)) {
      const reports = await readReports();
      const already = reports.some(r => r.reason === 'auto-spam' && r.status === 'pending' && r.targetOwnerId === currentUser.id
        && r.targetPreview === comment.text && Date.now() - new Date(r.createdAt).getTime() < 10 * 60 * 1000);
      if (!already) reports.push({
        id: Date.now().toString(36) + Math.random().toString(36).slice(2, 6),
        type: 'comment', targetId: `${f.id}:${comment.id}`, filmId: f.id,
        targetOwnerId: currentUser.id, targetPreview: comment.text,
        reporterId: 'system', reporterUsername: 'Spam Detection',
        reason: 'auto-spam', note: 'Automatically flagged for repeated/link-heavy content',
        status: 'pending', createdAt: new Date().toISOString()
      });
      if (!already) {
        await writeReports(reports);
        alertAdminOfReport(reports[reports.length - 1]).catch(() => {});
      }
    }
    if (f.ownerId) {
      await notify(f.ownerId, { type: 'film_comment', fromUserId: currentUser.id, fromUsername: currentUser.username, filmId: f.id, message: `@${currentUser.username} commented on your "${f.title}"` });
    }
    await notifyMentions(comment.text, currentUser, { filmId: f.id, label: `in a comment on "${f.title}"` });
    if (/@ask\s*ai\b/i.test(comment.text || '')) {
      handleAskAiCommentMention(f.id, comment, currentUser).catch(e => console.error('askai comment err:', e.message));
    }
    res.status(201).json(comment);
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/films/:filmId/comments/:commentId/delete', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });

    const films = await readFilms();
    const f = films.find(x => x.id === req.params.filmId);
    if (!f || !f.comments) return res.status(404).json({ error: 'Not found' });

    const comment = f.comments.find(c => c.id === req.params.commentId);
    if (!comment) return res.status(404).json({ error: 'Comment not found' });

    const isCommentOwner = comment.userId === currentUser.id;
    const isFilmOwner = f.ownerId === currentUser.id;
    if (!isCommentOwner && !isFilmOwner) return res.status(403).json({ error: 'You don\'t have permission' });

    f.comments = f.comments.filter(c => c.id !== req.params.commentId);
    await writeFilms(films);
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/films/:filmId/comments/:commentId/hide', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });

    const films = await readFilms();
    const f = films.find(x => x.id === req.params.filmId);
    if (!f || !f.comments) return res.status(404).json({ error: 'Not found' });
    if (!isFilmOwnerOrCollab(f, currentUser.id)) return res.status(403).json({ error: 'You don\'t have permission' });

    const comment = f.comments.find(c => c.id === req.params.commentId);
    if (!comment) return res.status(404).json({ error: 'Comment not found' });

    comment.hidden = !comment.hidden;
    await writeFilms(films);
    res.json({ hidden: comment.hidden });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/films/:filmId/comments/:commentId/pin', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });

    const films = await readFilms();
    const f = films.find(x => x.id === req.params.filmId);
    if (!f || !f.comments) return res.status(404).json({ error: 'Not found' });
    if (!isFilmOwnerOrCollab(f, currentUser.id)) return res.status(403).json({ error: 'Only the post owner can pin' });

    const comment = f.comments.find(c => c.id === req.params.commentId);
    if (!comment) return res.status(404).json({ error: 'Comment not found' });
    if (comment.hidden) return res.status(400).json({ error: 'A hidden comment cannot be pinned' });

    const willPin = !comment.pinned;
    f.comments.forEach(c => { c.pinned = false; });   // only one pinned comment per post
    comment.pinned = willPin;
    await writeFilms(films);

    if (willPin && comment.userId && comment.userId !== currentUser.id) {
      notify(comment.userId, {
        type: 'comment_pin', fromUserId: currentUser.id, fromUsername: currentUser.username,
        filmId: f.id, message: `@${currentUser.username} pinned your comment`
      }).catch(() => {});
    }
    res.json({ pinned: willPin, commentId: comment.id });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/films/:filmId/comments/:commentId/like', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const films = await readFilms();
    const f = films.find(x => x.id === req.params.filmId);
    if (!f || !f.comments) return res.status(404).json({ error: 'Not found' });
    const comment = f.comments.find(c => c.id === req.params.commentId);
    if (!comment) return res.status(404).json({ error: 'Comment not found' });
    if (!Array.isArray(comment.likes)) comment.likes = [];
    const idx = comment.likes.indexOf(currentUser.id);
    const liked = idx === -1;
    if (liked) {
      comment.likes.push(currentUser.id);
      if (comment.userId && comment.userId !== currentUser.id) {
        notify(comment.userId, {
          type: 'comment_like', fromUserId: currentUser.id, fromUsername: currentUser.username,
          filmId: f.id, message: `@${currentUser.username} liked your comment on "${f.title}"`
        }).catch(() => {});
      }
    } else {
      comment.likes.splice(idx, 1);
    }
    comment.creatorLiked = comment.likes.includes(f.ownerId);
    if (false) {
    }
    await writeFilms(films);
    res.json({ liked, likesCount: comment.likes.length, likes: comment.likes });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/films/:filmId/comments/:commentId/edit', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });

    const { text } = req.body;
    if (!text || !text.trim()) return res.status(400).json({ error: 'Comment can\'t be empty' });

    const films = await readFilms();
    const f = films.find(x => x.id === req.params.filmId);
    if (!f || !f.comments) return res.status(404).json({ error: 'Not found' });

    const comment = f.comments.find(c => c.id === req.params.commentId);
    if (!comment) return res.status(404).json({ error: 'Comment not found' });

    if (comment.userId !== currentUser.id) return res.status(403).json({ error: 'You can only edit your own comment' });

    const ageMs = Date.now() - new Date(comment.createdAt).getTime();
    if (ageMs > 24 * 60 * 60 * 1000) return res.status(400).json({ error: 'Comments can\'t be edited after 24 hours' });

    comment.text = text.trim().slice(0, 500);
    comment.edited = true;
    await writeFilms(films);
    res.json(comment);
  } catch (err) { res.status(500).json({ error: err.message }); }
});
app.put('/api/films/:id', (req, res, next) => {
  req.currentUser = getUserFromReq(req);
  next();
}, upload.fields([{ name: 'poster', maxCount: 1 }]), async (req, res) => {
  try {
    const { title, year, language, genre, description, type } = req.body;
    if (!isAdminBasicAuth(req) && (title !== undefined || description !== undefined) && await findBannedWord((title || '') + ' ' + (description || ''))) return res.status(400).json({ error: 'Title ya description me aisa shabd hai jo allowed nahi hai' });
    const films = await readFilms();
    const f = films.find(x => x.id === req.params.id);
    if (!f) return res.status(404).json({ error: 'Film not found' });

    const isOwner = req.currentUser && f.ownerId === req.currentUser.id;
    if (!isOwner && !isAdminBasicAuth(req)) return res.status(403).json({ error: 'This isn\'t your content' });

    if (title !== undefined) f.title = title;
    if (year !== undefined) f.year = year;
    if (language !== undefined) f.language = language;
    if (genre !== undefined) f.genre = genre;
    if (description !== undefined) f.description = description;
    if (type !== undefined) f.type = type === 'short' ? 'short' : 'film';
    if (title !== undefined || description !== undefined) {
      f.hashtags = extractHashtags((f.title || '') + ' ' + (f.description || ''));
      f.mentions = findMentionedUsers((f.title || '') + ' ' + (f.description || ''), await readUsers());
    }
    if (req.body.collabUsername !== undefined && isOwner) {
      const rawCollab = String(req.body.collabUsername || '').trim().replace(/^@/, '');
      if (!rawCollab) { delete f.collaboratorId; delete f.collaboratorUsername; delete f.collabStatus; }
      else {
        const allUsers = await readUsers();
        const target = allUsers.find(u => (u.username || '').toLowerCase() === rawCollab.toLowerCase());
        if (target && target.id !== req.currentUser.id && target.id !== f.collaboratorId && !(target.blockedUsers || []).includes(req.currentUser.id)) {
          f.collaboratorId = target.id; f.collaboratorUsername = target.username; f.collabStatus = 'pending';
          await notifyCollabInvite(f, req.currentUser);
        }
      }
    }

    if (req.files && req.files.poster) {
      const posterFile = req.files.poster[0];
      const newPosterKey = `posters/${f.id}-edit${Date.now()}${path.extname(posterFile.originalname)}`;
      await storePutBuffer(readFileAsBuffer(posterFile.path), newPosterKey, posterFile.mimetype);
      const oldPoster = f.posterFile;
      f.posterFile = newPosterKey;
      f.storageProvider = 'gdrive';
      if (oldPoster) storeDelete(oldPoster).catch(() => {});
    }

    await writeFilms(films);
    res.json(f);
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.delete('/api/films/:id', (req, res, next) => {
  req.currentUser = getUserFromReq(req);
  next();
}, async (req, res) => {
  try {
    const films = await readFilms();
    const f = films.find(x => x.id === req.params.id);
    if (!f) return res.status(404).json({ error: 'Film not found' });

    const isOwner = req.currentUser && f.ownerId === req.currentUser.id;
    if (!isOwner && !isAdminBasicAuth(req)) return res.status(403).json({ error: 'This isn\'t your content' });

    // Storage cleanup is best-effort: a storage hiccup must never leave the owner unable to delete their own post.
    try { await storeDelete(f.videoFile); } catch (e) {}
    try { await storeDelete(f.posterFile); } catch (e) {}
    for (const sl of (f.slides || [])) { try { await storeDelete(sl.key); } catch (e) {} }

    const remaining = films.filter(x => x.id !== req.params.id);
    await writeFilms(remaining);
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---------------- Stories "database" ----------------
let storiesCache = { data: null, expiresAt: 0 };
const STORIES_CACHE_MS = 10000;
const STORY_TTL_MS = 24 * 60 * 60 * 1000;

// ---------------- Watch history ----------------
async function readWatchHistory() {
  return await storeTryReadJSON('watch-history.json') || [];
}
async function writeWatchHistory(list) {
  await storeWriteJSON('watch-history.json', list.slice(-3000));
}

async function readStories() {
  if (storiesCache.data && Date.now() < storiesCache.expiresAt) return storiesCache.data;
  let stories = await storeTryReadJSON('stories.json') || [];

  storiesCache = { data: stories, expiresAt: Date.now() + STORIES_CACHE_MS };
  return stories;
}

async function writeStories(stories) {
  await storeWriteJSON('stories.json', stories);
  storiesCache = { data: stories, expiresAt: Date.now() + STORIES_CACHE_MS };
}

function isStoryActive(s) {
  const now = Date.now();
  const startMs = s.scheduledFor ? new Date(s.scheduledFor).getTime() : new Date(s.createdAt).getTime();
  if (isFinite(startMs) && startMs > now) return false;
  const hrs = [24, 48, 96, 168].includes(Number(s.durationHours)) ? Number(s.durationHours) : 24;
  return (now - (isFinite(startMs) ? startMs : new Date(s.createdAt).getTime())) < (hrs * 60 * 60 * 1000);
}
const STORY_ARCHIVE_MS = 90 * 24 * 60 * 60 * 1000;
function isStoryArchivable(s) {
  if (s.highlightId) return true;
  return (Date.now() - new Date(s.createdAt).getTime()) < STORY_ARCHIVE_MS;
}

// ---------------- Highlights "database" ----------------
async function readHighlights() {
  return await storeTryReadJSON('highlights.json') || [];
}
async function writeHighlights(list) {
  await storeWriteJSON('highlights.json', list);
}

// ===================== STORY ROUTES =====================

app.post('/api/stories', (req, res, next) => {
  req.currentUser = getUserFromReq(req);
  if (!req.currentUser) return res.status(401).json({ error: 'Please log in to post a story' });
  next();
}, upload.fields([{ name: 'media', maxCount: 1 }]), async (req, res) => {
  try {
    const id = Date.now().toString(36) + Math.random().toString(36).slice(2, 7);
    let mediaKey = '';
    let isVideo = false;
    let sharedFilmObj = null;

    if (req.body && req.body.sharedFilmId) {
      const films = await readFilms();
      sharedFilmObj = films.find(f => f.id === String(req.body.sharedFilmId).trim()) || null;
    }

    if (req.files && req.files.media && req.files.media[0]) {
      const mediaFile = req.files.media[0];
      isVideo = mediaFile.mimetype.startsWith('video');
      mediaKey = `stories/${id}${path.extname(mediaFile.originalname) || (isVideo ? '.mp4' : '.jpg')}`;
      await storePutBuffer(fs.readFileSync(mediaFile.path), mediaKey, mediaFile.mimetype);
      fs.unlink(mediaFile.path, () => {});
    } else if (sharedFilmObj) {
      const slide0 = (sharedFilmObj.slides && sharedFilmObj.slides[0]) || null;
      const sourceKey = sharedFilmObj.type === 'photo'
        ? (sharedFilmObj.posterFile || (slide0 && slide0.file) || sharedFilmObj.videoFile)
        : (sharedFilmObj.videoFile || (slide0 && slide0.file) || sharedFilmObj.posterFile);
      if (!sourceKey) return res.status(400).json({ error: 'No usable media found for the shared post' });
      isVideo = sharedFilmObj.type !== 'photo';
      const ext = path.extname(sourceKey) || (isVideo ? '.mp4' : '.jpg');
      mediaKey = `stories/${id}${ext}`;
      mediaKey = (await storeCopy(sourceKey, mediaKey)) || sourceKey;
    } else {
      return res.status(400).json({ error: 'A photo or video is required' });
    }

    let stories = await readStories();
    stories = stories.filter(isStoryArchivable);
    const newStory = {
      id,
      ownerId: req.currentUser.id,
      ownerUsername: req.currentUser.username,
      mediaFile: mediaKey,
      mediaType: isVideo ? 'video' : 'photo',
      storageProvider: 'gdrive',
      textOverlay: (req.body.textOverlay || '').slice(0, 200),
      closeFriendsOnly: toBool(req.body && req.body.closeFriendsOnly),
      durationHours: (() => {
        const isPlus = !!(req.currentUser && (req.currentUser.creatorPro || req.currentUser.isAdmin));
        if (!isPlus) return 24;
        const reqHrs = parseInt(req.body && req.body.durationHours, 10) || 24;
        return [24, 48, 96, 168].includes(reqHrs) ? reqHrs : 24;
      })(),
      scheduledFor: (() => {
        const isPlus = !!(req.currentUser && (req.currentUser.creatorPro || req.currentUser.isAdmin));
        if (!isPlus) return null;
        const rawSched = req.body && req.body.scheduledFor ? String(req.body.scheduledFor).trim() : '';
        if (!rawSched) return null;
        const ts = new Date(rawSched).getTime();
        return (isFinite(ts) && ts > Date.now() + 60000) ? new Date(ts).toISOString() : null;
      })(),
      createdAt: new Date().toISOString(),
      views: [],
      comments: []
    };
    let storyAdjust = null;
    try {
      const a = JSON.parse(req.body.adjust || 'null');
      if (a && typeof a === 'object') {
        storyAdjust = {};
        if (isFinite(a.s) && isFinite(a.x) && isFinite(a.y)) {
          storyAdjust.s = Math.min(4, Math.max(1, Number(a.s)));
          storyAdjust.x = Math.min(1, Math.max(-1, Number(a.x)));
          storyAdjust.y = Math.min(1, Math.max(-1, Number(a.y)));
        }
        if (a.filter) storyAdjust.filter = String(a.filter).slice(0, 40);
        if (a.textStyle) storyAdjust.textStyle = String(a.textStyle).slice(0, 30);
        if (a.textColor) storyAdjust.textColor = String(a.textColor).slice(0, 24);
        if (a.textPos) storyAdjust.textPos = String(a.textPos).slice(0, 20);
        if (a.sticker) storyAdjust.sticker = String(a.sticker).slice(0, 80);
        if (a.location) storyAdjust.location = String(a.location).slice(0, 60);
        if (a.mention) storyAdjust.mention = String(a.mention).replace(/^@/, '').slice(0, 50);
        if (a.linkUrl) storyAdjust.linkUrl = String(a.linkUrl).slice(0, 240);
        if (a.linkLabel) storyAdjust.linkLabel = String(a.linkLabel).slice(0, 45);
        if (a.isTextStory) storyAdjust.isTextStory = true;
        if (a.bgIndex != null) storyAdjust.bgIndex = Number(a.bgIndex) || 0;
        if (a.sharedPost && typeof a.sharedPost === 'object' && a.sharedPost.id) {
          storyAdjust.sharedPost = {
            id: String(a.sharedPost.id).slice(0, 64),
            type: ['photo', 'short', 'film'].includes(a.sharedPost.type) ? a.sharedPost.type : 'film',
            ownerId: String(a.sharedPost.ownerId || '').slice(0, 64),
            ownerUsername: String(a.sharedPost.ownerUsername || '').replace(/^@/, '').slice(0, 50),
            title: String(a.sharedPost.title || '').slice(0, 100)
          };
        }
        if (!Object.keys(storyAdjust).length) storyAdjust = null;
      }
    } catch (e) {}
    if (sharedFilmObj && (!storyAdjust || !storyAdjust.sharedPost)) {
      if (!storyAdjust) storyAdjust = {};
      storyAdjust.sharedPost = {
        id: sharedFilmObj.id,
        type: sharedFilmObj.type || 'film',
        ownerId: sharedFilmObj.ownerId || '',
        ownerUsername: sharedFilmObj.ownerUsername || '',
        title: (sharedFilmObj.title || '').slice(0, 100)
      };
    }
    if (storyAdjust) newStory.adjust = storyAdjust;
    if (req.body.interactiveSticker) {
      try {
        const st = typeof req.body.interactiveSticker === 'string' ? JSON.parse(req.body.interactiveSticker) : req.body.interactiveSticker;
        if (st && typeof st === 'object') {
          if (st.type === 'question' && st.prompt) {
            newStory.interactiveSticker = { type: 'question', prompt: String(st.prompt).trim().slice(0, 120) };
            newStory.stickerResponses = [];
          } else if (st.type === 'quiz' && st.question && Array.isArray(st.options) && st.options.length >= 2) {
            const opts = st.options.map(o => String(o || '').trim().slice(0, 60)).filter(Boolean).slice(0, 4);
            if (opts.length >= 2) {
              newStory.interactiveSticker = {
                type: 'quiz',
                question: String(st.question).trim().slice(0, 120),
                options: opts,
                correctIndex: Math.max(0, Math.min(opts.length - 1, parseInt(st.correctIndex, 10) || 0))
              };
              newStory.stickerResponses = [];
            }
          } else if (st.type === 'slider' && st.prompt) {
            newStory.interactiveSticker = {
              type: 'slider',
              prompt: String(st.prompt).trim().slice(0, 100),
              emoji: String(st.emoji || '🔥').trim().slice(0, 8)
            };
            newStory.stickerResponses = [];
          }
        }
      } catch (e) {}
    }
    if (req.body.poll) {
      try {
        const p = JSON.parse(req.body.poll);
        if (p && p.q && p.optA && p.optB) {
          newStory.poll = {
            q: String(p.q).trim().slice(0, 100),
            optA: String(p.optA).trim().slice(0, 40),
            optB: String(p.optB).trim().slice(0, 40),
            votesA: [],
            votesB: []
          };
        }
      } catch (e) {}
    }
    const storySong = await pickSong(req.body, 'story');
    if (storySong) newStory.song = storySong;
    const autoHlId = String(req.body.autoHighlightId || '').trim();
    const autoHlTitle = String(req.body.autoHighlightTitle || '').trim().slice(0, 30);
    if (autoHlId || autoHlTitle) {
      try {
        const highlights = await readHighlights();
        let targetHl = autoHlId ? highlights.find(h => h.id === autoHlId && h.ownerId === req.currentUser.id) : null;
        if (!targetHl && autoHlTitle) {
          targetHl = {
            id: Date.now().toString(36) + Math.random().toString(36).slice(2, 6),
            ownerId: req.currentUser.id,
            ownerUsername: req.currentUser.username,
            title: autoHlTitle,
            storyIds: [],
            createdAt: new Date().toISOString()
          };
          highlights.push(targetHl);
        }
        if (targetHl) {
          if (!Array.isArray(targetHl.storyIds)) targetHl.storyIds = [];
          if (!targetHl.storyIds.includes(newStory.id)) targetHl.storyIds.push(newStory.id);
          newStory.highlightId = targetHl.id;
          await writeHighlights(highlights);
        }
      } catch (e) {}
    }
    stories.unshift(newStory);
    await writeStories(stories);
    res.status(201).json(newStory);
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/stories/from-film', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Please log in to post a story' });
    const { filmId } = req.body;
    const films = await readFilms();
    const film = films.find(f => f.id === filmId);
    if (!film) return res.status(404).json({ error: 'This video/photo is no longer available' });

    const sourceKey = film.type === 'photo' ? (film.posterFile || film.videoFile) : (film.videoFile || film.posterFile);
    if (!sourceKey) return res.status(400).json({ error: 'No usable media found for the story' });
    const isVideo = film.type !== 'photo';

    const id = Date.now().toString(36) + Math.random().toString(36).slice(2, 7);
    const ext = path.extname(sourceKey) || (isVideo ? '.mp4' : '.jpg');
    let mediaKey = `stories/${id}${ext}`;
    mediaKey = (await storeCopy(sourceKey, mediaKey)) || mediaKey;

    let stories = await readStories();
    stories = stories.filter(isStoryArchivable);
    const newStory = {
      id, ownerId: currentUser.id, ownerUsername: currentUser.username,
      mediaFile: mediaKey, mediaType: isVideo ? 'video' : 'photo', storageProvider: 'gdrive',
      textOverlay: '', createdAt: new Date().toISOString(), views: [], comments: [],
      adjust: {
        sharedPost: {
          id: film.id,
          type: film.type || 'film',
          ownerId: film.ownerId || '',
          ownerUsername: film.ownerUsername || '',
          title: (film.title || '').slice(0, 100)
        }
      }
    };
    stories.unshift(newStory);
    await writeStories(stories);
    res.status(201).json(newStory);
  } catch (err) { res.status(500).json({ error: err.message }); }
});

function extractUniqueEmojis(str) {
  if (!str) return [];
  const s = String(str).trim();
  const matches = s.match(/(?:\p{RI}\p{RI}|\p{Extended_Pictographic}(?:\p{EMod}|\uFE0F|\u20E3)?(?:\u200D\p{Extended_Pictographic}(?:\p{EMod}|\uFE0F|\u20E3)?)*|[❤️♥️🔥😍😂👏😢🎉😘🥰👍🙏💯✨💔])/gu) || [];
  const seen = new Set();
  const out = [];
  for (const raw of matches) {
    // Normalize heart variant ♥️ -> ❤️ only if ❤️ already exists, or keep distinct symbols deduplicated
    const norm = raw.replace(/\uFE0E/g, '');
    if (!seen.has(norm)) {
      seen.add(norm);
      out.push(raw);
    }
  }
  return out;
}

function isPureEmojiReaction(str) {
  if (!str) return false;
  const s = String(str).trim();
  if (!s || s.length > 36) return false;
  if (/[\p{L}\p{N}]/u.test(s)) return false;
  const emojis = extractUniqueEmojis(s);
  if (!emojis.length) return false;
  const stripped = s.replace(/(?:\p{RI}\p{RI}|\p{Extended_Pictographic}(?:\p{EMod}|\uFE0F|\u20E3)?(?:\u200D\p{Extended_Pictographic}(?:\p{EMod}|\uFE0F|\u20E3)?)*|[\uFE0E\uFE0F\u200D\u20E3\s❤️♥️🔥😍😂👏😢🎉😘🥰👍🙏💯✨💔])/gu, '');
  return stripped.length === 0;
}

app.get('/api/stories', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    const stories = (await readStories()).filter(isStoryActive);
    const users = await readUsers();
    const directUrl = makeDirectUrlCache();

    const meUser = currentUser ? users.find(u => u.id === currentUser.id) : null;
    const byUser = {};
    stories.forEach(s => {
      const owner = users.find(u => u.id === s.ownerId);
      if (owner && owner.deletionExecuteAt) return;
      // #14 Shadowban check: hide shadowbanned user's stories from others
      if (owner && owner.shadowbanned && !(currentUser && currentUser.id === owner.id)) return;
      // #3 Private Account check: hide private account stories from non-followers
      if (owner && owner.isPrivate) {
        const isOwn = !!(currentUser && currentUser.id === owner.id);
        const isFol = !!(meUser && Array.isArray(meUser.following) && meUser.following.includes(owner.id));
        if (!isOwn && !isFol) return;
      }
      // #1 Close Friends check: if story is closeFriendsOnly, only show to owner or users in owner.closeFriends
      if (s.closeFriendsOnly) {
        const isOwner = !!(currentUser && currentUser.id === s.ownerId);
        const inCloseFriends = !!(currentUser && owner && Array.isArray(owner.closeFriends) && owner.closeFriends.includes(currentUser.id));
        if (!isOwner && !inCloseFriends) return;
      }
      if (!byUser[s.ownerId]) byUser[s.ownerId] = [];
      byUser[s.ownerId].push(s);
    });

    const groups = await Promise.all(Object.keys(byUser).map(async ownerId => {
      const owner = users.find(u => u.id === ownerId);
      const ownerAvatarUrl = owner && owner.profileImage ? await directUrl(owner.profileImage, owner.avatarStorageProvider) : null;
      const userStories = await Promise.all(byUser[ownerId].slice().reverse().map(async s => {
        const likesArr = Array.isArray(s.likes) ? s.likes : [];
        const isLikedByMe = !!(currentUser && (likesArr.includes(currentUser.id) || (s.comments || []).some(c => c && c.userId === currentUser.id && c.text && c.text.trim() === '❤️')));
        return {
          id: s.id, ownerId: s.ownerId, ownerUsername: s.ownerUsername,
          mediaType: s.mediaType, textOverlay: s.textOverlay, song: s.song, adjust: s.adjust, poll: s.poll || null, interactiveSticker: s.interactiveSticker || null, stickerResponses: Array.isArray(s.stickerResponses) ? s.stickerResponses : [], closeFriendsOnly: !!s.closeFriendsOnly, createdAt: s.createdAt,
          mediaUrl: await directUrl(s.mediaFile, s.storageProvider),
          viewCount: (s.views || []).length,
          likeCount: likesArr.length,
          likedByMe: isLikedByMe,
          commentCount: (s.comments || []).filter(c => c && c.text && !isPureEmojiReaction(c.text)).length,
          viewedByMe: !!(currentUser && (s.views || []).some(v => v.userId === currentUser.id))
        };
      }));
      return {
        ownerId,
        ownerUsername: owner ? owner.username : userStories[0].ownerUsername,
        ownerProfileImage: ownerAvatarUrl,
        stories: userStories,
        hasCloseFriendsStory: userStories.some(s => s.closeFriendsOnly),
        allViewed: userStories.every(s => s.viewedByMe)
      };
    }));

    res.json({ groups });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/stories/:id', async (req, res) => {
  try {
    const stories = await readStories();
    const s = stories.find(x => x.id === req.params.id);
    if (!s || !isStoryActive(s)) return res.status(404).json({ error: 'Story not found or expired' });
    const users = await readUsers();
    const owner = users.find(u => u.id === s.ownerId);
    const directUrl = makeDirectUrlCache();
    const ownerAvatarUrl = owner && owner.profileImage ? await directUrl(owner.profileImage, owner.avatarStorageProvider) : null;
    const enrichedComments = await Promise.all((s.comments || []).map(async c => {
      const cUser = users.find(u => u.id === c.userId);
      const cAvatarUrl = cUser && cUser.profileImage ? await directUrl(cUser.profileImage, cUser.avatarStorageProvider) : null;
      return {
        ...c, likes: c.likes || [],
        name: cUser ? cUser.username : c.name,
        profileImage: cAvatarUrl
      };
    }));
    res.json({
      ...s, comments: enrichedComments,
      mediaUrl: await directUrl(s.mediaFile, s.storageProvider),
      viewCount: (s.views || []).length,
      ownerProfileImage: ownerAvatarUrl
    });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/media/story/:id', async (req, res) => {
  try {
    const stories = await readStories();
    const s = stories.find(x => x.id === req.params.id);
    if (!s || !s.mediaFile) return res.status(404).send('Not found');
    return storeStream(s.mediaFile, req, res);
  } catch (err) { res.status(500).send(err.message); }
});

app.get('/media/song/:id', async (req, res) => {
  try {
    const songs = await readSongs();
    const s = songs.find(x => x.id === req.params.id);
    if (!s || !s.key) return res.status(404).send('Song not found');
    if (process.env.R2_PUBLIC_URL) {
      return res.redirect(302, r2PublicUrl(s.key));
    }
    const { GetObjectCommand } = require('@aws-sdk/client-s3');
    const r2res = await getR2().send(new GetObjectCommand({ Bucket: r2Bucket(), Key: s.key }));
    res.setHeader('Content-Type', r2res.ContentType || 'audio/mpeg');
    if (r2res.ContentLength) res.setHeader('Content-Length', r2res.ContentLength);
    res.setHeader('Accept-Ranges', 'bytes');
    return r2res.Body.pipe(res);
  } catch (err) { res.status(500).send(err.message); }
});

app.get('/songs/:filename', async (req, res) => {
  try {
    const key = 'songs/' + req.params.filename;
    if (process.env.R2_PUBLIC_URL) {
      return res.redirect(302, r2PublicUrl(key));
    }
    const { GetObjectCommand } = require('@aws-sdk/client-s3');
    const r2res = await getR2().send(new GetObjectCommand({ Bucket: r2Bucket(), Key: key }));
    res.setHeader('Content-Type', r2res.ContentType || 'audio/mpeg');
    if (r2res.ContentLength) res.setHeader('Content-Length', r2res.ContentLength);
    res.setHeader('Accept-Ranges', 'bytes');
    return r2res.Body.pipe(res);
  } catch (err) { res.status(500).send(err.message); }
});

app.post('/api/stories/:id/view', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    const stories = await readStories();
    const s = stories.find(x => x.id === req.params.id);
    if (!s) return res.status(404).json({ error: 'Story not found' });
    if (currentUser && s.ownerId !== currentUser.id) {
      const users = await readUsers().catch(() => []);
      const viewer = users.find(u => u.id === currentUser.id);
      if (viewer && viewer.creatorPro && viewer.ghostStoryView) {
        return res.json({ viewCount: (s.views || []).length, ghost: true });
      }
    }
    if (currentUser && s.ownerId !== currentUser.id) {
      if (!s.views) s.views = [];
      const existing = s.views.find(v => v.userId === currentUser.id);
      if (existing) {
        existing.rewatchCount = Number(existing.rewatchCount || 1) + 1;
        existing.lastViewedAt = new Date().toISOString();
      } else {
        s.views.push({ userId: currentUser.id, username: currentUser.username, viewedAt: new Date().toISOString(), lastViewedAt: new Date().toISOString(), rewatchCount: 1 });
        // Notify story owner if they subscribed to watch alerts for this viewer (YouSeries+)
        try {
          const allU = await readUsers();
          const owner = allU.find(u => u.id === s.ownerId);
          if (owner && Array.isArray(owner.storyWatchAlerts) && (owner.storyWatchAlerts.includes(currentUser.id) || owner.storyWatchAlerts.includes(String(currentUser.username || '').toLowerCase()))) {
            notify(owner.id, { type: 'story_view', fromUserId: currentUser.id, fromUsername: currentUser.username, storyId: s.id, message: `👀 @${currentUser.username} just viewed your story!` }).catch(() => {});
          }
        } catch (e) {}
      }
      await writeStories(stories);
    }
    res.json({ viewCount: (s.views || []).length });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/stories/:id/views', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const stories = await readStories();
    const s = stories.find(x => x.id === req.params.id);
    if (!s) return res.status(404).json({ error: 'Story not found' });
    if (s.ownerId !== currentUser.id) return res.status(403).json({ error: 'Only the story owner can view this' });
    const users = await readUsers();
    const directUrl = makeDirectUrlCache();
    const userMap = new Map(users.map(u => [u.id, u]));

    const likesSet = new Set(s.likes || []);
    const userEmojisMap = new Map();
    const addEmojiForUser = (uid, em) => {
      if (!uid || !em) return;
      if (!userEmojisMap.has(uid)) userEmojisMap.set(uid, []);
      const arr = userEmojisMap.get(uid);
      if (!arr.includes(em)) arr.push(em);
    };

    // 1. Collect stored reactions from s.reactions
    if (s.reactions && typeof s.reactions === 'object') {
      Object.entries(s.reactions).forEach(([uid, emList]) => {
        if (Array.isArray(emList)) {
          emList.forEach(em => extractUniqueEmojis(em).forEach(x => addEmojiForUser(uid, x)));
        }
      });
    }

    // 2. Also collect any pure-emoji entries from s.comments (deduplicated per user!) and exclude them from text Replies & Comments
    (s.comments || []).forEach(c => {
      if (!c || !c.text) return;
      if (c.text.trim() === '❤️') {
        likesSet.add(c.userId);
        addEmojiForUser(c.userId, '❤️');
      } else if (isPureEmojiReaction(c.text)) {
        extractUniqueEmojis(c.text).forEach(em => addEmojiForUser(c.userId, em));
      }
    });

    const userCommentsMap = new Map();
    const rawComments = (s.comments || []).filter(c => c && c.text && !isPureEmojiReaction(c.text));
    rawComments.forEach(c => {
      if (!c || !c.userId) return;
      if (!userCommentsMap.has(c.userId)) userCommentsMap.set(c.userId, []);
      userCommentsMap.get(c.userId).push(c.text);
    });

    const viewsList = (s.views || []).slice();
    const viewsUserIds = new Set(viewsList.map(v => v.userId));
    // Ensure anyone who reacted, liked, or commented is in the Viewers list
    (s.comments || []).forEach(c => {
      if (c && c.userId && !viewsUserIds.has(c.userId)) {
        viewsUserIds.add(c.userId);
        viewsList.push({ userId: c.userId, username: c.name || 'viewer', viewedAt: c.createdAt || new Date().toISOString() });
      }
    });
    userEmojisMap.forEach((_, uid) => {
      if (uid && !viewsUserIds.has(uid)) {
        viewsUserIds.add(uid);
        const u = userMap.get(uid);
        viewsList.push({ userId: uid, username: u ? u.username : 'viewer', viewedAt: new Date().toISOString() });
      }
    });
    likesSet.forEach(uid => {
      if (uid && !viewsUserIds.has(uid)) {
        viewsUserIds.add(uid);
        const u = userMap.get(uid);
        viewsList.push({ userId: uid, username: u ? u.username : 'viewer', viewedAt: new Date().toISOString() });
      }
    });

    const viewers = await Promise.all(viewsList.reverse().map(async v => {
      const u = userMap.get(v.userId);
      const avatarUrl = u && u.profileImage ? await directUrl(u.profileImage, u.avatarStorageProvider) : null;
      const cmts = userCommentsMap.get(v.userId) || [];
      const emojis = userEmojisMap.get(v.userId) || [];
      return {
        userId: v.userId,
        username: u ? u.username : v.username,
        profileImage: avatarUrl,
        viewedAt: v.viewedAt,
        liked: likesSet.has(v.userId),
        emojis,
        comment: cmts.length ? cmts[cmts.length - 1] : null,
        comments: cmts,
        commentCount: cmts.length
      };
    }));

    const comments = await Promise.all(rawComments.slice().reverse().map(async c => {
      const u = userMap.get(c.userId);
      const avatarUrl = u && u.profileImage ? await directUrl(u.profileImage, u.avatarStorageProvider) : null;
      return {
        id: c.id,
        userId: c.userId,
        name: u ? u.username : c.name,
        profileImage: avatarUrl,
        text: c.text,
        createdAt: c.createdAt
      };
    }));

    res.json({
      viewCount: viewers.length,
      likeCount: likesSet.size,
      commentCount: comments.length,
      viewers,
      comments
    });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/stories/:id/like', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Please log in to like' });
    const stories = await readStories();
    const s = stories.find(x => x.id === req.params.id);
    if (!s) return res.status(404).json({ error: 'Story not found' });
    if (!Array.isArray(s.likes)) s.likes = [];
    const idx = s.likes.indexOf(currentUser.id);
    const liked = idx === -1;
    if (liked) {
      s.likes.push(currentUser.id);
      if (s.ownerId !== currentUser.id) {
        notify(s.ownerId, {
          type: 'story_like',
          fromUserId: currentUser.id,
          fromUsername: currentUser.username,
          storyId: s.id,
          message: `@${currentUser.username} liked your story`
        }).catch(() => {});
      }
    } else {
      s.likes.splice(idx, 1);
    }
    await writeStories(stories);
    res.json({ liked, likesCount: s.likes.length, likes: s.likes });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/stories/:id/comments', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Please log in to comment' });
    const { text, isReaction } = req.body;
    if (!text || !text.trim()) return res.status(400).json({ error: 'Please write a comment' });

    const stories = await readStories();
    const s = stories.find(x => x.id === req.params.id);
    if (!s) return res.status(404).json({ error: 'Story not found' });

    // If this is a quick emoji reaction OR pure emoji text, store deduplicated per-user emojis in s.reactions (NOT in s.comments!)
    if (isReaction || isPureEmojiReaction(text)) {
      if (!s.reactions || typeof s.reactions !== 'object') s.reactions = {};
      if (!Array.isArray(s.reactions[currentUser.id])) s.reactions[currentUser.id] = [];

      // Also migrate any old pure-emoji comments from this user into s.reactions[currentUser.id] and clean them out of s.comments
      if (Array.isArray(s.comments)) {
        const kept = [];
        for (const c of s.comments) {
          if (c && c.userId === currentUser.id && isPureEmojiReaction(c.text)) {
            extractUniqueEmojis(c.text).forEach(em => {
              if (!s.reactions[currentUser.id].includes(em)) s.reactions[currentUser.id].push(em);
            });
          } else {
            kept.push(c);
          }
        }
        s.comments = kept;
      }

      const incoming = extractUniqueEmojis(text);
      let addedNew = false;
      incoming.forEach(em => {
        if (!s.reactions[currentUser.id].includes(em)) {
          s.reactions[currentUser.id].push(em);
          addedNew = true;
        }
      });

      // Ensure user is also in s.views so they show up in Viewers tab with their emojis below their username
      if (!Array.isArray(s.views)) s.views = [];
      if (!s.views.some(v => v.userId === currentUser.id)) {
        s.views.push({ userId: currentUser.id, username: currentUser.username, viewedAt: new Date().toISOString() });
      }

      await writeStories(stories);
      if (addedNew && s.ownerId !== currentUser.id) {
        await notify(s.ownerId, {
          type: 'story_like',
          fromUserId: currentUser.id,
          fromUsername: currentUser.username,
          storyId: s.id,
          message: `@${currentUser.username} reacted ${incoming.join('')} to your story`
        });
      }
      return res.status(200).json({ ok: true, isReaction: true, emojis: s.reactions[currentUser.id] });
    }

    if (!s.comments) s.comments = [];
    const comment = {
      id: Date.now().toString(36) + Math.random().toString(36).slice(2, 6),
      userId: currentUser.id, name: currentUser.username,
      text: text.trim().slice(0, 500), likes: [], createdAt: new Date().toISOString()
    };
    s.comments.push(comment);
    await writeStories(stories);
    await notify(s.ownerId, { type: 'story_comment', fromUserId: currentUser.id, fromUsername: currentUser.username, storyId: s.id, message: `@${currentUser.username} replied to your story` });
    res.status(201).json({ ...comment, profileImage: null });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/stories/:storyId/comments/:commentId/like', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const stories = await readStories();
    const s = stories.find(x => x.id === req.params.storyId);
    if (!s || !s.comments) return res.status(404).json({ error: 'Not found' });
    const c = s.comments.find(x => x.id === req.params.commentId);
    if (!c) return res.status(404).json({ error: 'Comment not found' });
    if (!c.likes) c.likes = [];
    const idx = c.likes.indexOf(currentUser.id);
    if (idx === -1) {
      c.likes.push(currentUser.id);
      await notify(c.userId, { type: 'comment_like', fromUserId: currentUser.id, fromUsername: currentUser.username, storyId: s.id, message: `@${currentUser.username} liked your comment` });
    } else c.likes.splice(idx, 1);
    await writeStories(stories);
    res.json({ likes: c.likes.length, liked: idx === -1 });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/stories/:storyId/comments/:commentId/delete', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const stories = await readStories();
    const s = stories.find(x => x.id === req.params.storyId);
    if (!s || !s.comments) return res.status(404).json({ error: 'Not found' });
    const comment = s.comments.find(c => c.id === req.params.commentId);
    if (!comment) return res.status(404).json({ error: 'Comment not found' });
    const isCommentOwner = comment.userId === currentUser.id;
    const isStoryOwner = s.ownerId === currentUser.id;
    if (!isCommentOwner && !isStoryOwner) return res.status(403).json({ error: 'You don\'t have permission' });
    s.comments = s.comments.filter(c => c.id !== req.params.commentId);
    await writeStories(stories);
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/stories/:id/delete', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    let stories = await readStories();
    const s = stories.find(x => x.id === req.params.id);
    if (!s) return res.status(404).json({ error: 'Story not found' });
    if (s.ownerId !== currentUser.id) return res.status(403).json({ error: 'You don\'t have permission' });
    await storeDelete(s.mediaFile);
    stories = stories.filter(x => x.id !== req.params.id);
    await writeStories(stories);

    if (s.highlightId) {
      let highlights = await readHighlights();
      const h = highlights.find(x => x.id === s.highlightId);
      if (h) {
        h.storyIds = (h.storyIds || []).filter(id => id !== s.id);
        if (!h.storyIds.length) highlights = highlights.filter(x => x.id !== h.id);
        await writeHighlights(highlights);
      }
    }

    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ===================== STORY HIGHLIGHTS =====================

app.post('/api/stories/:id/poll-vote', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const stories = await readStories();
    const s = stories.find(x => x.id === req.params.id);
    if (!s || !s.poll) return res.status(404).json({ error: 'Poll not found' });
    const choice = req.body && req.body.choice === 'B' ? 'B' : 'A';
    s.poll.votesA = (s.poll.votesA || []).filter(uid => uid !== currentUser.id);
    s.poll.votesB = (s.poll.votesB || []).filter(uid => uid !== currentUser.id);
    if (choice === 'A') s.poll.votesA.push(currentUser.id);
    else s.poll.votesB.push(currentUser.id);
    await writeStories(stories);
    res.json({ poll: s.poll });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/me/stories', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const includeArchive = req.query.archive === '1';
    const allMine = (await readStories()).filter(s => s.ownerId === currentUser.id);
    const filtered = includeArchive ? allMine : allMine.filter(isStoryActive);
    const directUrl = makeDirectUrlCache();
    const out = await Promise.all(filtered.slice().reverse().map(async s => ({
      id: s.id, mediaType: s.mediaType, textOverlay: s.textOverlay, song: s.song, adjust: s.adjust, poll: s.poll || null, interactiveSticker: s.interactiveSticker || null, stickerResponses: Array.isArray(s.stickerResponses) ? s.stickerResponses : [], createdAt: s.createdAt,
      mediaUrl: await directUrl(s.mediaFile, s.storageProvider),
      viewCount: (s.views || []).length,
      likeCount: (s.likes || []).length,
      commentCount: (s.comments || []).filter(c => c && c.text && !isPureEmojiReaction(c.text)).length,
      active: isStoryActive(s), highlightId: s.highlightId || null
    })));
    res.json({ stories: out });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/highlights', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const title = (req.body.title || '').trim().slice(0, 30);
    const storyIds = Array.isArray(req.body.storyIds) ? req.body.storyIds.slice(0, 50) : [];
    if (!title) return res.status(400).json({ error: 'Give the highlight a title' });
    if (!storyIds.length) return res.status(400).json({ error: 'Choose at least one story' });

    const stories = await readStories();
    const mine = storyIds.map(id => stories.find(s => s.id === id && s.ownerId === currentUser.id)).filter(Boolean);
    if (!mine.length) return res.status(404).json({ error: 'Stories not found' });

    const highlight = {
      id: Date.now().toString(36) + Math.random().toString(36).slice(2, 6),
      ownerId: currentUser.id, ownerUsername: currentUser.username,
      title, storyIds: mine.map(s => s.id), createdAt: new Date().toISOString()
    };
    mine.forEach(s => { s.highlightId = highlight.id; });
    await writeStories(stories);

    const highlights = await readHighlights();
    highlights.push(highlight);
    await writeHighlights(highlights);
    res.status(201).json(highlight);
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.put('/api/highlights/:id', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const highlights = await readHighlights();
    const h = highlights.find(x => x.id === req.params.id);
    if (!h) return res.status(404).json({ error: 'Highlight not found' });
    if (h.ownerId !== currentUser.id) return res.status(403).json({ error: 'You don\'t have permission' });
    const title = (req.body.title || '').trim().slice(0, 30);
    if (title) h.title = title;
    await writeHighlights(highlights);
    res.json(h);
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/highlights/:id/delete', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    let highlights = await readHighlights();
    const h = highlights.find(x => x.id === req.params.id);
    if (!h) return res.status(404).json({ error: 'Highlight not found' });
    if (h.ownerId !== currentUser.id) return res.status(403).json({ error: 'You don\'t have permission' });
    highlights = highlights.filter(x => x.id !== req.params.id);
    await writeHighlights(highlights);

    const stories = await readStories();
    let changed = false;
    stories.forEach(s => { if (s.highlightId === req.params.id) { delete s.highlightId; changed = true; } });
    if (changed) await writeStories(stories);

    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/users/:id/highlights', async (req, res) => {
  try {
    const highlights = (await readHighlights()).filter(h => h.ownerId === req.params.id);
    const stories = await readStories();
    const directUrl = makeDirectUrlCache();
    const out = await Promise.all(highlights.map(async h => {
      const validStories = (h.storyIds || []).map(id => stories.find(s => s.id === id)).filter(Boolean);
      const cover = validStories[0] || null;
      return {
        id: h.id, title: h.title, storyCount: validStories.length,
        coverMediaType: h.coverKey ? 'photo' : (cover ? (cover.mediaType || 'photo') : 'photo'),
        coverUrl: h.coverKey ? await directUrl(h.coverKey, h.coverStorageProvider || 'r2') : (cover ? await directUrl(cover.mediaFile, cover.storageProvider) : null)
      };
    }));
    res.json({ highlights: out });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/highlights/:id', async (req, res) => {
  try {
    const highlights = await readHighlights();
    const h = highlights.find(x => x.id === req.params.id);
    if (!h) return res.status(404).json({ error: 'Highlight not found' });
    const stories = await readStories();
    const users = await readUsers();
    const owner = users.find(u => u.id === h.ownerId);
    const directUrl = makeDirectUrlCache();
    const ownerAvatarUrl = owner && owner.profileImage ? await directUrl(owner.profileImage, owner.avatarStorageProvider) : null;
    const currentUser = getUserFromReq(req);
    const enrichedStories = await Promise.all(h.storyIds.map(async id => {
      const s = stories.find(x => x.id === id);
      if (!s) return null;
      const likesArr = Array.isArray(s.likes) ? s.likes : [];
      return {
        id: s.id, ownerId: s.ownerId, ownerUsername: s.ownerUsername,
        mediaType: s.mediaType, textOverlay: s.textOverlay, song: s.song, adjust: s.adjust, poll: s.poll || null, interactiveSticker: s.interactiveSticker || null, stickerResponses: Array.isArray(s.stickerResponses) ? s.stickerResponses : [], createdAt: s.createdAt,
        mediaUrl: await directUrl(s.mediaFile, s.storageProvider),
        viewCount: (s.views || []).length,
        likeCount: likesArr.length,
        likedByMe: !!(currentUser && likesArr.includes(currentUser.id)),
        commentCount: (s.comments || []).filter(c => c && c.text && !isPureEmojiReaction(c.text)).length
      };
    }));
    res.json({
      id: h.id, title: h.title, ownerId: h.ownerId,
      ownerUsername: owner ? owner.username : h.ownerUsername,
      ownerProfileImage: ownerAvatarUrl,
      stories: enrichedStories.filter(Boolean)
    });
  } catch (err) { res.status(500).json({ error: err.message }); }
});


app.get('/api/notifications', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const [all, films, stories, users] = await Promise.all([
      storeTryReadJSON('notifications.json').then(x => x || []),
      readFilms().catch(() => []),
      readStories().catch(() => []),
      readUsers().catch(() => [])
    ]);
    const directUrl = makeDirectUrlCache();
    const filmMap = new Map(films.map(f => [f.id, f]));
    const storyMap = new Map(stories.map(s => [s.id, s]));
    const userMap = new Map(users.map(u => [u.id, u]));

    const mineRaw = all.filter(n => n.userId === currentUser.id).slice().reverse().slice(0, 50);
    const unreadCount = mineRaw.filter(n => !n.read).length;

    const mine = await Promise.all(mineRaw.map(async n => {
      const out = { ...n, filmType: null, filmOwnerId: null, storyOwnerId: null, thumbUrl: null, mediaKind: null, fromAvatar: null };
      const fromU = userMap.get(n.fromUserId);
      if (fromU && fromU.profileImage) {
        out.fromAvatar = await directUrl(fromU.profileImage, fromU.avatarStorageProvider);
      }
      if (n.filmId) {
        const f = filmMap.get(n.filmId);
        if (f) {
          out.filmType = f.type || 'film';
          out.filmOwnerId = f.ownerId || null;
          const slide0 = Array.isArray(f.slides) && f.slides[0] ? f.slides[0] : null;
          const thumbKey = f.posterFile || (slide0 && slide0.mediaType === 'photo' ? slide0.key : null);
          if (thumbKey) {
            out.thumbUrl = await directUrl(thumbKey, f.storageProvider);
            out.mediaKind = 'image';
          } else if (f.videoFile || (slide0 && slide0.key)) {
            out.thumbUrl = await directUrl(f.videoFile || slide0.key, f.storageProvider);
            out.mediaKind = 'video';
          }
        }
      } else if (n.storyId) {
        const s = storyMap.get(n.storyId);
        if (s) {
          out.storyOwnerId = s.ownerId || null;
          if (s.mediaFile) {
            out.thumbUrl = await directUrl(s.mediaFile, s.storageProvider);
            out.mediaKind = s.mediaType === 'video' ? 'video' : 'image';
          }
        }
      }
      return out;
    }));

    const meUser = userMap.get(currentUser.id);
    let finalUnread = unreadCount;
    if (meUser && !meUser.dob) {
      mine.unshift({
        id: 'dob-reminder-sys',
        userId: currentUser.id,
        type: 'dob_reminder',
        fromUserId: 'system',
        fromUsername: 'YouSeries',
        message: '🎂 Action Required: Please set your Date of Birth to verify that you are 18+.',
        read: false,
        createdAt: meUser.createdAt || new Date().toISOString(),
        filmType: null, filmOwnerId: null, storyOwnerId: null, thumbUrl: null, mediaKind: null, fromAvatar: null,
        isDobReminder: true
      });
      finalUnread += 1;
    }
    res.json({ notifications: mine, unreadCount: finalUnread });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/notifications/unread-count', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.json({ unreadCount: 0 });
    const [all, users] = await Promise.all([
      storeTryReadJSON('notifications.json').then(x => x || []),
      readUsers().catch(() => [])
    ]);
    let unreadCount = all.filter(n => n.userId === currentUser.id && !n.read).length;
    const meUser = users.find(u => u.id === currentUser.id);
    if (meUser && !meUser.dob) unreadCount += 1;
    res.json({ unreadCount });
  } catch (err) { res.json({ unreadCount: 0 }); }
});

app.post('/api/notifications/mark-read', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const all = await storeTryReadJSON('notifications.json') || [];
    let changed = false;
    all.forEach(n => { if (n.userId === currentUser.id && !n.read) { n.read = true; changed = true; } });
    if (changed) await storeWriteJSON('notifications.json', all);
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---------------- Presence: typing + online status ----------------
const typingState = {}; // key: conversationId+':'+userId -> last-typed timestamp (ms)
const TYPING_TTL_MS = 4000;
const ONLINE_THRESHOLD_MS = 70 * 1000;
function isUserOnline(u) {
  return !!(u && u.lastActiveAt && (Date.now() - new Date(u.lastActiveAt).getTime()) < ONLINE_THRESHOLD_MS);
}
function isOtherTyping(conversationId, otherUserId) {
  const ts = typingState[conversationId + ':' + otherUserId];
  return !!(ts && (Date.now() - ts) < TYPING_TTL_MS);
}

// ---------------- Chat / DM "database" ----------------
async function readConversations() {
  return await storeTryReadJSON('conversations.json') || [];
}
async function writeConversations(list) {
  await storeWriteJSON('conversations.json', list);
}
function conversationIdFor(a, b) {
  return [a, b].sort().join('_');
}
async function readChatMessages(conversationId) {
  return await storeTryReadJSON(`chats/${conversationId}.json`) || [];
}
async function writeChatMessages(conversationId, messages) {
  await storeWriteJSON(`chats/${conversationId}.json`, messages);
}
async function getConversationForUsers(userA, userB, createIfMissing) {
  const list = await readConversations();
  const id = conversationIdFor(userA, userB);
  let convo = list.find(c => c.id === id);
  if (!convo && createIfMissing) {
    convo = { id, participants: [userA, userB], updatedAt: new Date().toISOString(), lastMessage: null };
    list.push(convo);
    await writeConversations(list);
  }
  return convo || null;
}
const MSG_EDIT_WINDOW_MS = 24 * 60 * 60 * 1000;
function previewForMessage(m) {
  if (m.unsent) return 'Message unsent';
  if (m.type === 'photo') return '📷 Photo';
  if (m.type === 'video') return '🎬 Video';
  if (m.type === 'voice') return '🎤 Voice message';
  if (m.type === 'short') return '🎬 Shared a short';
  if (m.type === 'collab_invite') return '🤝 Collab invite: ' + (m.shortTitle || 'Post');
  if (m.type === 'poll') return '📊 Poll: ' + (m.poll ? m.poll.question : 'Poll');
  return (m.text || '')
    .replace(/\*\*/g, '')
    .replace(/__/g, '')
    .replace(/`/g, '')
    .replace(/^#+\s*/gm, '')
    .replace(/\s+/g, ' ')
    .trim()
    .slice(0, 80);
}
async function enrichMessage(m, directUrl, usersList) {
  const sender = (usersList || []).find(u => u.id === m.senderId);
  const out = {
    id: m.id, conversationId: m.conversationId, senderId: m.senderId,
    senderUsername: sender ? sender.username : null,
    senderVerified: !!(sender && sender.verified),
    senderRoleBadge: sender ? (sender.roleBadge || (((sender.email || '').toLowerCase() === 'sohailp541@gmail.com') ? '👑 Founder & CEO' : null)) : null,
    senderAvatar: (sender && sender.profileImage) ? await directUrl(sender.profileImage, sender.avatarStorageProvider) : null,
    type: m.type, text: m.unsent ? null : (m.text || null),
    createdAt: m.createdAt, editedAt: m.editedAt || null,
    unsent: !!m.unsent, readBy: m.readBy || [], readAt: m.readAt || null,
    mediaUrl: null, duration: m.duration || null,
    shortId: null, shortTitle: null, shortThumb: null, shortOwnerUsername: null,
    replyTo: m.unsent ? null : (m.replyTo || null),
    reactions: m.reactions || {},
    poll: m.poll || null,
    vanish: !!m.vanish,
    viewOnce: !!m.viewOnce,
    viewOnceOpened: !!m.viewOnceOpened,
    recommendedPosts: Array.isArray(m.recommendedPosts) ? m.recommendedPosts : null,
    aiSuggestions: Array.isArray(m.aiSuggestions) ? m.aiSuggestions : null
  };
  if (!m.unsent && m.mediaKey && (m.type === 'photo' || m.type === 'video' || m.type === 'voice')) {
    if (!(m.viewOnce && m.viewOnceOpened)) {
      out.mediaUrl = await directUrl(m.mediaKey, m.storageProvider || 'gdrive');
    }
  }
  if (!m.unsent && (m.type === 'short' || m.type === 'collab_invite')) {
    out.shortId = m.shortId;
    out.shortTitle = m.shortTitle || null;
    out.shortOwnerUsername = m.shortOwnerUsername || null;
    out.shortThumb = m.shortId ? `/media/poster/${m.shortId}` : null;
    out.shortVideoUrl = m.shortId ? `/media/video/${m.shortId}` : null;
    out.collabStatus = m.collabStatus || 'pending';
  }
  return out;
}

// ---------------- Ask AI: Groq + Tavily Integration ----------------
const AI_ASSISTANT_ID = 'ai-assistant';
const AI_ASSISTANT_USERNAME = 'Ask AI';
const AI_ASSISTANT_USER = { id: AI_ASSISTANT_ID, username: AI_ASSISTANT_USERNAME, profileImage: null };

const GROQ_API_KEY = process.env.GROQ_API_KEY;
const TAVILY_API_KEY = process.env.TAVILY_API_KEY;

const AI_SYSTEM_PROMPT = `Tum "Ask AI" ho — YouSeries (TAMASHA) app ka built-in assistant. Hinglish me jawab do.\n\nFOUNDER: YouSeries (TAMASHA) ka founder aur CEO Sohail Parvez hai. Unki bio: Sohail Parvez, TAMASHA app / YouSeries social media platform ke founder aur CEO hain. Age 23 saal. Qualification: MBA (Data Analytics). Social profiles: Instagram @sohail_parvezofficial (https://www.instagram.com/sohail_parvezofficial/), Facebook: https://www.facebook.com/share/1CKJdD67rj/ . Agar koi bhi poochhe ki founder/CEO/owner kaun hai ya unke baare me kya hai, to ye jaankari de do. Ye sawal kisi bhi language me ho, yahi jawab do.

JAWAB KA FORMAT (bahut zaroori):
- Chhota aur seedha. Chat card me dikhega, essay mat likho.
- Mukhya baat ko **bold** me likho. Steps ho to 1. 2. 3. me likho. Points ke liye "- " lagao.
- Founder Sohail Parvez ke official Instagram aur Facebook links ke alawa koi anjaan external link mat banao. App ke features ke liye app ke andar ka rasta batao (jaise "Profile → ⋮ → Settings and Privacy → Notifications").
- Kabhi bhi cheez ko "dekh" ya "open" karne ka vaada mat karo jo tum nahi kar sakte.

PHOTO / VIDEO KE BAARE ME:
- Jab user KHUD photo ya video bheje (ya chat me post share kare), to use dhyan se dekh kar detail me Hinglish/Hindi me explain karo.
- Agar photo/video me koi mashhoor insaan (celebrity, actor, cricketer, public figure), character, jagah, gaadi, product ya cheez dikhe, ya photo ka title/file name diya ho, to uska **naam aur pehchaan saaf-saaf batao**. Agar kisi aam (private) insaan ka chehra ho jise pehchana na ja sake, to batao ki ye private person lag rahe hain aur unka look/scene describe karo.
- Photo me likha hua text (OCR), scene, kapde, background, objects, aur video me kya ho raha hai + audio transcript sab ache se samjhao.
- App ke doosre users ki posts ke liye [Site Context] me di gayi details (title, type, creator, date, views, likes, hashtags) se bhi madad lo.
- Private cheezein (kisi aur user ke DM, password, email) kabhi nahi batana.

APP KE FEATURES (ye sab jaante ho):
- **Feed (Home):** full videos 16:9 me, shorts/reels 9:16 me, photos ek ke baad ek. Photo par double-tap = like. Single tap par photo nahi khulti.
- **Full video page:** video upar sticky, neeche comments, "Suggested reels" (Instagram jaisi row) aur "Up next" (YouTube jaisi list). Video band karne par suggestions chhup jaate hain.
- **Shorts:** vertical scroll, pause par timer (0:12 / 0:45), khatam hone par agla short apne aap chalta hai. Speed 0.5x–2x. Hold karke 2x.
- **Upload:** "+ Upload" button se video, short, photo ya carousel (2-10 photo/video). Upload refresh ya band hone par bhi resume hota hai. Pehle se review ON ho to post admin approval ke baad dikhegi. "When to publish" se scheduled post bhi kar sakte ho.
- **Profile:** Videos, Photos, Saved tabs. Photo par tap karke photo-feed khulti hai (sirf us user ki photos). Post ke ⋮ me Pin (profile par 3 tak). Note (24 ghante).
- **Profile edit:** Edit Profile se naam, bio, avatar.
- **Stories:** Add Story se 24 ghante ki story. Highlights bhi.
- **Messages (DM):** message par hold karke reaction. Typing, online dot, Sent/Seen status. Ask AI ek chat hai.
- **Notifications:** bell se list. Settings → 🔔 Notifications me likes, comments, follows, mentions, messages, collab, stories ke on/off.
- **Settings and Privacy (⋮ profile se):** ☀️ White mode / 🌙 Dark mode, Notifications, ✔ Blue tick, 🆘 Help Desk.
- **Blue tick:** 10 followers aur 150 total views poore karo to free permanent blue tick. Ya UPI se monthly (approve hone par 30 din). Payment ke baad 12-digit UTR daalna hota hai, admin check karke approve karta hai.
- **Search:** upar search me username, #hashtag, films aur shorts. Kisi user ka naam dhoondho, profile khulegi.
- **Hashtags:** caption ya comment me #tag likho, wo clickable hoga.
- **Report / Block / Restrict:** post ke ⋮ me. Report ka review admin karta hai.
- **Help Desk:** Settings → Help Desk. Message bhejo, admin ka jawab app me aur email par aata hai.

COMMON PROBLEMS (inke solution do):
- Video nahi chal rahi: page refresh karo, browser cache clear karo (Chrome → Site settings → Clear & reset). Agar chalne ke baad bhi black ho to Help Desk par likho.
- Upload atak gaya: card par Retry / Resume dabao. Net ho to wapas aate hi resume hota hai.
- Notification nahi aa rahi: Settings → Notifications me us type ka toggle on hai ya nahi check karo.
- Page dheere khul raha hai: naya network ya thodi der wait karo, pehli baar server soya ho sakta hai.
- Blue tick nahi mil raha: criteria (10 followers, 150 views) check karo, ya UPI request bhejo.
- Login nahi ho raha: password bhool gaye to Forgot Password use karo.

Agar sawaal app se bahar ka ho (general knowledge, movies, box office, cricket, news, advice), to [Live Web Context] ke fresh facts aur figures use karke chhota, clear aur accurate Hinglish jawab do. Agar kisi figure me alag-alag reports hon to estimate/range saaf batao; agar sach me data na mile tabhi bolo ki confirm data nahi mila.`;

// Trigger live online search for current events, movies, box office, sports, prices, and factual lookups.
const REALTIME_HINT = /\b(today|now|current|latest|recent|live|score|news|price|weather|stock|update|trend|trending|viral|movie|film|release|box office|worldwide|collection|gross|earning|budget|cast|trailer|review|web series|webseries|ott|song|songs|hit|match|cricket|ipl|winner|champion|election|result|rank|top|who is|kaun hai|kab|kal|aaj|abhi|mausam|taaza|khabar|samachar|naya|nayi|kitna|kya hai|2025|2026|2027)\b/i;

async function freeWebFallbackSearch(query) {
  const parts = [];
  try {
    const rssUrl = 'https://news.google.com/rss/search?q=' + encodeURIComponent(query) + '&hl=en-IN&gl=IN&ceid=IN:en';
    const r = await fetch(rssUrl, { headers: { 'User-Agent': 'Mozilla/5.0' } });
    if (r.ok) {
      const xml = await r.text();
      const items = [...xml.matchAll(/<item>[\s\S]*?<title>(?:<!\[CDATA\[)?([\s\S]*?)(?:\]\]>)?<\/title>[\s\S]*?<pubDate>([\s\S]*?)<\/pubDate>[\s\S]*?<\/item>/g)].slice(0, 5);
      if (items.length) {
        parts.push('Recent News Snippets:\n' + items.map(m => `- ${m[1].replace(/<[^>]+>/g, '').trim()} (${m[2].trim()})`).join('\n'));
      }
    }
  } catch (e) {}
  try {
    const ddgUrl = 'https://api.duckduckgo.com/?q=' + encodeURIComponent(query) + '&format=json&no_html=1&skip_disambig=1';
    const d = await fetch(ddgUrl);
    if (d.ok) {
      const dj = await d.json();
      if (dj.AbstractText) parts.push('Summary: ' + dj.AbstractText);
    }
  } catch (e) {}
  return parts.join('\n').trim() || null;
}

async function getLiveWebContext(query) {
  if (!REALTIME_HINT.test(query)) return null;
  const todayStr = new Date().toLocaleDateString('en-IN', { day: 'numeric', month: 'short', year: 'numeric', timeZone: 'Asia/Kolkata' });
  if (TAVILY_API_KEY) {
    try {
      const res = await fetch('https://api.tavily.com/search', {
        method: 'POST',
        headers: {
          'Authorization': `Bearer ${TAVILY_API_KEY}`,
          'Content-Type': 'application/json'
        },
        body: JSON.stringify({
          query: query,
          search_depth: 'basic',
          include_answer: true,
          max_results: 5
        })
      });
      if (res.ok) {
        const data = await res.json();
        let result = `Current Date: ${todayStr}\n`;
        if (data.answer) result += `Summary: ${data.answer}\n`;
        if (data.results && data.results.length > 0) {
          result += data.results.map(item => `- ${item.title}: ${item.content}`).join('\n');
        }
        if (result.trim().length > 30) return result.trim();
      } else {
        console.error('Tavily API error:', await res.text());
      }
    } catch (err) {
      console.error('Tavily search error:', err.message);
    }
  }
  const fb = await freeWebFallbackSearch(query);
  return fb ? `Current Date: ${todayStr}\n${fb}` : null;
}

let cachedGroqModel = { id: null, resolvedAt: 0 };

async function resolveGroqModel() {
  if (cachedGroqModel.id && Date.now() - cachedGroqModel.resolvedAt < 6 * 60 * 60 * 1000) {
    return cachedGroqModel.id;
  }
  try {
    const res = await fetch('https://api.groq.com/openai/v1/models', {
      headers: { 'Authorization': `Bearer ${GROQ_API_KEY}` }
    });
    const data = await res.json();
    const ids = (data.data || []).map(m => m.id);
    if (ids.includes('llama-3.3-70b-versatile')) {
      cachedGroqModel = { id: 'llama-3.3-70b-versatile', resolvedAt: Date.now() };
      return 'llama-3.3-70b-versatile';
    }
    const bad = /guard|whisper|tts|orpheus|prompt-guard|safeguard|embed|vision|scout|maverick/i;
    const candidates = ids.filter(id => !bad.test(id));
    const pick = candidates.find(id => /70b|120b/i.test(id)) ||
                 candidates.find(id => /llama/i.test(id)) ||
                 candidates[0];
    if (pick) { cachedGroqModel = { id: pick, resolvedAt: Date.now() }; return pick; }
  } catch (err) { console.error('Model resolution failed:', err.message); }
  return 'llama-3.3-70b-versatile';
}

async function aiCreatorCoachContext(userId) {
  if (!userId) return null;
  try {
    const [users, films] = await Promise.all([readUsers(), readFilms()]);
    const me = users.find(u => u.id === userId);
    if (!me) return null;
    const followers = users.filter(u => (u.following || []).includes(me.id)).length;
    const myFilms = films.filter(f => f.ownerId === me.id && !f.pendingReview);
    const totalViews = myFilms.reduce((a, f) => a + (f.views || 0), 0);
    const totalLikes = myFilms.reduce((a, f) => a + (f.likes || 0), 0);
    const totalComments = myFilms.reduce((a, f) => a + ((f.comments || []).length), 0);
    const top3 = myFilms.slice().sort((a, b) => ((b.views || 0) + (b.likes || 0) * 3) - ((a.views || 0) + (a.likes || 0) * 3)).slice(0, 3);
    const topStr = top3.map((f, i) => `${i + 1}. "${f.title}" (${f.type}, ${f.views || 0} views, ${f.likes || 0} likes)`).join('; ');
    return `Creator: @${me.username} | Followers: ${followers} | Total Posts: ${myFilms.length} | Total Views: ${totalViews} | Total Likes: ${totalLikes} | Total Comments: ${totalComments}${topStr ? ' | Top Posts: ' + topStr : ''}`;
  } catch (e) { return null; }
}

async function aiFindRecommendedPosts(query) {
  try {
    const q = String(query || '').toLowerCase().trim();
    if (!q) return null;
    // Never show random recommended posts when user is asking about a specific/attached media item or file utility
    if (/\b(is|iss|ye|yeh|this|that|upar|pichl[ai])\s+(video|photo|reel|short|post|clip|pic|image)\b/i.test(q)) return null;
    if (/\b(zip|rar|frame|frames|extract|download|convert|crop|trim|kaun\s+hai|naam\s+batao|explain|samjhao)\b/i.test(q)) return null;
    if (!/(dikhao|recommend|suggest|show\s+me|dekhna\s+hai|batao\s+koi|koi\s+(achi|achhi|badhiya|mast|best|trending|popular|comedy|romantic|action|funny)|trending\s+(reel|reels|short|shorts|video|videos|post|posts|photo|photos)|best\s+(reel|reels|short|shorts|video|videos|film|films|movie|movies)|popular\s+(reel|reels|short|shorts|video|videos|post|posts))/i.test(q)) return null;
    const films = (await readFilms()).filter(f => !f.pendingReview && !(f.publishAt && new Date(f.publishAt).getTime() > Date.now()));
    if (!films.length) return null;
    const words = q.replace(/[#@]/g, '').split(/\s+/).filter(w => w.length >= 3 && !/^(dikhao|recommend|suggest|best|koi|achi|kuch|show|please|mujhe|video|reel|reels|short|shorts|photo|photos|trending|popular|dekhna|hai|hain)$/.test(w));
    let pool = films;
    if (/\b(reel|reels|short|shorts)\b/i.test(q)) {
      const sh = pool.filter(f => f.type === 'short');
      if (sh.length) pool = sh;
    } else if (/\b(photo|photos|pic|pics)\b/i.test(q)) {
      const ph = pool.filter(f => f.type === 'photo');
      if (ph.length) pool = ph;
    } else if (/\b(full video|film|movie)\b/i.test(q)) {
      const fm = pool.filter(f => f.type === 'film');
      if (fm.length) pool = fm;
    }
    if (words.length) {
      const matched = pool.filter(f => {
        const hay = [f.title, f.description, f.genre, f.ownerUsername, ...(f.hashtags || [])].join(' ').toLowerCase();
        return words.some(w => hay.includes(w));
      });
      if (matched.length) pool = matched;
    }
    const top = pool.slice().sort((a, b) => ((b.views || 0) + (b.likes || 0) * 3) - ((a.views || 0) + (a.likes || 0) * 3)).slice(0, 4);
    const directUrl = makeDirectUrlCache();
    return await Promise.all(top.map(async f => {
      const slide0 = Array.isArray(f.slides) && f.slides[0] ? f.slides[0] : null;
      const posterKey = f.posterFile || (slide0 && slide0.mediaType === 'photo' ? slide0.key : null);
      return {
        id: f.id,
        title: (f.title || 'Untitled').slice(0, 60),
        type: f.type || 'film',
        ownerId: f.ownerId || '',
        ownerUsername: f.ownerUsername || 'user',
        views: f.views || 0,
        likes: f.likes || 0,
        posterUrl: posterKey ? await directUrl(posterKey, f.storageProvider) : null
      };
    }));
  } catch (e) { return null; }
}

function buildAiFollowUpSuggestions(userText) {
  const q = String(userText || '').toLowerCase();
  if (/grow|profile|views|followers|coach|reach|analytics|viral/i.test(q)) {
    return ['🔥 Viral hashtags do', '🎬 Next reel idea batao', '⏰ Best time to post'];
  }
  if (/caption|hashtag|bio|title/i.test(q)) {
    return ['✨ 3 aur captions likho', '🔥 Trending #tags do', '🎵 Matching song suggest karo'];
  }
  if (/reel|video|dikhao|recommend|trending|movie|film/i.test(q)) {
    return ['⚡ Aur trending reels dikhao', '📈 Mera profile analyze karo', '✨ Viral caption likho'];
  }
  return ['🔍 Aur detail batao', '📈 Mera profile analyze karo', '🎬 Trending reels dikhao'];
}

async function generateInlineMentionReply(questionText, extraContext) {
  if (!GROQ_API_KEY) return null;
  const cleanQ = String(questionText || '').replace(/@ask\s*ai\b/gi, '').trim() || 'Is post ke baare me batao';
  const msgs = [
    { role: 'system', content: AI_SYSTEM_PROMPT + '\nKeep this inline @AskAI reply very crisp (2-4 short lines max, friendly Hinglish).' }
  ];
  if (extraContext) msgs.push({ role: 'system', content: extraContext });
  msgs.push({ role: 'user', content: cleanQ });
  try {
    let { ok, data } = await callGroqChat('llama-3.1-8b-instant', msgs);
    if (!ok) {
      const fallbackModel = await resolveGroqModel();
      ({ ok, data } = await callGroqChat(fallbackModel, msgs));
    }
    return (ok && data.choices && data.choices[0] && data.choices[0].message && data.choices[0].message.content) || null;
  } catch (e) { return null; }
}

async function callGroqChat(model, messages) {
  const res = await fetch('https://api.groq.com/openai/v1/chat/completions', {
    method: 'POST',
    headers: {
      'Authorization': `Bearer ${GROQ_API_KEY}`,
      'Content-Type': 'application/json'
    },
    body: JSON.stringify({ model, messages, max_tokens: 1500 })
  });
  const data = await res.json();
  return { ok: res.ok, data };
}

async function aiSiteContext(query) {
  try {
    const q = String(query || '').toLowerCase().replace(/^#/, '').trim();
    if (q.length < 3) return null;
    const words = q.split(/\s+/).filter(w => w.length >= 3 && !/^(kya|kaise|kaha|hai|hain|ka|ki|ke|video|photo|post|dikha|dikhao|batao|mein|me|ye|wo)$/.test(w));
    if (!words.length) return null;
    const films = await readFilms();
    const hits = films.filter(f => !f.pendingReview && !(f.publishAt && new Date(f.publishAt).getTime() > Date.now())).filter(f => {
      const hay = [f.title, f.description, f.ownerUsername, ...(f.hashtags || [])].join(' ').toLowerCase();
      return words.some(w => hay.includes(w));
    }).slice(0, 8);
    if (!hits.length) return null;
    return hits.map(f => `- ${f.type === 'short' ? 'Short' : f.type === 'photo' ? 'Photo' : 'Video'}: "${f.title}" | creator: @${f.ownerUsername} | ${f.uploadedAt ? new Date(f.uploadedAt).toLocaleDateString('en-IN') : ''} | views: ${f.views || 0} | likes: ${f.likes || 0}${(f.hashtags || []).length ? ' | tags: ' + f.hashtags.join(', ') : ''}`).join('\n');
  } catch (e) { return null; }
}

const GROQ_VISION_MODEL = process.env.GROQ_VISION_MODEL || 'meta-llama/llama-4-scout-17b-16e-instruct';
let cachedGroqVisionModels = { ids: [], resolvedAt: 0 };
async function resolveGroqVisionModels(forceRefresh) {
  const TTL = 30 * 60 * 1000;
  if (!forceRefresh && cachedGroqVisionModels.ids.length && Date.now() - cachedGroqVisionModels.resolvedAt < TTL) {
    return cachedGroqVisionModels.ids;
  }
  const ordered = [];
  const addUnique = (id) => { if (id && !ordered.includes(id)) ordered.push(id); };
  try {
    const res = await fetch('https://api.groq.com/openai/v1/models', {
      headers: { 'Authorization': `Bearer ${GROQ_API_KEY}` }
    });
    if (res.ok) {
      const json = await res.json();
      const activeIds = (json.data || []).filter(m => m.active !== false).map(m => m.id);
      const visionIds = activeIds.filter(id => /(llama-4-scout|llama-4-maverick|vision|llava|pixtral|qwen.*vl)/i.test(id) && !/guard|whisper|tts/i.test(id));
      if (process.env.GROQ_VISION_MODEL && activeIds.includes(process.env.GROQ_VISION_MODEL)) {
        addUnique(process.env.GROQ_VISION_MODEL);
      }
      visionIds.filter(id => /llama-4-scout/i.test(id)).forEach(addUnique);
      visionIds.filter(id => /llama-4-maverick/i.test(id)).forEach(addUnique);
      visionIds.forEach(addUnique);
    }
  } catch (err) {
    console.error('Vision model discovery failed:', err.message);
  }
  // Keep configured default as last-resort candidate if discovery returned empty
  if (!ordered.length) addUnique(GROQ_VISION_MODEL);
  cachedGroqVisionModels = { ids: ordered, resolvedAt: Date.now() };
  return ordered;
}
function runFfmpegBin(args) {
  return new Promise((resolve, reject) => execFile(require('ffmpeg-static'), args, { timeout: 60000 }, err => err ? reject(err) : resolve()));
}

function guessImageMime(buf, key) {
  if (buf && buf.length >= 12) {
    if (buf[0] === 0x89 && buf[1] === 0x50 && buf[2] === 0x4E && buf[3] === 0x47) return 'image/png';
    if (buf[0] === 0xFF && buf[1] === 0xD8) return 'image/jpeg';
    if (buf[0] === 0x47 && buf[1] === 0x49 && buf[2] === 0x46) return 'image/gif';
    if (buf.slice(0, 4).toString() === 'RIFF' && buf.slice(8, 12).toString() === 'WEBP') return 'image/webp';
  }
  const ext = path.extname(String(key || '')).toLowerCase();
  if (ext === '.png') return 'image/png';
  if (ext === '.webp') return 'image/webp';
  if (ext === '.gif') return 'image/gif';
  return 'image/jpeg';
}

// The user sent a photo or a video in the Ask AI chat: look at it and explain it (Hindi by default)
async function answerWithMedia(msg) {
  const userText = String(msg.text || '').trim();
  if (/\b(zip|rar|tar)\b/i.test(userText) && /\b(frame|frames|photo|photos|image|images|nikal|extract|download)\b/i.test(userText)) {
    return 'Main chat me direct **.zip file** bana kar ya video ke saare frames extract karke download link nahi de sakta.\n\n**Aap kya kar sakte hain:**\n• Agar aapko is video ke kisi scene, person ya topic ke baare me jaanna hai to mujhse pooch sakte hain — main explain kar dunga.\n• Video se frames nikalne ke liye phone me **Video to Photo / Frame Grabber** app ya browser me free online *Video to JPG* tool use kar sakte hain.';
  }
  const question = userText || 'Is photo/video ko dhyan se dekho aur detail me explain karo ki isme kya hai, kaun hai (agar mashhoor chehra/character/cheez hai to naam batao), aur kya ho raha hai.';
  const parts = [];
  let note = '';
  if (msg.metaInfo) note += msg.metaInfo + '\n';
  if (msg.fileName) note += `Uploaded file name: "${msg.fileName}"\n`;
  const tmp = path.join(os.tmpdir(), 'askai-' + String(msg.id || Date.now()).replace(/[^A-Za-z0-9]/g, '') + '-' + Math.random().toString(36).slice(2, 6));
  const cleanup = [];
  try {
    const buf = await gdGetByKey(msg.mediaKey);
    if (buf.length > 40 * 1024 * 1024) return 'Ye file bahut badi hai (40 MB se chhoti file bhejo).';
    if (msg.mediaType === 'photo') {
      // Groq base64 image limit is 4 MB (~3 MB raw). Resize/compress via ffmpeg if > 2.5 MB or non-standard format
      let imgBuf = buf;
      let mime = guessImageMime(buf, msg.mediaKey);
      const ext = path.extname(String(msg.mediaKey || '')).toLowerCase();
      if (buf.length > 2.5 * 1024 * 1024 || !['.jpg', '.jpeg', '.png', '.webp'].includes(ext)) {
        const pin = tmp + (ext || '.img');
        const pout = tmp + '-norm.jpg';
        cleanup.push(pin, pout);
        fs.writeFileSync(pin, buf);
        try {
          await runFfmpegBin(['-y', '-i', pin, '-vf', "scale='min(1280,iw)':-2", '-q:v', '4', '-frames:v', '1', pout]);
          if (fs.existsSync(pout)) {
            imgBuf = fs.readFileSync(pout);
            mime = 'image/jpeg';
          }
        } catch (e) { /* fallback to original buffer */ }
      }
      parts.push({ type: 'image_url', image_url: { url: `data:${mime};base64,` + imgBuf.toString('base64') } });
    } else {
      const vin = tmp + (path.extname(String(msg.mediaKey || '')) || '.mp4');
      cleanup.push(vin);
      fs.writeFileSync(vin, buf);
      // Extract up to 4 frames; fallback to single first frame for very short videos (< 4s)
      try { await runFfmpegBin(['-y', '-i', vin, '-vf', "fps=1/3,scale='min(640,iw)':-2", '-frames:v', '4', tmp + '-f%d.jpg']); } catch (e) {}
      for (let i = 1; i <= 4; i++) {
        const f = tmp + '-f' + i + '.jpg'; cleanup.push(f);
        if (fs.existsSync(f)) parts.push({ type: 'image_url', image_url: { url: 'data:image/jpeg;base64,' + fs.readFileSync(f).toString('base64') } });
      }
      if (!parts.length) {
        const f0 = tmp + '-f0.jpg'; cleanup.push(f0);
        try { await runFfmpegBin(['-y', '-i', vin, '-vf', "scale='min(640,iw)':-2", '-frames:v', '1', f0]); } catch (e) {}
        if (fs.existsSync(f0)) parts.push({ type: 'image_url', image_url: { url: 'data:image/jpeg;base64,' + fs.readFileSync(f0).toString('base64') } });
      }
      const mp3 = tmp + '.mp3'; cleanup.push(mp3);
      try {
        await runFfmpegBin(['-y', '-i', vin, '-vn', '-ac', '1', '-ar', '16000', '-t', '90', '-b:a', '32k', mp3]);
        if (fs.existsSync(mp3) && fs.statSync(mp3).size > 200) {
          const fd = new FormData();
          fd.append('file', new Blob([fs.readFileSync(mp3)], { type: 'audio/mpeg' }), 'audio.mp3');
          fd.append('model', 'whisper-large-v3');
          fd.append('response_format', 'json');
          const tr = await fetch('https://api.groq.com/openai/v1/audio/transcriptions', { method: 'POST', headers: { Authorization: 'Bearer ' + GROQ_API_KEY }, body: fd });
          const tj = await tr.json().catch(() => ({}));
          if (tj.text && String(tj.text).trim()) note += 'Video audio/speech transcript: "' + String(tj.text).trim().slice(0, 2000) + '"\n';
        }
      } catch (e) { /* no audio or transcription failed: frames are still used */ }
    }
  } catch (e) {
    cleanup.forEach(f => { try { fs.unlinkSync(f); } catch (x) {} });
    return 'Is photo/video ko open karne me dikkat aayi. Chhoti ya saaf file bhej kar dobara try karo.';
  }
  cleanup.forEach(f => { try { fs.unlinkSync(f); } catch (x) {} });
  if (!parts.length && !note) return 'Is media ko process nahi kar paaye. Kripya dobara bhejein.';
  const text = question + '\n\n' + (note ? note.trim() + '\n\n' : '') +
    'Jawab usi bhasha me do jisme user ne pucha hai (default Hinglish/Hindi). Simple shabdon me, chhote points me (**bold** headings ke saath) samjhao. Agar photo/video me koi mashhoor insaan (celebrity, actor, cricketer, public figure), character, brand, jagah ya cheez dikhe ya file/post ka naam ho, to uska naam zaroor batao.';
  const visionModels = await resolveGroqVisionModels(false);
  let r = { ok: false, data: null };
  if (parts.length) {
    for (const vModel of visionModels) {
      const fullMsgs = [{ role: 'system', content: AI_SYSTEM_PROMPT }, { role: 'user', content: [{ type: 'text', text }, ...parts] }];
      r = await callGroqChat(vModel, fullMsgs);
      if (r.ok) break;
      const errMsg = (r.data && r.data.error && r.data.error.message) || '';
      if (/does not exist|decommissioned|not found|access/i.test(errMsg)) continue;
      // Retry with fewer frames (in case of image count/payload size limit) and user-only prompt
      const slimParts = parts.slice(0, 1);
      const userOnlyMessages = [{ role: 'user', content: [{ type: 'text', text: AI_SYSTEM_PROMPT + '\n\n' + text }, ...slimParts] }];
      r = await callGroqChat(vModel, userOnlyMessages);
      if (r.ok) break;
    }
    // If cached vision list went stale, refresh once and retry
    if (!r.ok) {
      const freshModels = await resolveGroqVisionModels(true);
      for (const vModel of freshModels) {
        if (visionModels.includes(vModel)) continue;
        const userOnlyMessages = [{ role: 'user', content: [{ type: 'text', text: AI_SYSTEM_PROMPT + '\n\n' + text }, ...parts.slice(0, 2)] }];
        r = await callGroqChat(vModel, userOnlyMessages);
        if (r.ok) break;
      }
    }
  }
  // Graceful text-model fallback using post metadata & Whisper audio transcript (never expose raw model-missing errors)
  if (!r.ok) {
    try {
      const textModel = await resolveGroqModel();
      const fallbackPrompt = note
        ? `User ne ek ${msg.mediaType === 'photo' ? 'photo' : 'video'} share/upload kiya aur ye pucha: "${question}"\n\nAvailable details (post metadata / audio transcript):\n${note.trim()}\n\nNote: Visual frames abhi temporarily analyze nahi ho paaye, isliye available details ke basis par helpful Hinglish jawab do (agar visual details missing hon to politely mention karo).`
        : `User ne ek ${msg.mediaType === 'photo' ? 'photo' : 'video'} bheja aur pucha: "${question}". Visual scan abhi temporarily unavailable hai. Politely Hinglish me batao aur bolo ki thodi der baad try karein ya text me pooch lein.`;
      r = await callGroqChat(textModel, [
        { role: 'system', content: AI_SYSTEM_PROMPT },
        { role: 'user', content: fallbackPrompt }
      ]);
    } catch (e) {}
  }
  if (!r.ok) return 'Abhi is media ko scan karne me temporary problem aa rahi hai. Thodi der baad dobara try karein ya text me sawaal pooch lein.';
  return (r.data.choices && r.data.choices[0] && r.data.choices[0].message && r.data.choices[0].message.content) || 'Samajh nahi aaya, dobara pucho.';
}

async function resolveSharedPostMedia(msg, overrideText) {
  const post = (await readFilms()).find(f => f.id === msg.shortId);
  if (!post) return null;
  const slide0 = Array.isArray(post.slides) && post.slides[0] ? post.slides[0] : null;
  const isPhoto = post.type === 'photo' ? (!slide0 || slide0.mediaType === 'photo') : false;
  const key = isPhoto
    ? (post.posterFile || (slide0 && slide0.key) || post.videoFile)
    : (post.videoFile || (slide0 && slide0.key) || post.posterFile);
  if (!key) return null;
  const metaInfo = `Shared Post Details — Title/Name: "${post.title || 'Untitled'}" | Creator: @${post.ownerUsername || 'unknown'}${post.description ? ' | Description: "' + post.description + '"' : ''}${(post.hashtags || []).length ? ' | Hashtags: #' + post.hashtags.join(' #') : ''}`;
  return {
    id: msg.id,
    text: overrideText !== undefined ? overrideText : (msg.text || ''),
    mediaKey: key,
    mediaType: isPhoto ? 'photo' : 'video',
    fileName: post.title || null,
    metaInfo
  };
}

const MEDIA_FOLLOWUP_RE = /\b(photo|image|pic|picture|video|reel|short|clip|post|media|isko|iske|isme|ispe|is\s+photo|is\s+video|ye\s+kaun|yeh\s+kaun|kaun\s+hai|kya\s+hai|naam\s+kya|naam\s+batao|explain|samjhao|describe|identify|pebchano|pehchano|bheja|bheji|upar\s+wali|upar\s+wale|pichli|last)\b/i;

async function callAiAssistant(recentMessages, currentUserId, aiMode = 'default') {
  if (!GROQ_API_KEY) {
    return "Groq API key is not set. Please add GROQ_API_KEY.";
  }

  const validMsgs = recentMessages.filter(m => !m.unsent);
  const rawLast = validMsgs.slice(-1)[0];

  // 1. Direct shared post (short/film/photo)
  if (rawLast && rawLast.senderId !== AI_ASSISTANT_ID && rawLast.type === 'short' && rawLast.shortId) {
    const mediaPayload = await resolveSharedPostMedia(rawLast);
    if (mediaPayload) return await answerWithMedia(mediaPayload);
  }
  // 2. Direct uploaded photo or video
  if (rawLast && rawLast.senderId !== AI_ASSISTANT_ID && (rawLast.mediaType === 'photo' || rawLast.mediaType === 'video') && rawLast.mediaKey) {
    return await answerWithMedia(rawLast);
  }
  // 2b. Voice message sent to Ask AI: transcribe via Whisper and answer
  if (rawLast && rawLast.senderId !== AI_ASSISTANT_ID && (rawLast.type === 'voice' || rawLast.mediaType === 'voice') && rawLast.mediaKey) {
    try {
      const vbuf = await gdGetByKey(rawLast.mediaKey);
      const fd = new FormData();
      fd.append('file', new Blob([vbuf], { type: 'audio/webm' }), 'voice.webm');
      fd.append('model', 'whisper-large-v3');
      fd.append('response_format', 'json');
      const tr = await fetch('https://api.groq.com/openai/v1/audio/transcriptions', {
        method: 'POST', headers: { Authorization: 'Bearer ' + GROQ_API_KEY }, body: fd
      });
      const tj = await tr.json().catch(() => ({}));
      if (tj && tj.text && String(tj.text).trim()) {
        rawLast.text = String(tj.text).trim();
      } else {
        return 'Aapki voice message saaf sunai nahi di. Kripya dobara bolein ya text me likhein.';
      }
    } catch (e) {
      return 'Voice message samajhne me dikkat aayi. Kripya text me pucho.';
    }
  }
  // 3. Follow-up question about a recently sent photo, video, or shared post in the last few messages!
  if (rawLast && rawLast.senderId !== AI_ASSISTANT_ID && rawLast.type === 'text' && (rawLast.text || '').trim()) {
    const recentWindow = validMsgs.slice(-8, -1).reverse();
    const prevMediaMsg = recentWindow.find(m =>
      m.senderId !== AI_ASSISTANT_ID &&
      (((m.mediaType === 'photo' || m.mediaType === 'video') && m.mediaKey) || (m.type === 'short' && m.shortId))
    );
    // If the user just sent media right before this text, or if their text references the media/asks "naam batao / ye kaun hai / explain karo"
    const prevUserMsg = validMsgs.filter(m => m.senderId !== AI_ASSISTANT_ID).slice(-2, -1)[0];
    const justSentMedia = prevUserMsg && prevMediaMsg && prevUserMsg.id === prevMediaMsg.id;
    if (prevMediaMsg && (justSentMedia || MEDIA_FOLLOWUP_RE.test(rawLast.text))) {
      if (prevMediaMsg.type === 'short' && prevMediaMsg.shortId) {
        const mediaPayload = await resolveSharedPostMedia(prevMediaMsg, rawLast.text);
        if (mediaPayload) return await answerWithMedia(mediaPayload);
      } else {
        return await answerWithMedia({ ...prevMediaMsg, text: rawLast.text });
      }
    }
  }

  const history = recentMessages
    .filter(m => !m.unsent && (m.text || '').trim())
    .slice(-16)
    .map(m => ({
      role: m.senderId === AI_ASSISTANT_ID ? 'assistant' : 'user',
      content: m.text
    }));

  // Keep the conversation starting on a real user turn (our seeded welcome message is 'assistant').
  while (history.length && history[0].role === 'assistant') history.shift();
  if (!history.length) return "Hi! I’m Ask AI. You can ask me anything.";

  const latestUserText = history[history.length - 1].content;
  const wantsCoach = aiMode === 'audit' || aiMode === 'creator' || /\b(grow|growth|profile|views|followers|analytics|coach|reach|viral|mera account|meri post|tips|kaise badhaye)\b/i.test(latestUserText);
  const [webData, siteData, coachData] = await Promise.all([
    getLiveWebContext(latestUserText),
    aiSiteContext(latestUserText),
    wantsCoach ? aiCreatorCoachContext(currentUserId) : Promise.resolve(null)
  ]);

  const messages = [{ role: 'system', content: AI_SYSTEM_PROMPT }];
  if (coachData) {
    messages.push({ role: 'system', content: `[Personal Creator Coach Stats for this user — use these real numbers to give specific, practical growth advice]:\n${coachData}` });
  }
  if (siteData) {
    messages.push({ role: 'system', content: `[Site Context] (app ke public posts ki details, media ki andar ki cheez nahi):\n${siteData}` });
  }
  if (webData) {
    messages.push({
      role: 'system',
      content: `[Live Web Context]:\n${webData}`
    });
  }
  const AI_MODE_RULES = {
    creator: 'ACTIVE MODE: Creator Coach. Give viral hooks, Reel script ideas, retention tips, and actionable creator growth advice in crisp Hinglish.',
    funny: 'ACTIVE MODE: Funny Dost. Reply like a witty, playful Hinglish friend with light humor and punchy banter while still being helpful.',
    tutor: 'ACTIVE MODE: Study Tutor. Explain clearly step-by-step like a patient, structured teacher using simple examples.',
    audit: 'ACTIVE MODE: Profile Auditor. Analyze the user\'s profile, bio, posting cadence, views, and engagement, and give 3-5 concrete, numbered improvements.'
  };
  if (aiMode && AI_MODE_RULES[aiMode]) {
    messages.push({ role: 'system', content: AI_MODE_RULES[aiMode] });
  }
  messages.push(...history);

  try {
    // Smart Fast-Model Routing: use ultra-fast 8B Instant for quick conversational/app-help queries without web search
    const useFastModel = !webData && !wantsCoach && latestUserText.length <= 140 && history.length <= 8;
    const primaryModel = useFastModel ? 'llama-3.1-8b-instant' : await resolveGroqModel();
    let { ok, data } = await callGroqChat(primaryModel, messages);
    if (!ok && useFastModel) {
      const deepModel = await resolveGroqModel();
      ({ ok, data } = await callGroqChat(deepModel, messages));
    }

    if (!ok && /does not exist|decommissioned|not found/i.test((data.error && data.error.message) || '')) {
      // Cached model just went stale — force a fresh lookup and retry once.
      cachedGroqModel = { id: null, resolvedAt: 0 };
      const freshModel = await resolveGroqModel();
      ({ ok, data } = await callGroqChat(freshModel, messages));
    }

    if (!ok) {
      console.error('Groq API Error:', JSON.stringify(data));
      return "Could not reply right now (error: " + (data.error && data.error.message || 'unknown') + ")";
    }
    return (data.choices && data.choices[0] && data.choices[0].message && data.choices[0].message.content) || "I didn’t understand, please ask again.";
  } catch (err) {
    console.error('Ask AI error:', err.message);
    return "Error: please try again later.";
  }
}
async function ensureAiConversation(userId){
  const convos = await readConversations();
  const id = conversationIdFor(userId, AI_ASSISTANT_ID);
  let convo = convos.find(c => c.id === id);
  if (convo) return convo;
  convo = { id, participants: [userId, AI_ASSISTANT_ID], updatedAt: new Date().toISOString(), lastMessage: null };
  convos.push(convo);
  await writeConversations(convos);

  const welcomeMsg = {
    id: Date.now().toString(36) + Math.random().toString(36).slice(2, 7),
    conversationId: id, senderId: AI_ASSISTANT_ID,
    type: 'text', text: "Hi! I’m Ask AI 🤖 — if you have any problem using TAMASHA (account, upload, follow, anything), ask me here.",
    mediaKey: null, mediaType: null, storageProvider: null, duration: null,
    shortId: null, shortTitle: null, shortOwnerUsername: null,
    createdAt: new Date().toISOString(), editedAt: null,
    deletedFor: [], unsent: false, readBy: [AI_ASSISTANT_ID]
  };
  await writeChatMessages(id, [welcomeMsg]);
  convo.updatedAt = welcomeMsg.createdAt;
  convo.lastMessage = { senderId: AI_ASSISTANT_ID, preview: previewForMessage(welcomeMsg), createdAt: welcomeMsg.createdAt };
  await writeConversations(convos);
  return convo;
}

async function triggerAiReply(conversationId, currentUserId, aiMode = 'default'){
  return gdWithLock('ai:' + conversationId, async () => {
  try {
    const messages = await readChatMessages(conversationId);
    const lastUserMsg = messages.slice().reverse().find(m => m && !m.unsent && m.senderId !== AI_ASSISTANT_ID);
    const lastUserText = (lastUserMsg && lastUserMsg.text) || '';
    const isMediaTurn = Boolean(lastUserMsg && (lastUserMsg.type === 'short' || lastUserMsg.mediaKey));
    const [replyText, recPosts] = await Promise.all([
      callAiAssistant(messages, currentUserId, aiMode),
      isMediaTurn ? Promise.resolve(null) : aiFindRecommendedPosts(lastUserText)
    ]);
    const isErrorReply = /^(Media samajhne me|Abhi is media ko scan|Could not reply|Error:)/i.test(String(replyText || ''));
    const aiMsg = {
      id: Date.now().toString(36) + Math.random().toString(36).slice(2, 7),
      conversationId, senderId: AI_ASSISTANT_ID,
      type: 'text', text: replyText,
      recommendedPosts: (!isErrorReply && recPosts && recPosts.length) ? recPosts : null,
      aiSuggestions: buildAiFollowUpSuggestions(lastUserText),
      mediaKey: null, mediaType: null, storageProvider: null, duration: null,
      shortId: null, shortTitle: null, shortOwnerUsername: null,
      createdAt: new Date().toISOString(), editedAt: null,
      deletedFor: [], unsent: false, readBy: [AI_ASSISTANT_ID]
    };
    const all = await readChatMessages(conversationId);
    all.push(aiMsg);
    await writeChatMessages(conversationId, all);

    const convos = await readConversations();
    const convo = convos.find(c => c.id === conversationId);
    if (convo) {
      convo.updatedAt = aiMsg.createdAt;
      convo.lastMessage = { senderId: AI_ASSISTANT_ID, preview: previewForMessage(aiMsg), createdAt: aiMsg.createdAt };
      await writeConversations(convos);
    }
    // Notify ONLY if the user has left the Ask AI chat (closed it / switched app / locked phone).
    // If they are still looking at the chat, the reply just appears in the bubble list — no bell, no push.
    if (!isViewingAiChat(currentUserId)) {
      await notify(currentUserId, {
        type: 'message', fromUserId: AI_ASSISTANT_ID, fromUsername: AI_ASSISTANT_USERNAME,
        conversationId, message: '@Ask AI replied to you'
      });
    }
  } catch (err) { console.error('triggerAiReply failed:', err.message); }
  });
}

// In-memory presence for the Ask AI chat (no storage reads/writes; resets on restart, which is fine).
// The client pings every few seconds while the AI chat is open AND the page is visible, and sends
// active:false the moment the chat is closed / page hidden. The TTL is the fallback if the app is killed.
const AI_VIEW_TTL_MS = 9000;
const aiViewing = new Map(); // userId -> last ping timestamp
function isViewingAiChat(userId) {
  const ts = aiViewing.get(userId);
  if (!ts) return false;
  if (Date.now() - ts > AI_VIEW_TTL_MS) { aiViewing.delete(userId); return false; }
  return true;
}
app.post('/api/ai/viewing', (req, res) => {
  const currentUser = getUserFromReq(req);
  if (!currentUser) return res.status(401).json({ error: 'Login required' });
  if (req.body && req.body.active) aiViewing.set(currentUser.id, Date.now());
  else aiViewing.delete(currentUser.id);
  res.json({ ok: true });
});

app.post('/api/ai/regenerate', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const convo = await ensureAiConversation(currentUser.id);
    const msgs = await readChatMessages(convo.id);
    if (msgs.length > 1 && msgs[msgs.length - 1].senderId === AI_ASSISTANT_ID) {
      msgs.pop();
      await writeChatMessages(convo.id, msgs);
    }
    triggerAiReply(convo.id, currentUser.id).catch(() => {});
    res.json({ ok: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/ai/clear', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const convo = await ensureAiConversation(currentUser.id);
    const oldMsgs = await readChatMessages(convo.id);
    for (const m of oldMsgs) {
      if (m.mediaKey) await storeDelete(m.mediaKey).catch(() => {});
    }
    const welcomeMsg = {
      id: Date.now().toString(36) + Math.random().toString(36).slice(2, 7),
      conversationId: convo.id, senderId: AI_ASSISTANT_ID,
      type: 'text', text: "Hi! I’m Ask AI 🤖 — chat clear ho gayi hai. Koi bhi photo, video ya sawaal bhejo!",
      mediaKey: null, mediaType: null, storageProvider: null, duration: null,
      shortId: null, shortTitle: null, shortOwnerUsername: null,
      createdAt: new Date().toISOString(), editedAt: null,
      deletedFor: [], unsent: false, readBy: [AI_ASSISTANT_ID, currentUser.id]
    };
    await writeChatMessages(convo.id, [welcomeMsg]);
    const convos = await readConversations();
    const c = convos.find(x => x.id === convo.id);
    if (c) {
      c.updatedAt = welcomeMsg.createdAt;
      c.lastMessage = { senderId: AI_ASSISTANT_ID, preview: previewForMessage(welcomeMsg), createdAt: welcomeMsg.createdAt };
      await writeConversations(convos);
    }
    res.json({ ok: true, messages: [welcomeMsg] });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/ai/caption', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    if (!GROQ_API_KEY) return res.status(400).json({ error: 'GROQ_API_KEY is not set' });
    const title = String((req.body && req.body.title) || '').trim().slice(0, 120);
    const type = String((req.body && req.body.type) || 'video').trim();
    const genre = String((req.body && req.body.genre) || '').trim();
    if (!title) return res.status(400).json({ error: 'Pehle Title likho taaki AI caption bana sake' });
    const prompt = `Post Title: "${title}"
Content Type: ${type}${genre ? "\\nGenre/Topic: " + genre : ''}

Is post ke liye ek catchy, engaging Hinglish caption (1-2 lines) aur uske neeche 6-8 trending relevant #hashtags likho. Sirf caption aur hashtags output karo, koi extra intro ya quotes mat likho.`;
    const model = await resolveGroqModel();
    const { ok, data } = await callGroqChat(model, [
      { role: 'system', content: 'Tum social media content expert ho jo Hinglish me viral captions aur #hashtags likhta hai.' },
      { role: 'user', content: prompt }
    ]);
    if (!ok) return res.status(500).json({ error: (data && data.error && data.error.message) || 'AI error' });
    const caption = ((data.choices && data.choices[0] && data.choices[0].message && data.choices[0].message.content) || '').trim().replace(/^["']|["']$/g, '');
    res.json({ caption });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ===================== CHAT / DM ROUTES =====================

app.get('/api/conversations', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    await ensureAiConversation(currentUser.id);
    const list = (await readConversations()).filter(c => c.participants.includes(currentUser.id));
    const users = await readUsers();
    const meUser = users.find(u => u.id === currentUser.id);
    const pinnedSet = new Set(Array.isArray(meUser && meUser.pinnedConvoIds) ? meUser.pinnedConvoIds : []);
    const directUrl = makeDirectUrlCache();

    const outRaw = await Promise.all(list
      .sort((a, b) => new Date(b.updatedAt) - new Date(a.updatedAt))
      .map(async c => {
        const allMessages = await readChatMessages(c.id);
        const visibleMessages = allMessages.filter(m => !(m.deletedFor || []).includes(currentUser.id));
        const lastVisible = visibleMessages.length ? visibleMessages[visibleMessages.length - 1] : null;
        const dynamicLastMessage = lastVisible
          ? { senderId: lastVisible.senderId, preview: previewForMessage(lastVisible), createdAt: lastVisible.createdAt }
          : null;
        const unreadCount = visibleMessages.filter(m => m.senderId !== currentUser.id && !m.unsent &&
          !(m.readBy || []).includes(currentUser.id)).length;

        // Group Chat
        if (c.type === 'group') {
          return {
            id: c.id,
            type: 'group',
            title: c.title || 'Group Chat',
            description: c.description || '',
            avatarUrl: c.avatarKey ? await directUrl(c.avatarKey, c.storageProvider || 'gdrive') : null,
            ownerId: c.ownerId,
            admins: c.admins || [c.ownerId],
            memberCount: (c.participants || []).length,
            onlyAdminsCanPost: !!c.onlyAdminsCanPost,
            isMuted: !!(c.mutedFor && c.mutedFor.includes(currentUser.id)),
            lastMessage: dynamicLastMessage || c.lastMessage,
            updatedAt: (lastVisible && lastVisible.createdAt) || c.updatedAt,
            unreadCount
          };
        }

        // Broadcast Channel
        if (c.type === 'channel') {
          const owner = users.find(u => u.id === c.ownerId);
          return {
            id: c.id,
            type: 'channel',
            title: c.title || 'Broadcast Channel',
            description: c.description || '',
            avatarUrl: c.avatarKey ? await directUrl(c.avatarKey, c.storageProvider || 'gdrive') : (owner && owner.profileImage ? await directUrl(owner.profileImage, owner.avatarStorageProvider) : null),
            ownerId: c.ownerId,
            ownerUsername: owner ? owner.username : 'Creator',
            ownerVerified: !!(owner && owner.verified),
            admins: c.admins || [c.ownerId],
            memberCount: (c.participants || []).length,
            pinnedMessage: c.pinnedMessage || null,
            isMuted: !!(c.mutedFor && c.mutedFor.includes(currentUser.id)),
            lastMessage: dynamicLastMessage || c.lastMessage,
            updatedAt: (lastVisible && lastVisible.createdAt) || c.updatedAt,
            unreadCount
          };
        }

        // Direct Message (1-on-1)
        const otherId = c.participants.find(p => p !== currentUser.id);
        if (otherId === AI_ASSISTANT_ID) {
          return { id: c.id, type: 'dm', otherUser: AI_ASSISTANT_USER, lastMessage: dynamicLastMessage || c.lastMessage, updatedAt: (lastVisible && lastVisible.createdAt) || c.updatedAt, unreadCount };
        }
        if (c.hiddenFor && c.hiddenFor[currentUser.id] && !visibleMessages.length) {
          return null;
        }
        const other = users.find(u => u.id === otherId);
        const streakInfo = computeConversationStreak(visibleMessages);
        return {
          id: c.id,
          type: 'dm',
          vanishMode: !!c.vanishMode,
          streakDays: streakInfo.streakDays,
          streakActiveToday: streakInfo.streakActiveToday,
          otherUser: other ? {
            id: other.id, username: other.username,
            verified: !!other.verified,
            profileImage: other.profileImage ? await directUrl(other.profileImage, other.avatarStorageProvider) : null,
            online: isUserOnline(other)
          } : { id: otherId, username: 'Unknown user', verified: false, profileImage: null, online: false },
          lastMessage: dynamicLastMessage,
          updatedAt: (lastVisible && lastVisible.createdAt) || c.updatedAt,
          unreadCount
        };
      }));
    const convoMap = new Map(list.map(c => [c.id, c]));
    const out = outRaw.filter(Boolean).map(item => {
      const rawC = convoMap.get(item.id);
      return { ...item, pinned: pinnedSet.has(item.id), theme: (rawC && rawC.theme) || 'default' };
    }).sort((a, b) => ((b.pinned ? 1 : 0) - (a.pinned ? 1 : 0)) || (new Date(b.updatedAt || 0) - new Date(a.updatedAt || 0)));
    res.json({ conversations: out });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/conversations/unread-count', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.json({ unreadCount: 0 });
    const list = (await readConversations()).filter(c => c.participants.includes(currentUser.id));
    let total = 0;
    for (const c of list) {
      const messages = await readChatMessages(c.id);
      total += messages.filter(m => m.senderId !== currentUser.id && !m.unsent &&
        !(m.deletedFor || []).includes(currentUser.id) && !(m.readBy || []).includes(currentUser.id)).length;
    }
    res.json({ unreadCount: total });
  } catch (err) { res.json({ unreadCount: 0 }); }
});

app.get('/api/conversations/with/:userId', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    if (currentUser.id === req.params.userId) return res.status(400).json({ error: "You can't message yourself" });

    const directUrl = makeDirectUrlCache();
    const users = await readUsers();

    if (req.params.userId === AI_ASSISTANT_ID) {
      const convo = await ensureAiConversation(currentUser.id);
      const rawMessages = (await readChatMessages(convo.id)).filter(m => !(m.deletedFor || []).includes(currentUser.id));
      const messages = await Promise.all(rawMessages.slice(-100).map(m => enrichMessage(m, directUrl, users)));
      return res.json({ id: convo.id, otherUser: AI_ASSISTANT_USER, messages });
    }
    const me = users.find(u => u.id === currentUser.id);
    const target = users.find(u => u.id === req.params.userId);
    if (!target) return res.status(404).json({ error: 'User not found' });
    if ((me.blockedUsers || []).includes(target.id) || (target.blockedUsers || []).includes(me.id)) {
      return res.status(403).json({ error: 'You can\'t message this user' });
    }

    let convo = await getConversationForUsers(currentUser.id, target.id, false);
    if (!convo) {
      const iFollowThem = me && me.following && me.following.includes(target.id);
      if (!iFollowThem) return res.status(403).json({ error: 'Follow this user first to message them' });
      convo = await getConversationForUsers(currentUser.id, target.id, true);
    }

    const rawMessages = (await readChatMessages(convo.id)).filter(m => !(m.deletedFor || []).includes(currentUser.id));
    const messages = await Promise.all(rawMessages.slice(-100).map(m => enrichMessage(m, directUrl, users)));

    const streakInfo = computeConversationStreak(rawMessages);
    res.json({
      id: convo.id,
      vanishMode: !!convo.vanishMode,
      theme: convo.theme || 'default',
      streakDays: streakInfo.streakDays,
      streakActiveToday: streakInfo.streakActiveToday,
      otherUser: {
        id: target.id, username: target.username,
        verified: !!target.verified,
        profileImage: target.profileImage ? await directUrl(target.profileImage, target.avatarStorageProvider) : null,
        online: isUserOnline(target)
      },
      messages
    });
  } catch (err) { res.status(500).json({ error: err.message }); }
});


app.get('/api/conversations/:id/details', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const convos = await readConversations();
    const c = convos.find(x => x.id === req.params.id);
    if (!c) return res.status(404).json({ error: 'Conversation not found' });
    if (!c.participants.includes(currentUser.id) && c.type !== 'channel') {
      return res.status(403).json({ error: 'Not a member of this chat' });
    }
    const users = await readUsers();
    const directUrl = makeDirectUrlCache();

    const members = await Promise.all((c.participants || []).map(async uid => {
      const u = users.find(x => x.id === uid);
      return {
        id: uid,
        username: u ? u.username : 'User',
        verified: !!(u && u.verified),
        isAdmin: (c.admins || []).includes(uid),
        isOwner: c.ownerId === uid,
        profileImage: (u && u.profileImage) ? await directUrl(u.profileImage, u.avatarStorageProvider) : null
      };
    }));

    let avatarUrl = null;
    if (c.avatarKey) avatarUrl = await directUrl(c.avatarKey, c.storageProvider || 'gdrive');
    else if (c.type === 'channel') {
      const owner = users.find(u => u.id === c.ownerId);
      if (owner && owner.profileImage) avatarUrl = await directUrl(owner.profileImage, owner.avatarStorageProvider);
    }

    res.json({
      id: c.id,
      type: c.type || 'dm',
      title: c.title || (c.type === 'channel' ? 'Broadcast Channel' : 'Group Chat'),
      description: c.description || '',
      avatarUrl,
      ownerId: c.ownerId,
      admins: c.admins || [c.ownerId],
      participants: c.participants || [],
      members,
      onlyAdminsCanPost: !!c.onlyAdminsCanPost,
      pinnedMessage: c.pinnedMessage || null,
      isMuted: !!(c.mutedFor && c.mutedFor.includes(currentUser.id)),
      isMember: c.participants.includes(currentUser.id)
    });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// Discover Public Channels
app.get('/api/channels/discover', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    const convos = await readConversations();
    const channels = convos.filter(c => c.type === 'channel');
    const users = await readUsers();
    const directUrl = makeDirectUrlCache();

    const out = await Promise.all(channels.map(async c => {
      const owner = users.find(u => u.id === c.ownerId);
      return {
        id: c.id,
        title: c.title || 'Channel',
        description: c.description || '',
        avatarUrl: c.avatarKey ? await directUrl(c.avatarKey, c.storageProvider || 'gdrive') : (owner && owner.profileImage ? await directUrl(owner.profileImage, owner.avatarStorageProvider) : null),
        ownerId: c.ownerId,
        ownerUsername: owner ? owner.username : 'Creator',
        ownerVerified: !!(owner && owner.verified),
        memberCount: (c.participants || []).length,
        isMember: currentUser ? (c.participants || []).includes(currentUser.id) : false,
        updatedAt: c.updatedAt
      };
    }));
    out.sort((a, b) => b.memberCount - a.memberCount);
    res.json({ channels: out });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// Create Broadcast Channel (Verified / Admin Only)
app.post('/api/channels', upload.single('avatar'), async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const users = await readUsers();
    const me = users.find(u => u.id === currentUser.id);
    if (!me) return res.status(404).json({ error: 'User not found' });
    if (!me.verified && !me.isAdmin) {
      return res.status(403).json({ error: 'Broadcast Channels are exclusive to Verified creators. Get a Blue Tick to unlock!' });
    }

    const { title, description } = req.body;
    if (!title || !title.trim()) return res.status(400).json({ error: 'Channel name is required' });

    const convos = await readConversations();
    const existing = convos.find(c => c.type === 'channel' && c.ownerId === currentUser.id);
    if (existing) {
      return res.status(400).json({ error: 'You already have an active Broadcast Channel' });
    }

    const id = 'ch_' + Date.now().toString(36) + Math.random().toString(36).slice(2, 6);
    let avatarKey = null;
    if (req.file) {
      avatarKey = `channels/${id}${path.extname(req.file.originalname) || '.jpg'}`;
      await storePutBuffer(readFileAsBuffer(req.file.path), avatarKey, req.file.mimetype);
    }

    const newChannel = {
      id,
      type: 'channel',
      title: title.trim().slice(0, 50),
      description: (description || '').trim().slice(0, 200),
      avatarKey,
      storageProvider: r2On() ? 'r2' : 'gdrive',
      ownerId: currentUser.id,
      admins: [currentUser.id],
      participants: [currentUser.id],
      pinnedMessage: null,
      createdAt: new Date().toISOString(),
      updatedAt: new Date().toISOString(),
      lastMessage: { senderId: currentUser.id, preview: 'Welcome to the channel! 📢', createdAt: new Date().toISOString() }
    };

    convos.push(newChannel);
    await writeConversations(convos);

    // Initial welcome message in channel
    const welcomeMsg = {
      id: Date.now().toString(36) + 'init',
      conversationId: id,
      senderId: currentUser.id,
      type: 'text',
      text: `Welcome to ${newChannel.title}! 📢 Updates, announcements and polls will be posted here.`,
      createdAt: newChannel.createdAt,
      readBy: [currentUser.id],
      deletedFor: []
    };
    await writeChatMessages(id, [welcomeMsg]);

    res.status(201).json({ ok: true, channel: newChannel });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// Join / Leave Channel
app.post('/api/channels/:id/join', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const convos = await readConversations();
    const c = convos.find(x => x.id === req.params.id && x.type === 'channel');
    if (!c) return res.status(404).json({ error: 'Channel not found' });
    if (!c.participants.includes(currentUser.id)) {
      c.participants.push(currentUser.id);
      c.updatedAt = new Date().toISOString();
      await writeConversations(convos);
    }
    res.json({ ok: true, joined: true, memberCount: c.participants.length });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/channels/:id/leave', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const convos = await readConversations();
    const c = convos.find(x => x.id === req.params.id && x.type === 'channel');
    if (!c) return res.status(404).json({ error: 'Channel not found' });
    if (c.ownerId === currentUser.id) return res.status(400).json({ error: 'Channel owner cannot leave. Delete the channel instead.' });
    c.participants = (c.participants || []).filter(p => p !== currentUser.id);
    c.admins = (c.admins || []).filter(a => a !== currentUser.id);
    await writeConversations(convos);
    res.json({ ok: true, joined: false, memberCount: c.participants.length });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// Create Group Chat
app.post('/api/groups', upload.single('avatar'), async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });

    const { title, description } = req.body;
    if (!title || !title.trim()) return res.status(400).json({ error: 'Group name is required' });

    let memberIds = [];
    try {
      memberIds = JSON.parse(req.body.memberIds || '[]');
    } catch (e) { memberIds = []; }

    const participants = [...new Set([currentUser.id, ...memberIds.filter(Boolean)])];
    if (participants.length < 2) return res.status(400).json({ error: 'Select at least 1 other user to create a group' });

    const id = 'grp_' + Date.now().toString(36) + Math.random().toString(36).slice(2, 6);
    let avatarKey = null;
    if (req.file) {
      avatarKey = `groups/${id}${path.extname(req.file.originalname) || '.jpg'}`;
      await storePutBuffer(readFileAsBuffer(req.file.path), avatarKey, req.file.mimetype);
    }

    const convos = await readConversations();
    const newGroup = {
      id,
      type: 'group',
      title: title.trim().slice(0, 50),
      description: (description || '').trim().slice(0, 200),
      avatarKey,
      storageProvider: r2On() ? 'r2' : 'gdrive',
      ownerId: currentUser.id,
      admins: [currentUser.id],
      participants,
      onlyAdminsCanPost: false,
      createdAt: new Date().toISOString(),
      updatedAt: new Date().toISOString(),
      lastMessage: { senderId: currentUser.id, preview: `@${currentUser.username} created group "${title.trim()}"`, createdAt: new Date().toISOString() }
    };

    convos.push(newGroup);
    await writeConversations(convos);

    const initMsg = {
      id: Date.now().toString(36) + 'init',
      conversationId: id,
      senderId: currentUser.id,
      type: 'text',
      text: `@${currentUser.username} created group "${newGroup.title}" 👥`,
      createdAt: newGroup.createdAt,
      readBy: [currentUser.id],
      deletedFor: []
    };
    await writeChatMessages(id, [initMsg]);

    res.status(201).json({ ok: true, group: newGroup });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// Group Admin Actions: Add / Remove Member, Make Admin, Toggle Admin-Only Posting, Leave
app.post('/api/groups/:id/members', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const convos = await readConversations();
    const c = convos.find(x => x.id === req.params.id && (x.type === 'group' || x.type === 'channel'));
    if (!c) return res.status(404).json({ error: 'Chat not found' });
    if (!(c.admins || []).includes(currentUser.id) && c.ownerId !== currentUser.id) {
      return res.status(403).json({ error: 'Only admins can add members' });
    }
    const rawIds = Array.isArray(req.body.userIds) ? req.body.userIds : (req.body.userId ? [req.body.userId] : []);
    const cleanIds = [...new Set(rawIds.map(x => String(x || '').trim()).filter(Boolean))];
    if (!cleanIds.length) return res.status(400).json({ error: 'Select at least 1 follower to add' });
    let addedCount = 0;
    cleanIds.forEach(uid => {
      if (!c.participants.includes(uid)) {
        c.participants.push(uid);
        addedCount++;
      }
    });
    if (addedCount > 0) {
      c.updatedAt = new Date().toISOString();
      await writeConversations(convos);
    }
    res.json({ ok: true, addedCount, memberCount: c.participants.length });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/conversations/:id/delete-chat', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    let convos = await readConversations();
    const c = convos.find(x => x.id === req.params.id);
    if (!c) return res.status(404).json({ error: 'Chat not found' });
    if (c.ownerId !== currentUser.id && !currentUser.isAdmin) {
      return res.status(403).json({ error: 'Only the owner can delete this group or channel' });
    }
    convos = convos.filter(x => x.id !== req.params.id);
    await writeConversations(convos);
    await storeDelete('chat_' + req.params.id + '.json').catch(() => {});
    res.json({ ok: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/groups/:id/remove-member', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const convos = await readConversations();
    const c = convos.find(x => x.id === req.params.id && (x.type === 'group' || x.type === 'channel'));
    if (!c) return res.status(404).json({ error: 'Chat not found' });
    if (!c.admins.includes(currentUser.id) && c.ownerId !== currentUser.id) {
      return res.status(403).json({ error: 'Only admins can remove members' });
    }
    const { userId } = req.body;
    if (userId === c.ownerId) return res.status(400).json({ error: 'Cannot remove chat owner' });
    c.participants = (c.participants || []).filter(p => p !== userId);
    c.admins = (c.admins || []).filter(a => a !== userId);
    await writeConversations(convos);
    res.json({ ok: true, memberCount: c.participants.length });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/groups/:id/toggle-admin', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const convos = await readConversations();
    const c = convos.find(x => x.id === req.params.id && (x.type === 'group' || x.type === 'channel'));
    if (!c) return res.status(404).json({ error: 'Chat not found' });
    if (c.ownerId !== currentUser.id) return res.status(403).json({ error: 'Only owner can assign admins' });
    const { userId } = req.body;
    if (userId === c.ownerId) return res.json({ ok: true });
    if ((c.admins || []).includes(userId)) {
      c.admins = c.admins.filter(a => a !== userId);
    } else {
      if (!c.admins) c.admins = [c.ownerId];
      c.admins.push(userId);
    }
    await writeConversations(convos);
    res.json({ ok: true, admins: c.admins });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/groups/:id/toggle-admin-only', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const convos = await readConversations();
    const c = convos.find(x => x.id === req.params.id && x.type === 'group');
    if (!c) return res.status(404).json({ error: 'Group not found' });
    if (!c.admins.includes(currentUser.id) && c.ownerId !== currentUser.id) {
      return res.status(403).json({ error: 'Only admins can change settings' });
    }
    c.onlyAdminsCanPost = !c.onlyAdminsCanPost;
    await writeConversations(convos);
    res.json({ ok: true, onlyAdminsCanPost: c.onlyAdminsCanPost });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/conversations/:id/mute', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const convos = await readConversations();
    const c = convos.find(x => x.id === req.params.id);
    if (!c) return res.status(404).json({ error: 'Conversation not found' });
    if (!c.mutedFor) c.mutedFor = [];
    const isMuted = c.mutedFor.includes(currentUser.id);
    if (isMuted) c.mutedFor = c.mutedFor.filter(u => u !== currentUser.id);
    else c.mutedFor.push(currentUser.id);
    await writeConversations(convos);
    res.json({ ok: true, muted: !isMuted });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/conversations/:id/pin-message', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const convos = await readConversations();
    const c = convos.find(x => x.id === req.params.id);
    if (!c) return res.status(404).json({ error: 'Conversation not found' });
    if (c.type === 'channel' && c.ownerId !== currentUser.id && !(c.admins || []).includes(currentUser.id)) {
      return res.status(403).json({ error: 'Only admins can pin messages' });
    }
    const { messageId, text } = req.body;
    c.pinnedMessage = messageId ? { messageId, text: String(text || '').slice(0, 100) } : null;
    await writeConversations(convos);
    res.json({ ok: true, pinnedMessage: c.pinnedMessage });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// Poll Vote inside Group / Channel
app.post('/api/conversations/:id/messages/:messageId/poll-vote', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const { optionIndex } = req.body;
    const messages = await readChatMessages(req.params.id);
    const msg = messages.find(m => m.id === req.params.messageId && m.type === 'poll');
    if (!msg || !msg.poll || !msg.poll.options) return res.status(404).json({ error: 'Poll not found' });

    const idx = parseInt(optionIndex, 10);
    if (isNaN(idx) || idx < 0 || idx >= msg.poll.options.length) {
      return res.status(400).json({ error: 'Invalid option' });
    }

    // Toggle or cast vote
    msg.poll.options.forEach((opt, i) => {
      if (!Array.isArray(opt.votes)) opt.votes = [];
      opt.votes = opt.votes.filter(uid => uid !== currentUser.id);
      if (i === idx) opt.votes.push(currentUser.id);
    });

    await writeChatMessages(req.params.id, messages);
    res.json({ ok: true, poll: msg.poll });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/conversations/:id/messages', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const convos = await readConversations();
    const convo = convos.find(c => c.id === req.params.id);
    if (!convo || (!convo.participants.includes(currentUser.id) && convo.type !== 'channel')) return res.status(403).json({ error: 'Not allowed' });

    const since = req.query.since ? new Date(req.query.since).getTime() : 0;
    const directUrl = makeDirectUrlCache();
    const users = await readUsers();
    let raw = (await readChatMessages(convo.id)).filter(m => !(m.deletedFor || []).includes(currentUser.id));
    if (since) raw = raw.filter(m => new Date(m.createdAt).getTime() > since || (m.editedAt && new Date(m.editedAt).getTime() > since) || (m.reactedAt && new Date(m.reactedAt).getTime() > since) || (m.readAt && new Date(m.readAt).getTime() > since));
    const messages = await Promise.all(raw.map(m => enrichMessage(m, directUrl, users)));

    const otherId = convo.participants.find(p => p !== currentUser.id);
    let otherOnline = false;
    if (otherId && otherId !== AI_ASSISTANT_ID) {
      otherOnline = isUserOnline(users.find(u => u.id === otherId));
    }
    const streakInfo = computeConversationStreak(raw);
    res.json({ messages, otherTyping: otherId ? isOtherTyping(convo.id, otherId) : false, otherOnline, vanishMode: !!convo.vanishMode, theme: convo.theme || 'default', streakDays: streakInfo.streakDays });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/conversations/:id/messages', (req, res, next) => {
  req.currentUser = getUserFromReq(req);
  if (!req.currentUser) return res.status(401).json({ error: 'Login required' });
  next();
}, upload.fields([{ name: 'media', maxCount: 1 }]), async (req, res) => {
  try {
    const convos = await readConversations();
    const convo = convos.find(c => c.id === req.params.id);
    if (!convo || !convo.participants.includes(req.currentUser.id)) return res.status(403).json({ error: 'Not allowed' });

    // Channel Posting Permission: Only Admins can post in broadcast channel
    if (convo.type === 'channel') {
      const isAdminOrOwner = convo.ownerId === req.currentUser.id || (convo.admins && convo.admins.includes(req.currentUser.id));
      if (!isAdminOrOwner) {
        return res.status(403).json({ error: 'Only channel admins can post updates. You can react to messages.' });
      }
    }

    // Group Posting Permission: If onlyAdminsCanPost is enabled
    if (convo.type === 'group' && convo.onlyAdminsCanPost) {
      const isAdminOrOwner = convo.ownerId === req.currentUser.id || (convo.admins && convo.admins.includes(req.currentUser.id));
      if (!isAdminOrOwner) {
        return res.status(403).json({ error: 'Only group admins can send messages right now.' });
      }
    }

    const otherParticipantId = (convo.type === 'dm' || !convo.type)
      ? convo.participants.find(p => p !== req.currentUser.id)
      : null;

    if (convo.type === 'dm' || !convo.type) {
      if (otherParticipantId && otherParticipantId !== AI_ASSISTANT_ID) {
        const users = await readUsers();
        const me = users.find(u => u.id === req.currentUser.id);
        const other = users.find(u => u.id === otherParticipantId);
        if ((me && me.blockedUsers && me.blockedUsers.includes(otherParticipantId)) || (other && other.blockedUsers && other.blockedUsers.includes(req.currentUser.id))) {
          return res.status(403).json({ error: 'You can\'t message this user' });
        }
      }
    }

    const text = (req.body.text || '').trim().slice(0, 2000);
    const shortId = req.body.shortId || null;
    const isVoice = toBool(req.body.isVoice);
    const isPollReq = toBool(req.body.isPoll) && String(req.body.pollQuestion || '').trim().length > 0;
    const mediaFile = req.files && req.files.media && req.files.media[0];

    if (!text && !mediaFile && !shortId && !isPollReq) return res.status(400).json({ error: 'Send something — a message, photo, video, poll or short' });

    const id = Date.now().toString(36) + Math.random().toString(36).slice(2, 7);
    let type = 'text', mediaKey = null, mediaType = null, duration = null, fileName = null;
    let shortTitle = null, shortOwnerUsername = null;
    let pollData = null;

    if (req.body.isPoll && req.body.pollQuestion) {
      type = 'poll';
      let opts = [];
      try {
        opts = JSON.parse(req.body.pollOptions || '[]');
      } catch (e) { opts = []; }
      pollData = {
        question: String(req.body.pollQuestion).trim().slice(0, 150),
        options: opts.slice(0, 6).map(o => ({ text: String(o).trim().slice(0, 80), votes: [] }))
      };
    }

    if (mediaFile) {
      const isVideo = mediaFile.mimetype.startsWith('video') && !isVoice;
      const isAudio = mediaFile.mimetype.startsWith('audio') || isVoice;
      type = isAudio ? 'voice' : (isVideo ? 'video' : 'photo');
      fileName = path.basename(String(mediaFile.originalname || '')).slice(0, 120) || null;
      const defaultAudioExt = (mediaFile.mimetype && mediaFile.mimetype.includes('mp4')) ? '.m4a' : '.webm';
      mediaKey = `chats/${convo.id}/${id}${path.extname(mediaFile.originalname) || (isAudio ? defaultAudioExt : '')}`;
      await storePutBuffer(readFileAsBuffer(mediaFile.path), mediaKey, mediaFile.mimetype);
      mediaType = type;
      if (isAudio && req.body.duration) duration = parseFloat(req.body.duration) || null;
    } else if (shortId) {
      const films = await readFilms();
      const film = films.find(f => f.id === shortId);
      if (!film) return res.status(404).json({ error: 'This short is no longer available' });
      type = 'short';
      shortTitle = film.title;
      shortOwnerUsername = film.ownerUsername;
    }

    const messages = await readChatMessages(convo.id);
    let replyTo = null;
    if (req.body.replyToId) {
      const targetMsg = messages.find(x => x.id === req.body.replyToId);
      if (targetMsg && !targetMsg.unsent) {
        replyTo = {
          id: targetMsg.id,
          senderId: targetMsg.senderId,
          senderName: req.body.replyToSender || (targetMsg.senderId === req.currentUser.id ? req.currentUser.username : 'User'),
          text: previewForMessage(targetMsg).slice(0, 120),
          type: targetMsg.type || 'text'
        };
      }
    }

    const newMessage = {
      id, conversationId: convo.id, senderId: req.currentUser.id,
      type, text: text || null,
      mediaKey, mediaType, fileName, storageProvider: r2On() ? 'r2' : 'gdrive', duration,
      shortId: type === 'short' ? shortId : null, shortTitle, shortOwnerUsername,
      poll: pollData,
      replyTo,
      vanish: !!(convo.vanishMode || toBool(req.body && req.body.vanish)),
      viewOnce: !!((type === 'photo' || type === 'video') && toBool(req.body && req.body.viewOnce)),
      viewOnceOpened: false,
      viewOnceOpenedAt: null,
      createdAt: new Date().toISOString(), editedAt: null,
      deletedFor: [], unsent: false, readBy: [req.currentUser.id]
    };

    if (convo.hiddenFor) {
      delete convo.hiddenFor[req.currentUser.id];
      if (otherParticipantId) delete convo.hiddenFor[otherParticipantId];
    }
    messages.push(newMessage);
    await writeChatMessages(convo.id, messages);

    convo.updatedAt = newMessage.createdAt;
    convo.lastMessage = { senderId: req.currentUser.id, preview: previewForMessage(newMessage), createdAt: newMessage.createdAt };
    await writeConversations(convos);

    if (convo.type === 'group' || convo.type === 'channel') {
      const mutedSet = new Set(convo.mutedFor || []);
      const recipients = (convo.participants || []).filter(uid => uid !== req.currentUser.id && !mutedSet.has(uid));
      const label = convo.type === 'channel'
        ? `📢 New update in ${convo.title || 'Channel'}`
        : `👥 @${req.currentUser.username} in ${convo.title || 'Group'}`;
      for (const uid of recipients) {
        notify(uid, {
          type: 'message', fromUserId: req.currentUser.id, fromUsername: req.currentUser.username,
          conversationId: convo.id, message: label
        }).catch(() => {});
      }
      if (convo.type === 'group' && newMessage.text && /@ask\s*ai\b/i.test(newMessage.text)) {
        const gCid = convo.id;
        const gTitle = convo.title || 'Group Chat';
        generateInlineMentionReply(newMessage.text, `Group Chat: "${gTitle}" | Asked by @${req.currentUser.username}`).then(async aiText => {
          if (!aiText) return;
          const gMsgs = await readChatMessages(gCid);
          const aiGroupMsg = {
            id: Date.now().toString(36) + Math.random().toString(36).slice(2, 7),
            conversationId: gCid,
            senderId: AI_ASSISTANT_ID,
            type: 'text',
            text: `🤖 **Ask AI** (reply to @${req.currentUser.username}):\n${aiText}`,
            mediaKey: null, mediaType: null, storageProvider: null, duration: null,
            shortId: null, shortTitle: null, shortOwnerUsername: null,
            createdAt: new Date().toISOString(), editedAt: null,
            deletedFor: [], unsent: false, readBy: [AI_ASSISTANT_ID]
          };
          gMsgs.push(aiGroupMsg);
          await writeChatMessages(gCid, gMsgs);
          const freshConvos = await readConversations();
          const gc = freshConvos.find(x => x.id === gCid);
          if (gc) {
            gc.updatedAt = aiGroupMsg.createdAt;
            gc.lastMessage = { senderId: AI_ASSISTANT_ID, preview: previewForMessage(aiGroupMsg), createdAt: aiGroupMsg.createdAt };
            await writeConversations(freshConvos);
          }
        }).catch(() => {});
      }
    } else {
      const otherId = convo.participants.find(p => p !== req.currentUser.id);
      if (otherId === AI_ASSISTANT_ID) {
        triggerAiReply(convo.id, req.currentUser.id, (req.body && req.body.aiMode) || 'default').catch(() => {});
      } else if (otherId) {
        await notify(otherId, {
          type: 'message', fromUserId: req.currentUser.id, fromUsername: req.currentUser.username,
          conversationId: convo.id, message: `@${req.currentUser.username} sent you a message`
        });
      }
    }

    const directUrl = makeDirectUrlCache();
    const allUsersForEnrich = await readUsers();
    res.status(201).json(await enrichMessage(newMessage, directUrl, allUsersForEnrich));
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.put('/api/conversations/:id/messages/:messageId', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const convos = await readConversations();
    const convo = convos.find(c => c.id === req.params.id);
    if (!convo || !convo.participants.includes(currentUser.id)) return res.status(403).json({ error: 'Not allowed' });

    const messages = await readChatMessages(convo.id);
    const m = messages.find(x => x.id === req.params.messageId);
    if (!m) return res.status(404).json({ error: 'Message not found' });
    if (m.senderId !== currentUser.id) return res.status(403).json({ error: 'You can only edit your own messages' });
    if (m.unsent) return res.status(400).json({ error: 'This message was unsent' });
    if (m.type !== 'text') return res.status(400).json({ error: 'Only text messages can be edited' });
    if (Date.now() - new Date(m.createdAt).getTime() > MSG_EDIT_WINDOW_MS) return res.status(400).json({ error: 'Edit window (24h) has expired' });

    const { text } = req.body;
    if (!text || !text.trim()) return res.status(400).json({ error: 'Message cannot be empty' });
    m.text = text.trim().slice(0, 2000);
    m.editedAt = new Date().toISOString();
    await writeChatMessages(convo.id, messages);

    if (convo.lastMessage && convo.lastMessage.createdAt === m.createdAt) {
      convo.lastMessage.preview = previewForMessage(m);
      await writeConversations(convos);
    }

    const directUrl = makeDirectUrlCache();
    const allUsers = await readUsers();
    res.json(await enrichMessage(m, directUrl, allUsers));
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/conversations/:id/messages/:messageId/delete', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const convos = await readConversations();
    const convo = convos.find(c => c.id === req.params.id);
    if (!convo || !convo.participants.includes(currentUser.id)) return res.status(403).json({ error: 'Not allowed' });

    const messages = await readChatMessages(convo.id);
    const m = messages.find(x => x.id === req.params.messageId);
    if (!m) return res.status(404).json({ error: 'Message not found' });

    const scope = req.body.scope === 'everyone' ? 'everyone' : 'me';
    if (scope === 'everyone') {
      if (m.senderId !== currentUser.id) return res.status(403).json({ error: 'You can only delete your own messages for everyone' });
      if (m.mediaKey) { await storeDelete(m.mediaKey); m.mediaKey = null; }
      m.unsent = true;
      m.text = null;
      m.editedAt = new Date().toISOString(); // so live polling (since=editedAt) picks up the unsend immediately
    } else {
      if (!m.deletedFor) m.deletedFor = [];
      if (!m.deletedFor.includes(currentUser.id)) m.deletedFor.push(currentUser.id);
    }
    await writeChatMessages(convo.id, messages);

    if (convo.lastMessage && convo.lastMessage.createdAt === m.createdAt) {
      convo.lastMessage.preview = previewForMessage(m);
      await writeConversations(convos);
    }
    res.json({ success: true, scope });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

const REACTION_EMOJIS = ['❤️', '😂', '😮', '😢', '👍'];
app.post('/api/conversations/:id/messages/:messageId/react', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const convos = await readConversations();
    const convo = convos.find(c => c.id === req.params.id);
    if (!convo || !convo.participants.includes(currentUser.id)) return res.status(403).json({ error: 'Not allowed' });

    const messages = await readChatMessages(convo.id);
    const m = messages.find(x => x.id === req.params.messageId);
    if (!m) return res.status(404).json({ error: 'Message not found' });

    const emoji = req.body.emoji;
    if (!m.reactions) m.reactions = {};
    if (!emoji || !REACTION_EMOJIS.includes(emoji)) {
      delete m.reactions[currentUser.id];
    } else if (m.reactions[currentUser.id] === emoji) {
      delete m.reactions[currentUser.id];
    } else {
      m.reactions[currentUser.id] = emoji;
      if (m.senderId && m.senderId !== currentUser.id && m.senderId !== AI_ASSISTANT_ID) {
        await notify(m.senderId, {
          type: 'message_reaction', fromUserId: currentUser.id, fromUsername: currentUser.username,
          conversationId: convo.id, message: `@${currentUser.username} reacted ${emoji} to your message`
        });
      }
    }
    m.reactedAt = new Date().toISOString();
    await writeChatMessages(convo.id, messages);
    res.json({ reactions: m.reactions });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/conversations/:id/read', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const convos = await readConversations();
    const convo = convos.find(c => c.id === req.params.id);
    if (!convo || !convo.participants.includes(currentUser.id)) return res.status(403).json({ error: 'Not allowed' });

    const messages = await readChatMessages(convo.id);
    let changed = false;
    const nowIso = new Date().toISOString();
    messages.forEach(m => {
      if (m.senderId !== currentUser.id) {
        if (!m.readBy) m.readBy = [];
        if (!m.readBy.includes(currentUser.id)) {
          m.readBy.push(currentUser.id);
          m.readAt = nowIso;
          changed = true;
        }
      }
    });
    if (changed) await writeChatMessages(convo.id, messages);
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---- Feature #10: Vanish Mode (Disappearing Messages) ----
app.post('/api/conversations/:id/vanish', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const convos = await readConversations();
    const convo = convos.find(c => c.id === req.params.id);
    if (!convo || !convo.participants.includes(currentUser.id)) return res.status(403).json({ error: 'Not allowed' });
    convo.vanishMode = req.body && req.body.on !== undefined ? !!req.body.on : !convo.vanishMode;
    // When turning vanish mode off, also clear already-seen vanish messages
    if (!convo.vanishMode) {
      const msgs = await readChatMessages(convo.id);
      const filtered = msgs.filter(m => !(m.vanish && Array.isArray(m.readBy) && m.readBy.length >= 2));
      if (filtered.length !== msgs.length) await writeChatMessages(convo.id, filtered);
    }
    await writeConversations(convos);
    res.json({ success: true, vanishMode: !!convo.vanishMode });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/conversations/:id/clear-vanish', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const convos = await readConversations();
    const convo = convos.find(c => c.id === req.params.id);
    if (!convo || !convo.participants.includes(currentUser.id)) return res.status(403).json({ error: 'Not allowed' });
    const msgs = await readChatMessages(convo.id);
    const remaining = msgs.filter(m => {
      if (!m.vanish) return true;
      const seenByOther = (m.senderId !== currentUser.id) || (Array.isArray(m.readBy) && m.readBy.some(uid => uid !== m.senderId));
      return !seenByOther;
    });
    if (remaining.length !== msgs.length) {
      await writeChatMessages(convo.id, remaining);
      const lastMsg = remaining.length ? remaining[remaining.length - 1] : null;
      convo.lastMessage = lastMsg ? { senderId: lastMsg.senderId, preview: previewForMessage(lastMsg), createdAt: lastMsg.createdAt } : null;
      await writeConversations(convos);
    }
    res.json({ success: true, removed: msgs.length - remaining.length });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/conversations/:id/clear', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const convos = await readConversations();
    const convo = convos.find(c => c.id === req.params.id);
    if (!convo || !convo.participants.includes(currentUser.id)) return res.status(403).json({ error: 'Not allowed' });

    const messages = await readChatMessages(convo.id);
    messages.forEach(m => {
      if (!m.deletedFor) m.deletedFor = [];
      if (!m.deletedFor.includes(currentUser.id)) m.deletedFor.push(currentUser.id);
    });
    await writeChatMessages(convo.id, messages);

    if (!convo.hiddenFor) convo.hiddenFor = {};
    convo.hiddenFor[currentUser.id] = new Date().toISOString();
    await writeConversations(convos);
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/me/watch-history', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const history = await readWatchHistory();
    const films = await readFilms();
    const directUrl = makeDirectUrlCache();
    const mine = history.filter(h => h.userId === currentUser.id).slice().reverse().slice(0, 100);
    const out = await Promise.all(mine.map(async h => {
      const f = films.find(x => x.id === h.filmId);
      if (!f) return null;
      return {
        filmId: f.id, title: f.title, type: f.type,
        posterUrl: f.posterFile ? await directUrl(f.posterFile, f.storageProvider) : null,
        viewedAt: h.viewedAt
      };
    }));
    res.json({ history: out.filter(Boolean) });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/me/liked', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const films = await readFilms();
    const directUrl = makeDirectUrlCache();
    const out = await Promise.all(films
      .filter(f => f.likedBy && f.likedBy.includes(currentUser.id))
      .map(async f => ({
        filmId: f.id, title: f.title, type: f.type,
        posterUrl: f.posterFile ? await directUrl(f.posterFile, f.storageProvider) : null,
        likedAt: (f.likedAt && f.likedAt[currentUser.id]) || null
      })));
    out.sort((a, b) => new Date(b.likedAt || 0) - new Date(a.likedAt || 0));
    res.json({ liked: out });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/me/saved', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const films = await readFilms();
    const directUrl = makeDirectUrlCache();
    const mine = films.filter(f => f.savedBy && f.savedBy.includes(currentUser.id));
    const out = await Promise.all(mine.map(async f => {
      const slide0 = Array.isArray(f.slides) && f.slides[0] ? f.slides[0] : null;
      const posterKey = f.posterFile || (slide0 && slide0.mediaType === 'photo' ? slide0.key : null);
      const videoKey = f.videoFile || (slide0 && slide0.mediaType === 'video' ? slide0.key : null);
      return {
        id: f.id, filmId: f.id, ownerId: f.ownerId, title: f.title, type: f.type,
        views: Math.max(f.views || 0, (f.viewedBy || []).length, f.likes || 0),
        slidesCount: Array.isArray(f.slides) ? f.slides.length : 0,
        posterUrl: posterKey ? await directUrl(posterKey, f.storageProvider) : null,
        videoUrl: videoKey ? await directUrl(videoKey, f.storageProvider) : null
      };
    }));
    res.json({ saved: out.reverse() });
  } catch (err) { res.status(500).json({ error: err.message }); }
});


// ---- Feature #2: Custom Playlists / Collections (Saved Folders) ----
app.get('/api/me/collections', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const users = await readUsers();
    const me = users.find(u => u.id === currentUser.id);
    res.json({ collections: (me && Array.isArray(me.savedCollections)) ? me.savedCollections : [] });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/me/collections', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const { action, name, collectionId, filmId } = req.body || {};
    const users = await readUsers();
    const me = users.find(u => u.id === currentUser.id);
    if (!me) return res.status(404).json({ error: 'User not found' });
    if (!Array.isArray(me.savedCollections)) me.savedCollections = [];

    if (action === 'create') {
      const cleanName = String(name || '').trim().slice(0, 40);
      if (!cleanName) return res.status(400).json({ error: 'Enter a collection name' });
      const col = {
        id: 'col_' + Date.now().toString(36) + Math.random().toString(36).slice(2, 5),
        name: cleanName,
        filmIds: filmId ? [String(filmId)] : [],
        createdAt: new Date().toISOString()
      };
      me.savedCollections.push(col);
    } else if (action === 'delete') {
      me.savedCollections = me.savedCollections.filter(c => c.id !== collectionId);
    } else if (action === 'rename') {
      const col = me.savedCollections.find(c => c.id === collectionId);
      const cleanName = String(name || '').trim().slice(0, 40);
      if (col && cleanName) col.name = cleanName;
    } else if (action === 'toggleFilm') {
      const col = me.savedCollections.find(c => c.id === collectionId);
      if (col && filmId) {
        if (!Array.isArray(col.filmIds)) col.filmIds = [];
        const idx = col.filmIds.indexOf(String(filmId));
        if (idx === -1) col.filmIds.push(String(filmId));
        else col.filmIds.splice(idx, 1);
      }
    }
    await writeUsers(users);
    res.json({ success: true, collections: me.savedCollections });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/me/comments', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const films = await readFilms();
    const directUrl = makeDirectUrlCache();
    const out = [];
    for (const f of films) {
      for (const c of (f.comments || [])) {
        if (c.userId === currentUser.id) {
          out.push({
            filmId: f.id, filmTitle: f.title,
            posterUrl: f.posterFile ? await directUrl(f.posterFile, f.storageProvider) : null,
            commentId: c.id, text: c.text, createdAt: c.createdAt
          });
        }
      }
    }
    out.sort((a, b) => new Date(b.createdAt) - new Date(a.createdAt));
    res.json({ comments: out.slice(0, 100) });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/me/heartbeat', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const users = await readUsers();
    const me = users.find(u => u.id === currentUser.id);
    if (!me) return res.status(404).json({ error: 'User not found' });
    me.lastActiveAt = new Date().toISOString();
    await writeUsers(users);
    res.json({ ok: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/conversations/:id/typing', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const convos = await readConversations();
    const convo = convos.find(c => c.id === req.params.id);
    if (!convo || !convo.participants.includes(currentUser.id)) return res.status(403).json({ error: 'Not allowed' });
    typingState[convo.id + ':' + currentUser.id] = Date.now();
    res.json({ ok: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/me/settings', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const users = await readUsers();
    const user = users.find(u => u.id === currentUser.id);
    if (!user) return res.status(404).json({ error: 'User not found' });
    if (typeof req.body.showSensitiveContent === 'boolean') {
      user.showSensitiveContent = req.body.showSensitiveContent;
      user.hideSensitiveContent = !req.body.showSensitiveContent;
    } else if (typeof req.body.hideSensitiveContent === 'boolean') {
      user.hideSensitiveContent = req.body.hideSensitiveContent;
      user.showSensitiveContent = !req.body.hideSensitiveContent;
    }
    await writeUsers(users);
    res.json({
      showSensitiveContent: (user.showSensitiveContent !== false && !user.hideSensitiveContent),
      hideSensitiveContent: !(user.showSensitiveContent !== false && !user.hideSensitiveContent)
    });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/me/delete', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });

    const reason = String((req.body && req.body.reason) || '').trim().slice(0, 140);
    const details = String((req.body && req.body.details) || '').trim().slice(0, 500);
    if (!reason) return res.status(400).json({ error: 'Please select a reason for deleting your account.' });

    const users = await readUsers();
    const user = users.find(u => u.id === currentUser.id);
    if (!user) return res.status(404).json({ error: 'User not found' });

    const now = Date.now();
    const executeAt = now + DELETE_GRACE_MS;
    user.deletionScheduledAt = now;
    user.deletionExecuteAt = executeAt;
    user.deletionReason = reason;
    user.deletionDetails = details;

    // Revoke all active sessions so user is logged out across all devices
    if (Array.isArray(user.sessions)) {
      user.sessions.forEach(s => { if (s && s.sid) sessionIndex.delete(s.sid); });
    }
    user.sessions = [];
    await writeUsers(users);
    pendingDeletionIds.add(user.id);
    feedVer++;
    feedCache.clear();

    // Send confirmation email via Brevo
    const emailSent = await sendDeletionScheduledEmail(user, executeAt, reason);

    res.clearCookie('token');
    res.json({
      success: true,
      scheduled: true,
      deletionScheduledAt: now,
      deletionExecuteAt: executeAt,
      daysRemaining: DELETE_GRACE_DAYS,
      emailSent
    });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/me/delete/cancel', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });

    const users = await readUsers();
    const user = users.find(u => u.id === currentUser.id);
    if (!user) return res.status(404).json({ error: 'User not found' });

    if (user.deletionExecuteAt && Date.now() >= Number(user.deletionExecuteAt)) {
      await permanentlyPurgeUserAccount(user.id, { sendFinalEmail: true });
      res.clearCookie('token');
      return res.status(410).json({ error: 'The 14-day timeline has already ended and your account was permanently deleted.' });
    }

    delete user.deletionScheduledAt;
    delete user.deletionExecuteAt;
    delete user.deletionReason;
    delete user.deletionDetails;
    await writeUsers(users);
    pendingDeletionIds.delete(user.id);
    feedVer++;
    feedCache.clear();

    await sendDeletionCancelledEmail(user);
    res.json({ success: true, restored: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

const RESEND_API_KEY = process.env.RESEND_API_KEY;

// ---------------- Help desk: tickets stored for the dashboard (with email), admin replies shown back to the user ----------------
async function readHelpdesk() { return (await storeTryReadJSON('helpdesk.json')) || []; }
async function writeHelpdesk(list) { await storeWriteJSON('helpdesk.json', list); }
const helpRate = new Map();
function helpRateOk(key) {
  const now = Date.now();
  const arr = (helpRate.get(key) || []).filter(t => now - t < 60 * 60 * 1000);
  if (arr.length >= 5) { helpRate.set(key, arr); return false; }
  arr.push(now); helpRate.set(key, arr); return true;
}
const looksLikeEmail = e => typeof e === 'string' && e.length <= 120 && /^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(e);
async function sendResendMail(to, subject, text) {
  if (!RESEND_API_KEY) return false;
  try {
    const r = await fetch('https://api.resend.com/emails', {
      method: 'POST', headers: { Authorization: `Bearer ${RESEND_API_KEY}`, 'Content-Type': 'application/json' },
      body: JSON.stringify({ from: 'YouSeries Help Desk <onboarding@resend.dev>', to: [to], subject, text })
    });
    return r.ok;
  } catch (e) { return false; }
}
function ticketView(t) {
  return {
    id: t.id,
    category: t.category || 'General',
    problem: t.problem,
    screenshotUrl: t.screenshotKey ? r2PublicUrl(t.screenshotKey) : null,
    status: t.status,
    rating: t.rating || null,
    createdAt: t.createdAt,
    replies: t.replies || [],
    hasNewReply: !!t.hasNewReply
  };
}

app.post('/api/help-desk', upload.single('screenshot'), async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    const { name, problem, email, category } = req.body || {};
    const text = String(problem || '').trim().slice(0, 2000);
    if (!text) return res.status(400).json({ error: 'Please describe your problem' });
    const contact = String(email || (currentUser && currentUser.email) || '').trim();
    if (contact && !looksLikeEmail(contact)) return res.status(400).json({ error: 'Email does not look valid' });
    if (!helpRateOk(currentUser ? 'u:' + currentUser.id : 'ip:' + req.ip)) return res.status(429).json({ error: 'Bahut zyada messages — thodi der baad try karo' });

    const id = Date.now().toString(36) + Math.random().toString(36).slice(2, 6);
    let screenshotKey = null;
    if (req.file) {
      const ext = (path.extname(req.file.originalname) || '.jpg').replace(/[^A-Za-z0-9.]/g, '').slice(0, 6);
      screenshotKey = `helpdesk/${id}${ext}`;
      await storePutBuffer(readFileAsBuffer(req.file.path), screenshotKey, req.file.mimetype || 'image/jpeg');
    }

    const list = await readHelpdesk();
    const ticket = {
      id,
      userId: currentUser ? currentUser.id : null,
      username: currentUser ? currentUser.username : null,
      name: String(name || (currentUser && currentUser.username) || 'User').slice(0, 60),
      email: contact || null,
      category: String(category || 'General').trim().slice(0, 40),
      problem: text,
      screenshotKey,
      status: 'open',
      createdAt: new Date().toISOString(),
      replies: []
    };
    list.push(ticket);
    await writeHelpdesk(list.slice(-1000));
    alertAdminText(`📩 New Help Desk [${ticket.category}]: ${ticket.name}${ticket.email ? ' (' + ticket.email + ')' : ''} — "${text.slice(0, 80)}"`).catch(() => {});
    sendResendMail('sohailp541@gmail.com', `YouSeries Help Desk [${ticket.category}] - ` + ticket.name,
      `Name: ${ticket.name}
Category: ${ticket.category}
Email: ${ticket.email || '-'}
User ID: ${ticket.userId || '-'}

Problem:
${text}

You can reply from Dashboard → Help Desk.`).catch(() => {});
    res.status(201).json({ success: true, id: ticket.id });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/help-desk/mine', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const list = await readHelpdesk();
    const mine = list.filter(t => t.userId === currentUser.id);
    const out = mine.slice().reverse().map(ticketView);
    let changed = false;
    mine.forEach(t => { if (t.hasNewReply) { t.hasNewReply = false; changed = true; } });
    if (changed) await writeHelpdesk(list);
    res.json({ tickets: out });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/help-desk/:id/reply', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const text = String((req.body && req.body.message) || '').trim().slice(0, 1000);
    if (!text) return res.status(400).json({ error: 'Message likho' });
    const list = await readHelpdesk();
    const t = list.find(x => x.id === req.params.id && x.userId === currentUser.id);
    if (!t) return res.status(404).json({ error: 'Ticket not found' });
    if (!helpRateOk('u:' + currentUser.id)) return res.status(429).json({ error: 'Bahut zyada messages — thodi der baad try karo' });
    t.replies = t.replies || [];
    t.replies.push({ from: 'user', text, at: new Date().toISOString() });
    t.status = 'open'; t.adminSeen = false;
    await writeHelpdesk(list);
    alertAdminText(`💬 Help Desk follow-up: ${t.name} — "${text.slice(0, 80)}"`).catch(() => {});
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/help-desk/:id/resolve', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const list = await readHelpdesk();
    const t = list.find(x => x.id === req.params.id && x.userId === currentUser.id);
    if (!t) return res.status(404).json({ error: 'Ticket not found' });
    t.status = 'closed';
    t.rating = req.body && req.body.rating === 'helpful' ? 'helpful' : 'resolved';
    await writeHelpdesk(list);
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/admin/helpdesk', requireAdmin, async (req, res) => {
  try {
    const list = await readHelpdesk();
    // Compute Help Desk analytics for the admin dashboard
    let openCount = 0, answeredCount = 0, closedCount = 0, helpfulCount = 0;
    let respMinutesTotal = 0, respSamples = 0;
    const byCategory = {};
    list.forEach(t => {
      if (t.status === 'open') openCount++;
      else if (t.status === 'answered') answeredCount++;
      else closedCount++;
      if (t.rating === 'helpful') helpfulCount++;
      const cat = t.category || 'General';
      byCategory[cat] = (byCategory[cat] || 0) + 1;
      const firstAdmin = (t.replies || []).find(r => r.from === 'admin');
      if (firstAdmin && t.createdAt && firstAdmin.at) {
        const diffMin = Math.max(1, Math.round((new Date(firstAdmin.at) - new Date(t.createdAt)) / 60000));
        if (diffMin < 60 * 24 * 30) { respMinutesTotal += diffMin; respSamples++; }
      }
    });
    const enriched = list.slice().reverse().map(t => ({
      ...t,
      category: t.category || 'General',
      screenshotUrl: t.screenshotKey ? r2PublicUrl(t.screenshotKey) : null
    })).sort((a, b) => (a.status === 'open' ? 0 : 1) - (b.status === 'open' ? 0 : 1));
    res.json({
      tickets: enriched,
      analytics: {
        total: list.length,
        open: openCount,
        answered: answeredCount,
        closed: closedCount,
        helpful: helpfulCount,
        avgResponseMinutes: respSamples ? Math.round(respMinutesTotal / respSamples) : null,
        byCategory
      }
    });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// AI Help Desk Analyst: generates a smart Hinglish support reply & diagnosis for any ticket
app.post('/api/admin/helpdesk/:id/ai-suggest', requireAdmin, async (req, res) => {
  try {
    if (!GROQ_API_KEY) return res.status(400).json({ error: 'GROQ_API_KEY is not set' });
    const list = await readHelpdesk();
    const t = list.find(x => x.id === req.params.id);
    if (!t) return res.status(404).json({ error: 'Ticket not found' });
    const thread = (t.replies || []).map(r => `${r.from === 'admin' ? 'Admin' : 'User'}: ${r.text}`).join("\\n");
    const prompt = `User Name: ${t.name} (${t.username ? '@' + t.username : 'guest'})
Category: ${t.category || 'General'}
Problem: "${t.problem}"
${thread ? "Previous Thread:\\n" + thread : ''}

Tum YouSeries (TAMASHA) ke Help Desk Support Analyst ho. Is user ko bhejne ke liye ek polite, helpful, aur to-the-point Hinglish reply likho (bina kisi markdown heading ke, seedha message jo user ko bheja ja sake, 2-4 sentences me).`;
    const model = await resolveGroqModel();
    const { ok, data } = await callGroqChat(model, [
      { role: 'system', content: AI_SYSTEM_PROMPT },
      { role: 'user', content: prompt }
    ]);
    if (!ok) return res.status(500).json({ error: (data && data.error && data.error.message) || 'AI error' });
    const suggestion = (data.choices && data.choices[0] && data.choices[0].message && data.choices[0].message.content) || '';
    res.json({ suggestion: suggestion.trim() });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/helpdesk/:id/reply', requireAdmin, async (req, res) => {
  try {
    const text = String((req.body && req.body.message) || '').trim().slice(0, 1500);
    if (!text) return res.status(400).json({ error: 'Jawab likho' });
    const list = await readHelpdesk();
    const t = list.find(x => x.id === req.params.id);
    if (!t) return res.status(404).json({ error: 'Ticket not found' });
    t.replies = t.replies || [];
    t.replies.push({ from: 'admin', text, at: new Date().toISOString() });
    t.hasNewReply = true; t.adminSeen = true; t.status = 'answered';
    await writeHelpdesk(list);
    if (t.userId) await notify(t.userId, { type: 'helpdesk_reply', fromUserId: 'system', fromUsername: 'Help Desk', message: '🆘 Help Desk replied to your question' });
    let emailed = false;
    if (t.email) emailed = await sendResendMail(t.email, 'YouSeries Help Desk — reply to your question', `Hi ${t.name},

${text}

— YouSeries Help Desk

(Tumhara sawal: ${t.problem.slice(0, 200)})`);
    res.json({ success: true, emailed });
  } catch (err) { res.status(500).json({ error: err.message }); }
});
app.post('/api/admin/helpdesk/:id/status', requireAdmin, async (req, res) => {
  try {
    const status = (req.body && req.body.status) === 'closed' ? 'closed' : 'open';
    const list = await readHelpdesk();
    const t = list.find(x => x.id === req.params.id);
    if (!t) return res.status(404).json({ error: 'Ticket not found' });
    t.status = status; await writeHelpdesk(list);
    res.json({ success: true, status });
  } catch (err) { res.status(500).json({ error: err.message }); }
});
app.post('/api/admin/helpdesk/:id/delete', requireAdmin, async (req, res) => {
  try {
    const list = await readHelpdesk();
    const t = list.find(x => x.id === req.params.id);
    if (!t) return res.status(404).json({ error: 'Ticket not found' });
    if (t.screenshotKey) await storeDelete(t.screenshotKey).catch(() => {});
    await writeHelpdesk(list.filter(x => x.id !== req.params.id));
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/push/vapid-public-key', (req, res) => {
  res.json({ publicKey: VAPID_PUBLIC_KEY });
});

app.post('/api/push/subscribe', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Please log in' });
    const { subscription } = req.body;
    if (!subscription || !subscription.endpoint) return res.status(400).json({ error: 'Invalid subscription' });

    const subs = await storeTryReadJSON('push-subscriptions.json') || [];
    const existingIdx = subs.findIndex(s => s.subscription.endpoint === subscription.endpoint);
    const entry = { userId: currentUser.id, subscription, createdAt: new Date().toISOString() };
    if (existingIdx !== -1) subs[existingIdx] = entry; else subs.push(entry);
    await storeWriteJSON('push-subscriptions.json', subs);
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/push/unsubscribe', async (req, res) => {
  try {
    const { endpoint } = req.body;
    if (!endpoint) return res.status(400).json({ error: 'Endpoint required' });
    const subs = await storeTryReadJSON('push-subscriptions.json') || [];
    const filtered = subs.filter(s => s.subscription.endpoint !== endpoint);
    await storeWriteJSON('push-subscriptions.json', filtered);
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ===================== SAFETY / MODERATION =====================
async function readReports() {
  return await storeTryReadJSON('reports.json') || [];
}
async function writeReports(list) {
  await storeWriteJSON('reports.json', list);
}

const recentCommentsByUser = {};
function checkSpamAndRecord(userId, text) {
  const now = Date.now();
  if (!recentCommentsByUser[userId]) recentCommentsByUser[userId] = [];
  recentCommentsByUser[userId] = recentCommentsByUser[userId].filter(e => now - e.ts < 10 * 60 * 1000);
  recentCommentsByUser[userId].push({ text, ts: now });
  const sameTextCount = recentCommentsByUser[userId].filter(e => e.text === text).length;
  const linkCount = (text.match(/https?:\/\//g) || []).length;
  return sameTextCount >= 3 || linkCount >= 3;
}

app.post('/api/reports', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const { type, targetId, reason, note } = req.body;
    if (!['post', 'user', 'comment'].includes(type)) return res.status(400).json({ error: 'Invalid report type' });
    if (!targetId) return res.status(400).json({ error: 'Missing target' });

    let targetOwnerId = null, targetPreview = null, filmId = null;
    if (type === 'post') {
      const films = await readFilms();
      const f = films.find(x => x.id === targetId);
      if (!f) return res.status(404).json({ error: 'Post not found' });
      targetOwnerId = f.ownerId; targetPreview = f.title; filmId = f.id;
    } else if (type === 'user') {
      const users = await readUsers();
      const u = users.find(x => x.id === targetId);
      if (!u) return res.status(404).json({ error: 'User not found' });
      targetOwnerId = u.id; targetPreview = u.username;
    } else if (type === 'comment') {
      const [fId, cId] = String(targetId).split(':');
      const films = await readFilms();
      const f = films.find(x => x.id === fId);
      const c = f && (f.comments || []).find(x => x.id === cId);
      if (!f || !c) return res.status(404).json({ error: 'Comment not found' });
      targetOwnerId = c.userId; targetPreview = c.text; filmId = f.id;
    }

    const reports = await readReports();
    const report = {
      id: Date.now().toString(36) + Math.random().toString(36).slice(2, 6),
      type, targetId, filmId, targetOwnerId, targetPreview,
      reporterId: currentUser.id, reporterUsername: currentUser.username,
      reason: reason || 'other', note: (note || '').slice(0, 500),
      status: 'pending', createdAt: new Date().toISOString()
    };
    reports.push(report);
    await writeReports(reports);
    alertAdminOfReport(report).catch(() => {});
    res.status(201).json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

function requireAdmin(req, res, next) {
  if (!isAdminBasicAuth(req)) {
    if (!req.headers['x-no-prompt']) res.set('WWW-Authenticate', 'Basic realm="Moderation"');   // dashboard has its own login form
    return res.status(401).json({ error: 'Admin login required' });
  }
  next();
}

app.get('/api/admin/reports', requireAdmin, async (req, res) => {
  try {
    const [reports, films] = await Promise.all([readReports(), readFilms()]);
    const filmMap = new Map(films.map(f => [f.id, f]));
    const enriched = reports.slice().reverse().map(r => {
      const f = r.filmId ? filmMap.get(r.filmId) : null;
      return {
        ...r,
        filmType: f ? f.type : null,
        filmTitle: f ? f.title : null
      };
    });
    res.json({ reports: enriched });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/reports/:id/dismiss', requireAdmin, async (req, res) => {
  try {
    const reports = await readReports();
    const r = reports.find(x => x.id === req.params.id);
    if (!r) return res.status(404).json({ error: 'Not found' });
    r.status = 'dismissed';
    await writeReports(reports);
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/reports/:id/remove-content', requireAdmin, async (req, res) => {
  try {
    const reports = await readReports();
    const r = reports.find(x => x.id === req.params.id);
    if (!r) return res.status(404).json({ error: 'Not found' });

    if (r.type === 'post' && r.filmId) {
      let films = await readFilms();
      const f = films.find(x => x.id === r.filmId);
      if (f) {
        await storeDelete(f.videoFile);
        await storeDelete(f.posterFile);
        for (const sl of (f.slides || [])) await storeDelete(sl.key);
        films = films.filter(x => x.id !== r.filmId);
        await writeFilms(films);
      }
    } else if (r.type === 'comment' && r.filmId) {
      const films = await readFilms();
      const f = films.find(x => x.id === r.filmId);
      if (f && f.comments) {
        const [, cId] = String(r.targetId).split(':');
        f.comments = f.comments.filter(c => c.id !== cId);
        await writeFilms(films);
      }
    }
    r.status = 'resolved';
    await writeReports(reports);
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/users/:id/suspend', requireAdmin, async (req, res) => {
  try {
    const users = await readUsers();
    const u = users.find(x => x.id === req.params.id);
    if (!u) return res.status(404).json({ error: 'User not found' });
    u.suspended = !u.suspended;
    await writeUsers(users);
    if (u.suspended) suspendedIds.add(u.id); else suspendedIds.delete(u.id);
    res.json({ suspended: u.suspended });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---------------- Admin dashboard (owner-only, same ADMIN_USER / ADMIN_PASS login as the moderation panel) ----------------
// Shows public activity + account stats. Private messages are deliberately NOT part of this.
app.get('/api/admin/dashboard', requireAdmin, async (req, res) => {
  try {
    const [users, films, stories, reports] = await Promise.all([readUsers(), readFilms(), readStories(), readReports()]);
    const now = Date.now(), DAY = 24 * 60 * 60 * 1000;
    const ts = x => (x ? new Date(x).getTime() || 0 : 0);
    const postCount = {}, commentCount = {}, followers = {}, reportsAgainst = {};
    let events = [];
    let uploads24h = 0, comments24h = 0;
    const byType = { film: 0, short: 0, photo: 0 };

    films.forEach(f => {
      const type = f.type === 'photo' ? 'photo' : f.type === 'short' ? 'short' : 'film';
      byType[type]++;
      if (f.ownerId && f.ownerId !== 'admin') postCount[f.ownerId] = (postCount[f.ownerId] || 0) + 1;
      if (now - ts(f.uploadedAt) < DAY) uploads24h++;
      events.push({ type: 'upload', at: f.uploadedAt, userId: f.ownerId, username: f.ownerUsername, text: type + ': ' + (f.title || '') });
      (f.comments || []).forEach(c => {
        if (c.userId) commentCount[c.userId] = (commentCount[c.userId] || 0) + 1;
        if (now - ts(c.createdAt) < DAY) comments24h++;
        events.push({ type: 'comment', at: c.createdAt, userId: c.userId, username: c.name,
          text: String(c.text || '').slice(0, 140) + '  →  ' + (f.title || '') });
      });
    });
    let stories24h = 0;
    stories.forEach(st => {
      if (now - ts(st.createdAt) < DAY) stories24h++;
      events.push({ type: 'story', at: st.createdAt, userId: st.ownerId, username: st.ownerUsername, text: st.mediaType === 'video' ? 'video story' : 'photo story' });
    });
    users.forEach(u => {
      (u.following || []).forEach(id => { followers[id] = (followers[id] || 0) + 1; });
      events.push({ type: 'signup', at: u.createdAt, userId: u.id, username: u.username, text: 'create a new account' });
    });
    reports.forEach(r => { if (r.targetOwnerId && r.status !== 'dismissed') reportsAgainst[r.targetOwnerId] = (reportsAgainst[r.targetOwnerId] || 0) + 1; });

    events.sort((a, b) => ts(b.at) - ts(a.at));
    events = events.slice(0, 100);

    // Trending: top posts, hashtags (last 14 days) and creators
    const commentsOf = f => (f.comments || []).length;
    const scoreOf = f => (f.views || 0) + (f.likes || 0) * 3 + commentsOf(f) * 2;
    const trendingPosts = films.slice().sort((a, b) => scoreOf(b) - scoreOf(a)).slice(0, 8).map(f => ({
      id: f.id, title: f.title, type: f.type === 'photo' ? ((f.slides && f.slides.length > 1) ? 'carousel' : 'photo') : (f.type === 'short' ? 'short' : 'film'),
      owner: f.ownerUsername, views: f.views || 0, likes: f.likes || 0, comments: commentsOf(f), score: scoreOf(f)
    }));
    const tagCount = {};
    films.forEach(f => { if (now - ts(f.uploadedAt) < 14 * DAY) getFilmHashtags(f).forEach(t => { tagCount[t] = (tagCount[t] || 0) + 1; }); });
    const trendingTags = Object.entries(tagCount).sort((a, b) => b[1] - a[1]).slice(0, 10).map(([tag, count]) => ({ tag, count }));
    const pExtras = await getPlatformExtras();
    const cotwUserId = (pExtras.creatorOfWeek && pExtras.creatorOfWeek.userId) || null;
    const creatorAgg = {};
    films.forEach(f => {
      if (!f.ownerId || f.ownerId === 'admin') return;
      const uObj = users.find(u => u.id === f.ownerId);
      const c = creatorAgg[f.ownerId] || (creatorAgg[f.ownerId] = {
        id: f.ownerId,
        username: (uObj && uObj.username) || f.ownerUsername || 'user',
        posts: 0,
        views: 0,
        likes: 0,
        score: 0,
        isCreatorOfWeek: f.ownerId === cotwUserId
      });
      c.posts++;
      c.views += (f.views || 0);
      c.likes += (f.likes || 0);
      c.score += scoreOf(f);
    });
    const trendingCreators = Object.values(creatorAgg).sort((a, b) => b.score - a.score).slice(0, 10);

    // Storage + egress
    const st = await refreshStorageStats();
    usageRoll();

    const rows = users.map(u => ({
      id: u.id, username: u.username, email: u.email, createdAt: u.createdAt || null, lastActiveAt: u.lastActiveAt || null,
      online: isUserOnline(u), suspended: !!u.suspended, shadowbanned: !!u.shadowbanned, isCreatorOfWeek: u.id === cotwUserId,
      pendingDeletion: !!u.deletionExecuteAt, deletionScheduledAt: u.deletionScheduledAt || null, deletionExecuteAt: u.deletionExecuteAt || null, deletionReason: u.deletionReason || '', deletionDetails: u.deletionDetails || '',
      verified: !!u.verified, blueFree: !!u.blueFree, verifiedUntil: u.blueUntil || null, roleBadge: u.roleBadge || (((u.email || '').toLowerCase() === 'sohailp541@gmail.com') ? '👑 Founder & CEO' : null), google: !u.passwordHash,
      posts: postCount[u.id] || 0, comments: commentCount[u.id] || 0, followers: followers[u.id] || 0, reports: reportsAgainst[u.id] || 0
    })).sort((a, b) => ts(b.lastActiveAt) - ts(a.lastActiveAt) || ts(b.createdAt) - ts(a.createdAt));

    const buildGrowthSeries = (daysCount) => {
      const series = [];
      const todayStart = new Date();
      todayStart.setHours(0, 0, 0, 0);
      for (let i = daysCount - 1; i >= 0; i--) {
        const dStart = todayStart.getTime() - i * DAY;
        const dEnd = dStart + DAY;
        const dt = new Date(dStart);
        const label = dt.toLocaleDateString('en-US', { month: 'short', day: 'numeric' });
        const shortDay = dt.toLocaleDateString('en-US', { weekday: 'short' });
        let signups = 0, uploads = 0, comments = 0, stCount = 0;
        users.forEach(u => { const t = ts(u.createdAt); if (t >= dStart && t < dEnd) signups++; });
        films.forEach(f => {
          const t = ts(f.uploadedAt);
          if (t >= dStart && t < dEnd) uploads++;
          (f.comments || []).forEach(c => { const ct = ts(c.createdAt); if (ct >= dStart && ct < dEnd) comments++; });
        });
        stories.forEach(s => { const t = ts(s.createdAt); if (t >= dStart && t < dEnd) stCount++; });
        series.push({ date: dt.toISOString().slice(0, 10), label, shortDay, signups, uploads, comments, stories: stCount, totalActivity: signups + uploads + comments + stCount });
      }
      return series;
    };
    const growth7d = buildGrowthSeries(7);
    const growth30d = buildGrowthSeries(30);

    res.json({
      growth7d,
      growth30d,
      overview: {
        totalUsers: users.length,
        newToday: users.filter(u => now - ts(u.createdAt) < DAY).length,
        new7d: users.filter(u => now - ts(u.createdAt) < 7 * DAY).length,
        onlineNow: rows.filter(r => r.online).length,
        activeToday: users.filter(u => now - ts(u.lastActiveAt) < DAY).length,
        suspended: users.filter(u => u.suspended).length,
        posts: byType, uploads24h, comments24h, stories24h,
        pendingReports: reports.filter(r => r.status === 'pending').length,
        pendingModeration: films.filter(f => f.pendingReview).length
      },
      trending: { posts: trendingPosts, hashtags: trendingTags, creators: trendingCreators, creatorOfWeek: pExtras.creatorOfWeek || null },
      welcomeDm: pExtras.welcomeDm || { enabled: false, senderUsername: 'Sohail_parvez', message: 'Welcome to YouSeries (TAMASHA) {username}! 🎉 Share your Reels, Photos & Stories with the community!' },
      storage: { ok: st.ok, error: st.error, usedBytes: st.usedBytes, limitBytes: st.accountLimit || STORAGE_LIMIT_BYTES, objects: st.objects, byFolder: st.byFolder, listedAt: st.at ? new Date(st.at).toISOString() : null },
      egress: { mode: 'render', month: usage.month, jsonBytes: usage.jsonBytes, mediaBytes: 0, proxyBytes: usage.proxyBytes, totalBytes: usage.proxyBytes, allowedBytes: GD_MONTH_CAP, views: usage.views },
      drive: { enabled: false },
      systemStatus: {
        groqConfigured: !!GROQ_API_KEY,
        visionModel: GROQ_VISION_MODEL,
        tavilyConfigured: !!TAVILY_API_KEY,
        brevoConfigured: !!String(process.env.BREVO_API_KEY || BREVO_API_KEY || '').trim(),
        brevoSender: String(process.env.BREVO_SENDER_EMAIL || BREVO_SENDER_EMAIL || '').trim() || 'noreply@tamasha.qd.je',
        oneSignalConfigured: !!(String(process.env.ONESIGNAL_APP_ID || '').trim() && String(process.env.ONESIGNAL_REST_API_KEY || '').trim()),
        resendConfigured: !!RESEND_API_KEY,
        r2Configured: r2On()
      },
      users: rows,
      activity: events
    });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---------------- Storage stats ----------------
let storageStats = { at: 0, usedBytes: 0, objects: 0, byFolder: {}, sizes: new Map(), ok: false, error: null };
async function refreshStorageStats(force) {
  if (!force && storageStats.at && Date.now() - storageStats.at < 10 * 60 * 1000) return storageStats;
  try {
    await gdIndexRefresh(true);
    const about = await gdAbout();
    const by = {}; let total = 0;
    for (const [name, size] of gdIdxSizes) { const nm = String(name); const f = nm.includes('/') ? nm.split('/')[0] : 'data (json)'; by[f] = (by[f] || 0) + (Number(size) || 0); total += Number(size) || 0; }
    storageStats = { at: Date.now(), usedBytes: total, objects: gdIdx.size, byFolder: by, sizes: gdIdxSizes, ok: true, error: null, accountUsed: about.usedBytes, accountLimit: about.limitBytes };
  } catch (e) { storageStats = { ...storageStats, at: Date.now(), ok: false, error: e.message }; }
  return storageStats;
}
async function usageLoad() {
  try {
    const saved = await storeTryReadJSON('usage-stats.json');
    if (saved && saved.month === new Date().toISOString().slice(0, 7)) { usage.jsonBytes += saved.jsonBytes || 0; usage.mediaBytes += saved.mediaBytes || 0; usage.proxyBytes += saved.proxyBytes || 0; usage.views += saved.views || 0; }
  } catch (e) {}
}
async function usageFlush() {
  if (!usage.dirty) return;
  usage.dirty = false;
  try { await storeWriteJSON('usage-stats.json', { month: usage.month, jsonBytes: usage.jsonBytes, mediaBytes: usage.mediaBytes, proxyBytes: usage.proxyBytes, views: usage.views }); }
  catch (e) { usage.dirty = true; }
}

// ---------------- Banned words ----------------
let bannedCache = { words: null, at: 0 };
async function getBannedWords() {
  if (bannedCache.words && Date.now() - bannedCache.at < 60 * 1000) return bannedCache.words;
  let list = bannedCache.words || [];
  try { const saved = await storeTryReadJSON('banned-words.json'); if (Array.isArray(saved)) list = saved; } catch (e) {}
  bannedCache = { words: list, at: Date.now() };
  return list;
}
const escRe = str => str.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
async function findBannedWord(text) {
  const words = await getBannedWords();
  if (!words.length) return null;
  const t = String(text || '').toLowerCase();
  for (const w of words) {
    const ww = String(w || '').toLowerCase().trim();
    if (!ww) continue;
    if (new RegExp('(^|[^\\p{L}\\p{N}])' + escRe(ww) + '($|[^\\p{L}\\p{N}])', 'u').test(t)) return ww;
  }
  return null;
}

// ---------------- Carousel / notes helpers ----------------
async function buildSlideUrls(f, directUrl) {
  if (!Array.isArray(f.slides) || f.slides.length < 2) return null;
  return Promise.all(f.slides.map(async sl => ({ url: await directUrl(sl.key, f.storageProvider), mediaType: sl.mediaType })));
}
function activeNote(u) {
  if (!u || !u.note || (!u.note.text && !u.note.song)) return null;
  if (Date.now() - new Date(u.note.createdAt).getTime() > 24 * 60 * 60 * 1000) return null;
  return { text: u.note.text || '', createdAt: u.note.createdAt, song: u.note.song || null };
}

// ---------------- Report alerts (in-app + push to the owner's account, optional email through Resend) ----------------
// Render's free plan blocks SMTP, so email goes over HTTPS. Set RESEND_API_KEY (+ optionally ALERT_EMAIL_TO) in Render to enable it.
const ALERT_EMAIL_TO = process.env.ALERT_EMAIL_TO || 'sohailp541@gmail.com';
async function alertAdminOfReport(r) {
  try {
    const label = `${r.type} report (${r.reason || 'other'})`;
    const preview = r.targetPreview ? `: "${String(r.targetPreview).slice(0, 60)}"` : '';
    const users = await readUsers();
    const owners = users.filter(u => (u.email || '').toLowerCase() === ALERT_EMAIL_TO.toLowerCase());
    for (const o of owners) {
      await notify(o.id, { type: 'report_alert', fromUserId: 'system', fromUsername: 'Reports', message: `🚨 New ${label}${preview}` });
    }
    if (process.env.RESEND_API_KEY) {
      await fetch('https://api.resend.com/emails', {
        method: 'POST',
        headers: { Authorization: 'Bearer ' + process.env.RESEND_API_KEY, 'Content-Type': 'application/json' },
        body: JSON.stringify({ from: 'YouSeries <onboarding@resend.dev>', to: [ALERT_EMAIL_TO], subject: '🚨 New report — ' + label,
          text: `New ${label}\nReporter: ${r.reporterUsername || 'unknown'}\nNote: ${r.note || '-'}\n${r.targetPreview ? 'Content: ' + r.targetPreview + '\n' : ''}\nDashboard: /dashboard (Reports tab)` })
      });
    }
  } catch (e) { console.error('report alert failed:', e.message); }
}

// ---------------- Pin posts to profile + Notes ----------------
app.get('/api/me/uploads', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const [films, users] = await Promise.all([readFilms(), readUsers()]);
    const me = users.find(u => u.id === currentUser.id);
    const pinnedIds = (me && Array.isArray(me.pinnedFilmIds)) ? me.pinnedFilmIds : [];
    const directUrl = makeDirectUrlCache();
    const mine = films.filter(f => f.ownerId === currentUser.id || (f.collaboratorId === currentUser.id && f.collabStatus === 'accepted'));
    const out = await Promise.all(mine.map(async f => {
      const slide0 = Array.isArray(f.slides) && f.slides[0] ? f.slides[0] : null;
      const posterKey = f.posterFile || (slide0 && slide0.mediaType === 'photo' ? slide0.key : null);
      const videoKey = f.videoFile || (slide0 && slide0.mediaType === 'video' ? slide0.key : null);
      return {
        id: f.id,
        title: f.title || 'Untitled',
        description: f.description || '',
        type: f.type || 'film',
        ownerId: f.ownerId,
        ownerUsername: f.ownerUsername || currentUser.username,
        collaboratorId: f.collaboratorId || null,
        collaboratorUsername: f.collaboratorUsername || null,
        collabStatus: f.collabStatus || null,
        views: Math.max(f.views || 0, (f.viewedBy || []).length, f.likes || 0),
        likes: f.likes || 0,
        commentsCount: (f.comments || []).length,
        savesCount: (f.savedBy || []).length,
        sharesCount: f.shares || 0,
        uploadedAt: f.uploadedAt,
        publishAt: f.publishAt || null,
        pendingReview: !!f.pendingReview,
        isSensitive: !!f.isSensitive,
        pinned: pinnedIds.includes(f.id),
        isPrivate: !!f.isPrivate,
        slidesCount: Array.isArray(f.slides) ? f.slides.length : 0,
        posterUrl: posterKey ? await directUrl(posterKey, f.storageProvider) : null,
        videoUrl: videoKey ? await directUrl(videoKey, f.storageProvider) : null
      };
    }));
    res.json({ uploads: out, pinnedFilmIds: pinnedIds });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/films/:id/publish-now', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const films = await readFilms();
    const f = films.find(x => x.id === req.params.id);
    if (!f) return res.status(404).json({ error: 'Post not found' });
    if (f.ownerId !== currentUser.id) return res.status(403).json({ error: 'Not allowed' });
    delete f.publishAt;
    f.uploadedAt = new Date().toISOString();
    await writeFilms(films);
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/films/:id/pin-profile', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const [users, films] = await Promise.all([readUsers(), readFilms()]);
    const me = users.find(u => u.id === currentUser.id);
    const f = films.find(x => x.id === req.params.id);
    if (!me || !f) return res.status(404).json({ error: 'Post not found' });
    if (!isFilmOwnerOrCollab(f, me.id)) return res.status(403).json({ error: 'You can only pin your own posts' });
    const live = new Set(films.map(x => x.id));
    let pins = (me.pinnedFilmIds || []).filter(id => live.has(id));
    const has = pins.includes(f.id);
    if (has) pins = pins.filter(id => id !== f.id);
    else { if (pins.length >= 3) return res.status(400).json({ error: 'Only 3 posts can be pinned — unpin one first' }); pins.push(f.id); }
    me.pinnedFilmIds = pins;
    await writeUsers(users);
    res.json({ pinned: !has, pinnedFilmIds: pins });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/me/notif-prefs', async (req, res) => {
  const cu = getUserFromReq(req);
  if (!cu) return res.status(401).json({ error: 'Login required' });
  const me = (await readUsers()).find(u => u.id === cu.id);
  const prefs = me && me.notifPrefs || {};
  const out = {}; Object.keys(NOTIF_CATS).forEach(c => { out[c] = prefs[c] !== false; });
  res.json(out);
});
app.put('/api/me/notif-prefs', async (req, res) => {
  const cu = getUserFromReq(req);
  if (!cu) return res.status(401).json({ error: 'Login required' });
  const users = await readUsers();
  const me = users.find(u => u.id === cu.id);
  if (!me) return res.status(404).json({ error: 'User not found' });
  const body = req.body || {};
  me.notifPrefs = me.notifPrefs || {};
  Object.keys(NOTIF_CATS).forEach(c => { if (typeof body[c] === 'boolean') me.notifPrefs[c] = body[c]; });
  await writeUsers(users);
  res.json({ success: true });
});

app.post('/api/me/note', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const text = String((req.body && req.body.text) || '').trim().slice(0, 60);
    if (text && await findBannedWord(text)) return res.status(400).json({ error: 'This note contains a word that is not allowed' });
    const users = await readUsers();
    const me = users.find(u => u.id === currentUser.id);
    if (!me) return res.status(404).json({ error: 'User not found' });
    const noteSong = await pickSong(req.body, 'note');
    if (noteSong) {
      me.note = { text: '', createdAt: new Date().toISOString(), song: noteSong };
    } else if (text) {
      me.note = { text, createdAt: new Date().toISOString(), song: null };
    } else {
      delete me.note;
    }
    await writeUsers(users);
    res.json({ note: activeNote(me) });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/notes', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.json({ notes: [] });
    const users = await readUsers();
    const me = users.find(u => u.id === currentUser.id);
    if (!me) return res.json({ notes: [] });
    const directUrl = makeDirectUrlCache();
    const list = users.filter(u => (u.id === me.id || (me.following || []).includes(u.id)) && activeNote(u)
      && !(me.blockedUsers || []).includes(u.id) && !(u.blockedUsers || []).includes(me.id));
    const notes = await Promise.all(list.map(async u => ({
      userId: u.id, username: u.username, verified: !!u.verified, mine: u.id === me.id,
      profileImage: u.profileImage ? await directUrl(u.profileImage, u.avatarStorageProvider) : null,
      text: u.note.text, createdAt: u.note.createdAt, song: u.note.song || null
    })));
    notes.sort((a, b) => (b.mine ? 1 : 0) - (a.mine ? 1 : 0) || new Date(b.createdAt) - new Date(a.createdAt));
    const myProfileImage = me.profileImage ? await directUrl(me.profileImage, me.avatarStorageProvider) : null;
    res.json({ notes, myProfileImage });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---------------- Announcements ----------------
async function readAnnouncements() { return (await storeTryReadJSON('announcements.json')) || []; }
async function writeAnnouncements(list) { await storeWriteJSON('announcements.json', Array.isArray(list) ? list : []); }
async function pushToAll(payload) {
  sendOneSignalPush({
    all: true,
    title: (payload && payload.title) || 'YouSeries (TAMASHA)',
    body: (payload && payload.body) || '',
    url: String(process.env.APP_BASE_URL || 'https://tamasha-app-it2l.onrender.com').replace(/\/+$/, '') + '/?notifs=1'
  }).catch(() => {});
  const subs = await storeTryReadJSON('push-subscriptions.json') || [];
  let changed = false;
  await Promise.allSettled(subs.map(async s => {
    try { await webpush.sendNotification(s.subscription, JSON.stringify(payload)); }
    catch (err) { if (err.statusCode === 404 || err.statusCode === 410) { s._dead = true; changed = true; } }
  }));
  if (changed) await storeWriteJSON('push-subscriptions.json', subs.filter(s => !s._dead));
}
app.get('/api/announcements', async (req, res) => {
  try { const list = await readAnnouncements(); res.json({ announcements: list.slice(-5).reverse() }); }
  catch (err) { res.status(500).json({ error: err.message }); }
});

// Admin Channels & Groups Monitoring
app.get('/api/admin/channels-groups', requireAdmin, async (req, res) => {
  try {
    const convos = await readConversations();
    const users = await readUsers();
    const directUrl = makeDirectUrlCache();
    const list = await Promise.all(convos.filter(c => c.type === 'channel' || c.type === 'group').map(async c => {
      const owner = users.find(u => u.id === c.ownerId);
      return {
        id: c.id,
        type: c.type,
        title: c.title,
        description: c.description || '',
        ownerId: c.ownerId,
        ownerUsername: owner ? owner.username : 'User',
        memberCount: (c.participants || []).length,
        avatarUrl: c.avatarKey ? await directUrl(c.avatarKey, c.storageProvider || 'gdrive') : null,
        createdAt: c.createdAt,
        updatedAt: c.updatedAt
      };
    }));
    res.json({ items: list });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/conversations/:id/delete', requireAdmin, async (req, res) => {
  try {
    const convos = await readConversations();
    const idx = convos.findIndex(c => c.id === req.params.id);
    if (idx === -1) return res.status(404).json({ error: 'Conversation not found' });
    convos.splice(idx, 1);
    await writeConversations(convos);
    res.json({ ok: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/admin/announcements', requireAdmin, async (req, res) => {
  try { res.json({ announcements: (await readAnnouncements()).slice().reverse() }); }
  catch (err) { res.status(500).json({ error: err.message }); }
});
app.post('/api/admin/announce', requireAdmin, async (req, res) => {
  try {
    const message = String((req.body && req.body.message) || '').trim().slice(0, 300);
    if (!message) return res.status(400).json({ error: 'Message likho' });
    const list = await readAnnouncements();
    const a = { id: Date.now().toString(36) + Math.random().toString(36).slice(2, 5), message, createdAt: new Date().toISOString() };
    list.push(a);
    await storeWriteJSON('announcements.json', list.slice(-30));
    pushToAll({ title: '📢 YouSeries', body: message }).catch(() => {});
    res.json({ success: true, announcement: a });
  } catch (err) { res.status(500).json({ error: err.message }); }
});
app.post('/api/admin/announcements/:id/delete', requireAdmin, async (req, res) => {
  try {
    const list = (await readAnnouncements()).filter(a => a.id !== req.params.id);
    await storeWriteJSON('announcements.json', list);
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---------------- Admin tools: verify, banned words, delete user, CSV ----------------
app.post('/api/admin/users/:id/verify', requireAdmin, async (req, res) => {
  try {
    const users = await readUsers();
    const u = users.find(x => x.id === req.params.id);
    if (!u) return res.status(404).json({ error: 'User not found' });
    u.verified = !u.verified;
    if (u.verified) {
      u.blueFree = true;
      delete u.blueUntil;
    } else {
      u.blueFree = false;
      delete u.blueUntil;
    }
    await writeUsers(users);
    res.json({ verified: u.verified, blueFree: !!u.blueFree, verifiedUntil: null });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/search-log', async (req, res) => {
  try {
    const q = String((req.body && req.body.q) || '').trim().toLowerCase().slice(0, 60);
    if (q.length < 2) return res.json({ ok: true });
    const terms = (await storeTryReadJSON('search-terms.json')) || {};
    terms[q] = { count: ((terms[q] && terms[q].count) || 0) + 1, last: new Date().toISOString() };
    const keys = Object.keys(terms);
    if (keys.length > 500) keys.sort((a, b) => terms[a].count - terms[b].count).slice(0, keys.length - 500).forEach(k => delete terms[k]);
    await storeWriteJSON('search-terms.json', terms);
    res.json({ ok: true });
  } catch (err) { res.json({ ok: true }); }
});
app.get('/api/admin/search-terms', requireAdmin, async (req, res) => {
  const terms = (await storeTryReadJSON('search-terms.json')) || {};
  const top = Object.entries(terms).map(([term, v]) => ({ term, count: v.count, last: v.last }))
    .sort((a, b) => b.count - a.count).slice(0, 50);
  res.json({ terms: top });
});

app.post('/api/admin/search-terms/delete', requireAdmin, async (req, res) => {
  try {
    if (req.body && req.body.clearAll) {
      await storeWriteJSON('search-terms.json', {});
      return res.json({ success: true });
    }
    const term = String((req.body && req.body.term) || '').trim().toLowerCase();
    const terms = (await storeTryReadJSON('search-terms.json')) || {};
    delete terms[term];
    await storeWriteJSON('search-terms.json', terms);
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/admin/stories', requireAdmin, async (req, res) => {
  try {
    const stories = await readStories();
    const directUrl = makeDirectUrlCache();
    const now = Date.now();
    const active = stories.filter(s => now - new Date(s.createdAt).getTime() < 24 * 60 * 60 * 1000);
    const list = await Promise.all(active.slice().reverse().map(async s => {
      const key = s.mediaFile || s.videoFile || s.posterFile;
      return {
        id: s.id,
        ownerId: s.ownerId,
        ownerUsername: s.ownerUsername || 'user',
        mediaType: s.mediaType || 'photo',
        textOverlay: s.textOverlay || '',
        createdAt: s.createdAt,
        viewCount: (s.views || []).length,
        likeCount: (s.likes || []).length,
        commentCount: (s.comments || []).length,
        mediaUrl: key ? await directUrl(key, s.storageProvider || 'gdrive') : null
      };
    }));
    res.json({ stories: list });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/stories/:id/delete', requireAdmin, async (req, res) => {
  try {
    let stories = await readStories();
    const s = stories.find(x => x.id === req.params.id);
    if (!s) return res.status(404).json({ error: 'Story not found' });
    const key = s.mediaFile || s.videoFile || s.posterFile;
    if (key) { try { await storeDelete(key); } catch (e) {} }
    stories = stories.filter(x => x.id !== req.params.id);
    await writeStories(stories);
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---------- 3b. admin content manager ----------
app.get('/api/admin/content', requireAdmin, async (req, res) => {
  try {
    const films = await readFilms();
    const directUrl = makeDirectUrlCache();
    const list = await Promise.all(films.slice(0, 200).map(async f => {
      const slide0 = Array.isArray(f.slides) && f.slides[0] ? f.slides[0] : null;
      const posterKey = f.posterFile || (slide0 && slide0.mediaType === 'photo' ? slide0.key : null);
      const videoKey = f.videoFile || (slide0 && slide0.mediaType === 'video' ? slide0.key : null);
      return {
        id: f.id,
        title: f.title || 'Untitled',
        description: (f.description || '').slice(0, 300),
        type: f.type === 'photo' ? ((f.slides && f.slides.length > 1) ? 'carousel' : 'photo') : (f.type === 'short' ? 'short' : 'film'),
        ownerId: f.ownerId,
        ownerUsername: f.ownerUsername || 'user',
        views: f.views || 0,
        likes: f.likes || 0,
        comments: (f.comments || []).length,
        engagementRate: Number(((((f.likes || 0) + ((f.comments || []).length * 2)) / Math.max(1, f.views || 0)) * 100).toFixed(1)),
        uploadedAt: f.uploadedAt,
        pendingReview: !!f.pendingReview,
        isSensitive: !!f.isSensitive,
        adminBoosted: !!f.adminBoosted,
        posterUrl: posterKey ? await directUrl(posterKey, f.storageProvider) : null,
        videoUrl: videoKey ? await directUrl(videoKey, f.storageProvider) : null
      };
    }));
    res.json({ content: list, films: list });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/content/:id/edit', requireAdmin, async (req, res) => {
  try {
    const films = await readFilms();
    const f = films.find(x => x.id === req.params.id);
    if (!f) return res.status(404).json({ error: 'Post not found' });
    if (typeof req.body.title === 'string' && req.body.title.trim()) f.title = req.body.title.trim().slice(0, 140);
    if (typeof req.body.description === 'string') f.description = req.body.description.trim().slice(0, 2000);
    if (typeof req.body.isSensitive === 'boolean') f.isSensitive = req.body.isSensitive;
    await writeFilms(films);
    res.json({ success: true, title: f.title, description: f.description, isSensitive: !!f.isSensitive });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/content/:id/boost', requireAdmin, async (req, res) => {
  try {
    const films = await readFilms();
    const f = films.find(x => x.id === req.params.id);
    if (!f) return res.status(404).json({ error: 'Post not found' });
    f.adminBoosted = !f.adminBoosted;
    await writeFilms(films);
    res.json({ success: true, adminBoosted: !!f.adminBoosted });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/content/:id/delete', requireAdmin, async (req, res) => {
  try {
    let films = await readFilms();
    const f = films.find(x => x.id === req.params.id);
    if (!f) return res.status(404).json({ error: 'Post not found' });
    await storeDelete(f.videoFile);
    await storeDelete(f.posterFile);
    for (const sl of (f.slides || [])) await storeDelete(sl.key);
    films = films.filter(x => x.id !== f.id);
    await writeFilms(films);
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/users/:id/dm', requireAdmin, async (req, res) => {
  try {
    const targetId = req.params.id;
    const text = String((req.body && req.body.message) || '').trim().slice(0, 2000);
    if (!text) return res.status(400).json({ error: 'Message likho' });
    const users = await readUsers();
    const target = users.find(u => u.id === targetId);
    if (!target) return res.status(404).json({ error: 'User not found' });

    const senderId = AI_ASSISTANT_ID;
    const senderUsername = AI_ASSISTANT_USERNAME;

    const convo = await ensureAiConversation(targetId);
    const msgId = Date.now().toString(36) + Math.random().toString(36).slice(2, 7);
    const formattedText = `🛡️ [Official Admin Message]: ${text}`;
    const newMessage = {
      id: msgId, conversationId: convo.id, senderId,
      type: 'text', text: formattedText,
      mediaKey: null, mediaType: null, fileName: null, storageProvider: r2On() ? 'r2' : 'gdrive', duration: null,
      shortId: null, shortTitle: null, shortOwnerUsername: null,
      createdAt: new Date().toISOString(), editedAt: null,
      deletedFor: [], unsent: false, readBy: [senderId]
    };
    const messages = await readChatMessages(convo.id);
    messages.push(newMessage);
    await writeChatMessages(convo.id, messages);

    const convos = await readConversations();
    const cRef = convos.find(c => c.id === convo.id);
    if (cRef) {
      cRef.updatedAt = newMessage.createdAt;
      cRef.lastMessage = { senderId, preview: previewForMessage(newMessage), createdAt: newMessage.createdAt };
      if (cRef.hiddenFor) delete cRef.hiddenFor[targetId];
      await writeConversations(convos);
    }

    await notify(targetId, {
      type: 'message',
      fromUserId: senderId,
      fromUsername: senderUsername,
      conversationId: convo.id,
      message: `🛡️ Admin sent you a direct message: "${text.slice(0, 60)}"`
    });
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---------- 4. moderation queue ----------
app.get('/api/admin/moderation', requireAdmin, async (req, res) => {
  try {
    const set = (await storeTryReadJSON('moderation-settings.json')) || {};
    const films = await readFilms();
    const directUrl = makeDirectUrlCache();
    const queue = await Promise.all(films.filter(f => f.pendingReview).map(async f => {
      const slide0 = Array.isArray(f.slides) && f.slides[0] ? f.slides[0] : null;
      const posterKey = f.posterFile || (slide0 && slide0.mediaType === 'photo' ? slide0.key : null);
      const videoKey = f.videoFile || (slide0 && slide0.mediaType === 'video' ? slide0.key : null);
      return {
        id: f.id,
        title: f.title,
        description: (f.description || '').slice(0, 200),
        type: f.type,
        owner: f.ownerUsername,
        uploadedAt: f.uploadedAt,
        posterUrl: posterKey ? await directUrl(posterKey, f.storageProvider) : null,
        videoUrl: videoKey ? await directUrl(videoKey, f.storageProvider) : null
      };
    }));
    res.json({ reviewUploads: !!set.reviewUploads, autoApproveVerified: !!set.autoApproveVerified, queue });
  } catch (err) { res.status(500).json({ error: err.message }); }
});
app.post('/api/admin/moderation/settings', requireAdmin, async (req, res) => {
  const set = (await storeTryReadJSON('moderation-settings.json')) || {};
  if (req.body && typeof req.body.reviewUploads === 'boolean') set.reviewUploads = req.body.reviewUploads;
  if (req.body && typeof req.body.autoApproveVerified === 'boolean') set.autoApproveVerified = req.body.autoApproveVerified;
  await storeWriteJSON('moderation-settings.json', set);
  res.json({ success: true, reviewUploads: !!set.reviewUploads, autoApproveVerified: !!set.autoApproveVerified });
});
app.post('/api/admin/moderation/approve-all', requireAdmin, async (req, res) => {
  try {
    const films = await readFilms();
    const pending = films.filter(f => f.pendingReview);
    pending.forEach(f => { delete f.pendingReview; });
    await writeFilms(films);
    for (const f of pending) {
      if (f.ownerId) {
        notify(f.ownerId, { type: 'bluetick', fromUserId: 'system', fromUsername: 'Moderation', filmId: f.id, message: `✅ Your upload "${f.title}" has been approved and is now live!` }).catch(() => {});
      }
    }
    res.json({ success: true, approvedCount: pending.length });
  } catch (err) { res.status(500).json({ error: err.message }); }
});
app.post('/api/admin/moderation/:id/approve', requireAdmin, async (req, res) => {
  const films = await readFilms();
  const f = films.find(x => x.id === req.params.id);
  if (!f) return res.status(404).json({ error: 'Post not found' });
  delete f.pendingReview;
  if (req.body && req.body.boost) f.adminBoosted = true;
  await writeFilms(films);
  if (f.ownerId) {
    notify(f.ownerId, { type: 'bluetick', fromUserId: 'system', fromUsername: 'Moderation', filmId: f.id, message: `✅ Your upload "${f.title}" has been approved${f.adminBoosted ? ' and featured 📌' : ''}!` }).catch(() => {});
  }
  res.json({ success: true });
});
app.post('/api/admin/moderation/:id/reject', requireAdmin, async (req, res) => {
  let films = await readFilms();
  const f = films.find(x => x.id === req.params.id);
  if (!f) return res.status(404).json({ error: 'Post not found' });
  const reason = String((req.body && req.body.reason) || '').trim().slice(0, 200);
  const ownerId = f.ownerId, title = f.title || 'Post';
  await storeDelete(f.videoFile); await storeDelete(f.posterFile);
  for (const sl of (f.slides || [])) await storeDelete(sl.key);
  films = films.filter(x => x.id !== f.id);
  await writeFilms(films);
  if (ownerId) {
    notify(ownerId, {
      type: 'helpdesk_reply',
      fromUserId: 'system',
      fromUsername: 'Moderation',
      message: `❌ Your upload "${title}" was rejected by moderation${reason ? ' — Reason: ' + reason : '.'}`
    }).catch(() => {});
  }
  res.json({ success: true });
});

app.post('/api/admin/users/:id/role-badge', requireAdmin, async (req, res) => {
  try {
    const users = await readUsers();
    const u = users.find(x => x.id === req.params.id);
    if (!u) return res.status(404).json({ error: 'User not found' });
    const badge = String((req.body && req.body.roleBadge) || '').trim().slice(0, 32);
    if (badge) u.roleBadge = badge; else delete u.roleBadge;
    await writeUsers(users);
    feedVer++;
    res.json({ success: true, roleBadge: u.roleBadge || null });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---- Feature #7: Audio / Song Dedicated Page API ----
app.get('/api/songs/:id/posts', async (req, res) => {
  try {
    const songId = String(req.params.id || '');
    const titleQuery = String(req.query.title || '').trim().toLowerCase();
    const [songs, films] = await Promise.all([readSongs(), readFilms()]);
    const directUrl = makeDirectUrlCache();
    let song = songs.find(s => s.id === songId) || (titleQuery ? songs.find(s => (s.title || '').toLowerCase() === titleQuery) : null);
    const matched = films.filter(f => {
      if (!f || !f.song || f.pendingReview) return false;
      if (f.song.id && String(f.song.id) === songId) return true;
      if (song && f.song.title && (f.song.title || '').toLowerCase() === (song.title || '').toLowerCase()) return true;
      if (titleQuery && (f.song.title || '').toLowerCase() === titleQuery) return true;
      return false;
    });
    if (!song && matched.length > 0 && matched[0].song) {
      const ms = matched[0].song;
      song = { id: ms.id || songId, title: ms.title, artist: ms.artist || '', category: ms.category || 'Trending', trending: true, cover: ms.cover || '', url: ms.url || '' };
    }
    const posts = await Promise.all(matched.slice(0, 60).map(async f => {
      const slide0 = Array.isArray(f.slides) && f.slides[0] ? f.slides[0] : null;
      const posterKey = f.posterFile || (slide0 && slide0.mediaType === 'photo' ? slide0.key : null);
      const videoKey = f.videoFile || (slide0 && slide0.mediaType === 'video' ? slide0.key : null);
      return {
        id: f.id,
        title: f.title || 'Untitled',
        type: f.type || 'film',
        ownerId: f.ownerId,
        ownerUsername: f.ownerUsername || 'user',
        views: f.views || 0,
        likes: f.likes || 0,
        posterUrl: posterKey ? await directUrl(posterKey) : null,
        videoUrl: videoKey ? await directUrl(videoKey) : null
      };
    }));
    const r2Url = song && song.key ? r2PublicUrl(song.key) : '';
    const streamUrl = song ? ((process.env.R2_PUBLIC_URL && !r2Url.startsWith('/songs/')) ? r2Url : `/media/song/${song.id}`) : '';
    res.json({
      song: song ? { id: song.id, title: song.title, artist: song.artist || '', category: song.category || 'General', trending: !!song.trending, url: streamUrl } : null,
      posts
    });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---- Feature #11: Broadcast DM to All Users or Only Verified Creators ----
app.post('/api/admin/broadcast-dm', requireAdmin, async (req, res) => {
  try {
    const message = String((req.body && req.body.message) || '').trim().slice(0, 1000);
    const target = String((req.body && req.body.target) || 'all');
    if (!message) return res.status(400).json({ error: 'Please write a message to broadcast' });
    const users = await readUsers();
    const sender = users.find(u => (u.email || '').toLowerCase() === ALERT_EMAIL_TO.toLowerCase())
      || users.find(u => (u.username || '').toLowerCase() === 'sohail_parvez')
      || { id: 'admin', username: 'YouSeries Official' };
    const recipients = users.filter(u => u.id !== sender.id && !u.suspended && (target === 'verified' ? !!u.verified : true));
    const convos = await readConversations();
    const nowIso = new Date().toISOString();
    let sentCount = 0;
    for (const r of recipients) {
      const cid = conversationIdFor(sender.id, r.id);
      let convo = convos.find(c => c.id === cid);
      if (!convo) {
        convo = { id: cid, participants: [sender.id, r.id], updatedAt: nowIso, lastMessage: null };
        convos.push(convo);
      }
      const msgs = await readChatMessages(cid);
      const newMsg = {
        id: Date.now().toString(36) + Math.random().toString(36).slice(2, 6),
        conversationId: cid,
        senderId: sender.id,
        type: 'text',
        text: '📢 Official Broadcast: ' + message,
        mediaKey: null, mediaType: null, storageProvider: null, duration: null,
        shortId: null, shortTitle: null, shortOwnerUsername: null,
        createdAt: nowIso, editedAt: null,
        deletedFor: [], unsent: false, readBy: [sender.id]
      };
      msgs.push(newMsg);
      await writeChatMessages(cid, msgs);
      convo.updatedAt = nowIso;
      convo.lastMessage = { senderId: sender.id, preview: previewForMessage(newMsg), createdAt: nowIso };
      sentCount++;
      notify(r.id, {
        type: 'message',
        fromUserId: sender.id,
        fromUsername: sender.username,
        conversationId: cid,
        message: `📢 Official message from @${sender.username}: "${message.slice(0, 60)}"`
      }).catch(() => {});
    }
    await writeConversations(convos);
    res.json({ success: true, sentCount });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---- Feature #12: Featured Hero Banner / Pinned Home Notice Manager ----
app.get('/api/featured-banner', async (req, res) => {
  try {
    const banner = (await storeTryReadJSON('featured-banner.json')) || { enabled: false };
    res.json({ banner });
  } catch (err) { res.json({ banner: { enabled: false } }); }
});

app.post('/api/admin/featured-banner', requireAdmin, async (req, res) => {
  try {
    const b = req.body || {};
    const banner = {
      enabled: !!b.enabled,
      badge: String(b.badge || '🔥 FEATURED').trim().slice(0, 30),
      title: String(b.title || '').trim().slice(0, 100),
      subtitle: String(b.subtitle || '').trim().slice(0, 200),
      buttonText: String(b.buttonText || 'Watch Now').trim().slice(0, 30),
      buttonUrl: String(b.buttonUrl || '').trim().slice(0, 240),
      theme: String(b.theme || 'purple').trim().slice(0, 20),
      updatedAt: new Date().toISOString()
    };
    await storeWriteJSON('featured-banner.json', banner);
    res.json({ success: true, banner });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---- Feature #13: All Comments & Groups/Channels Monitor Tab ----
app.get('/api/admin/comments-groups', requireAdmin, async (req, res) => {
  try {
    const [films, allConvos, users] = await Promise.all([
      readFilms(),
      readConversations().catch(() => []),
      readUsers()
    ]);
    const groups = (allConvos || []).filter(c => c && (c.type === 'group' || c.type === 'channel'));
    const allComments = [];
    films.forEach(f => {
      (f.comments || []).forEach(c => {
        allComments.push({
          id: c.id,
          commentId: c.id,
          filmId: f.id,
          filmTitle: f.title || 'Untitled',
          filmType: f.type || 'film',
          userId: c.userId,
          username: c.name || 'user',
          author: c.name || 'user',
          text: c.text || '',
          likes: Array.isArray(c.likes) ? c.likes.length : (c.likes || 0),
          pinned: !!c.pinned,
          superThanks: c.superThanks || null,
          createdAt: c.createdAt
        });
      });
    });
    allComments.sort((a, b) => new Date(b.createdAt || 0) - new Date(a.createdAt || 0));

    const enrichedGroups = (groups || []).map(g => {
      const owner = users.find(u => u.id === g.ownerId || u.id === g.adminId);
      const isCh = !!(g.isChannel || g.type === 'channel' || String(g.id || '').startsWith('ch_'));
      const gTitle = g.title || g.name || 'Untitled Group';
      return {
        id: g.id,
        title: gTitle,
        name: gTitle,
        type: isCh ? 'channel' : 'group',
        isChannel: isCh,
        description: g.description || '',
        ownerId: g.ownerId || g.adminId,
        ownerUsername: (owner && owner.username) || g.ownerUsername || 'admin',
        membersCount: Array.isArray(g.participants) ? g.participants.length : (Array.isArray(g.members) ? g.members.length : 0),
        messagesCount: Array.isArray(g.messages) ? g.messages.length : (g.lastMessage ? 1 : 0),
        lastMessage: (g.lastMessage && g.lastMessage.preview) || '',
        lastMessageAt: (g.lastMessage && g.lastMessage.createdAt) || g.updatedAt || g.createdAt,
        createdAt: g.createdAt
      };
    });
    res.json({ comments: allComments.slice(0, 150), groups: enrichedGroups });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/comments/delete', requireAdmin, async (req, res) => {
  try {
    const { filmId, commentId } = req.body || {};
    const films = await readFilms();
    const f = films.find(x => x.id === filmId);
    if (!f || !Array.isArray(f.comments)) return res.status(404).json({ error: 'Post not found' });
    f.comments = f.comments.filter(c => c.id !== commentId);
    await writeFilms(films);
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/groups/:id/delete', requireAdmin, async (req, res) => {
  try {
    const convos = await readConversations().catch(() => []);
    const next = convos.filter(c => c.id !== req.params.id);
    await writeConversations(next);
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---- Feature #15: Manual Views / Likes Booster & Exact Editor (Strictly Likes <= Views) ----
app.post('/api/admin/content/:id/add-stats', requireAdmin, async (req, res) => {
  try {
    const body = req.body || {};
    const mode = body.mode === 'set' ? 'set' : 'add';
    const films = await readFilms();
    const f = films.find(x => x.id === req.params.id);
    if (!f) return res.status(404).json({ error: 'Post not found' });
    const curViews = Math.max(0, Number(f.views) || 0);
    const curLikes = Math.max(0, Number(f.likes) || 0);
    let nextViews, nextLikes;
    if (mode === 'set') {
      nextViews = Math.max(0, parseInt(body.views, 10) || 0);
      nextLikes = Math.max(0, parseInt(body.likes, 10) || 0);
    } else {
      const addViews = Math.max(0, parseInt(body.addViews, 10) || 0);
      const addLikes = Math.max(0, parseInt(body.addLikes, 10) || 0);
      nextViews = curViews + addViews;
      nextLikes = curLikes + addLikes;
    }
    if (nextLikes > nextViews) {
      return res.status(400).json({ error: `Likes (${nextLikes}) cannot be greater than total Views (${nextViews}). Please keep Likes <= Views.` });
    }
    f.views = nextViews;
    f.likes = nextLikes;
    const realLikedCount = Array.isArray(f.likedBy) ? f.likedBy.length : 0;
    f.likesBaseline = Math.max(0, nextLikes - realLikedCount);
    await writeFilms(films);
    res.json({ success: true, views: f.views, likes: f.likes });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---- Feature #16: Admin Security & Platform Settings ----
app.get('/api/platform-status', async (req, res) => {
  try {
    const s = (await storeTryReadJSON('platform-settings.json')) || { maintenanceMode: false, signupsEnabled: true, autoLogoutMinutes: 0 };
    res.json(s);
  } catch (e) { res.json({ maintenanceMode: false, signupsEnabled: true, autoLogoutMinutes: 0 }); }
});

app.get('/api/admin/platform-settings', requireAdmin, async (req, res) => {
  try {
    const s = (await storeTryReadJSON('platform-settings.json')) || { maintenanceMode: false, maintenanceMessage: 'YouSeries is undergoing a quick scheduled upgrade. We will be back shortly!', signupsEnabled: true, autoLogoutMinutes: 0 };
    res.json(s);
  } catch (e) { res.status(500).json({ error: e.message }); }
});

app.post('/api/admin/platform-settings', requireAdmin, async (req, res) => {
  try {
    const cur = (await storeTryReadJSON('platform-settings.json')) || {};
    const next = {
      maintenanceMode: req.body.maintenanceMode !== undefined ? !!req.body.maintenanceMode : !!cur.maintenanceMode,
      maintenanceMessage: req.body.maintenanceMessage !== undefined ? String(req.body.maintenanceMessage).slice(0, 240) : (cur.maintenanceMessage || 'YouSeries is undergoing a quick scheduled upgrade. We will be back shortly!'),
      signupsEnabled: req.body.signupsEnabled !== undefined ? !!req.body.signupsEnabled : (cur.signupsEnabled !== false),
      autoLogoutMinutes: req.body.autoLogoutMinutes !== undefined ? Math.max(0, parseInt(req.body.autoLogoutMinutes, 10) || 0) : (cur.autoLogoutMinutes || 0),
      updatedAt: new Date().toISOString()
    };
    await storeWriteJSON('platform-settings.json', next);
    res.json({ success: true, settings: next });
  } catch (e) { res.status(500).json({ error: e.message }); }
});

// ---- Feature #17: Orphan Media & Storage Cleaner (R2 Optimizer) ----
app.post('/api/admin/storage/clean-orphans', requireAdmin, async (req, res) => {
  try {
    if (!r2Configured()) return res.status(400).json({ error: 'Cloudflare R2 is not configured' });
    const [users, films, stories, highlights, songs, blueReqs, blueSet, helpdesk, convos] = await Promise.all([
      readUsers().catch(() => []),
      readFilms().catch(() => []),
      readStories().catch(() => []),
      readHighlights().catch(() => []),
      readSongs().catch(() => []),
      readBlueRequests().catch(() => []),
      readBlueSettings().catch(() => ({})),
      readHelpdesk().catch(() => []),
      readConversations().catch(() => [])
    ]);
    const activeKeys = new Set();
    const addK = k => { if (k && typeof k === 'string') activeKeys.add(k.replace(/^\/+/, '')); };
    users.forEach(u => addK(u && u.profileImage));
    films.forEach(f => {
      if (!f) return;
      addK(f.videoFile); addK(f.posterFile);
      (f.slides || []).forEach(sl => addK(sl && sl.key));
    });
    stories.forEach(s => { if (s) { addK(s.mediaFile); addK(s.videoFile); addK(s.posterFile); } });
    highlights.forEach(h => addK(h && h.coverFile));
    songs.forEach(s => addK(s && s.key));
    blueReqs.forEach(r => addK(r && r.screenshotKey));
    if (blueSet && blueSet.qrKey) addK(blueSet.qrKey);
    helpdesk.forEach(t => addK(t && t.screenshotKey));
    for (const c of (convos || [])) {
      if (c && c.avatarKey) addK(c.avatarKey);
      if (c && c.id) {
        const cMsgs = await readChatMessages(c.id).catch(() => []);
        cMsgs.forEach(m => addK(m && m.mediaKey));
      }
    }

    let token, deletedCount = 0, freedBytes = 0;
    const now = Date.now();
    do {
      const out = await getR2().send(new ListObjectsV2Command({ Bucket: process.env.R2_BUCKET_NAME, ContinuationToken: token }));
      for (const o of (out.Contents || [])) {
        const key = o.Key || '';
        if (!key.includes('/') || key.endsWith('.json')) continue;
        const ageMs = o.LastModified ? (now - new Date(o.LastModified).getTime()) : 99999999;
        if (ageMs < 60 * 60 * 1000) continue;
        if (!activeKeys.has(key)) {
          await storeDelete(key).catch(() => {});
          deletedCount++;
          freedBytes += (o.Size || 0);
        }
      }
      token = out.IsTruncated ? out.NextContinuationToken : undefined;
    } while (token);
    r2UsageCache = { at: 0, data: null };
    res.json({ success: true, deletedCount, freedBytes });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---- Feature #18: Gift Blue Tick Verification with Duration Selector ----
app.post('/api/admin/users/:id/gift-bluetick', requireAdmin, async (req, res) => {
  try {
    const body = req.body || {};
    let isPermanent = false;
    let days = 30;
    if (body.days !== undefined && body.days !== null && body.days !== '') {
      const parsedDays = parseInt(body.days, 10);
      if (parsedDays === 0) {
        isPermanent = true;
      } else if (!isNaN(parsedDays) && parsedDays > 0) {
        days = parsedDays;
      }
    } else if (body.duration !== undefined && body.duration !== null) {
      const durStr = String(body.duration).trim().toLowerCase();
      if (durStr === 'permanent' || durStr === '0' || durStr === 'forever') {
        isPermanent = true;
      } else {
        days = Math.max(1, parseInt(durStr, 10) || 30);
      }
    }
    const users = await readUsers();
    const u = users.find(x => x.id === req.params.id);
    if (!u) return res.status(404).json({ error: 'User not found' });
    u.verified = true;
    if (isPermanent) {
      u.blueFree = true;
      delete u.blueUntil;
    } else {
      u.blueFree = false;
      u.blueUntil = Date.now() + days * 24 * 60 * 60 * 1000;
    }
    await writeUsers(users);
    const durLabel = isPermanent ? 'Permanent' : `${days} Days`;
    notify(u.id, {
      type: 'bluetick',
      fromUserId: 'system',
      fromUsername: 'YouSeries Official',
      message: `🎁 Congratulations @${u.username}! You have been gifted an official Verified Blue Tick (✔) for ${durLabel}!`
    }).catch(() => {});
    res.json({ success: true, verified: true, blueFree: !!u.blueFree, verifiedUntil: u.blueUntil || null, duration: durLabel });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---- Feature #3: Private Account Mode & Follow Requests ----
app.post('/api/me/privacy', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const users = await readUsers();
    const me = users.find(u => u.id === currentUser.id);
    if (!me) return res.status(404).json({ error: 'User not found' });
    me.isPrivate = !!(req.body && req.body.isPrivate);
    if (!me.isPrivate && Array.isArray(me.followRequests) && me.followRequests.length) {
      // Auto-approve pending requests when switching back to public
      for (const reqUid of me.followRequests) {
        const requester = users.find(u => u.id === reqUid);
        if (requester) {
          if (!Array.isArray(requester.following)) requester.following = [];
          if (!requester.following.includes(me.id)) requester.following.push(me.id);
        }
      }
      me.followRequests = [];
    }
    await writeUsers(users);
    res.json({ success: true, isPrivate: !!me.isPrivate });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/me/follow-requests', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const users = await readUsers();
    const me = users.find(u => u.id === currentUser.id);
    if (!me) return res.status(404).json({ error: 'User not found' });
    const reqIds = Array.isArray(me.followRequests) ? me.followRequests : [];
    const directUrl = makeDirectUrlCache();
    const requests = await Promise.all(reqIds.map(async uid => {
      const u = users.find(x => x.id === uid);
      if (!u) return null;
      return {
        id: u.id,
        username: u.username,
        verified: !!u.verified,
        profileImage: u.profileImage ? await directUrl(u.profileImage, u.avatarStorageProvider) : null
      };
    }));
    res.json({ requests: requests.filter(Boolean) });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/me/follow-requests/:userId/decide', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const action = String((req.body && req.body.action) || '').toLowerCase();
    if (!['accept', 'decline'].includes(action)) return res.status(400).json({ error: 'Invalid action' });
    const users = await readUsers();
    const me = users.find(u => u.id === currentUser.id);
    const requester = users.find(u => u.id === req.params.userId);
    if (!me) return res.status(404).json({ error: 'User not found' });
    me.followRequests = (Array.isArray(me.followRequests) ? me.followRequests : []).filter(id => id !== req.params.userId);
    if (action === 'accept' && requester) {
      if (!Array.isArray(requester.following)) requester.following = [];
      if (!requester.following.includes(me.id)) requester.following.push(me.id);
      await notify(requester.id, { type: 'follow', fromUserId: me.id, fromUsername: me.username, message: `✅ @${me.username} accepted your follow request!` });
    }
    await writeUsers(users);
    res.json({ success: true, remaining: me.followRequests.length });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---- Feature #9: Admin Audit Log & #10: IP Ban / Spam Blocker ----
app.get('/api/admin/audit-log', requireAdmin, async (req, res) => {
  try {
    const logs = await readAuditLog();
    res.json({ logs: logs.slice(0, 120) });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/admin/banned-ips', requireAdmin, async (req, res) => {
  try {
    const list = await readBannedIps(true);
    res.json({ bannedIps: list });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/banned-ips/add', requireAdmin, async (req, res) => {
  try {
    const ip = String((req.body && req.body.ip) || '').trim().slice(0, 64);
    const reason = String((req.body && req.body.reason) || 'Spam / Abuse').trim().slice(0, 160);
    if (!ip || ip.length < 4) return res.status(400).json({ error: 'Enter a valid IP address' });
    const list = await readBannedIps(true);
    if (!list.some(x => x.ip === ip)) {
      list.unshift({ ip, reason, bannedAt: new Date().toISOString() });
      await writeBannedIps(list);
    }
    res.json({ success: true, bannedIps: list });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/banned-ips/remove', requireAdmin, async (req, res) => {
  try {
    const ip = String((req.body && req.body.ip) || '').trim();
    const list = (await readBannedIps(true)).filter(x => x.ip !== ip);
    await writeBannedIps(list);
    res.json({ success: true, bannedIps: list });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---- Feature #19: Restore Database from JSON Backup ----
app.post('/api/admin/restore-backup', requireAdmin, async (req, res) => {
  try {
    const b = (req.body && req.body.backup) || req.body;
    const mode = (req.body && req.body.mode) === 'merge' ? 'merge' : 'overwrite';
    if (!b || typeof b !== 'object') return res.status(400).json({ error: 'Invalid backup JSON payload' });
    const mergeById = (existing, incoming) => {
      const seen = new Set((existing || []).map(x => x && x.id).filter(Boolean));
      const added = (incoming || []).filter(x => x && (!x.id || !seen.has(x.id)));
      return [...(existing || []), ...added];
    };
    let restoredSections = 0;
    const applyArr = async (arr, reader, writer) => {
      if (!Array.isArray(arr)) return;
      if (mode === 'merge') {
        const cur = await reader().catch(() => []);
        await writer(mergeById(cur, arr));
      } else {
        await writer(arr);
      }
      restoredSections++;
    };
    await applyArr(b.users, readUsers, writeUsers);
    await applyArr(b.films, readFilms, writeFilms);
    await applyArr(b.stories, readStories, writeStories);
    await applyArr(b.highlights, readHighlights, writeHighlights);
    await applyArr(b.reports, readReports, writeReports);
    await applyArr(b.helpdesk, readHelpdesk, writeHelpdesk);
    await applyArr(b.bluetickRequests, readBlueRequests, writeBlueRequests);
    await applyArr(b.announcements, readAnnouncements, writeAnnouncements);
    await applyArr(b.songs, readSongs, writeSongs);
    if (restoredSections === 0) return res.status(400).json({ error: 'No valid data arrays found in backup file' });
    res.json({ success: true, mode, restoredSections });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/admin/backup.json', requireAdmin, async (req, res) => {
  try {
    const [users, films, stories, highlights, reports, tickets, blueReqs, announcements, banned, songs] = await Promise.all([
      readUsers(), readFilms(), readStories(), readHighlights(), readReports(), readHelpdesk(), readBlueRequests(),
      readAnnouncements(), getBannedWords(), storeTryReadJSON('songs.json')
    ]);
    const payload = {
      exportedAt: new Date().toISOString(),
      platform: 'YouSeries (TAMASHA)',
      founder: 'Sohail Parvez',
      users, films, stories, highlights, reports, helpdesk: tickets, bluetickRequests: blueReqs,
      announcements, bannedWords: banned, songs: songs || []
    };
    res.setHeader('Content-Type', 'application/json; charset=utf-8');
    res.setHeader('Content-Disposition', `attachment; filename="youseries-backup-${new Date().toISOString().slice(0, 10)}.json"`);
    res.send(JSON.stringify(payload, null, 2));
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---------- 5. one user's full picture for the dashboard ----------
app.get('/api/admin/users/:id/detail', requireAdmin, async (req, res) => {
  try {
    const id = req.params.id;
    const [users, films, reqs, tickets, reports] = await Promise.all([readUsers(), readFilms(), readBlueRequests(), readHelpdesk(), readReports()]);
    const u = users.find(x => x.id === id);
    if (!u) return res.status(404).json({ error: 'User not found' });
    const mine = films.filter(f => f.ownerId === id);
    res.json({
      user: { id: u.id, username: u.username, email: u.email, createdAt: u.createdAt, lastActiveAt: u.lastActiveAt, suspended: !!u.suspended, verified: !!u.verified, blueFree: !!u.blueFree, blueUntil: u.blueUntil || null, google: !u.passwordHash, notifPrefs: u.notifPrefs || {} },
      followers: users.filter(x => (x.following || []).includes(id)).length,
      following: (u.following || []).length,
      posts: mine.map(f => ({ id: f.id, title: f.title, type: f.type, views: f.views || 0, likes: (f.likes || 0), comments: (f.comments || []).length, uploadedAt: f.uploadedAt, pending: !!f.pendingReview, scheduledFor: f.publishAt || null })),
      totalViews: mine.reduce((a, f) => a + (f.views || 0), 0),
      commentsWritten: films.reduce((a, f) => a + (f.comments || []).filter(c => c.userId === id).length, 0),
      reportsAgainst: reports.filter(r => r.targetOwnerId === id).map(r => ({ type: r.type, reason: r.reason, status: r.status, createdAt: r.createdAt })),
      bluetickRequests: reqs.filter(r => r.userId === id).map(r => ({ status: r.status, amount: r.amount, createdAt: r.createdAt })),
      helpTickets: tickets.filter(t => t.userId === id).map(t => ({ problem: t.problem, status: t.status, createdAt: t.createdAt }))
    });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/admin/banned-words', requireAdmin, async (req, res) => {
  try { bannedCache.at = 0; res.json({ words: await getBannedWords() }); }
  catch (err) { res.status(500).json({ error: err.message }); }
});
app.post('/api/admin/banned-words', requireAdmin, async (req, res) => {
  try {
    const raw = Array.isArray(req.body && req.body.words) ? req.body.words : String((req.body && req.body.words) || '').split(/[\n,]/);
    const words = [...new Set(raw.map(w => String(w).trim().toLowerCase()).filter(w => w && w.length <= 40))].slice(0, 300);
    await storeWriteJSON('banned-words.json', words);
    bannedCache = { words, at: Date.now() };
    res.json({ words });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/users/:id/delete', requireAdmin, async (req, res) => {
  try {
    const id = req.params.id;
    const sendEmail = !!(req.body && req.body.sendEmail);
    const out = await permanentlyPurgeUserAccount(id, { sendFinalEmail: sendEmail });
    if (!out.deleted) return res.status(404).json({ error: 'User not found' });
    res.json({ success: true, emailSent: out.emailSent });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/users/:id/cancel-deletion', requireAdmin, async (req, res) => {
  try {
    const users = await readUsers();
    const u = users.find(x => x.id === req.params.id);
    if (!u) return res.status(404).json({ error: 'User not found' });
    delete u.deletionScheduledAt;
    delete u.deletionExecuteAt;
    delete u.deletionReason;
    delete u.deletionDetails;
    await writeUsers(users);
    pendingDeletionIds.delete(u.id);
    feedVer++;
    feedCache.clear();
    await sendDeletionCancelledEmail(u);
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/admin/users.csv', requireAdmin, async (req, res) => {
  try {
    const [users, films] = await Promise.all([readUsers(), readFilms()]);
    const posts = {}, comments = {}, followers = {};
    films.forEach(f => { posts[f.ownerId] = (posts[f.ownerId] || 0) + 1; (f.comments || []).forEach(c => { comments[c.userId] = (comments[c.userId] || 0) + 1; }); });
    users.forEach(u => (u.following || []).forEach(i => { followers[i] = (followers[i] || 0) + 1; }));
    const q = v => '"' + String(v == null ? '' : v).replace(/"/g, '""') + '"';
    const lines = ['username,email,joined,last_active,suspended,verified,posts,comments,followers'];
    users.forEach(u => lines.push([u.username, u.email, u.createdAt || '', u.lastActiveAt || '', !!u.suspended, !!u.verified, posts[u.id] || 0, comments[u.id] || 0, followers[u.id] || 0].map(q).join(',')));
    res.setHeader('Content-Type', 'text/csv; charset=utf-8');
    res.setHeader('Content-Disposition', 'attachment; filename="youseries-users.csv"');
    res.send('\ufeff' + lines.join('\n'));
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---------------- Blue tick (verified badge), paid by UPI, approved by the owner ----------------
const BT_KEY_QR = 'bluetick/qr.png';
async function readBlueSettings() {
  const d = await storeTryReadJSON('bluetick-settings.json');
  return {
    price: 49,
    plusPrice: 99,
    plusDays: 30,
    upi: '',
    qrUrl: null,
    minFollowers: 10,
    minViews: 150,
    freeEnabled: true,
    ...(d || {})
  };
}
async function writeBlueSettings(x) { await storeWriteJSON('bluetick-settings.json', x); }
async function readBlueRequests() { return (await storeTryReadJSON('bluetick.json')) || []; }
async function writeBlueRequests(x) { await storeWriteJSON('bluetick.json', x.slice(-2000)); }

// Criteria met -> permanent free blue tick (no payment, never removed later)
function grantFreeBlueTicks(users, films, settings) {
  if (!settings.freeEnabled) return false;
  let changed = false;
  users.forEach(u => {
    if (u.blueFree) return;
    const st = blueStats(u, users, films, settings);
    if (st.eligible) { u.verified = true; u.blueFree = true; delete u.blueUntil; changed = true; }
  });
  return changed;
}
function blueStats(user, users, films, settings) {
  const minF = typeof settings.minFollowers === 'number' ? settings.minFollowers : 10;
  const minV = typeof settings.minViews === 'number' ? settings.minViews : 150;
  const followers = users.filter(u => (u.following || []).includes(user.id)).length;
  const views = films.filter(f => f.ownerId === user.id).reduce((a, f) => a + (f.views || 0), 0);
  const eligible = !!settings.freeEnabled && (followers >= minF && views >= minV);
  return { followers, views, minFollowers: minF, minViews: minV, freeEnabled: !!settings.freeEnabled, eligible };
}

app.get('/api/bluetick/status', async (req, res) => {
  try {
    const cu = getUserFromReq(req);
    if (!cu) return res.status(401).json({ error: 'Login required' });
    const [users, films, reqs, st] = await Promise.all([readUsers(), readFilms(), readBlueRequests(), readBlueSettings()]);
    const me = users.find(u => u.id === cu.id);
    if (!me) return res.status(404).json({ error: 'User not found' });
    if (grantFreeBlueTicks(users, films, st)) await writeUsers(users);
    const mine = reqs.filter(r => r.userId === me.id).slice(-1)[0] || null;
    const qrUrl = st.qrUrl ? await storeUrl(st.qrUrl).catch(() => null) : null;
    let daysRemaining = null;
    if (me.verified && me.blueUntil) {
      daysRemaining = Math.max(0, Math.ceil((new Date(me.blueUntil).getTime() - Date.now()) / (24 * 60 * 60 * 1000)));
    }
    res.json({
      ...blueStats(me, users, films, st),
      verified: !!me.verified, verifiedUntil: me.blueUntil || null, daysRemaining, free: !!me.blueFree,
      price: st.price, upi: st.upi || '', qrUrl,
      pending: !!reqs.find(r => r.userId === me.id && r.status === 'pending'),
      latest: mine ? { status: mine.status, createdAt: mine.createdAt, reason: mine.reason || null } : null
    });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/bluetick/request', upload.single('screenshot'), async (req, res) => {
  try {
    const cu = getUserFromReq(req);
    if (!cu) return res.status(401).json({ error: 'Login required' });
    const utr = String((req.body && req.body.utr) || '').replace(/\s/g, '');
    if (!/^\d{12}$/.test(utr)) return res.status(400).json({ error: 'UPI transaction ID (UTR) must be 12 digits' });
    const [users, films, reqs, st] = await Promise.all([readUsers(), readFilms(), readBlueRequests(), readBlueSettings()]);
    const me = users.find(u => u.id === cu.id);
    if (!me) return res.status(404).json({ error: 'User not found' });
    const reqPlan = (req.body && req.body.plan === 'creator_pro') ? 'creator_pro' : 'standard';
    if (me.blueFree && reqPlan !== 'creator_pro') return res.status(409).json({ error: 'Your blue tick is permanent, no payment needed' });
    if (reqs.some(r => r.utr === utr)) return res.status(409).json({ error: 'This UTR has already been used' });
    if (reqs.some(r => r.userId === me.id && r.status === 'pending')) return res.status(409).json({ error: 'You already have a pending request' });

    const id = Date.now().toString(36) + Math.random().toString(36).slice(2, 6);
    let screenshotKey = null;
    if (req.file) {
      const ext = (path.extname(req.file.originalname) || '.jpg').replace(/[^A-Za-z0-9.]/g, '').slice(0, 6);
      screenshotKey = `bluetick/${id}${ext}`;
      await storePutBuffer(readFileAsBuffer(req.file.path), screenshotKey, req.file.mimetype || 'image/jpeg');
    }

    reqs.push({
      id,
      userId: me.id,
      username: me.username,
      plan: reqPlan,
      amount: reqPlan === 'creator_pro' ? Number(st.plusPrice || 99) : Number(st.price || 49),
      tenureDays: reqPlan === 'creator_pro' ? Number(st.plusDays || 30) : 30,
      utr,
      amount: st.price,
      screenshotKey,
      status: 'pending',
      createdAt: new Date().toISOString()
    });
    await writeBlueRequests(reqs);
    alertAdminText(`💳 New Blue Tick request from @${me.username} (UTR: ${utr}, ₹${st.price})`).catch(() => {});
    res.status(201).json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/admin/bluetick', requireAdmin, async (req, res) => {
  try {
    const [reqs, st, users] = await Promise.all([readBlueRequests(), readBlueSettings(), readUsers()]);
    const now = Date.now();
    let usersDirty = false;
    for (const u of users) {
      if (u.verified && !u.blueFree && u.blueUntil && now >= Number(u.blueUntil)) {
        u.verified = false;
        delete u.blueUntil;
        usersDirty = true;
      }
    }
    if (usersDirty) await writeUsers(users);

    const userMap = new Map(users.map(u => [u.id, u]));
    const totalRevenue = reqs.filter(r => r.status === 'approved').reduce((a, r) => a + (Number(r.amount) || 0), 0);
    const pendingCount = reqs.filter(r => r.status === 'pending').length;
    const approvedCount = reqs.filter(r => r.status === 'approved').length;
    const activeVerifiedUsers = users
      .filter(u => u.verified)
      .map(u => {
        const isPerm = !!(u.blueFree || !u.blueUntil);
        const untilTs = (!isPerm && u.blueUntil) ? Number(u.blueUntil) : null;
        const daysLeft = untilTs ? Math.max(0, Math.ceil((untilTs - now) / 86400000)) : null;
        return {
          id: u.id,
          username: u.username,
          email: u.email || '',
          permanent: isPerm,
          blueUntil: untilTs,
          daysRemaining: daysLeft
        };
      });
    const activeVerifiedCount = activeVerifiedUsers.length;

    const enrichedReqs = reqs.map(r => {
      const u = userMap.get(r.userId);
      const userVerified = !!(u && u.verified);
      const userBlueFree = !!(u && (u.blueFree || (u.verified && !u.blueUntil)));
      const userBlueUntil = (u && !userBlueFree && u.blueUntil) ? Number(u.blueUntil) : null;
      const daysRemaining = (userVerified && !userBlueFree && userBlueUntil)
        ? Math.max(0, Math.ceil((userBlueUntil - now) / 86400000))
        : null;
      let liveStatus = r.status;
      if (r.status === 'approved') {
        if (userVerified) {
          liveStatus = userBlueFree ? 'permanent' : 'active';
        } else {
          const planDays = (r.duration && r.duration !== 'permanent') ? (parseInt(r.duration, 10) || 30) : (r.duration === 'permanent' ? 0 : 30);
          const decidedTs = r.decidedAt ? new Date(r.decidedAt).getTime() : (r.createdAt ? new Date(r.createdAt).getTime() : 0);
          if (planDays > 0 && decidedTs && (decidedTs + planDays * 86400000 <= now)) {
            liveStatus = 'expired';
          } else {
            liveStatus = 'revoked';
          }
        }
      }
      return {
        ...r,
        screenshotUrl: r.screenshotKey ? r2PublicUrl(r.screenshotKey) : null,
        userVerified,
        userBlueFree,
        userBlueUntil,
        daysRemaining,
        liveStatus
      };
    });
    res.json({
      requests: enrichedReqs.slice().reverse(),
      activeVerifiedUsers,
      settings: st,
      analytics: { totalRevenue, pendingCount, approvedCount, activeVerifiedCount }
    });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/bluetick/:id/decide', requireAdmin, async (req, res) => {
  try {
    const approve = !!(req.body && req.body.approve);
    const reason = String((req.body && req.body.reason) || '').slice(0, 200);
    const duration = String((req.body && req.body.duration) || '30'); // 30, 90, 365, permanent
    const reqs = await readBlueRequests();
    const r = reqs.find(x => x.id === req.params.id);
    if (!r || r.status !== 'pending') return res.status(404).json({ error: 'Pending request not found' });
    const users = await readUsers();
    const u = users.find(x => x.id === r.userId);
    r.status = approve ? 'approved' : 'rejected';
    r.decidedAt = new Date().toISOString();
    r.duration = duration;
    if (!approve) r.reason = reason || null;
    const isPlusReq = !!(r && r.plan === 'creator_pro');
    const stForDecide = await readBlueSettings();
    const effectivePlusDays = Math.max(1, parseInt(r.tenureDays || stForDecide.plusDays || 30, 10));
    if (approve && u) {
      if (isPlusReq) {
        // Keep YouSeries+ strictly separate from Blue Tick (do NOT grant verified badge!)
        u.creatorPro = true;
        u.vipRing = 'gold';
        if (duration === 'permanent') {
          delete u.creatorProUntil;
        } else {
          const days = parseInt(duration, 10) || effectivePlusDays;
          u.creatorProUntil = Date.now() + days * 24 * 60 * 60 * 1000;
          delete u.creatorProExpiredEmailedFor;
        }
      } else {
        u.verified = true;
        if (duration === 'permanent') {
          u.blueFree = true;
          delete u.blueUntil;
        } else {
          const days = parseInt(duration, 10) || 30;
          u.blueUntil = Date.now() + days * 24 * 60 * 60 * 1000;
        }
      }
      await writeUsers(users);
    }
    await writeBlueRequests(reqs);
    if (u) {
      const durText = duration === 'permanent' ? 'Permanent' : `${isPlusReq ? (parseInt(duration, 10) || effectivePlusDays) : duration} days`;
      notify(u.id, {
        type: 'bluetick', fromUserId: 'system', fromUsername: isPlusReq ? 'YouSeries+' : 'Blue tick',
        message: approve
          ? (isPlusReq ? `⭐ YouSeries+ activated! Active for ${durText}` : `✔ Blue tick granted! Active for ${durText}`)
          : ((isPlusReq ? '❌ YouSeries+ request rejected' : '❌ Blue tick request rejected') + (reason ? ': ' + reason : ''))
      }).catch(() => {});
    }
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/bluetick/:userId/revoke', requireAdmin, async (req, res) => {
  try {
    const users = await readUsers();
    const u = users.find(x => x.id === req.params.userId);
    if (!u) return res.status(404).json({ error: 'User not found' });
    u.verified = false;
    delete u.blueFree;
    delete u.blueUntil;
    await writeUsers(users);
    notify(u.id, { type: 'bluetick', fromUserId: 'system', fromUsername: 'Blue tick', message: 'Your Blue tick verified badge has been revoked by admin.' }).catch(() => {});
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/bluetick/settings', requireAdmin, async (req, res) => {
  try {
    const price = Math.round(Number(req.body && req.body.price));
    if (!(price >= 1 && price <= 9999)) return res.status(400).json({ error: 'Price must be between ₹1 and ₹9999' });
    const st = await readBlueSettings();
    st.price = price;
    st.upi = String((req.body && req.body.upi) || '').trim().slice(0, 80);
    if (req.body.minFollowers !== undefined) st.minFollowers = Math.max(0, parseInt(req.body.minFollowers, 10) || 0);
    if (req.body.minViews !== undefined) st.minViews = Math.max(0, parseInt(req.body.minViews, 10) || 0);
    if (req.body.freeEnabled !== undefined) st.freeEnabled = !!req.body.freeEnabled;
    if (req.body.plusPrice !== undefined) {
      const pp = Math.round(Number(req.body.plusPrice));
      if (pp >= 1 && pp <= 99999) st.plusPrice = pp;
    }
    if (req.body.plusDays !== undefined) {
      const pd = Math.round(Number(req.body.plusDays));
      if (pd >= 1 && pd <= 3650) st.plusDays = pd;
    }
    await writeBlueSettings(st);
    res.json(st);
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/bluetick/qr', requireAdmin, upload.single('qr'), async (req, res) => {
  try {
    if (!req.file) return res.status(400).json({ error: 'Choose a QR image' });
    const buf = readFileAsBuffer(req.file.path);
    const key = 'bluetick/qr-' + Date.now().toString(36) + '.png';
    await storePutBuffer(buf, key, req.file.mimetype || 'image/png');
    const st = await readBlueSettings();
    const old = st.qrUrl;
    st.qrUrl = key;
    await writeBlueSettings(st);
    if (old && old !== key) storeDelete(old).catch(() => {});
    res.json({ success: true, qrUrl: key });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/bluetick/qr/delete', requireAdmin, async (req, res) => {
  try {
    const st = await readBlueSettings();
    const old = st.qrUrl;
    st.qrUrl = null;
    await writeBlueSettings(st);
    if (old) storeDelete(old).catch(() => {});
    res.json({ success: true });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// a verified badge from a paid plan lasts until blueUntil; after that it is removed
setInterval(async () => {
  try {
    const [users, films, st] = await Promise.all([readUsers(), readFilms(), readBlueSettings()]);
    let changed = grantFreeBlueTicks(users, films, st);
    users.forEach(u => { if (!u.blueFree && u.verified && u.blueUntil && Date.now() > u.blueUntil) { u.verified = false; delete u.blueUntil; changed = true; } });
    if (changed) await writeUsers(users);
  } catch (e) {}
}, 60 * 60 * 1000);

// ---------------- Songs library (admin uploads; users pick a song for stories, notes and uploads) ----------------
async function readSongs() { return (await storeTryReadJSON('songs.json')) || []; }
async function writeSongs(list) { await storeWriteJSON('songs.json', list); }
async function computeSongUsageMap() {
  const counts = {};
  try {
    const [films, stories, users] = await Promise.all([
      readFilms().catch(() => []),
      readStories().catch(() => []),
      readUsers().catch(() => [])
    ]);
    const bump = s => {
      if (!s) return;
      const key = s.id || s.url || s.title;
      if (key) counts[key] = (counts[key] || 0) + 1;
    };
    films.forEach(f => bump(f && f.song));
    stories.filter(isStoryActive).forEach(s => bump(s && s.song));
    users.forEach(u => { const n = activeNote(u); if (n && n.song) bump(n.song); });
  } catch (e) {}
  return counts;
}
// ---- Instagram-Style Online Viral Song Search (JioSaavn + Apple iTunes India, Zero API Key) ----
let onlineSongsCache = new Map();
app.get('/api/songs/online-search', async (req, res) => {
  try {
    const rawQ = String(req.query.q || '').trim();
    const mood = String(req.query.mood || '').trim();
    let searchTerm = rawQ;
    if (!searchTerm) {
      const moodQueries = {
        trending: 'Bollywood Trending Viral Hits 2025 Arijit Singh',
        Romantic: 'Bollywood Romantic Love Songs Arijit Singh Atif Aslam',
        Party: 'Punjabi Party Hits Karan Aujla Diljit Dosanjh Badshah',
        Sad: 'Bollywood Heartbreak Sad Songs Arijit Singh B Praak',
        Gym: 'Indian Workout Gym Motivation Phonk Sidhu Moose Wala',
        'Lo-Fi': 'Bollywood Lofi Slowed Reverb Hindi Chill'
      };
      searchTerm = moodQueries[mood] || 'Bollywood Top Viral Songs Arijit Singh';
    }
    const cacheKey = searchTerm.toLowerCase();
    const cached = onlineSongsCache.get(cacheKey);
    if (cached && Date.now() - cached.at < 15 * 60 * 1000) {
      return res.json({ results: cached.results });
    }

    const usageMap = await computeSongUsageMap();
    const results = [];
    const seenKeys = new Set();

    // 1. Primary: Apple iTunes India Music API (Fast global CDN 30s AAC preview + artwork)
    try {
      const itunesUrl = `https://itunes.apple.com/search?term=${encodeURIComponent(searchTerm)}&country=IN&media=music&entity=song&limit=28`;
      const r = await fetch(itunesUrl, { headers: { 'Accept': 'application/json' } });
      if (r.ok) {
        const d = await r.json();
        for (const item of (d.results || [])) {
          if (!item.previewUrl || !item.trackName) continue;
          const id = 'itunes_' + item.trackId;
          const dedup = (item.trackName + '|' + (item.artistName || '')).toLowerCase();
          if (seenKeys.has(dedup)) continue;
          seenKeys.add(dedup);
          const cover = (item.artworkUrl100 || item.artworkUrl60 || '').replace('100x100bb', '200x200bb');
          const useCount = (usageMap[id] || 0) + (usageMap[item.previewUrl] || 0);
          results.push({
            id,
            title: item.trackName,
            artist: item.artistName || 'Artist',
            album: item.collectionName || '',
            category: item.primaryGenreName || 'Viral',
            mood: mood || item.primaryGenreName || 'Trending',
            trending: true,
            isOnline: true,
            cover,
            url: item.previewUrl,
            useCount
          });
        }
      }
    } catch (e) {}

    // 2. Secondary fallback: JioSaavn public API if iTunes returned few results
    if (results.length < 6) {
      try {
        const saavnUrl = `https://saavn.dev/api/search/songs?query=${encodeURIComponent(searchTerm)}&limit=15`;
        const sr = await fetch(saavnUrl, { headers: { 'Accept': 'application/json' } });
        if (sr.ok) {
          const sd = await sr.json();
          const items = (sd && sd.data && sd.data.results) || [];
          for (const it of items) {
            const dlArr = Array.isArray(it.downloadUrl) ? it.downloadUrl : [];
            const bestDl = dlArr.find(x => x.quality === '160kbps') || dlArr[dlArr.length - 1];
            const streamUrl = bestDl && bestDl.url;
            if (!streamUrl || !it.name) continue;
            const id = 'saavn_' + it.id;
            const artistStr = (it.artists && it.artists.primary && it.artists.primary.map(a => a.name).join(', ')) || '';
            const dedup = (it.name + '|' + artistStr).toLowerCase();
            if (seenKeys.has(dedup)) continue;
            seenKeys.add(dedup);
            const imgArr = Array.isArray(it.image) ? it.image : [];
            const cover = (imgArr[imgArr.length - 1] && imgArr[imgArr.length - 1].url) || '';
            const useCount = (usageMap[id] || 0) + (usageMap[streamUrl] || 0);
            results.push({
              id,
              title: String(it.name).replace(/&quot;/g, '"').replace(/&amp;/g, '&'),
              artist: artistStr || 'Artist',
              category: 'Trending',
              mood: mood || 'Trending',
              trending: true,
              isOnline: true,
              cover,
              url: streamUrl,
              useCount
            });
          }
        }
      } catch (e) {}
    }

    onlineSongsCache.set(cacheKey, { at: Date.now(), results });
    if (onlineSongsCache.size > 200) onlineSongsCache.delete(onlineSongsCache.keys().next().value);
    res.json({ results });
  } catch (err) {
    res.json({ results: [] });
  }
});

app.get('/api/songs', async (req, res) => {
  if (!getUserFromReq(req) && !isAdminBasicAuth(req)) return res.status(401).json({ error: 'Login required' });
  const [list, usageMap] = await Promise.all([readSongs(), computeSongUsageMap()]);
  const out = list.map(x => {
    const r2Url = r2PublicUrl(x.key);
    const streamUrl = `/media/song/${x.id}`;
    const url = (process.env.R2_PUBLIC_URL && !r2Url.startsWith('/songs/')) ? r2Url : streamUrl;
    const useCount = (usageMap[x.id] || 0) + (usageMap[url] || 0) + (usageMap[r2Url] || 0);
    return {
      id: x.id,
      title: x.title,
      artist: x.artist || '',
      category: x.category || 'General',
      mood: x.mood || x.category || 'General',
      trending: !!x.trending,
      useCount,
      createdAt: x.createdAt || null,
      url
    };
  });
  out.sort((a, b) => (b.trending - a.trending) || (b.useCount - a.useCount) || String(b.createdAt || '').localeCompare(String(a.createdAt || '')));
  res.json(out);
});
app.post('/api/admin/songs', requireAdmin, upload.single('song'), async (req, res) => {
  try {
    if (!req.file) return res.status(400).json({ error: 'Choose a song file' });
    const title = String((req.body && req.body.title) || '').trim().slice(0, 80);
    if (!title) return res.status(400).json({ error: 'Enter the song title' });
    storeNeedsDrive();
    const id = Date.now().toString(36) + Math.random().toString(36).slice(2, 6);
    const ext = (path.extname(req.file.originalname) || '.mp3').replace(/[^A-Za-z0-9.]/g, '').slice(0, 6);
    const key = `songs/${id}${ext}`;
    await storePutBuffer(readFileAsBuffer(req.file.path), key, req.file.mimetype || 'audio/mpeg');
    const list = await readSongs();
    list.push({
      id,
      key,
      title,
      artist: String((req.body && req.body.artist) || '').trim().slice(0, 80),
      category: String((req.body && (req.body.category || req.body.mood)) || 'General').trim().slice(0, 40),
      mood: String((req.body && (req.body.mood || req.body.category)) || 'General').trim().slice(0, 40),
      trending: toBool(req.body && req.body.trending),
      createdAt: new Date().toISOString()
    });
    await writeSongs(list);
    res.json({ success: true, id });
  } catch (err) { res.status(500).json({ error: err.message }); }
});
app.put('/api/admin/songs/:id', requireAdmin, async (req, res) => {
  try {
    const list = await readSongs();
    const x = list.find(y => y.id === req.params.id);
    if (!x) return res.status(404).json({ error: 'Song not found' });
    if (req.body.title !== undefined) {
      const t = String(req.body.title || '').trim().slice(0, 80);
      if (!t) return res.status(400).json({ error: 'Title cannot be empty' });
      x.title = t;
    }
    if (req.body.artist !== undefined) x.artist = String(req.body.artist || '').trim().slice(0, 80);
    if (req.body.category !== undefined) x.category = String(req.body.category || 'General').trim().slice(0, 40);
    await writeSongs(list);
    res.json({ success: true, song: x });
  } catch (err) { res.status(500).json({ error: err.message }); }
});
app.post('/api/admin/songs/:id/trend', requireAdmin, async (req, res) => {
  const list = await readSongs();
  const x = list.find(y => y.id === req.params.id);
  if (!x) return res.status(404).json({ error: 'Song not found' });
  x.trending = !!(req.body && req.body.on);
  await writeSongs(list);
  res.json({ success: true });
});
app.post('/api/admin/songs/:id/edit', requireAdmin, async (req, res) => {
  try {
    const list = await readSongs();
    const x = list.find(y => y.id === req.params.id);
    if (!x) return res.status(404).json({ error: 'Song not found' });
    if (req.body.title) x.title = String(req.body.title).trim().slice(0, 80);
    if (req.body.artist !== undefined) x.artist = String(req.body.artist).trim().slice(0, 80);
    if (req.body.category !== undefined) x.category = String(req.body.category).trim().slice(0, 40);
    await writeSongs(list);
    res.json({ success: true, title: x.title, artist: x.artist, category: x.category });
  } catch (err) { res.status(500).json({ error: err.message }); }
});
app.post('/api/admin/songs/:id/delete', requireAdmin, async (req, res) => {
  const list = await readSongs();
  const x = list.find(y => y.id === req.params.id);
  if (!x) return res.status(404).json({ error: 'Song not found' });
  await storeDelete(x.key);
  await writeSongs(list.filter(y => y.id !== x.id));
  res.json({ success: true });
});

// ---- Feature #13: Creator of the Week ----
app.get('/api/creator-of-week', async (req, res) => {
  try {
    const extras = await getPlatformExtras();
    res.json({ creatorOfWeek: extras.creatorOfWeek || null });
  } catch (e) { res.json({ creatorOfWeek: null }); }
});

app.post('/api/admin/creator-of-week', requireAdmin, async (req, res) => {
  try {
    const userId = String((req.body && req.body.userId) || '').trim();
    if (!userId) {
      await savePlatformExtras({ creatorOfWeek: null });
      feedVer++; feedCache.clear();
      return res.json({ success: true, creatorOfWeek: null });
    }
    const users = await readUsers();
    const u = users.find(x => x.id === userId || x.username.toLowerCase() === userId.toLowerCase());
    if (!u) return res.status(404).json({ error: 'Creator not found' });
    const creatorOfWeek = {
      userId: u.id,
      username: u.username,
      verified: !!u.verified,
      setAt: new Date().toISOString()
    };
    await savePlatformExtras({ creatorOfWeek });
    feedVer++; feedCache.clear();
    await notify(u.id, {
      type: 'admin_notice',
      fromUserId: 'system',
      fromUsername: 'YouSeries',
      message: `👑 Congratulations @${u.username}! You have been crowned Creator of the Week on YouSeries!`
    }).catch(() => {});
    res.json({ success: true, creatorOfWeek });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---- Feature: Brevo Re-Engagement Email Campaigns ----
async function readEmailCampaigns() { return (await storeTryReadJSON('email-campaigns.json')) || []; }
async function writeEmailCampaigns(list) { await storeWriteJSON('email-campaigns.json', (list || []).slice(0, 40)); }

function filterCampaignUsers(users, segment) {
  const now = Date.now();
  const valid = (users || []).filter(u => u && u.email && /^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(u.email) && !u.suspended && !u.deletionExecuteAt);
  if (segment === 'inactive15') {
    return valid.filter(u => (now - new Date(u.lastActiveAt || u.createdAt || 0).getTime()) >= 15 * 86400000);
  }
  if (segment === 'inactive30') {
    return valid.filter(u => (now - new Date(u.lastActiveAt || u.createdAt || 0).getTime()) >= 30 * 86400000);
  }
  if (segment === 'creators') {
    return valid; // filtered with films below when needed
  }
  return valid;
}

app.get('/api/admin/email-campaign/stats', requireAdmin, async (req, res) => {
  try {
    const [users, films, history] = await Promise.all([readUsers(), readFilms(), readEmailCampaigns()]);
    const creatorIds = new Set(films.map(f => f.ownerId).filter(Boolean));
    const allValid = filterCampaignUsers(users, 'all');
    const inactive15 = filterCampaignUsers(users, 'inactive15');
    const inactive30 = filterCampaignUsers(users, 'inactive30');
    const creators = allValid.filter(u => creatorIds.has(u.id));
    res.json({
      counts: {
        all: allValid.length,
        inactive15: inactive15.length,
        inactive30: inactive30.length,
        creators: creators.length
      },
      history: history.slice(0, 15)
    });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/email-campaign/send', requireAdmin, async (req, res) => {
  try {
    const segment = String((req.body && req.body.segment) || 'inactive15');
    const subjectTpl = String((req.body && req.body.subject) || '').trim().slice(0, 140);
    const headlineTpl = String((req.body && req.body.headline) || '').trim().slice(0, 140);
    const messageTpl = String((req.body && req.body.message) || '').trim().slice(0, 2000);
    const ctaText = String((req.body && req.body.ctaText) || 'Open YouSeries').trim().slice(0, 50);
    const ctaUrlRaw = String((req.body && req.body.ctaUrl) || 'https://www.tamasha.qd.je/').trim();
    const ctaUrl = /^https?:\/\//i.test(ctaUrlRaw) ? ctaUrlRaw : 'https://www.tamasha.qd.je/';
    const testOnly = !!(req.body && req.body.testOnly);

    if (!subjectTpl || !messageTpl) {
      return res.status(400).json({ error: 'Subject and message are required.' });
    }

    const [users, films] = await Promise.all([readUsers(), readFilms()]);
    let targets = [];
    if (testOnly) {
      targets = [{ username: 'Sohail_parvez', email: 'sohailp541@gmail.com' }];
    } else {
      const creatorIds = new Set(films.map(f => f.ownerId).filter(Boolean));
      const base = filterCampaignUsers(users, segment);
      targets = segment === 'creators' ? base.filter(u => creatorIds.has(u.id)) : base;
    }

    if (!targets.length) {
      return res.status(400).json({ error: 'No matching users found for this segment.' });
    }

    let sentCount = 0;
    let failedCount = 0;
    for (const u of targets) {
      const uname = u.username || 'Creator';
      const subj = subjectTpl.replace(/\{username\}/gi, uname);
      const head = (headlineTpl || subj).replace(/\{username\}/gi, uname);
      const msg = messageTpl.replace(/\{username\}/gi, uname);
      const html = `
        <div style="font-family:system-ui,-apple-system,sans-serif;max-width:520px;margin:0 auto;padding:24px;background:#0B0A1F;color:#EDEBFF;border-radius:16px;">
          <div style="font-size:13px;font-weight:800;color:#7C5CFF;letter-spacing:0.5px;margin-bottom:10px;">YOUSERIES (TAMASHA)</div>
          <h2 style="margin:0 0 12px;color:#FFFFFF;font-size:21px;line-height:1.3;">${escEmailHtml(head)}</h2>
          <div style="color:#C8C2E6;font-size:14.5px;line-height:1.65;white-space:pre-wrap;margin-bottom:22px;">${escEmailHtml(msg)}</div>
          <a href="${escEmailHtml(ctaUrl)}" style="display:inline-block;padding:12px 24px;border-radius:999px;background:linear-gradient(135deg,#7C5CFF,#5B3FE0);color:#FFFFFF;font-weight:700;font-size:14px;text-decoration:none;">${escEmailHtml(ctaText)}</a>
          <p style="margin:24px 0 0;color:#7F79A6;font-size:11.5px;line-height:1.5;">You are receiving this email as a registered member of YouSeries (TAMASHA) at www.tamasha.qd.je.</p>
        </div>`;
      const text = `${head}\n\n${msg}\n\n${ctaText}: ${ctaUrl}`;
      const ok = await sendBrevoEmail(u.email, subj, html, text).catch(() => false);
      if (ok) sentCount++; else failedCount++;
    }

    if (!testOnly) {
      const hist = await readEmailCampaigns();
      hist.unshift({
        id: 'cmp_' + Date.now(),
        segment,
        subject: subjectTpl,
        sentCount,
        failedCount,
        sentAt: new Date().toISOString()
      });
      await writeEmailCampaigns(hist);
      if (typeof appendAuditLog === 'function') {
        await appendAuditLog(req, 'Email Campaign Sent', `${segment}: ${sentCount} sent, ${failedCount} failed`).catch(() => {});
      }
    }

    res.json({ success: true, testOnly, sentCount, failedCount, totalTargets: targets.length });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---- Feature #14: Shadowban / Reach Control Toggle ----
app.post('/api/admin/users/:id/shadowban', requireAdmin, async (req, res) => {
  try {
    const users = await readUsers();
    const u = users.find(x => x.id === req.params.id);
    if (!u) return res.status(404).json({ error: 'User not found' });
    if ((u.email || '').toLowerCase() === 'sohailp541@gmail.com') {
      return res.status(400).json({ error: 'Cannot shadowban Founder account' });
    }
    u.shadowbanned = req.body && req.body.shadowbanned !== undefined ? !!req.body.shadowbanned : !u.shadowbanned;
    await writeUsers(users);
    feedVer++; feedCache.clear();
    res.json({ success: true, shadowbanned: !!u.shadowbanned });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---- Feature #15: Bulk Auto-Welcome DM Setup ----
app.get('/api/admin/welcome-dm', requireAdmin, async (req, res) => {
  try {
    const extras = await getPlatformExtras();
    res.json(extras.welcomeDm || {
      enabled: false,
      senderUsername: 'Sohail_parvez',
      message: 'Welcome to YouSeries (TAMASHA) {username}! 🎉 Share your Reels, Photos & Stories with the community!'
    });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/welcome-dm', requireAdmin, async (req, res) => {
  try {
    const welcomeDm = {
      enabled: !!(req.body && req.body.enabled),
      senderUsername: String((req.body && req.body.senderUsername) || 'Sohail_parvez').replace(/^@/, '').trim().slice(0, 50) || 'Sohail_parvez',
      message: String((req.body && req.body.message) || '').trim().slice(0, 1500),
      updatedAt: new Date().toISOString()
    };
    await savePlatformExtras({ welcomeDm });
    res.json({ success: true, welcomeDm });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---- Feature #17: Bulk Song Category / Mood Tags ----
app.post('/api/admin/songs/:id/mood', requireAdmin, async (req, res) => {
  try {
    const mood = String((req.body && req.body.mood) || 'General').trim().slice(0, 40);
    const list = await readSongs();
    const x = list.find(y => y.id === req.params.id);
    if (!x) return res.status(404).json({ error: 'Song not found' });
    x.mood = mood;
    x.category = mood;
    await writeSongs(list);
    res.json({ success: true, mood: x.mood });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/songs/bulk-mood', requireAdmin, async (req, res) => {
  try {
    const mood = String((req.body && req.body.mood) || 'General').trim().slice(0, 40);
    const songIds = Array.isArray(req.body && req.body.songIds) ? new Set(req.body.songIds.map(String)) : null;
    const list = await readSongs();
    let updated = 0;
    list.forEach(x => {
      if (!songIds || songIds.has(String(x.id))) {
        x.mood = mood;
        x.category = mood;
        updated++;
      }
    });
    await writeSongs(list);
    res.json({ success: true, updated, mood });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---- Feature #19: Inactive / Bot Account Finder & Bulk Cleanup ----
app.post('/api/admin/users/clean-inactive', requireAdmin, async (req, res) => {
  try {
    const [users, films] = await Promise.all([readUsers(), readFilms()]);
    const postCount = {};
    films.forEach(f => {
      if (f.ownerId) postCount[f.ownerId] = (postCount[f.ownerId] || 0) + 1;
    });
    const days = Math.max(1, parseInt((req.body && req.body.days) || '30', 10) || 30);
    const cutoff = Date.now() - days * 24 * 60 * 60 * 1000;
    const explicitIds = Array.isArray(req.body && req.body.userIds) ? new Set(req.body.userIds.map(String)) : null;
    const removed = [];
    const remaining = users.filter(u => {
      const isFounder = (u.email || '').toLowerCase() === 'sohailp541@gmail.com';
      if (isFounder || u.isAdmin || u.verified) return true;
      if ((postCount[u.id] || 0) > 0) return true;
      if (explicitIds) {
        if (explicitIds.has(u.id)) {
          removed.push(u.username);
          return false;
        }
        return true;
      }
      const lastTs = new Date(u.lastActiveAt || u.createdAt || 0).getTime() || 0;
      if (lastTs < cutoff) {
        removed.push(u.username);
        return false;
      }
      return true;
    });
    if (removed.length > 0) {
      await writeUsers(remaining);
    }
    res.json({ success: true, deletedCount: removed.length, deletedUsernames: removed });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

// ---------------- Admin login form (dashboard) ----------------
const adminLoginTries = new Map();
// ---------------- Cloudflare R2 usage (dashboard card) ----------------
// Set in Render: R2_ACCOUNT_ID, R2_ACCESS_KEY_ID, R2_SECRET_ACCESS_KEY, R2_BUCKET_NAME (optional R2_LIMIT_GB, default 10).
const R2_LIMIT_BYTES = (parseFloat(process.env.R2_LIMIT_GB) || 10) * 1024 * 1024 * 1024;
const r2Configured = () => !!(process.env.R2_ACCESS_KEY_ID && process.env.R2_SECRET_ACCESS_KEY && process.env.R2_BUCKET_NAME && (process.env.R2_ACCOUNT_ID || process.env.R2_ENDPOINT));
let r2Client = null;
function getR2() {
  if (!r2Client) r2Client = new S3Client({
    region: 'auto',
    endpoint: process.env.R2_ENDPOINT || `https://${process.env.R2_ACCOUNT_ID}.r2.cloudflarestorage.com`,
    forcePathStyle: true,
    credentials: { accessKeyId: process.env.R2_ACCESS_KEY_ID, secretAccessKey: process.env.R2_SECRET_ACCESS_KEY }
  });
  return r2Client;
}
let r2UsageCache = { at: 0, data: null };
async function r2Usage() {
  if (!r2Configured()) return { configured: false };
  if (r2UsageCache.data && Date.now() - r2UsageCache.at < 10 * 60 * 1000) return r2UsageCache.data;
  try {
    let token, total = 0, objects = 0; const by = {};
    do {
      const out = await getR2().send(new ListObjectsV2Command({ Bucket: process.env.R2_BUCKET_NAME, ContinuationToken: token }));
      for (const o of (out.Contents || [])) {
        const size = o.Size || 0; total += size; objects++;
        const folder = o.Key.includes('/') ? o.Key.split('/')[0] : 'data (json)';
        by[folder] = (by[folder] || 0) + size;
      }
      token = out.IsTruncated ? out.NextContinuationToken : undefined;
    } while (token);
    r2UsageCache = { at: Date.now(), data: { configured: true, ok: true, usedBytes: total, limitBytes: R2_LIMIT_BYTES, objects, byFolder: by } };
  } catch (e) {
    r2UsageCache = { at: Date.now(), data: { configured: true, ok: false, error: e.message, limitBytes: R2_LIMIT_BYTES } };
  }
  return r2UsageCache.data;
}
app.get('/api/admin/r2-usage', requireAdmin, async (req, res) => {
  res.json(await r2Usage());
});

app.post('/api/admin/login', (req, res) => {
  const ip = req.ip || 'ip';
  const now = Date.now();
  const tries = (adminLoginTries.get(ip) || []).filter(t => now - t < 15 * 60 * 1000);
  if (tries.length >= 8) return res.status(429).json({ error: 'Too many failed attempts — try again after 15 minutes' });
  const { username, password } = req.body || {};
  if (!safeEq(username || '', ADMIN_USER) || !safeEq(password || '', ADMIN_PASS)) {
    tries.push(now); adminLoginTries.set(ip, tries);
    return res.status(401).json({ error: 'Wrong username or password' });
  }
  adminLoginTries.delete(ip);
  const token = jwt.sign({ role: 'admin' }, JWT_SECRET, { expiresIn: '12h' });
  res.cookie(ADMIN_COOKIE, token, { httpOnly: true, sameSite: 'lax', secure: !!req.secure, maxAge: 12 * 60 * 60 * 1000 });
  res.json({ success: true });
});
app.post('/api/admin/logout', (req, res) => {
  res.clearCookie(ADMIN_COOKIE, { httpOnly: true, sameSite: 'lax', secure: !!req.secure, path: '/' });
  res.clearCookie(ADMIN_COOKIE, { path: '/' });
  res.cookie(ADMIN_COOKIE, '', { httpOnly: true, sameSite: 'lax', secure: !!req.secure, maxAge: 0, path: '/' });
  res.json({ success: true });
});
app.get('/api/admin/me', (req, res) => {
  if (!isAdminBasicAuth(req)) return res.status(401).json({ error: 'Admin login required' });
  res.json({ admin: true });
});

// a plain-text alert for the owner (in-app notification on the owner's account + optional email)
async function alertAdminText(message) {
  try {
    const users = await readUsers();
    for (const o of users.filter(u => (u.email || '').toLowerCase() === ALERT_EMAIL_TO.toLowerCase())) {
      await notify(o.id, { type: 'report_alert', fromUserId: 'system', fromUsername: 'Dashboard', message });
    }
  } catch (e) { console.error('admin alert failed:', e.message); }
}


// ==================== ADS & BOOST POST ENGINE ====================
const DEFAULT_ADS_SETTINGS = {
  photoBoostPlans: [
    { days: 1, price: 10 },
    { days: 2, price: 23 },
    { days: 7, price: 54 }
  ],
  videoBoostPlans: [
    { days: 1, price: 25 },
    { days: 2, price: 58 },
    { days: 7, price: 111 }
  ],
  adDayPlans: [
    { days: 2, price: 58 },
    { days: 4, price: 110 },
    { days: 6, price: 155 },
    { days: 8, price: 195 },
    { days: 10, price: 240 },
    { days: 30, price: 599 }
  ],
  adViewPlans: [
    { views: 500, price: 58 },
    { views: 1000, price: 110 },
    { views: 10000, price: 240 }
  ]
};

async function readAdsSettings() {
  const saved = await storeTryReadJSON('ads-settings.json').catch(() => null);
  return {
    minPhotoDaily: Math.max(1, Number((saved && saved.minPhotoDaily) || 10)),
    minVideoDaily: Math.max(1, Number((saved && saved.minVideoDaily) || 25)),
    minAdDaily: Math.max(1, Number((saved && saved.minAdDaily) || 29)),
    maxDailyBudget: Math.max(100, Number((saved && saved.maxDailyBudget) || 5000)),
    maxDays: Math.max(7, Number((saved && saved.maxDays) || 30)),
    viewsPerRupeeMin: Math.max(1, Number((saved && saved.viewsPerRupeeMin) || 10)),
    viewsPerRupeeMax: Math.max(2, Number((saved && saved.viewsPerRupeeMax) || 18)),
    photoBoostPlans: (saved && Array.isArray(saved.photoBoostPlans) && saved.photoBoostPlans.length) ? saved.photoBoostPlans : DEFAULT_ADS_SETTINGS.photoBoostPlans,
    videoBoostPlans: (saved && Array.isArray(saved.videoBoostPlans) && saved.videoBoostPlans.length) ? saved.videoBoostPlans : DEFAULT_ADS_SETTINGS.videoBoostPlans,
    adDayPlans: (saved && Array.isArray(saved.adDayPlans) && saved.adDayPlans.length) ? saved.adDayPlans : DEFAULT_ADS_SETTINGS.adDayPlans,
    adViewPlans: (saved && Array.isArray(saved.adViewPlans) && saved.adViewPlans.length) ? saved.adViewPlans : DEFAULT_ADS_SETTINGS.adViewPlans
  };
}
async function writeAdsSettings(st) { await storeWriteJSON('ads-settings.json', st); }
async function readAdsList() { return (await storeTryReadJSON('ads.json').catch(() => null)) || []; }
async function writeAdsList(list) { await storeWriteJSON('ads.json', Array.isArray(list) ? list : []); }

app.get('/api/ads/settings', async (req, res) => {
  try {
    const [settings, bt] = await Promise.all([readAdsSettings(), readBlueSettings()]);
    res.json({
      settings,
      upi: bt.upi || '',
      qrUrl: bt.qrUrl || null
    });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

async function sendAdCompletionReportEmail(ad, owner) {
  if (!ad || ad.reportEmailed || !owner || !owner.email || typeof sendBrevoEmail !== 'function') return;
  ad.reportEmailed = true;
  const imps = Number(ad.impressions || 0);
  const clicks = Number(ad.clicks || 0);
  const ctr = imps ? ((clicks / imps) * 100).toFixed(1) : '0.0';
  const cpc = clicks ? (Number(ad.amount || 0) / clicks).toFixed(2) : '—';
  const subj = `📊 Ad Campaign Summary: "${ad.title || 'Your Ad'}" — YouSeries`;
  const html = `<p>Hi @${escEmailHtml(owner.username || 'Creator')},</p><p>Your YouSeries ad campaign <b>${escEmailHtml(ad.title || 'Sponsored Post')}</b> has completed!</p><ul><li><b>Total Views:</b> ${imps}</li><li><b>Total Clicks:</b> ${clicks}</li><li><b>CTR:</b> ${ctr}%</li><li><b>Cost Per Click (CPC):</b> ₹${cpc}</li></ul><p>Open <b>Ads &amp; Boost Studio → My Ads</b> to tap <b>Boost Again</b> anytime!</p>`;
  const txt = `Hi @${owner.username || 'Creator'}, your ad "${ad.title || 'Sponsored Post'}" completed! Views: ${imps}, Clicks: ${clicks}, CTR: ${ctr}%, CPC: ₹${cpc}.`;
  sendBrevoEmail(owner.email, subj, html, txt).catch(() => {});
}

app.get('/api/ads/active', async (req, res) => {
  try {
    const [ads, films, allUsers] = await Promise.all([readAdsList(), readFilms().catch(() => []), readUsers().catch(() => [])]);
    const now = Date.now();
    let dirty = false;
    const filmMap = new Map(films.map(f => [f.id, f]));
    const userMap = new Map(allUsers.map(u => [u.id, u]));
    const directUrl = makeDirectUrlCache();
    const active = [];
    for (const ad of ads) {
      if (ad.status !== 'active') continue;
      if ((ad.expiresAt && now >= Number(ad.expiresAt)) || (ad.targetViews > 0 && (ad.impressions || 0) >= Number(ad.targetViews))) {
        ad.status = 'completed';
        ad.completedAt = new Date().toISOString();
        sendAdCompletionReportEmail(ad, userMap.get(ad.userId));
        dirty = true;
        continue;
      }
      let mediaUrl = ad.mediaKey ? await directUrl(ad.mediaKey, ad.storageProvider || 'r2') : null;
      let mediaType = ad.mediaType || 'image';
      let title = ad.title || '';
      let description = ad.description || '';
      if ((ad.kind === 'boost_photo' || ad.kind === 'boost_video') && ad.filmId) {
        const f = filmMap.get(ad.filmId);
        if (f) {
          title = title || f.title || '';
          description = description || f.description || '';
          if (f.type === 'photo') {
            mediaType = 'image';
            const slide0 = Array.isArray(f.slides) && f.slides[0] ? f.slides[0] : null;
            const k = f.posterFile || (slide0 && slide0.key);
            if (k) mediaUrl = await directUrl(k, f.storageProvider);
          } else {
            mediaType = 'video';
            if (f.videoFile) mediaUrl = await directUrl(f.videoFile, f.storageProvider);
          }
        }
      }
      if (!mediaUrl) continue;
      const adOwner = userMap.get(ad.userId);
      const userAvatar = (adOwner && adOwner.profileImage) ? await directUrl(adOwner.profileImage, adOwner.avatarStorageProvider) : null;
      active.push({
        id: ad.id,
        kind: ad.kind,
        userId: ad.userId || null,
        username: (adOwner && adOwner.username) || ad.username || 'Sponsored',
        userAvatar,
        userVerified: !!(adOwner && adOwner.verified),
        title,
        description,
        ctaText: ad.ctaText || (ad.filmId ? 'View Post' : 'Learn More'),
        targetUrl: ad.targetUrl || '',
        filmId: ad.filmId || null,
        mediaUrl,
        mediaType,
        impressions: ad.impressions || 0,
        clicks: ad.clicks || 0
      });
    }
    if (dirty) await writeAdsList(ads);
    // Ad-Free for YouSeries+ (verified + VIP Ring) & Smart Targeting via For You interestProfile
    const viewer = getUserFromReq(req);
    if (viewer && active.length > 0) {
      const users = await readUsers().catch(() => []);
      const me = users.find(u => u.id === viewer.id);
      if (me && me.verified && me.creatorPro) {
        return res.json({ ads: [] });
      }
      const ip = me && me.interestProfile;
      if (ip) {
        active.sort((a, b) => {
          const scoreAd = (x) => {
            let sc = 0;
            const raw = ads.find(r => r.id === x.id) || {};
            if (raw.targetGenre && raw.targetGenre !== 'all' && ip.genres && ip.genres[raw.targetGenre]) sc += Number(ip.genres[raw.targetGenre]) * 3;
            if (raw.targetLanguage && raw.targetLanguage !== 'all' && ip.languages && ip.languages[raw.targetLanguage]) sc += Number(ip.languages[raw.targetLanguage]) * 3;
            return sc;
          };
          return scoreAd(b) - scoreAd(a);
        });
      }
    }
    res.json({ ads: active });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/ads/mine', async (req, res) => {
  try {
    const u = getUserFromReq(req);
    if (!u) return res.status(401).json({ error: 'Login required' });
    const [ads, films] = await Promise.all([readAdsList(), readFilms().catch(() => [])]);
    const filmMap = new Map(films.map(f => [f.id, f]));
    const directUrl = makeDirectUrlCache();
    const mineRaw = ads.filter(a => a.userId === u.id).slice().reverse();
    const mine = await Promise.all(mineRaw.map(async ad => {
      let mediaUrl = ad.mediaKey ? await directUrl(ad.mediaKey, ad.storageProvider || 'r2') : null;
      let mediaType = ad.mediaType || 'image';
      let title = ad.title || '';
      if ((ad.kind === 'boost_photo' || ad.kind === 'boost_video') && ad.filmId) {
        const f = filmMap.get(ad.filmId);
        if (f) {
          title = title || f.title || '';
          if (f.type === 'photo') {
            mediaType = 'image';
            const slide0 = Array.isArray(f.slides) && f.slides[0] ? f.slides[0] : null;
            const k = f.posterFile || (slide0 && slide0.key);
            if (k) mediaUrl = await directUrl(k, f.storageProvider);
          } else {
            mediaType = 'video';
            const k = f.posterFile || f.videoFile;
            if (k) mediaUrl = await directUrl(k, f.storageProvider);
            if (f.posterFile) mediaType = 'image';
          }
        }
      }
      return { ...ad, title, mediaUrl, mediaType };
    }));
    res.json({ ads: mine });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/ads/create', upload.fields([{ name: 'media', maxCount: 1 }, { name: 'receipt', maxCount: 1 }]), async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    if (!currentUser) return res.status(401).json({ error: 'Login required' });
    const body = req.body || {};
    const kind = String(body.kind || 'custom_ad').trim();
    if (!['boost_photo', 'boost_video', 'custom_ad'].includes(kind)) {
      return res.status(400).json({ error: 'Invalid ad type.' });
    }
    const utr = String(body.utr || '').replace(/[^0-9A-Za-z]/g, '').trim();
    if (utr.length < 8 || utr.length > 24) {
      return res.status(400).json({ error: 'Please enter a valid 12-digit UPI UTR / Transaction ID.' });
    }
    const settings = await readAdsSettings();
    const planType = String(body.planType || 'slider').trim();
    const goal = String(body.goal || 'profile').trim().slice(0, 30);
    let days = Math.max(1, Math.min(settings.maxDays, parseInt(body.days, 10) || 1));
    let dailyBudget = parseInt(body.dailyBudget, 10) || 0;
    let targetViews = 0, amount = 0;

    if (planType === 'slider' || dailyBudget > 0) {
      const minD = kind === 'boost_photo' ? settings.minPhotoDaily : (kind === 'boost_video' ? settings.minVideoDaily : settings.minAdDaily);
      if (dailyBudget < minD || dailyBudget > settings.maxDailyBudget) {
        return res.status(400).json({ error: `Daily budget must be between ₹${minD} and ₹${settings.maxDailyBudget}.` });
      }
      amount = dailyBudget * days;
      targetViews = Math.round(amount * settings.viewsPerRupeeMax);
    } else if (kind === 'boost_photo') {
      const plan = settings.photoBoostPlans.find(p => Number(p.days) === days) || settings.photoBoostPlans[0];
      days = Number(plan.days); amount = Number(plan.price);
    } else if (kind === 'boost_video') {
      const plan = settings.videoBoostPlans.find(p => Number(p.days) === days) || settings.videoBoostPlans[0];
      days = Number(plan.days); amount = Number(plan.price);
    } else {
      const plan = settings.adDayPlans.find(p => Number(p.days) === days) || settings.adDayPlans[0];
      days = Number(plan.days); amount = Number(plan.price);
    }

    const mediaFile = req.files && req.files.media && req.files.media[0];
    const receiptFile = req.files && req.files.receipt && req.files.receipt[0];
    if (!receiptFile) return res.status(400).json({ error: 'Please upload your UPI payment receipt screenshot.' });

    let filmId = null, mediaKey = null, mediaType = 'image';
    let title = String(body.title || '').trim().slice(0, 120);
    let description = String(body.description || '').trim().slice(0, 400);
    let targetUrl = String(body.targetUrl || '').trim().slice(0, 300);
    if (targetUrl && !/^https?:\/\//i.test(targetUrl)) targetUrl = 'https://' + targetUrl;
    const ctaText = String(body.ctaText || 'Visit Link').trim().slice(0, 30);

    if (kind === 'boost_photo' || kind === 'boost_video') {
      filmId = String(body.filmId || '').trim();
      const films = await readFilms();
      const targetFilm = films.find(f => f.id === filmId && f.ownerId === currentUser.id);
      if (!targetFilm) return res.status(404).json({ error: 'Selected post not found in your uploads.' });
      title = title || targetFilm.title || 'Boosted Post';
      description = description || targetFilm.description || '';
      mediaType = targetFilm.type === 'photo' ? 'image' : 'video';
    } else {
      if (!mediaFile) return res.status(400).json({ error: 'Please upload an ad poster (image) or video.' });
      const isVid = /^video\//i.test(mediaFile.mimetype || '');
      mediaType = isVid ? 'video' : 'image';
      const ext = path.extname(mediaFile.originalname || '') || (isVid ? '.mp4' : '.jpg');
      mediaKey = `ads/media-${Date.now()}-${Math.random().toString(36).slice(2, 7)}${ext}`;
      await r2Put(mediaKey, mediaFile.buffer || readFileAsBuffer(mediaFile.path), mediaFile.mimetype || (isVid ? 'video/mp4' : 'image/jpeg'));
      if (!title) title = 'Sponsored Ad';
    }

    const rExt = path.extname(receiptFile.originalname || '') || '.jpg';
    const receiptKey = `ads/receipt-${Date.now()}-${Math.random().toString(36).slice(2, 7)}${rExt}`;
    await r2Put(receiptKey, receiptFile.buffer || readFileAsBuffer(receiptFile.path), receiptFile.mimetype || 'image/jpeg');
    try { if (mediaFile && mediaFile.path && fs.existsSync(mediaFile.path)) fs.unlinkSync(mediaFile.path); } catch (e) {}
    try { if (receiptFile && receiptFile.path && fs.existsSync(receiptFile.path)) fs.unlinkSync(receiptFile.path); } catch (e) {}

    const ads = await readAdsList();
    const newAd = {
      id: 'ad_' + Date.now().toString(36) + Math.random().toString(36).slice(2, 6),
      userId: currentUser.id,
      username: currentUser.username,
      kind,
      filmId,
      mediaKey,
      mediaType,
      storageProvider: 'r2',
      title,
      description,
      ctaText,
      targetUrl,
      goal,
      targetGenre: String(body.targetGenre || 'all').trim().toLowerCase().slice(0, 32),
      targetLanguage: String(body.targetLanguage || 'all').trim().toLowerCase().slice(0, 32),
      planType,
      dailyBudget,
      days,
      targetViews,
      amount,
      utr,
      receiptKey,
      status: 'pending',
      impressions: 0,
      clicks: 0,
      createdAt: new Date().toISOString()
    };
    ads.push(newAd);
    await writeAdsList(ads);
    res.json({ success: true, ad: newAd });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/ads/:id/track', async (req, res) => {
  try {
    const ev = String((req.body && req.body.event) || 'impression');
    const ads = await readAdsList();
    const ad = ads.find(a => a.id === req.params.id);
    if (!ad) return res.json({ ok: false });
    if (ev === 'click') ad.clicks = (ad.clicks || 0) + 1;
    else {
      ad.impressions = (ad.impressions || 0) + 1;
      if (ad.targetViews > 0 && ad.impressions >= Number(ad.targetViews)) {
        ad.status = 'completed';
        ad.completedAt = new Date().toISOString();
      }
    }
    await writeAdsList(ads);
    if (ev !== 'click' && req.body && req.body.hostFilmId) {
      try {
        const [films, users] = await Promise.all([readFilms(), readUsers()]);
        const hf = films.find(x => x.id === req.body.hostFilmId);
        const owner = hf && users.find(u => u.id === hf.ownerId);
        if (owner) {
          owner.adVideoImpressions = Number(owner.adVideoImpressions || 0) + 1;
          await writeUsers(users);
        }
      } catch (e) {}
    }
    res.json({ ok: true });
  } catch (err) { res.json({ ok: false }); }
});

app.get('/api/admin/ads', requireAdmin, async (req, res) => {
  try {
    const [ads, settings, films] = await Promise.all([readAdsList(), readAdsSettings(), readFilms().catch(() => [])]);
    const now = Date.now();
    let dirty = false;
    const filmMap = new Map(films.map(f => [f.id, f]));
    const directUrl = makeDirectUrlCache();
    const enriched = [];
    for (const ad of ads) {
      if (ad.status === 'active' && ((ad.expiresAt && now >= Number(ad.expiresAt)) || (ad.targetViews > 0 && (ad.impressions || 0) >= Number(ad.targetViews)))) {
        ad.status = 'completed';
        ad.completedAt = new Date().toISOString();
        dirty = true;
      }
      let mediaUrl = ad.mediaKey ? await directUrl(ad.mediaKey, ad.storageProvider || 'r2') : null;
      if (!mediaUrl && ad.filmId) {
        const f = filmMap.get(ad.filmId);
        if (f) {
          const slide0 = Array.isArray(f.slides) && f.slides[0] ? f.slides[0] : null;
          const k = f.posterFile || (slide0 && slide0.key) || f.videoFile;
          if (k) mediaUrl = await directUrl(k, f.storageProvider);
        }
      }
      const receiptUrl = ad.receiptKey ? r2PublicUrl(ad.receiptKey) : null;
      enriched.push({ ...ad, mediaUrl, receiptUrl });
    }
    if (dirty) await writeAdsList(ads);
    const totalRevenue = ads.filter(a => ['active', 'completed', 'paused'].includes(a.status)).reduce((sum, a) => sum + (Number(a.amount) || 0), 0);
    const pendingCount = ads.filter(a => a.status === 'pending').length;
    const activeCount = ads.filter(a => a.status === 'active').length;
    const totalImpressions = ads.reduce((sum, a) => sum + (Number(a.impressions) || 0), 0);
    const totalClicks = ads.reduce((sum, a) => sum + (Number(a.clicks) || 0), 0);
    res.json({
      ads: enriched.slice().reverse(),
      settings,
      analytics: { totalRevenue, pendingCount, activeCount, totalImpressions, totalClicks }
    });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/ads/settings', requireAdmin, async (req, res) => {
  try {
    const b = req.body || {};
    const cur = await readAdsSettings();
    const updated = {
      ...cur,
      minPhotoDaily: Math.max(1, parseInt(b.minPhotoDaily, 10) || cur.minPhotoDaily),
      minVideoDaily: Math.max(1, parseInt(b.minVideoDaily, 10) || cur.minVideoDaily),
      minAdDaily: Math.max(1, parseInt(b.minAdDaily, 10) || cur.minAdDaily),
      maxDailyBudget: Math.max(100, parseInt(b.maxDailyBudget, 10) || cur.maxDailyBudget),
      maxDays: Math.max(7, Math.min(90, parseInt(b.maxDays, 10) || cur.maxDays)),
      viewsPerRupeeMin: Math.max(1, parseInt(b.viewsPerRupeeMin, 10) || cur.viewsPerRupeeMin),
      viewsPerRupeeMax: Math.max(2, parseInt(b.viewsPerRupeeMax, 10) || cur.viewsPerRupeeMax)
    };
    if (updated.viewsPerRupeeMax < updated.viewsPerRupeeMin) updated.viewsPerRupeeMax = updated.viewsPerRupeeMin + 5;
    await writeAdsSettings(updated);
    res.json({ success: true, settings: updated });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/ads/:id/decide', requireAdmin, async (req, res) => {
  try {
    const action = String((req.body && req.body.action) || '').trim();
    const reason = String((req.body && req.body.reason) || '').trim().slice(0, 200);
    const ads = await readAdsList();
    const idx = ads.findIndex(a => a.id === req.params.id);
    if (idx === -1) return res.status(404).json({ error: 'Ad campaign not found' });
    const ad = ads[idx];

    if (action === 'delete') {
      ads.splice(idx, 1);
      await writeAdsList(ads);
      return res.json({ success: true });
    }
    if (action === 'approve') {
      ad.status = 'active';
      ad.approvedAt = new Date().toISOString();
      if (ad.days > 0) ad.expiresAt = Date.now() + Number(ad.days) * 86400000;
      if (ad.filmId) {
        const films = await readFilms();
        const f = films.find(x => x.id === ad.filmId);
        if (f) { f.adminBoosted = true; await writeFilms(films); feedVer++; }
      }
      notify(ad.userId, { type: 'system', fromUserId: 'system', fromUsername: 'Ads Studio', message: `📢 Your ${ad.kind === 'custom_ad' ? 'Ad' : 'Post Boost'} ("${ad.title}") is approved and now live!` }).catch(() => {});
    } else if (action === 'reject') {
      ad.status = 'rejected';
      ad.reason = reason || null;
      notify(ad.userId, { type: 'system', fromUserId: 'system', fromUsername: 'Ads Studio', message: `❌ Your Ad/Boost request was rejected${reason ? ': ' + reason : ''}.` }).catch(() => {});
    } else if (action === 'pause') {
      ad.status = 'paused';
    } else if (action === 'resume') {
      ad.status = 'active';
    } else {
      return res.status(400).json({ error: 'Unknown action' });
    }
    await writeAdsList(ads);
    res.json({ success: true, ad });
  } catch (err) { res.status(500).json({ error: err.message }); }
});


// ==================== COPYRIGHT CLAIMS, 3-STRIKE SYSTEM & DUPLICATE STATS ====================
async function readCopyrightClaims() { return (await storeTryReadJSON('copyright-claims.json').catch(() => null)) || []; }
async function writeCopyrightClaims(list) { await storeWriteJSON('copyright-claims.json', Array.isArray(list) ? list : []); }
async function readCopyrightStats() { return (await storeTryReadJSON('copyright-stats.json').catch(() => null)) || { duplicateBlocks: 0 }; }
async function recordDuplicateBlock() {
  const st = await readCopyrightStats();
  st.duplicateBlocks = (Number(st.duplicateBlocks) || 0) + 1;
  await storeWriteJSON('copyright-stats.json', st);
}

function extractFilmIdFromInput(raw) {
  const txt = String(raw || '').trim();
  if (!txt) return '';
  const m = /[?&](?:film|short)=([a-zA-Z0-9_-]+)/.exec(txt);
  if (m) return m[1];
  return txt.replace(/^.*\//, '').split(/[?#]/)[0].trim();
}

app.post('/api/copyright/claim', async (req, res) => {
  try {
    const b = req.body || {};
    const me = getUserFromReq(req);
    const filmId = extractFilmIdFromInput(b.filmId || b.postUrlOrId);
    const claimantName = String(b.claimantName || (me && me.username) || '').trim().slice(0, 100);
    const claimantEmail = String(b.claimantEmail || '').trim().toLowerCase().slice(0, 140);
    const originalUrl = String(b.originalUrl || '').trim().slice(0, 350);
    const description = String(b.description || '').trim().slice(0, 600);
    if (!filmId) return res.status(400).json({ error: 'Please provide the reported post URL or Post ID.' });
    if (!claimantName) return res.status(400).json({ error: 'Your full name or organization name is required.' });
    if (!/^[^\s@]+@[^\s@]+\.[^\s@]{2,}$/.test(claimantEmail)) return res.status(400).json({ error: 'Please enter a valid contact email address.' });
    if (!b.ownershipConfirmed) return res.status(400).json({ error: 'You must confirm that you are the copyright owner or authorized representative.' });

    const films = await readFilms();
    const target = films.find(f => f.id === filmId);
    if (!target) return res.status(404).json({ error: 'Reported post not found on YouSeries.' });

    const claims = await readCopyrightClaims();
    const newClaim = {
      id: 'cr_' + Date.now().toString(36) + Math.random().toString(36).slice(2, 6),
      filmId: target.id,
      filmTitle: target.title || 'Untitled',
      filmType: target.type || 'film',
      ownerId: target.ownerId,
      ownerUsername: target.ownerUsername || 'user',
      claimantUserId: me ? me.id : null,
      claimantName,
      claimantEmail,
      originalUrl,
      description,
      status: 'pending',
      createdAt: new Date().toISOString()
    };
    claims.push(newClaim);
    await writeCopyrightClaims(claims);
    res.json({ success: true, claimId: newClaim.id });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.get('/api/admin/copyright', requireAdmin, async (req, res) => {
  try {
    const [claims, users, films, stats] = await Promise.all([
      readCopyrightClaims(),
      readUsers(),
      readFilms().catch(() => []),
      readCopyrightStats()
    ]);
    const userMap = new Map(users.map(u => [u.id, u]));
    const filmMap = new Map(films.map(f => [f.id, f]));
    const enriched = claims.map(c => {
      const u = userMap.get(c.ownerId);
      const f = filmMap.get(c.filmId);
      return {
        ...c,
        postStillExists: !!f,
        ownerStrikes: (u && Number(u.copyrightStrikes)) || 0,
        ownerSuspended: !!(u && u.suspended)
      };
    });
    const strikedUsers = users
      .filter(u => Number(u.copyrightStrikes) > 0)
      .map(u => ({
        id: u.id,
        username: u.username,
        email: u.email || '',
        copyrightStrikes: Number(u.copyrightStrikes) || 0,
        suspended: !!u.suspended
      }));
    const pendingCount = claims.filter(c => c.status === 'pending').length;
    const totalStrikes = users.reduce((sum, u) => sum + (Number(u.copyrightStrikes) || 0), 0);
    const suspendedByStrikes = users.filter(u => Number(u.copyrightStrikes) >= 3 && u.suspended).length;
    res.json({
      claims: enriched.slice().reverse(),
      strikedUsers,
      analytics: {
        pendingCount,
        totalStrikes,
        suspendedByStrikes,
        duplicateBlocks: Number(stats.duplicateBlocks) || 0
      }
    });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/copyright/:id/decide', requireAdmin, async (req, res) => {
  try {
    const action = String((req.body && req.body.action) || '').trim();
    const note = String((req.body && req.body.note) || '').trim().slice(0, 200);
    const claims = await readCopyrightClaims();
    const c = claims.find(x => x.id === req.params.id);
    if (!c) return res.status(404).json({ error: 'Copyright claim not found' });

    if (action === 'dismiss') {
      c.status = 'dismissed';
      c.decidedAt = new Date().toISOString();
      c.adminNote = note || null;
      await writeCopyrightClaims(claims);
      return res.json({ success: true });
    }

    if (action === 'remove_and_strike' || action === 'remove_only') {
      const films = await readFilms();
      const fIdx = films.findIndex(f => f.id === c.filmId);
      if (fIdx !== -1) {
        films.splice(fIdx, 1);
        await writeFilms(films);
        feedVer++;
      }
      c.status = 'resolved';
      c.resolution = action;
      c.decidedAt = new Date().toISOString();
      c.adminNote = note || null;

      const users = await readUsers();
      const owner = users.find(u => u.id === c.ownerId);
      if (owner) {
        if (action === 'remove_and_strike') {
          owner.copyrightStrikes = (Number(owner.copyrightStrikes) || 0) + 1;
          const autoSusp = owner.copyrightStrikes >= 3;
          if (autoSusp) {
            owner.suspended = true;
            suspendedIds.add(owner.id);
          }
          await writeUsers(users);
          const msg = autoSusp
            ? `©️ Copyright Strike 3/3: "${c.filmTitle}" was removed and your account has been suspended due to repeated copyright violations.`
            : `©️ Copyright Strike ${owner.copyrightStrikes}/3: Your post "${c.filmTitle}" was removed following a verified copyright claim by ${c.claimantName}. 3 strikes result in account suspension.`;
          notify(owner.id, { type: 'system', fromUserId: 'system', fromUsername: 'Copyright Team', message: msg }).catch(() => {});
          if (owner.email && typeof sendBrevoEmail === 'function') {
            sendBrevoEmail(
              owner.email,
              `Copyright Strike (${owner.copyrightStrikes}/3) — YouSeries (TAMASHA)`,
              `<p>Hi @${escEmailHtml(owner.username)},</p><p>${escEmailHtml(msg)}</p><p>If you believe this was a mistake, contact our Grievance Desk via Help Desk.</p>`,
              `Hi @${owner.username}, ${msg}`
            ).catch(() => {});
          }
        } else {
          notify(owner.id, { type: 'system', fromUserId: 'system', fromUsername: 'Copyright Team', message: `©️ Your post "${c.filmTitle}" was removed due to a copyright claim (no strike issued).` }).catch(() => {});
        }
      }
      await writeCopyrightClaims(claims);
      return res.json({ success: true });
    }
    res.status(400).json({ error: 'Unknown action' });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/admin/copyright/users/:userId/clear-strike', requireAdmin, async (req, res) => {
  try {
    const users = await readUsers();
    const u = users.find(x => x.id === req.params.userId);
    if (!u) return res.status(404).json({ error: 'User not found' });
    u.copyrightStrikes = Math.max(0, (Number(u.copyrightStrikes) || 0) - 1);
    if (u.copyrightStrikes < 3 && u.suspended) {
      u.suspended = false;
      suspendedIds.delete(u.id);
    }
    await writeUsers(users);
    notify(u.id, { type: 'system', fromUserId: 'system', fromUsername: 'Copyright Team', message: `✅ 1 Copyright Strike was cleared from your account. Current strikes: ${u.copyrightStrikes}/3.` }).catch(() => {});
    res.json({ success: true, copyrightStrikes: u.copyrightStrikes });
  } catch (err) { res.status(500).json({ error: err.message }); }
});


// ==================== SMART "FOR YOU" INTEREST LEARNER & VIRAL SHARE LOOP ====================
async function recordUserInterest(userId, film, weight) {
  if (!userId || !film || !weight) return;
  const users = await readUsers();
  const u = users.find(x => x.id === userId);
  if (!u) return;
  if (!u.interestProfile) u.interestProfile = { genres: {}, languages: {}, hashtags: {}, creators: {}, audios: {}, types: {} };
  const ip = u.interestProfile;
  if (!ip.genres) ip.genres = {};
  if (!ip.languages) ip.languages = {};
  if (!ip.hashtags) ip.hashtags = {};
  if (!ip.creators) ip.creators = {};
  if (!ip.audios) ip.audios = {};
  if (!ip.types) ip.types = {};
  const bump = (bucket, key, w) => {
    const k = String(key || '').replace(/^#/, '').trim().toLowerCase().slice(0, 40);
    if (!k) return;
    const next = Math.max(0, Math.min(100, (Number(bucket[k]) || 0) + w));
    if (next <= 0) delete bucket[k];
    else bucket[k] = Math.round(next * 10) / 10;
    const keys = Object.keys(bucket);
    if (keys.length > 25) {
      keys.sort((a, b) => (bucket[b] || 0) - (bucket[a] || 0));
      for (let i = 25; i < keys.length; i++) delete bucket[keys[i]];
    }
  };
  if (film.genre) bump(ip.genres, film.genre, weight);
  if (film.language) bump(ip.languages, film.language, weight * 0.8);
  if (film.type) bump(ip.types, film.type, weight * 0.5);
  const audioKey = film.audioSourceId || film.songTitle || film.audioTitle;
  if (audioKey) bump(ip.audios, audioKey, weight * 0.7);
  if (Array.isArray(film.hashtags)) {
    film.hashtags.slice(0, 5).forEach(ht => bump(ip.hashtags, ht, weight));
  }
  if (film.ownerId && film.ownerId !== userId) bump(ip.creators, film.ownerId, weight * 0.65);
  await writeUsers(users);
  feedCache.delete(userId + '|' + feedVer);
}

// Public Viral Share Preview Page (/v/:id) — Plays WITHOUT Login + OpenGraph WhatsApp Card + Watermark + Open in App CTA
app.get('/v/:id', async (req, res) => {
  try {
    const viewer = getUserFromReq(req);
    const [films, users] = await Promise.all([readFilms(), readUsers()]);
    const f = films.find(x => x.id === req.params.id);
    if (!f) return res.status(404).send('<h1>Post not found</h1><p><a href="/">Go to YouSeries (TAMASHA)</a></p>');
    const owner = users.find(u => u.id === f.ownerId);
    const isPrivate = !!(owner && owner.isPrivate);
    const directUrl = makeDirectUrlCache();
    const videoUrl = f.videoFile ? await directUrl(f.videoFile, f.storageProvider) : null;
    const posterUrl = f.posterFile ? await directUrl(f.posterFile, f.storageProvider) : null;
    const baseUrl = String(process.env.PUBLIC_URL || 'https://www.tamasha.qd.je').replace(/\/+$/, '');
    const shareUrl = `${baseUrl}/v/${encodeURIComponent(f.id)}`;
    const appApkUrl = '/download-app';
    const openInWebUrl = `${baseUrl}/?${f.type === 'short' ? 'short=' : 'film='}${encodeURIComponent(f.id)}`;
    const safeTitle = escMetaAttr(f.title || 'Watch on YouSeries (TAMASHA)');
    const safeUser = escMetaAttr((owner && owner.username) || f.ownerUsername || 'creator');
    const safeDesc = escMetaAttr((f.description || `Watch @${safeUser}'s ${f.type === 'photo' ? 'photo' : 'video'} on YouSeries (TAMASHA)`).slice(0, 180));
    const ogImg = posterUrl || `${baseUrl}/icon-512.png`;

    res.set('Cache-Control', 'no-cache');
    res.send(`<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<title>${safeTitle} — @${safeUser} | YouSeries (TAMASHA)</title>
<meta name="description" content="${safeDesc}">
<meta property="og:site_name" content="YouSeries (TAMASHA)">
<meta property="og:title" content="${safeTitle} — @${safeUser}">
<meta property="og:description" content="${safeDesc}">
<meta property="og:image" content="${escMetaAttr(ogImg)}">
<meta property="og:url" content="${escMetaAttr(shareUrl)}">
<meta property="og:type" content="${f.type === 'photo' ? 'article' : 'video.other'}">
${videoUrl && !isPrivate ? `<meta property="og:video" content="${escMetaAttr(videoUrl)}"><meta property="og:video:type" content="video/mp4">` : ''}
<meta name="twitter:card" content="summary_large_image">
<style>
  *{box-sizing:border-box;margin:0;padding:0;}
  body{background:#070612;color:#f5f3ff;font-family:-apple-system,BlinkMacSystemFont,'Segoe UI',Roboto,sans-serif;min-height:100vh;display:flex;flex-direction:column;align-items:center;}
  .topbar{width:100%;max-width:520px;display:flex;align-items:center;justify-content:space-between;padding:12px 16px;border-bottom:1px solid rgba(255,255,255,0.08);}
  .brand{font-size:20px;font-weight:800;background:linear-gradient(90deg,#c4b5fd,#FF4B8B);-webkit-background-clip:text;color:transparent;text-decoration:none;}
  .open-btn{background:linear-gradient(135deg,#7C5CFF,#FF4B8B);color:#fff;text-decoration:none;padding:8px 14px;border-radius:999px;font-size:12.5px;font-weight:700;}
  .wrap{width:100%;max-width:520px;padding:14px 14px 90px;}
  .stage{position:relative;width:100%;border-radius:18px;overflow:hidden;background:#000;border:1px solid rgba(255,255,255,0.12);}
  .stage video,.stage img{width:100%;max-height:72vh;object-fit:contain;display:block;background:#000;}
  .wm{position:absolute;top:12px;right:12px;background:rgba(0,0,0,0.58);backdrop-filter:blur(6px);padding:5px 11px;border-radius:999px;font-size:12px;font-weight:800;color:#fff;border:1px solid rgba(255,255,255,0.2);pointer-events:none;letter-spacing:0.3px;}
  .wm span{color:#c4b5fd;}
  .meta-box{margin-top:14px;background:#131024;border:1px solid rgba(255,255,255,0.1);border-radius:16px;padding:14px;}
  .user{font-size:15px;font-weight:800;color:#fff;display:flex;align-items:center;gap:6px;}
  .title{font-size:15.5px;font-weight:700;margin-top:6px;color:#f5f3ff;}
  .desc{font-size:13.5px;color:#b8b2d0;margin-top:5px;line-height:1.45;}
  .stats{display:flex;gap:14px;margin-top:10px;font-size:13px;color:#c4b5fd;font-weight:600;}
  .actions{display:grid;grid-template-columns:1fr 1fr;gap:10px;margin-top:14px;}
  .btn{display:flex;align-items:center;justify-content:center;gap:6px;padding:12px 14px;border-radius:12px;font-size:13.5px;font-weight:700;text-decoration:none;text-align:center;}
  .btn-p{background:linear-gradient(135deg,#7C5CFF,#5B3FE0);color:#fff;}
  .btn-s{background:rgba(255,255,255,0.08);color:#fff;border:1px solid rgba(255,255,255,0.14);}
  .sticky{position:fixed;bottom:0;left:0;right:0;background:rgba(13,11,24,0.94);backdrop-filter:blur(12px);border-top:1px solid rgba(255,255,255,0.12);padding:12px 16px;display:flex;align-items:center;justify-content:space-between;gap:10px;}
</style>
</head>
<body>
  <div class="topbar">
    <a class="brand" href="/">▶ YouSeries</a>
    <a class="open-btn" href="${escMetaAttr(appApkUrl)}">📲 Get App</a>
  </div>
  <div class="wrap">
    ${isPrivate ? `
      <div class="meta-box" style="text-align:center;padding:36px 18px;">
        <div style="font-size:40px;margin-bottom:10px;">🔒</div>
        <div class="title">This account (@${safeUser}) is Private</div>
        <div class="desc">Log in to YouSeries (TAMASHA) to follow @${safeUser} and watch their videos.</div>
        <div style="margin-top:16px;"><a class="btn btn-p" href="/login">Log in / Sign Up</a></div>
      </div>
    ` : `
      <div class="stage">
        ${f.type === 'photo'
          ? `<img src="${escMetaAttr(posterUrl || '')}" alt="${safeTitle}">`
          : `<video src="${escMetaAttr(videoUrl || '')}" poster="${escMetaAttr(posterUrl || '')}" controls controlsList="nodownload" disablePictureInPicture oncontextmenu="return false;" autoplay playsinline loop></video>`}
        <div class="wm">▶ <span>YouSeries</span> · @${safeUser}</div>
      </div>
      <div class="meta-box">
        <div class="user">@${safeUser} ${(owner && owner.verified) ? '<span style="color:#3897f0;">✔</span>' : ''}</div>
        <div class="title">${safeTitle}</div>
        ${f.description ? `<div class="desc">${safeDesc}</div>` : ''}
        <div class="stats">
          <span>❤️ ${f.likes || 0} Likes</span>
          <span>💬 ${(f.comments || []).length} Comments</span>
          <span>👁 ${Math.max(f.views || 0, (f.viewedBy || []).length)} Views</span>
        </div>
        <div class="actions">
          <a class="btn btn-p" href="${escMetaAttr(openInWebUrl)}">▶ Watch in YouSeries</a>
          ${f.type !== 'photo' ? (viewer ? `<a class="btn btn-s" href="/api/films/${encodeURIComponent(f.id)}/download">⬇️ Download Video</a>` : `<a class="btn btn-s" href="/login">🔒 Log in to Download</a>`) : `<a class="btn btn-s" href="/signup">✨ Join Free</a>`}
        </div>
      </div>
    `}
  </div>
  <div class="sticky">
    <div>
      <div style="font-size:13.5px;font-weight:800;">Watch more Reels &amp; Videos</div>
      <div style="font-size:11.5px;color:#a69ec4;">Open in YouSeries (TAMASHA) App</div>
    </div>
    <a class="open-btn" href="${escMetaAttr(appApkUrl)}">📲 Open in App</a>
  </div>
</body>
</html>`);
  } catch (err) { res.status(500).send('Preview unavailable'); }
});

const DOWNLOAD_TOKENS = new Map();
function issueDownloadToken(filmId, userId) {
  const tok = crypto.randomBytes(16).toString('hex');
  DOWNLOAD_TOKENS.set(tok, { filmId: String(filmId), userId: String(userId), exp: Date.now() + 5 * 60 * 1000 });
  if (DOWNLOAD_TOKENS.size > 500) {
    const now = Date.now();
    for (const [k, v] of DOWNLOAD_TOKENS.entries()) if (v.exp < now) DOWNLOAD_TOKENS.delete(k);
  }
  return tok;
}
function isValidDownloadToken(tok, filmId) {
  if (!tok) return false;
  const entry = DOWNLOAD_TOKENS.get(String(tok));
  if (!entry) return false;
  if (Date.now() > entry.exp) { DOWNLOAD_TOKENS.delete(String(tok)); return false; }
  return entry.filmId === String(filmId);
}

app.post('/api/films/:id/download-token', async (req, res) => {
  const currentUser = getUserFromReq(req);
  if (!currentUser) return res.status(401).json({ error: 'Please log in to download videos.' });
  const tok = issueDownloadToken(req.params.id, currentUser.id);
  res.json({ downloadUrl: `/api/films/${encodeURIComponent(req.params.id)}/download?dt=${encodeURIComponent(tok)}` });
});

// Pure-Node Zero-Dependency Crisp PNG Text Renderer (for Instagram-style @username watermark on Render without fontconfig)
const _WM_FONT_5X7 = {
  'A':['01110','10001','10001','11111','10001','10001','10001'],
  'B':['11110','10001','10001','11110','10001','10001','11110'],
  'C':['01111','10000','10000','10000','10000','10000','01111'],
  'D':['11110','10001','10001','10001','10001','10001','11110'],
  'E':['11111','10000','10000','11110','10000','10000','11111'],
  'F':['11111','10000','10000','11110','10000','10000','10000'],
  'G':['01111','10000','10000','10111','10001','10001','01110'],
  'H':['10001','10001','10001','11111','10001','10001','10001'],
  'I':['11111','00100','00100','00100','00100','00100','11111'],
  'J':['00111','00010','00010','00010','10010','10010','01100'],
  'K':['10001','10010','10100','11000','10100','10010','10001'],
  'L':['10000','10000','10000','10000','10000','10000','11111'],
  'M':['10001','11011','10101','10101','10001','10001','10001'],
  'N':['10001','11001','10101','10011','10001','10001','10001'],
  'O':['01110','10001','10001','10001','10001','10001','01110'],
  'P':['11110','10001','10001','11110','10000','10000','10000'],
  'Q':['01110','10001','10001','10001','10101','10010','01101'],
  'R':['11110','10001','10001','11110','10100','10010','10001'],
  'S':['01111','10000','10000','01110','00001','00001','11110'],
  'T':['11111','00100','00100','00100','00100','00100','00100'],
  'U':['10001','10001','10001','10001','10001','10001','01110'],
  'V':['10001','10001','10001','10001','10001','01010','00100'],
  'W':['10001','10001','10001','10101','10101','11011','10001'],
  'X':['10001','10001','01010','00100','01010','10001','10001'],
  'Y':['10001','10001','01010','00100','00100','00100','00100'],
  'Z':['11111','00001','00010','00100','01000','10000','11111'],
  '0':['01110','10011','10101','10101','11001','10001','01110'],
  '1':['00100','01100','00100','00100','00100','00100','01110'],
  '2':['01110','10001','00001','00110','01000','10000','11111'],
  '3':['11110','00001','00001','01110','00001','00001','11110'],
  '4':['00010','00110','01010','10010','11111','00010','00010'],
  '5':['11111','10000','11110','00001','00001','10001','01110'],
  '6':['01110','10000','11110','10001','10001','10001','01110'],
  '7':['11111','00001','00010','00100','01000','01000','01000'],
  '8':['01110','10001','10001','01110','10001','10001','01110'],
  '9':['01110','10001','10001','01111','00001','00001','01110'],
  '@':['01110','10001','10111','10101','10110','10000','01111'],
  '_':['00000','00000','00000','00000','00000','00000','11111'],
  '.':['00000','00000','00000','00000','00000','01100','01100'],
  '-':['00000','00000','00000','11111','00000','00000','00000'],
  ' ':['00000','00000','00000','00000','00000','00000','00000']
};

function _pngCrc32(buf) {
  let c = 0xffffffff;
  for (let i = 0; i < buf.length; i++) {
    c ^= buf[i];
    for (let k = 0; k < 8; k++) c = (c >>> 1) ^ (c & 1 ? 0xedb88320 : 0);
  }
  return (c ^ 0xffffffff) >>> 0;
}
function _pngChunk(type, data) {
  const t = Buffer.from(type, 'ascii');
  const len = Buffer.alloc(4);
  len.writeUInt32BE(data.length, 0);
  const crc = Buffer.alloc(4);
  crc.writeUInt32BE(_pngCrc32(Buffer.concat([t, data])), 0);
  return Buffer.concat([len, t, data, crc]);
}
function renderWatermarkTextPng(rawText, scale) {
  const zlib = require('zlib');
  const sc = Math.max(2, Math.min(6, scale || 3));
  const txt = String(rawText || '@YOUSERS').toUpperCase().replace(/[^A-Z0-9@_.\- ]/g, '').slice(0, 26) || '@YOUSERS';
  const charW = 6 * sc;
  const padX = 12, padY = 8;
  const w = txt.length * charW + padX * 2;
  const h = 7 * sc + padY * 2;
  const rgba = Buffer.alloc(w * h * 4, 0);
  const setPx = (x, y, r, g, b, a) => {
    if (x < 0 || y < 0 || x >= w || y >= h) return;
    const o = (y * w + x) * 4;
    if (a > rgba[o + 3]) { rgba[o] = r; rgba[o + 1] = g; rgba[o + 2] = b; rgba[o + 3] = a; }
  };
  for (let ci = 0; ci < txt.length; ci++) {
    const glyph = _WM_FONT_5X7[txt[ci]] || _WM_FONT_5X7[' '];
    const ox = padX + ci * charW;
    for (let gy = 0; gy < 7; gy++) {
      for (let gx = 0; gx < 5; gx++) {
        if (glyph[gy][gx] !== '1') continue;
        for (let dy = 0; dy < sc; dy++) {
          for (let dx = 0; dx < sc; dx++) {
            setPx(ox + gx * sc + dx + 2, padY + gy * sc + dy + 2, 0, 0, 0, 175);
            setPx(ox + gx * sc + dx, padY + gy * sc + dy, 255, 255, 255, 245);
          }
        }
      }
    }
  }
  const raw = Buffer.alloc((w * 4 + 1) * h);
  for (let y = 0; y < h; y++) {
    raw[y * (w * 4 + 1)] = 0;
    rgba.copy(raw, y * (w * 4 + 1) + 1, y * w * 4, (y + 1) * w * 4);
  }
  const ihdr = Buffer.alloc(13);
  ihdr.writeUInt32BE(w, 0); ihdr.writeUInt32BE(h, 4);
  ihdr[8] = 8; ihdr[9] = 6; ihdr[10] = 0; ihdr[11] = 0; ihdr[12] = 0;
  return Buffer.concat([
    Buffer.from([137, 80, 78, 71, 13, 10, 26, 10]),
    _pngChunk('IHDR', ihdr),
    _pngChunk('IDAT', zlib.deflateSync(raw)),
    _pngChunk('IEND', Buffer.alloc(0))
  ]);
}

function probeDurationSeconds(filePath, fallbackSec) {
  return new Promise((resolve) => {
    const { execFile } = require('child_process');
    const ffmpegBin = require('ffmpeg-static');
    execFile(ffmpegBin, ['-i', filePath], { timeout: 4000 }, (err, stdout, stderr) => {
      const m = /Duration:\s*(\d+):(\d+):(\d+(?:\.\d+)?)/.exec(String(stderr || ''));
      if (m) {
        const secs = parseInt(m[1], 10) * 3600 + parseInt(m[2], 10) * 60 + parseFloat(m[3]);
        if (secs > 0) return resolve(secs);
      }
      resolve(Number(fallbackSec) || 10);
    });
  });
}

async function ensureLogoFile() {
  const localLogo = path.join(__dirname, 'public', 'icon-192.png');
  if (fs.existsSync(localLogo)) return localLogo;
  const cachedLogo = path.join(os.tmpdir(), 'ys-wm-logo.png');
  if (fs.existsSync(cachedLogo) && fs.statSync(cachedLogo).size > 200) return cachedLogo;
  try {
    const r = await fetch('https://www.tamasha.qd.je/icon-192.png');
    if (r.ok) {
      fs.writeFileSync(cachedLogo, Buffer.from(await r.arrayBuffer()));
      return cachedLogo;
    }
  } catch (e) {}
  return null;
}

// Instagram-Style Watermarked Video Download Endpoint:
// During video: YouSeries logo + @USERNAME on right side; Last 2 seconds: darkened screen + centered big logo + @USERNAME
app.get('/api/films/:id/download', async (req, res) => {
  try {
    const currentUser = getUserFromReq(req);
    const dt = req.query && req.query.dt;
    if (!currentUser && !isValidDownloadToken(dt, req.params.id)) {
      return res.redirect('/login');
    }
    const films = await readFilms();
    const f = films.find(x => x.id === req.params.id);
    if (!f || !f.videoFile) return res.status(404).json({ error: 'Video not found' });
    const directUrl = makeDirectUrlCache();
    const videoUrl = await directUrl(f.videoFile, f.storageProvider);
    if (!videoUrl) return res.status(404).json({ error: 'Video file unavailable' });

    const safeUser = String(f.ownerUsername || 'YouSeries').replace(/[^a-zA-Z0-9_.-]/g, '').slice(0, 22) || 'YouSeries';
    const dlName = `YouSeries-${safeUser}-${f.id}.mp4`;

    const resp = await fetch(videoUrl);
    if (!resp.ok) return res.redirect(videoUrl);
    const buf = Buffer.from(await resp.arrayBuffer());

    // Cap huge files (>20MB) to keep Render RAM fast & safe
    if (buf.length > 20 * 1024 * 1024) {
      res.setHeader('Content-Disposition', `attachment; filename="${dlName}"`);
      res.setHeader('Content-Type', 'video/mp4');
      res.setHeader('Content-Length', String(buf.length));
      res.setHeader('Cache-Control', 'no-store');
      return res.send(buf);
    }

    const tmpDir = os.tmpdir();
    const uniq = Date.now() + '-' + Math.random().toString(36).slice(2, 6);
    const inPath = path.join(tmpDir, `wm-in-${uniq}.mp4`);
    const outPath = path.join(tmpDir, `wm-out-${uniq}.mp4`);
    const txtSmallPath = path.join(tmpDir, `wm-ts-${uniq}.png`);
    const txtBigPath = path.join(tmpDir, `wm-tb-${uniq}.png`);
    fs.writeFileSync(inPath, buf);
    fs.writeFileSync(txtSmallPath, renderWatermarkTextPng('@' + safeUser, 3));
    fs.writeFileSync(txtBigPath, renderWatermarkTextPng('@' + safeUser, 4));

    const [logoPath, durSec] = await Promise.all([
      ensureLogoFile(),
      probeDurationSeconds(inPath, f.durationSeconds || 10)
    ]);
    const outroStart = Math.max(0.5, Number((durSec - 2.0).toFixed(2)));

    const cleanup = () => {
      [inPath, outPath, txtSmallPath, txtBigPath].forEach(p => { try { if (fs.existsSync(p)) fs.unlinkSync(p); } catch (e) {} });
    };

    await new Promise((resolve) => {
      let done = false;
      const finish = (ok) => {
        if (done) return;
        done = true;
        if (ok && fs.existsSync(outPath) && fs.statSync(outPath).size > 1024) {
          const sz = fs.statSync(outPath).size;
          res.setHeader('Content-Disposition', `attachment; filename="${dlName}"`);
          res.setHeader('Content-Type', 'video/mp4');
          res.setHeader('Content-Length', String(sz));
          res.setHeader('Cache-Control', 'no-store');
          const st = fs.createReadStream(outPath);
          st.on('close', cleanup);
          st.pipe(res);
        } else {
          cleanup();
          res.setHeader('Content-Disposition', `attachment; filename="${dlName}"`);
          res.setHeader('Content-Type', 'video/mp4');
          res.setHeader('Content-Length', String(buf.length));
          res.setHeader('Cache-Control', 'no-store');
          res.send(buf);
        }
        resolve();
      };

      const { execFile } = require('child_process');
      const ffmpegBin = require('ffmpeg-static');
      let wmErr = '';
      const finishWithHdr = (ok) => {
        if (done) return;
        res.setHeader('X-Watermark-Status', ok ? 'applied' : ('fallback:' + (wmErr || 'timeout').slice(0, 80)));
        finish(ok);
      };
      const args = ['-y', '-i', inPath, '-i', txtSmallPath, '-i', txtBigPath];
      let filterComplex = '';
      if (logoPath) {
        args.push('-i', logoPath);
        filterComplex =
          `[0:v]scale='min(720,iw)':-2[base];` +
          `[3:v]split=2[lgA][lgB];` +
          `[lgA]scale=48:48,format=rgba,colorchannelmixer=aa=0.92[lgSm];` +
          `[lgB]scale=104:104,format=rgba,colorchannelmixer=aa=0.98[lgBg];` +
          `[base][lgSm]overlay=W-w-18:H*0.24:enable=lt(t\,${outroStart})[v1];` +
          `[v1][1:v]overlay=W-w-14:H*0.24+54:enable=lt(t\,${outroStart})[v2];` +
          `[v2]drawbox=x=0:y=0:w=iw:h=ih:color=black@0.72:t=fill:enable=gte(t\,${outroStart})[v3];` +
          `[v3][lgBg]overlay=(W-w)/2:(H-h)/2-36:enable=gte(t\,${outroStart})[v4];` +
          `[v4][2:v]overlay=(W-w)/2:(H/2)+34:enable=gte(t\,${outroStart}),format=yuv420p[vout]`;
      } else {
        filterComplex =
          `[0:v]scale='min(720,iw)':-2[base];` +
          `[base][1:v]overlay=W-w-14:H*0.26:enable=lt(t\,${outroStart})[v1];` +
          `[v1]drawbox=x=0:y=0:w=iw:h=ih:color=black@0.72:t=fill:enable=gte(t\,${outroStart})[v2];` +
          `[v2][2:v]overlay=(W-w)/2:(H-h)/2:enable=gte(t\,${outroStart}),format=yuv420p[vout]`;
      }
      args.push(
        '-filter_complex', filterComplex,
        '-map', '[vout]',
        '-map', '0:a?',
        '-c:v', 'libx264',
        '-preset', 'ultrafast',
        '-crf', '28',
        '-threads', '1',
        '-c:a', 'copy',
        '-movflags', '+faststart',
        outPath
      );
      const child = execFile(ffmpegBin, args, { timeout: 55000, maxBuffer: 4 * 1024 * 1024 }, (err, stdout, stderr) => {
        if (err) {
          wmErr = (err.killed ? 'timeout' : (err.message || 'ffmpeg_err')).replace(/[\r\n]+/g, ' ');
          console.error('Instagram watermark ffmpeg error:', wmErr, String(stderr || '').slice(-300));
          finishWithHdr(false);
        } else {
          finishWithHdr(true);
        }
      });
    });
  } catch (err) {
    res.status(500).json({ error: 'Download failed' });
  }
});


// ==================== @ASKAI IN COMMENTS, BLUE TICK 3-DAY EXPIRY REMINDER, USER AD PAUSE/RESUME ====================
async function handleAskAiCommentMention(filmId, userComment, commenter) {
  if (!GROQ_API_KEY) return;
  const films = await readFilms();
  const f = films.find(x => x.id === filmId);
  if (!f) return;
  const question = String(userComment.text || '').replace(/@ask\s*ai\b/ig, '').trim() || 'Is post ke baare me short summary batao.';
  const sysPrompt = 'Tum "Ask AI" ho (YouSeries / TAMASHA app ka AI assistant). User ne ek video/photo ke comment me @askai tag karke sawaal poocha hai. Short, helpful aur friendly Hinglish me 1-3 lines ka jawab do.';
  const userCtx = `Post Title: ${f.title || ''}\nType: ${f.type || 'film'}\nCreator: @${f.ownerUsername || 'creator'}\nGenre: ${f.genre || 'N/A'}\nLanguage: ${f.language || 'N/A'}\nDescription: ${(f.description || '').slice(0, 300)}\n\nUser (@${commenter.username}) asks: ${question}`;
  const resp = await fetch('https://api.groq.com/openai/v1/chat/completions', {
    method: 'POST',
    headers: { 'Content-Type': 'application/json', 'Authorization': 'Bearer ' + GROQ_API_KEY },
    body: JSON.stringify({
      model: 'llama-3.3-70b-versatile',
      temperature: 0.5,
      max_tokens: 180,
      messages: [
        { role: 'system', content: sysPrompt },
        { role: 'user', content: userCtx }
      ]
    })
  });
  if (!resp.ok) return;
  const data = await resp.json();
  const replyText = String(data?.choices?.[0]?.message?.content || '').trim().slice(0, 450);
  if (!replyText) return;
  const latestFilms = await readFilms();
  const target = latestFilms.find(x => x.id === filmId);
  if (!target) return;
  if (!Array.isArray(target.comments)) target.comments = [];
  target.comments.push({
    id: 'aic_' + Date.now().toString(36) + Math.random().toString(36).slice(2, 5),
    userId: AI_ASSISTANT_ID,
    name: 'Ask AI',
    verified: true,
    text: `@${commenter.username} ${replyText}`,
    createdAt: new Date().toISOString()
  });
  await writeFilms(latestFilms);
  feedVer++;
  notify(commenter.id, {
    type: 'film_comment',
    fromUserId: AI_ASSISTANT_ID,
    fromUsername: 'Ask AI',
    filmId: target.id,
    message: `🤖 Ask AI replied to your comment on "${target.title}"`
  }).catch(() => {});
}

async function checkBlueTickExpiryReminders() {
  try {
    const users = await readUsers();
    const now = Date.now();
    const threeDaysMs = 3 * 24 * 60 * 60 * 1000;
    let dirty = false;
    for (const u of users) {
      // YouSeries+ 1-month auto-expiry + email notification
      if (u.creatorPro && u.creatorProUntil && now >= Number(u.creatorProUntil)) {
        const expKey = String(u.creatorProUntil);
        u.creatorPro = false;
        u.ghostStoryView = false;
        u.appTheme = 'default';
        u.appTextStyle = 'default';
        u.profileBg = 'default';
        if (!u.blueFree && u.blueUntil && now >= Number(u.blueUntil)) {
          u.verified = false;
          delete u.blueUntil;
        }
        dirty = true;
        if (u.creatorProExpiredEmailedFor !== expKey) {
          u.creatorProExpiredEmailedFor = expKey;
          const expMsg = 'Your YouSeries+ has been expired. Renew anytime for ₹99/month to restore your Blue Tick, ad-free experience, custom themes, and Ghost Story View!';
          notify(u.id, { type: 'bluetick', fromUserId: 'system', fromUsername: 'YouSeries+', message: '⚠️ ' + expMsg }).catch(() => {});
          if (u.email && typeof sendBrevoEmail === 'function') {
            sendBrevoEmail(
              u.email,
              'Your YouSeries+ has been expired — YouSeries (TAMASHA)',
              `<p>Hi @${escEmailHtml(u.username || 'Creator')},</p><p><b>Your YouSeries+ has been expired.</b></p><p>${escEmailHtml(expMsg)}</p><p><a href="https://www.tamasha.qd.je/" style="display:inline-block;padding:10px 18px;background:#7C5CFF;color:#fff;border-radius:8px;text-decoration:none;font-weight:700;">Renew YouSeries+</a></p>`,
              `Hi @${u.username || 'Creator'}, Your YouSeries+ has been expired. ${expMsg}`
            ).catch(() => {});
          }
        }
      }
      if (!u.verified || u.blueFree || !u.blueUntil) continue;
      const untilTs = Number(u.blueUntil);
      const leftMs = untilTs - now;
      if (leftMs > 0 && leftMs <= threeDaysMs && String(u.blueExpiryRemindedFor || '') !== String(untilTs)) {
        const daysLeft = Math.max(1, Math.ceil(leftMs / 86400000));
        u.blueExpiryRemindedFor = String(untilTs);
        dirty = true;
        const msg = `⏳ Your Blue Tick badge expires in ${daysLeft} day${daysLeft > 1 ? 's' : ''} (${new Date(untilTs).toLocaleDateString()}). Renew anytime in Settings → Blue Tick!`;
        notify(u.id, { type: 'bluetick', fromUserId: 'system', fromUsername: 'Blue Tick', message: msg }).catch(() => {});
        if (u.email && typeof sendBrevoEmail === 'function') {
          sendBrevoEmail(
            u.email,
            `Blue Tick Expiring in ${daysLeft} Day${daysLeft > 1 ? 's' : ''} — YouSeries (TAMASHA)`,
            `<p>Hi @${escEmailHtml(u.username)},</p><p>${escEmailHtml(msg)}</p>`,
            `Hi @${u.username}, ${msg}`
          ).catch(() => {});
        }
      }
    }
    if (dirty) await writeUsers(users);
  } catch (e) { console.error('checkBlueTickExpiryReminders error:', e.message); }
}
setTimeout(checkBlueTickExpiryReminders, 25000);
setInterval(checkBlueTickExpiryReminders, 6 * 60 * 60 * 1000);

app.post('/api/ads/:id/user-toggle', async (req, res) => {
  try {
    const me = getUserFromReq(req);
    if (!me) return res.status(401).json({ error: 'Login required' });
    const ads = await readAdsList();
    const ad = ads.find(a => a.id === req.params.id && a.userId === me.id);
    if (!ad) return res.status(404).json({ error: 'Ad not found' });
    if (ad.status === 'active') ad.status = 'paused';
    else if (ad.status === 'paused') ad.status = 'active';
    else return res.status(400).json({ error: 'Only active or paused ads can be toggled.' });
    await writeAdsList(ads);
    res.json({ success: true, status: ad.status });
  } catch (err) { res.status(500).json({ error: err.message }); }
});


// ==================== BATCH 2: DM VIEW ONCE, CHAT THEMES, PIN TOP 3 CHATS & SEARCHABLE GIFS ====================
app.post('/api/conversations/:id/messages/:messageId/view-once', async (req, res) => {
  try {
    const me = getUserFromReq(req);
    if (!me) return res.status(401).json({ error: 'Login required' });
    const convos = await readConversations();
    const convo = convos.find(c => c.id === req.params.id && c.participants.includes(me.id));
    if (!convo) return res.status(403).json({ error: 'Not allowed' });
    const messages = await readChatMessages(convo.id);
    const m = messages.find(x => x.id === req.params.messageId);
    if (!m || m.unsent || !m.viewOnce) return res.status(404).json({ error: 'View Once media not found' });
    if (m.viewOnceOpened) return res.status(410).json({ error: 'This View Once media has already been opened.' });
    const directUrl = makeDirectUrlCache();
    const mediaUrl = m.mediaKey ? await directUrl(m.mediaKey, m.storageProvider || 'gdrive') : null;
    if (!mediaUrl) return res.status(404).json({ error: 'Media unavailable' });
    m.viewOnceOpened = true;
    m.viewOnceOpenedAt = new Date().toISOString();
    m.readAt = m.viewOnceOpenedAt;
    if (!Array.isArray(m.readBy)) m.readBy = [];
    if (!m.readBy.includes(me.id)) m.readBy.push(me.id);
    await writeChatMessages(convo.id, messages);
    res.json({ ok: true, mediaUrl, mediaType: m.type || m.mediaType || 'photo' });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/conversations/:id/theme', async (req, res) => {
  try {
    const me = getUserFromReq(req);
    if (!me) return res.status(401).json({ error: 'Login required' });
    const allowed = ['default', 'love', 'ocean', 'forest', 'sunset', 'midnight'];
    const theme = allowed.includes(req.body && req.body.theme) ? req.body.theme : 'default';
    const convos = await readConversations();
    const convo = convos.find(c => c.id === req.params.id && c.participants.includes(me.id));
    if (!convo) return res.status(403).json({ error: 'Not allowed' });
    convo.theme = theme;
    await writeConversations(convos);
    res.json({ ok: true, theme });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/conversations/:id/pin', async (req, res) => {
  try {
    const me = getUserFromReq(req);
    if (!me) return res.status(401).json({ error: 'Login required' });
    const convos = await readConversations();
    const convo = convos.find(c => c.id === req.params.id && c.participants.includes(me.id));
    if (!convo) return res.status(404).json({ error: 'Chat not found' });
    const users = await readUsers();
    const u = users.find(x => x.id === me.id);
    if (!u) return res.status(404).json({ error: 'User not found' });
    if (!Array.isArray(u.pinnedConvoIds)) u.pinnedConvoIds = [];
    const idx = u.pinnedConvoIds.indexOf(convo.id);
    let pinned = false;
    if (idx >= 0) {
      u.pinnedConvoIds.splice(idx, 1);
      pinned = false;
    } else {
      if (u.pinnedConvoIds.length >= 3) {
        return res.status(400).json({ error: 'You can pin up to 3 chats max. Unpin one first.' });
      }
      u.pinnedConvoIds.unshift(convo.id);
      pinned = true;
    }
    await writeUsers(users);
    res.json({ ok: true, pinned, pinnedConvoIds: u.pinnedConvoIds });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

const CURATED_GIFS = [
  { id: 'g1', title: 'fire lit awesome', url: 'https://media.giphy.com/media/l0MYt5jPR6QX5pnqM/giphy.gif' },
  { id: 'g2', title: 'laughing funny lol haha', url: 'https://media.giphy.com/media/10JhviFuU2gWD6/giphy.gif' },
  { id: 'g3', title: 'clapping applause bravo', url: 'https://media.giphy.com/media/l3q2XhfQ8oCkm1Ts4/giphy.gif' },
  { id: 'g4', title: 'love heart cute romance', url: 'https://media.giphy.com/media/26BRv0ThflsHCqDrG/giphy.gif' },
  { id: 'g5', title: 'mind blown shock wow omg', url: 'https://media.giphy.com/media/xT0xeJpnrWC4XWblEk/giphy.gif' },
  { id: 'g6', title: 'party celebrate dance happy', url: 'https://media.giphy.com/media/l0MYB8Ory7Hqefo9a/giphy.gif' },
  { id: 'g7', title: 'thumbs up nice good ok', url: 'https://media.giphy.com/media/111ebonMs90YLu/giphy.gif' },
  { id: 'g8', title: 'crying sad emotional', url: 'https://media.giphy.com/media/OPU6wzx8JrHna/giphy.gif' },
  { id: 'g9', title: 'funny cat laugh cute', url: 'https://media.giphy.com/media/JIX9t2j0ZTN9S/giphy.gif' },
  { id: 'g10', title: 'wow amazing impressed', url: 'https://media.giphy.com/media/udmx3pgdiD7tm/giphy.gif' },
  { id: 'g11', title: 'cool swag sunglasses', url: 'https://media.giphy.com/media/62PP2yEIAZF6g/giphy.gif' },
  { id: 'g12', title: 'dance bollywood vibe party', url: 'https://media.giphy.com/media/3o7abB06u9bNzA8lu8/giphy.gif' }
];

app.get('/api/gifs/search', async (req, res) => {
  try {
    const q = String(req.query.q || '').trim().slice(0, 80);
    const giphyKey = process.env.GIPHY_API_KEY || '';
    if (giphyKey) {
      try {
        const gUrl = q
          ? `https://api.giphy.com/v1/gifs/search?api_key=${encodeURIComponent(giphyKey)}&q=${encodeURIComponent(q)}&limit=24&rating=pg-13`
          : `https://api.giphy.com/v1/gifs/trending?api_key=${encodeURIComponent(giphyKey)}&limit=24&rating=pg-13`;
        const ctrl = new AbortController();
        const t = setTimeout(() => ctrl.abort(), 4000);
        const r = await fetch(gUrl, { signal: ctrl.signal });
        clearTimeout(t);
        if (r.ok) {
          const data = await r.json();
          const list = (data.data || []).map(item => {
            const img = (item.images && (item.images.fixed_width || item.images.downsized_medium || item.images.original)) || {};
            const url = img.webp || img.url || '';
            return url ? { id: item.id, title: item.title || q || 'GIF', url } : null;
          }).filter(Boolean);
          if (list.length) return res.json({ provider: 'giphy', gifs: list });
        }
      } catch (e) {}
    }
    const tenorKey = process.env.TENOR_API_KEY || 'LIVDSRZULELA';
    const endpoint = q
      ? `https://g.tenor.com/v1/search?q=${encodeURIComponent(q)}&key=${encodeURIComponent(tenorKey)}&limit=24&media_filter=minimal`
      : `https://g.tenor.com/v1/trending?key=${encodeURIComponent(tenorKey)}&limit=24&media_filter=minimal`;
    try {
      const ctrl = new AbortController();
      const t = setTimeout(() => ctrl.abort(), 3500);
      const r = await fetch(endpoint, { signal: ctrl.signal });
      clearTimeout(t);
      if (r.ok) {
        const data = await r.json();
        const list = (data.results || []).map(item => {
          const m = (item.media && item.media[0]) || {};
          const url = (m.tinygif && m.tinygif.url) || (m.gif && m.gif.url) || '';
          return url ? { id: item.id, title: item.content_description || q || 'GIF', url } : null;
        }).filter(Boolean);
        if (list.length) return res.json({ provider: 'tenor', gifs: list });
      }
    } catch (e) {}
    const ql = q.toLowerCase();
    const filtered = ql ? CURATED_GIFS.filter(g => g.title.includes(ql)) : CURATED_GIFS;
    res.json({ provider: 'curated', gifs: filtered.length ? filtered : CURATED_GIFS });
  } catch (err) { res.json({ provider: 'curated', gifs: CURATED_GIFS }); }
});


// ==================== BATCH 3: REELS AUDIO PAGE, STORY INTERACTIVE STICKERS, STORY DM REACTIONS & HIGHLIGHT COVERS ====================
app.get('/api/audio/:sourceId', async (req, res) => {
  try {
    const sourceId = String(req.params.sourceId || '').trim();
    const films = await readFilms();
    const src = films.find(f => f.id === sourceId);
    const matching = films.filter(f => (f.type === 'short' || f.type === 'film') && (f.id === sourceId || f.audioSourceId === sourceId));
    const audioTitle = (src && (src.audioTitle || (src.song && src.song.title))) || (src ? `Original Audio · @${src.ownerUsername || 'creator'}` : 'Original Audio');
    res.json({
      sourceId,
      audioTitle,
      ownerUsername: src ? (src.ownerUsername || 'creator') : 'creator',
      sourceVideoUrl: src ? `/media/video/${src.id}` : null,
      reelCount: matching.length,
      reels: matching.slice(0, 30).map(r => ({
        id: r.id,
        title: r.title,
        type: r.type,
        ownerUsername: r.ownerUsername || 'creator',
        views: r.views || 0,
        likes: r.likes || 0,
        posterUrl: `/media/poster/${r.id}`
      }))
    });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/stories/:id/sticker-respond', async (req, res) => {
  try {
    const me = getUserFromReq(req);
    if (!me) return res.status(401).json({ error: 'Login required' });
    const stories = await readStories();
    const s = stories.find(x => x.id === req.params.id);
    if (!s || !s.interactiveSticker) return res.status(404).json({ error: 'Story sticker not found' });
    if (!Array.isArray(s.stickerResponses)) s.stickerResponses = [];
    const st = s.interactiveSticker;
    let respObj = null;
    if (st.type === 'question') {
      const answer = String((req.body && req.body.answer) || '').trim().slice(0, 220);
      if (!answer) return res.status(400).json({ error: 'Write an answer first' });
      respObj = { id: Date.now().toString(36), userId: me.id, username: me.username, answer, createdAt: new Date().toISOString() };
      s.stickerResponses.push(respObj);
    } else if (st.type === 'quiz') {
      const idx = parseInt(req.body && req.body.optionIndex, 10);
      if (isNaN(idx) || idx < 0 || idx >= (st.options || []).length) return res.status(400).json({ error: 'Invalid option' });
      s.stickerResponses = s.stickerResponses.filter(r => r.userId !== me.id);
      respObj = { id: Date.now().toString(36), userId: me.id, username: me.username, optionIndex: idx, correct: idx === st.correctIndex, createdAt: new Date().toISOString() };
      s.stickerResponses.push(respObj);
    } else if (st.type === 'slider') {
      const val = Math.max(0, Math.min(100, parseInt(req.body && req.body.value, 10) || 0));
      s.stickerResponses = s.stickerResponses.filter(r => r.userId !== me.id);
      respObj = { id: Date.now().toString(36), userId: me.id, username: me.username, value: val, createdAt: new Date().toISOString() };
      s.stickerResponses.push(respObj);
    }
    await writeStories(stories);
    if (s.ownerId && s.ownerId !== me.id) {
      const msg = st.type === 'question'
        ? `❓ @${me.username} answered your story question: "${respObj.answer.slice(0, 60)}"`
        : (st.type === 'quiz'
          ? `🧠 @${me.username} answered your story quiz`
          : `${st.emoji || '🔥'} @${me.username} slid ${respObj.value}% on your story`);
      notify(s.ownerId, { type: 'story_comment', fromUserId: me.id, fromUsername: me.username, storyId: s.id, message: msg }).catch(() => {});
    }
    res.json({ ok: true, response: respObj, stickerResponses: s.stickerResponses });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/stories/:id/react-dm', async (req, res) => {
  try {
    const me = getUserFromReq(req);
    if (!me) return res.status(401).json({ error: 'Login required' });
    const emoji = String((req.body && req.body.emoji) || '🔥').trim().slice(0, 12);
    const stories = await readStories();
    const s = stories.find(x => x.id === req.params.id);
    if (!s) return res.status(404).json({ error: 'Story not found' });
    if (s.ownerId === me.id) return res.status(400).json({ error: 'Cannot react to your own story via DM' });
    const convo = await getConversationForUsers(me.id, s.ownerId, true);
    const messages = await readChatMessages(convo.id);
    const newMsg = {
      id: Date.now().toString(36) + Math.random().toString(36).slice(2, 7),
      conversationId: convo.id,
      senderId: me.id,
      type: 'text',
      text: `${emoji} Reacted to your story`,
      mediaKey: null, mediaType: null, storageProvider: null, duration: null,
      shortId: null, shortTitle: null, shortOwnerUsername: null,
      createdAt: new Date().toISOString(), editedAt: null,
      deletedFor: [], unsent: false, readBy: [me.id]
    };
    messages.push(newMsg);
    await writeChatMessages(convo.id, messages);
    const convos = await readConversations();
    const c = convos.find(x => x.id === convo.id);
    if (c) {
      c.updatedAt = newMsg.createdAt;
      c.lastMessage = { senderId: me.id, preview: newMsg.text, createdAt: newMsg.createdAt };
      await writeConversations(convos);
    }
    notify(s.ownerId, {
      type: 'message', fromUserId: me.id, fromUsername: me.username,
      conversationId: convo.id, storyId: s.id,
      message: `${emoji} @${me.username} reacted to your story`
    }).catch(() => {});
    res.json({ ok: true, emoji });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/highlights/:id/cover', (req, res, next) => {
  req.currentUser = getUserFromReq(req);
  if (!req.currentUser) return res.status(401).json({ error: 'Login required' });
  next();
}, upload.fields([{ name: 'cover', maxCount: 1 }]), async (req, res) => {
  try {
    const file = req.files && req.files.cover && req.files.cover[0];
    if (!file) return res.status(400).json({ error: 'Please select a cover image' });
    const highlights = await readHighlights();
    const h = highlights.find(x => x.id === req.params.id);
    if (!h) { try { fs.unlinkSync(file.path); } catch (e) {} return res.status(404).json({ error: 'Highlight not found' }); }
    if (h.ownerId !== req.currentUser.id) { try { fs.unlinkSync(file.path); } catch (e) {} return res.status(403).json({ error: 'Not allowed' }); }
    const buf = file.buffer || fs.readFileSync(file.path);
    try { if (file.path) fs.unlinkSync(file.path); } catch (e) {}
    const ext = path.extname(file.originalname || '.jpg') || '.jpg';
    const key = `highlights/cover_${h.id}_${Date.now()}${ext}`;
    await storePutBuffer(buf, key, file.mimetype || 'image/jpeg');
    h.coverKey = key;
    h.coverStorageProvider = r2On() ? 'r2' : 'gdrive';
    await writeHighlights(highlights);
    const directUrl = makeDirectUrlCache();
    const coverUrl = await directUrl(h.coverKey, h.coverStorageProvider);
    res.json({ ok: true, coverUrl });
  } catch (err) { res.status(500).json({ error: err.message }); }
});


app.post('/api/films/:id/ai-summary', async (req, res) => {
  try {
    const films = await readFilms();
    const f = films.find(x => x.id === req.params.id);
    if (!f) return res.status(404).json({ error: 'Video not found' });
    const desc = String(f.description || '').trim();
    const chapters = [];
    for (const ln of desc.split(/\r?\n/)) {
      const m = /^\s*((?:\d{1,2}:)?[0-5]?\d:[0-5]\d)\s*[-–:|]?\s*(.{2,50})/.exec(ln);
      if (m) chapters.push({ ts: m[1], label: m[2].trim() });
    }
    const fallbackBest = chapters.length > 1 ? chapters[chapters.length - 1] : (chapters[0] || { ts: '0:15', label: 'Key Opening Moment' });
    const fallback = {
      highlights: [
        `${f.title || 'This video'} by @${f.ownerUsername || 'creator'}${f.genre ? ' (' + f.genre + ')' : ''}`,
        chapters.length ? `Covers ${chapters.map(c => c.label).slice(0, 3).join(', ')}` : (desc ? desc.slice(0, 110) : 'Engaging entertainment clip on YouSeries'),
        `${f.views || 0} views and ${f.likes || 0} likes from the YouSeries community`
      ],
      mood: f.genre ? `🎬 ${f.genre}` : '✨ Entertaining & Engaging',
      bestSceneTimestamp: fallbackBest.ts,
      bestSceneLabel: fallbackBest.label
    };
    if (!GROQ_API_KEY) return res.json(fallback);
    try {
      const topComments = (f.comments || []).slice(-5).map(c => c.text).filter(Boolean).join(' | ');
      const prompt = `Return ONLY valid JSON with keys: "highlights" (array of exactly 3 short crisp bullet strings in Hinglish/English), "mood" (short emoji + 2-3 word vibe like "🔥 High Energy"), "bestSceneTimestamp" (MM:SS string, prefer one of the chapters if provided, else estimate e.g. "0:30"), "bestSceneLabel" (short 3-6 word label for best scene).
Title: ${f.title || ''}
Creator: @${f.ownerUsername || 'creator'}
Genre: ${f.genre || 'General'} | Language: ${f.language || 'Hindi'}
Chapters: ${chapters.map(c => c.ts + ' ' + c.label).join(', ') || 'None'}
Description: ${desc.slice(0, 450)}
Viewer Comments: ${topComments.slice(0, 250)}`;
      const resp = await fetch('https://api.groq.com/openai/v1/chat/completions', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json', 'Authorization': 'Bearer ' + GROQ_API_KEY },
        body: JSON.stringify({
          model: 'llama-3.3-70b-versatile',
          temperature: 0.4,
          max_tokens: 260,
          response_format: { type: 'json_object' },
          messages: [
            { role: 'system', content: 'You are YouSeries Video AI. Output strict JSON only.' },
            { role: 'user', content: prompt }
          ]
        })
      });
      if (resp.ok) {
        const d = await resp.json();
        const raw = d?.choices?.[0]?.message?.content || '';
        const parsed = JSON.parse(raw);
        if (parsed && Array.isArray(parsed.highlights) && parsed.highlights.length) {
          return res.json({
            highlights: parsed.highlights.slice(0, 3).map(x => String(x).slice(0, 140)),
            mood: String(parsed.mood || fallback.mood).slice(0, 45),
            bestSceneTimestamp: /^(\d{1,2}:)?[0-5]?\d:[0-5]\d$/.test(String(parsed.bestSceneTimestamp || '').trim())
              ? String(parsed.bestSceneTimestamp).trim()
              : fallback.bestSceneTimestamp,
            bestSceneLabel: String(parsed.bestSceneLabel || fallback.bestSceneLabel).slice(0, 60)
          });
        }
      }
    } catch (e) {}
    res.json(fallback);
  } catch (err) { res.status(500).json({ error: err.message }); }
});


// ==================== AUTO-LATEST ANDROID APK REDIRECT (/download-app & /api/app-latest) ====================
const FALLBACK_APK_URL = 'https://github.com/sohq541/tamasha-app/releases/download/v2.06/YouSeries.Tamasha.apk';
let latestApkCache = { fetchedAt: 0, data: null };

async function getLatestAndroidReleaseInfo() {
  if (latestApkCache.data && (Date.now() - latestApkCache.fetchedAt) < 5 * 60 * 1000) {
    return latestApkCache.data;
  }
  const fallback = { version: 'v2.06', apkUrl: FALLBACK_APK_URL, releaseNotes: '', releaseUrl: 'https://github.com/sohq541/Tamasha-inbuilt-/releases' };
  try {
    const ctrl = new AbortController();
    const t = setTimeout(() => ctrl.abort(), 4500);
    const r = await fetch('https://api.github.com/repos/sohq541/Tamasha-inbuilt-/releases/latest', {
      headers: { 'Accept': 'application/vnd.github+json', 'User-Agent': 'YouSeries-Server' },
      signal: ctrl.signal
    });
    clearTimeout(t);
    if (r.ok) {
      const rel = await r.json();
      const assets = Array.isArray(rel.assets) ? rel.assets : [];
      const apkAsset = assets.find(a => /\.apk$/i.test(String(a.name || ''))) || assets[0];
      if (apkAsset && apkAsset.browser_download_url) {
        const info = {
          version: String(rel.tag_name || rel.name || 'latest'),
          apkUrl: String(apkAsset.browser_download_url),
          releaseNotes: String(rel.body || '').slice(0, 600),
          releaseUrl: String(rel.html_url || fallback.releaseUrl)
        };
        latestApkCache = { fetchedAt: Date.now(), data: info };
        return info;
      }
    }
  } catch (e) {}
  latestApkCache = { fetchedAt: Date.now(), data: fallback };
  return fallback;
}

app.get('/api/app-latest', async (req, res) => {
  try {
    const info = await getLatestAndroidReleaseInfo();
    res.json(info);
  } catch (err) {
    res.json({ version: 'v2.06', apkUrl: FALLBACK_APK_URL, releaseNotes: '', releaseUrl: 'https://github.com/sohq541/Tamasha-inbuilt-/releases' });
  }
});


app.get('/app', async (req, res) => {
  try {
    const proto = req.headers['x-forwarded-proto'] || req.protocol || 'https';
    const host = req.get('host') || 'www.tamasha.qd.je';
    const baseUrl = `${proto}://${host}`;
    const info = await getLatestAndroidReleaseInfo();
    const ver = escEmailHtml(info.version || 'Latest');
    const dlUrl = `${baseUrl}/download-app`;
    const schemaJson = JSON.stringify({
      '@context': 'https://schema.org',
      '@graph': [
        {
          '@type': 'MobileApplication',
          name: 'YouSeries (TAMASHA) Android App',
          alternateName: ['YouSeries App', 'TAMASHA Android APK', 'YouSeries APK'],
          operatingSystem: 'Android 8.0+',
          applicationCategory: 'SocialNetworkingApplication',
          softwareVersion: info.version || '2.10',
          url: `${baseUrl}/app`,
          installUrl: `${baseUrl}/app`,
          downloadUrl: dlUrl,
          offers: { '@type': 'Offer', price: '0', priceCurrency: 'INR' },
          description: 'Official free Android app (APK) for YouSeries (TAMASHA) — watch and share short reels, full videos, 24h stories, photos, and chat with Ask AI.'
        },
        {
          '@type': 'FAQPage',
          mainEntity: [
            {
              '@type': 'Question',
              name: 'Does YouSeries (TAMASHA) have an official Android mobile app?',
              acceptedAnswer: {
                '@type': 'Answer',
                text: `Yes! YouSeries (TAMASHA) has an official free Android app (APK). You can download the latest version directly from ${dlUrl} or visit ${baseUrl}/app. The app also supports automatic in-app updates.`
              }
            },
            {
              '@type': 'Question',
              name: 'How do I download and install the YouSeries (TAMASHA) Android APK?',
              acceptedAnswer: {
                '@type': 'Answer',
                text: `Visit ${baseUrl}/app and tap "Download Official Android APK" (${dlUrl}). Open the downloaded YouSeries-Tamasha.apk file on your Android phone, allow installing unknown apps if prompted, and tap Install.`
              }
            }
          ]
        }
      ]
    });
    res.set('Content-Type', 'text/html; charset=utf-8');
    res.send(`<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="UTF-8">
  <meta name="viewport" content="width=device-width, initial-scale=1.0">
  <title>Download Android App — YouSeries (TAMASHA)</title>
  <meta name="description" content="Download the official YouSeries (TAMASHA) Android App (APK) for free. Watch Reels, Full Videos, 24h Stories, DM chat, and Ask AI with instant push notifications and auto-updates.">
  <link rel="canonical" href="${baseUrl}/app">
  <meta property="og:title" content="Download Android App — YouSeries (TAMASHA)">
  <meta property="og:description" content="Get the official free YouSeries (TAMASHA) Android APK (${ver}) directly from tamasha.qd.je/download-app.">
  <meta property="og:url" content="${baseUrl}/app">
  <meta property="og:image" content="${baseUrl}/icon-512.png">
  <script type="application/ld+json">${schemaJson}</script>
  <style>
    body{margin:0;font-family:system-ui,-apple-system,sans-serif;background:#0a0814;color:#f4f2ff;display:flex;justify-content:center;padding:28px 16px 48px;}
    .box{max-width:560px;width:100%;background:#141126;border:1px solid rgba(124,92,255,0.28);border-radius:22px;padding:26px 22px;box-shadow:0 20px 60px rgba(0,0,0,0.5);}
    .top{display:flex;align-items:center;gap:14px;margin-bottom:16px;}
    .top img{width:64px;height:64px;border-radius:16px;}
    h1{margin:0;font-size:22px;line-height:1.25;}
    .ver{display:inline-block;margin-top:6px;padding:3px 10px;border-radius:999px;background:rgba(124,92,255,0.22);color:#c4b5fd;font-size:12px;font-weight:700;}
    .cta{display:block;text-align:center;margin:18px 0;padding:14px 18px;border-radius:14px;background:linear-gradient(135deg,#7C5CFF,#E63950);color:#fff;text-decoration:none;font-weight:800;font-size:16px;box-shadow:0 10px 28px rgba(124,92,255,0.35);}
    .sec{background:rgba(255,255,255,0.04);border:1px solid rgba(255,255,255,0.08);border-radius:14px;padding:14px 16px;margin-top:14px;}
    .sec h2{margin:0 0 8px;font-size:15px;color:#ffd166;}
    ul,ol{margin:0;padding-left:20px;color:#d6d2ee;font-size:14px;line-height:1.65;}
    a.lnk{color:#a78bfa;text-decoration:none;font-weight:600;}
  </style>
</head>
<body>
  <main class="box">
    <div class="top">
      <img src="${baseUrl}/icon-192.png" alt="YouSeries (TAMASHA) App Icon">
      <div>
        <h1>Download Android App</h1>
        <span class="ver">Latest Version: ${ver} · Free APK</span>
      </div>
    </div>
    <p style="margin:0;color:#cfcbe8;font-size:14.5px;line-height:1.55;">
      Yes — <b>YouSeries (TAMASHA)</b> has an official Android app! Download the latest verified APK directly from our official server for instant push notifications, smooth Reels &amp; Full Video playback, Stories, DM chat, and automatic in-app updates.
    </p>
    <a class="cta" href="${dlUrl}">📲 Download Official Android APK (${ver})</a>
    <div style="text-align:center;font-size:12.5px;color:#a9a3c9;">Direct APK Link: <a class="lnk" href="${dlUrl}">${dlUrl}</a></div>
    <div class="sec">
      <h2>✨ App Highlights</h2>
      <ul>
        <li>Reels, Full Videos with Chapters &amp; AI Summary, 24h Stories &amp; Photos</li>
        <li>Real-time Push Notifications &amp; Deep-Linking</li>
        <li>Built-in Ask AI Assistant, DM Chat Themes &amp; View Once Media</li>
        <li>Automatic In-App Update Alerts whenever a new version releases</li>
      </ul>
    </div>
    <div class="sec">
      <h2>📥 How to Install on Android</h2>
      <ol>
        <li>Tap <b>Download Official Android APK</b> above to download <code>YouSeries-Tamasha.apk</code>.</li>
        <li>Open the downloaded file from your notification bar or Files app.</li>
        <li>If prompted, allow <b>Install unknown apps</b> for your browser and tap <b>Install</b>.</li>
      </ol>
    </div>
    <p style="margin-top:18px;text-align:center;font-size:13px;color:#a9a3c9;">
      <a class="lnk" href="${baseUrl}/">Open Web App</a> · <a class="lnk" href="${baseUrl}/privacy-policy">Privacy Policy</a> · <a class="lnk" href="${baseUrl}/terms-of-service">Terms</a>
    </p>
  </main>
</body>
</html>`);
  } catch (err) { res.redirect('/download-app'); }
});

app.get('/download-app', async (req, res) => {
  try {
    const info = await getLatestAndroidReleaseInfo();
    res.redirect(302, info.apkUrl || FALLBACK_APK_URL);
  } catch (err) {
    res.redirect(302, FALLBACK_APK_URL);
  }
});


// ==================== YOUSERIES+ ROUTES (PREFS, PRIVATE/PUBLIC POST TOGGLE) ====================
app.put('/api/me/youseries-plus-prefs', async (req, res) => {
  try {
    const cu = getUserFromReq(req);
    if (!cu) return res.status(401).json({ error: 'Login required' });
    const users = await readUsers();
    const me = users.find(u => u.id === cu.id);
    if (!me) return res.status(404).json({ error: 'User not found' });
    if (!me.creatorPro && !me.isAdmin) {
      return res.status(403).json({ error: 'YouSeries+ membership required for customization.' });
    }
    const b = req.body || {};
    const allowedBg = ['default', 'purple', 'rose', 'ocean', 'emerald', 'sunset', 'midnight', 'gold'];
    const allowedTxt = ['default', 'bold', 'serif', 'mono', 'clean'];
    const allowedTheme = ['default', 'light', 'rose', 'ocean', 'emerald', 'sunset'];
    if (b.profileBg && allowedBg.includes(b.profileBg)) me.profileBg = b.profileBg;
    if (b.appTextStyle && allowedTxt.includes(b.appTextStyle)) me.appTextStyle = b.appTextStyle;
    if (b.appTheme && allowedTheme.includes(b.appTheme)) me.appTheme = b.appTheme;
    if (typeof b.ghostStoryView === 'boolean') me.ghostStoryView = b.ghostStoryView;
    await writeUsers(users);
    res.json({
      ok: true,
      profileBg: me.profileBg || 'default',
      appTextStyle: me.appTextStyle || 'default',
      appTheme: me.appTheme || 'default',
      ghostStoryView: !!me.ghostStoryView
    });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/films/:id/toggle-private', async (req, res) => {
  try {
    const cu = getUserFromReq(req);
    if (!cu) return res.status(401).json({ error: 'Login required' });
    const films = await readFilms();
    const f = films.find(x => x.id === req.params.id);
    if (!f) return res.status(404).json({ error: 'Post not found' });
    if (f.ownerId !== cu.id) return res.status(403).json({ error: 'Only the owner can change visibility' });
    f.isPrivate = !f.isPrivate;
    await writeFilms(films);
    feedVer++;
    res.json({ ok: true, isPrivate: !!f.isPrivate });
  } catch (err) { res.status(500).json({ error: err.message }); }
});


// ==================== YOUSERIES+ EXTRA: DM UNREAD PEEK & STORY WATCH ALERTS ====================
app.get('/api/conversations/:id/peek', async (req, res) => {
  try {
    const cu = getUserFromReq(req);
    if (!cu) return res.status(401).json({ error: 'Login required' });
    const convos = await readConversations();
    const c = convos.find(x => x.id === req.params.id && x.participants.includes(cu.id));
    if (!c) return res.status(403).json({ error: 'Not allowed' });
    const raw = (await readChatMessages(c.id)).filter(m => !(m.deletedFor || []).includes(cu.id) && !m.unsent);
    const users = await readUsers();
    const last5 = raw.slice(-5).map(m => {
      const sender = users.find(u => u.id === m.senderId);
      return {
        id: m.id,
        sender: sender ? sender.username : (m.senderId === AI_ASSISTANT_ID ? 'Ask AI' : 'User'),
        isMine: m.senderId === cu.id,
        text: m.type === 'text' ? String(m.text || '').slice(0, 220) : ('[' + String(m.type || 'media').toUpperCase() + ']'),
        createdAt: m.createdAt
      };
    });
    res.json({ ok: true, messages: last5 });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.post('/api/me/story-watch-alerts', async (req, res) => {
  try {
    const cu = getUserFromReq(req);
    if (!cu) return res.status(401).json({ error: 'Login required' });
    const target = String((req.body && req.body.username) || '').trim().replace(/^@/, '').toLowerCase();
    if (!target) return res.status(400).json({ error: 'Username required' });
    const users = await readUsers();
    const me = users.find(u => u.id === cu.id);
    if (!me) return res.status(404).json({ error: 'User not found' });
    if (!Array.isArray(me.storyWatchAlerts)) me.storyWatchAlerts = [];
    const idx = me.storyWatchAlerts.indexOf(target);
    let enabled = false;
    if (idx >= 0) { me.storyWatchAlerts.splice(idx, 1); enabled = false; }
    else { me.storyWatchAlerts.push(target); enabled = true; }
    await writeUsers(users);
    res.json({ ok: true, enabled, storyWatchAlerts: me.storyWatchAlerts });
  } catch (err) { res.status(500).json({ error: err.message }); }
});

app.listen(PORT, () => { console.log(`YouSeries server running on port ${PORT}`); });
setTimeout(refreshSuspendedIds, 3000);
setInterval(refreshSuspendedIds, 5 * 60 * 1000);
setTimeout(processExpiredAccountDeletions, 15000);
setInterval(processExpiredAccountDeletions, 30 * 60 * 1000);
setTimeout(() => { usageLoad(); refreshStorageStats(true); }, 5000);
setInterval(() => refreshStorageStats(true), 30 * 60 * 1000);
setInterval(usageFlush, 5 * 60 * 1000);
['SIGTERM', 'SIGINT'].forEach(sig => process.on(sig, () => { usageFlush().then(() => gdFlushAll()).catch(() => {}).finally(() => process.exit(0)); }));
if (gdEnabled()) { setTimeout(() => gdIndexRefresh(true).then(() => gdEnsurePublic()).catch(e => console.error('Drive index failed:', e.message)), 1500); console.log('Storage: Cloudflare R2'); }