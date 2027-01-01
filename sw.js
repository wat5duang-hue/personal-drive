/* Service Worker สำหรับ:
 * 1) อัปโหลดพื้นหลัง (Background Fetch)
 * 2) Virtual Media Stream (/__stream__/...) สำหรับสตรีมและดาวน์โหลดไฟล์ขนาดใหญ่โดยไม่ต้องล็อกอิน Google
 * ไม่แคชไฟล์หน้าเว็บ และไม่ดัก fetch ของ API อื่นเพื่อป้องกันโค้ดเก่าค้างแคช
 */
'use strict';

const BG_DB_NAME = 'pdrive_bg_uploads_v1';
const BG_STORE_NAME = 'jobs';
const ICON_URL = './icon-192.png';

// เก็บ accessToken และแคชบล็อกวิดีโอสำหรับสตรีมใน RAM ของ Service Worker เท่านั้น (ห้ามบันทึกลง IndexedDB/Cache)
const STREAM_CHUNK_SIZE = 2 * 1024 * 1024; // 2 MB ต่อบล็อก (เริ่มเล่นไวและกรอเวลาไว)
const STREAM_PREFETCH_AHEAD = 3; // โหลดล่วงหน้า 3 บล็อก (6 MB)
const STREAM_MAX_CACHE_CHUNKS = 12; // เก็บสูงสุด 12 บล็อก (24 MB) แบบ LRU
const STREAM_MAX_CONCURRENT_PREFETCH = 2; // จำกัดโหลดล่วงหน้าไม่เกิน 2 คำขอพร้อมกัน

const streamSessions = new Map();
const chunkCache = new Map(); // "streamKey:blockIdx" -> { bytes, lastUsedAt, streamKey }
const inFlightChunks = new Map(); // "streamKey:blockIdx" -> { promise, controller, streamKey }
let activePrefetchCount = 0;
const prefetchQueue = [];

function evictChunksForStream(streamKey) {
  const keyStr = String(streamKey || '');
  if (!keyStr) return;
  chunkCache.forEach(function (val, key) {
    if (val && val.streamKey === keyStr) {
      chunkCache.delete(key);
    }
  });
  inFlightChunks.forEach(function (val, key) {
    if (val && val.streamKey === keyStr) {
      try { val.controller.abort(); } catch (err) {}
      inFlightChunks.delete(key);
    }
  });
  for (let i = prefetchQueue.length - 1; i >= 0; i--) {
    if (prefetchQueue[i] && prefetchQueue[i].streamKey === keyStr) {
      prefetchQueue.splice(i, 1);
    }
  }
}

function clearAllStreamChunks() {
  inFlightChunks.forEach(function (val) {
    if (val && val.controller) {
      try { val.controller.abort(); } catch (err) {}
    }
  });
  inFlightChunks.clear();
  prefetchQueue.length = 0;
  chunkCache.clear();
}

function pruneGlobalChunkCache() {
  while (chunkCache.size > STREAM_MAX_CACHE_CHUNKS) {
    let oldestKey = null;
    let oldestTs = Infinity;
    chunkCache.forEach(function (val, key) {
      const ts = val ? val.lastUsedAt : 0;
      if (ts < oldestTs) {
        oldestTs = ts;
        oldestKey = key;
      }
    });
    if (oldestKey === null) break;
    chunkCache.delete(oldestKey);
  }
}

function pruneExpiredStreams() {
  const now = Date.now();
  streamSessions.forEach(function (val, key) {
    if (!val || now >= val.expiresAt) {
      streamSessions.delete(key);
      evictChunksForStream(key);
    }
  });
}

function delayMs(ms) {
  return new Promise(function (resolve) { setTimeout(resolve, ms); });
}

function fetchDriveBlock(session, streamKey, blockIdx, isPrefetch) {
  const cacheKey = streamKey + ':' + blockIdx;
  const cached = chunkCache.get(cacheKey);
  if (cached && cached.bytes) {
    cached.lastUsedAt = Date.now();
    return Promise.resolve(cached.bytes);
  }

  const existing = inFlightChunks.get(cacheKey);
  if (existing && existing.promise) {
    return existing.promise;
  }

  const blockStart = blockIdx * STREAM_CHUNK_SIZE;
  const blockEnd = Math.min(session.size - 1, blockStart + STREAM_CHUNK_SIZE - 1);
  if (blockStart > blockEnd || blockStart < 0) {
    return Promise.reject(new Error('Block out of range'));
  }

  const controller = new AbortController();
  const driveUrl = 'https://www.googleapis.com/drive/v3/files/' + encodeURIComponent(session.fileId) + '?alt=media';

  async function doFetch(attempt) {
    let resp;
    try {
      resp = await fetch(driveUrl, {
        method: 'GET',
        mode: 'cors',
        credentials: 'omit',
        headers: {
          Authorization: 'Bearer ' + session.accessToken,
          Range: 'bytes=' + blockStart + '-' + blockEnd
        },
        signal: controller.signal
      });
    } catch (err) {
      if (err && err.name === 'AbortError') throw err;
      if (attempt < 1) {
        await delayMs(400);
        return doFetch(attempt + 1);
      }
      throw err;
    }

    if (resp.status === 401) {
      const authErr = new Error('Unauthorized stream');
      authErr.status = 401;
      throw authErr;
    }

    if (resp.status >= 500 && attempt < 1) {
      await delayMs(400);
      return doFetch(attempt + 1);
    }

    if (!resp.ok && resp.status !== 206) {
      const httpErr = new Error('Upstream HTTP ' + resp.status);
      httpErr.status = resp.status;
      throw httpErr;
    }

    const buf = await resp.arrayBuffer();
    const bytes = new Uint8Array(buf);
    if (!streamSessions.has(streamKey)) {
      throw new Error('Stream closed');
    }
    chunkCache.set(cacheKey, {
      bytes: bytes,
      lastUsedAt: Date.now(),
      streamKey: streamKey
    });
    pruneGlobalChunkCache();
    return bytes;
  }

  const promise = doFetch(0).finally(function () {
    const cur = inFlightChunks.get(cacheKey);
    if (cur && cur.promise === promise) {
      inFlightChunks.delete(cacheKey);
    }
  });

  inFlightChunks.set(cacheKey, {
    promise: promise,
    controller: controller,
    streamKey: streamKey,
    isPrefetch: Boolean(isPrefetch)
  });

  return promise;
}

function drainPrefetchQueue() {
  while (activePrefetchCount < STREAM_MAX_CONCURRENT_PREFETCH && prefetchQueue.length > 0) {
    const task = prefetchQueue.shift();
    if (!task) continue;
    const session = streamSessions.get(task.streamKey);
    if (!session || Date.now() >= session.expiresAt) continue;
    const cacheKey = task.streamKey + ':' + task.blockIdx;
    if (chunkCache.has(cacheKey) || inFlightChunks.has(cacheKey)) continue;

    activePrefetchCount++;
    fetchDriveBlock(session, task.streamKey, task.blockIdx, true)
      .catch(function () {})
      .finally(function () {
        activePrefetchCount = Math.max(0, activePrefetchCount - 1);
        drainPrefetchQueue();
      });
  }
}

function schedulePrefetch(session, streamKey, nextBlockIdx) {
  if (!session || !session.size) return;
  const totalBlocks = Math.ceil(session.size / STREAM_CHUNK_SIZE);
  const lastBlock = Math.min(totalBlocks - 1, nextBlockIdx + STREAM_PREFETCH_AHEAD - 1);
  for (let b = nextBlockIdx; b <= lastBlock; b++) {
    const cacheKey = streamKey + ':' + b;
    if (chunkCache.has(cacheKey) || inFlightChunks.has(cacheKey)) continue;
    const alreadyQueued = prefetchQueue.some(function (t) {
      return t.streamKey === streamKey && t.blockIdx === b;
    });
    if (!alreadyQueued) {
      prefetchQueue.push({ streamKey: streamKey, blockIdx: b });
    }
  }
  drainPrefetchQueue();
}

function openBgDb() {
  return new Promise(function (resolve, reject) {
    if (typeof indexedDB === 'undefined') {
      reject(new Error('IndexedDB not available'));
      return;
    }
    const req = indexedDB.open(BG_DB_NAME, 1);
    req.onupgradeneeded = function (event) {
      const db = event.target.result;
      if (!db.objectStoreNames.contains(BG_STORE_NAME)) {
        db.createObjectStore(BG_STORE_NAME, { keyPath: 'id' });
      }
    };
    req.onsuccess = function () { resolve(req.result); };
    req.onerror = function () { reject(req.error || new Error('IndexedDB open failed')); };
  });
}

function dbGet(id) {
  return openBgDb().then(function (db) {
    return new Promise(function (resolve, reject) {
      const tx = db.transaction(BG_STORE_NAME, 'readonly');
      const req = tx.objectStore(BG_STORE_NAME).get(id);
      req.onsuccess = function () { resolve(req.result || null); };
      req.onerror = function () { reject(req.error); };
      tx.oncomplete = function () { db.close(); };
    });
  }).catch(function () { return null; });
}

function dbPut(record) {
  return openBgDb().then(function (db) {
    return new Promise(function (resolve, reject) {
      const tx = db.transaction(BG_STORE_NAME, 'readwrite');
      const req = tx.objectStore(BG_STORE_NAME).put(record);
      req.onsuccess = function () { resolve(record); };
      req.onerror = function () { reject(req.error); };
      tx.oncomplete = function () { db.close(); };
    });
  }).catch(function () { return null; });
}

function dbDelete(id) {
  return openBgDb().then(function (db) {
    return new Promise(function (resolve, reject) {
      const tx = db.transaction(BG_STORE_NAME, 'readwrite');
      const req = tx.objectStore(BG_STORE_NAME).delete(id);
      req.onsuccess = function () { resolve(true); };
      req.onerror = function () { reject(req.error); };
      tx.oncomplete = function () { db.close(); };
    });
  }).catch(function () { return false; });
}

function notifyWindowClients(payload) {
  return self.clients.matchAll({ type: 'window', includeUncontrolled: true }).then(function (clients) {
    clients.forEach(function (client) {
      try {
        client.postMessage(payload);
      } catch (err) {}
    });
  }).catch(function () {});
}

self.addEventListener('install', function () {
  self.skipWaiting();
});

self.addEventListener('activate', function (event) {
  event.waitUntil(self.clients.claim());
});

self.addEventListener('message', function (event) {
  const data = event && event.data;
  if (!data || typeof data.type !== 'string') return;

  if (data.type === 'REGISTER_STREAM') {
    pruneExpiredStreams();
    if (data.streamKey && data.fileId && data.accessToken) {
      streamSessions.set(String(data.streamKey), {
        fileId: String(data.fileId),
        accessToken: String(data.accessToken),
        mimeType: String(data.mimeType || 'application/octet-stream'),
        name: String(data.name || 'file'),
        size: Number(data.size) || 0,
        expiresAt: Number(data.expiresAt) || (Date.now() + 50 * 60 * 1000)
      });
    }
    if (event.ports && event.ports[0]) {
      event.ports[0].postMessage({ ok: true });
    }
    return;
  }

  if (data.type === 'PING_STREAM') {
    pruneExpiredStreams();
    if (data.streamKey && !streamSessions.has(String(data.streamKey)) && data.fileId && data.accessToken) {
      streamSessions.set(String(data.streamKey), {
        fileId: String(data.fileId),
        accessToken: String(data.accessToken),
        mimeType: String(data.mimeType || 'application/octet-stream'),
        name: String(data.name || 'file'),
        size: Number(data.size) || 0,
        expiresAt: Number(data.expiresAt) || (Date.now() + 50 * 60 * 1000)
      });
    }
    if (event.ports && event.ports[0]) {
      event.ports[0].postMessage({ ok: true });
    }
    return;
  }

  if (data.type === 'REMOVE_STREAM') {
    if (data.streamKey) {
      const k = String(data.streamKey);
      streamSessions.delete(k);
      evictChunksForStream(k);
    }
    if (event.ports && event.ports[0]) {
      event.ports[0].postMessage({ ok: true });
    }
    return;
  }

  if (data.type === 'CLEAR_STREAMS') {
    streamSessions.clear();
    clearAllStreamChunks();
    if (event.ports && event.ports[0]) {
      event.ports[0].postMessage({ ok: true });
    }
  }
});

self.addEventListener('fetch', function (event) {
  const req = event.request;
  if (!req || req.method !== 'GET') return;

  let url;
  try {
    url = new URL(req.url);
  } catch (err) {
    return;
  }

  const marker = '/__stream__/';
  const idx = url.pathname.indexOf(marker);
  if (idx === -1) return; // ไม่ยุ่งกับไฟล์หน้าเว็บหรือ API อื่นเด็ดขาด

  const rest = url.pathname.slice(idx + marker.length);
  const slashIdx = rest.indexOf('/');
  if (slashIdx === -1) {
    event.respondWith(new Response('Invalid stream path', { status: 400 }));
    return;
  }

  const streamKey = decodeURIComponent(rest.slice(0, slashIdx));
  const fileId = decodeURIComponent(rest.slice(slashIdx + 1));
  const isDownload = url.searchParams.get('download') === '1';

  event.respondWith(handleDriveStreamRequest(req, streamKey, fileId, isDownload));
});

async function handleDriveStreamRequest(request, streamKey, fileId, isDownload) {
  pruneExpiredStreams();
  const session = streamSessions.get(streamKey);
  if (!session || session.fileId !== fileId || Date.now() >= session.expiresAt) {
    return new Response('Stream expired', { status: 401 });
  }

  const rangeHeader = request.headers.get('Range') || request.headers.get('range');
  const isMedia = /^(video|audio)\//i.test(session.mimeType || '');

  // โหมดวิดีโอ/เสียง: ใช้ Aligned 2 MB Chunk Cache + Read-Ahead Prefetch 6 MB ใน RAM เพื่อให้เล่นลื่นไม่กระตุก
  if (!isDownload && isMedia && rangeHeader && session.size > 0) {
    const rm = rangeHeader.match(/bytes=(\d*)-(\d*)/i);
    if (rm) {
      const total = session.size;
      let start = rm[1] !== '' ? parseInt(rm[1], 10) : 0;
      let reqEnd = rm[2] !== '' ? parseInt(rm[2], 10) : (total - 1);
      if (rm[1] === '' && rm[2] !== '') {
        const suffix = parseInt(rm[2], 10);
        start = Math.max(0, total - suffix);
        reqEnd = total - 1;
      }
      reqEnd = Math.min(reqEnd, total - 1);

      if (isNaN(start) || isNaN(reqEnd) || start < 0 || start >= total || start > reqEnd) {
        return new Response('Range Not Satisfiable', {
          status: 416,
          headers: { 'Content-Range': 'bytes */' + total }
        });
      }

      const blockIdx = Math.floor(start / STREAM_CHUNK_SIZE);
      const blockStart = blockIdx * STREAM_CHUNK_SIZE;
      const blockEnd = Math.min(total - 1, blockStart + STREAM_CHUNK_SIZE - 1);
      const sliceEnd = Math.min(reqEnd, blockEnd);

      let blockBytes;
      try {
        blockBytes = await fetchDriveBlock(session, streamKey, blockIdx, false);
      } catch (err) {
        if (err && err.status === 401) {
          return new Response('Stream expired', { status: 401 });
        }
        return new Response('Upstream stream error', { status: 502 });
      }

      // สั่งโหลดล่วงหน้า 3 บล็อกถัดไป (6 MB) ทันทีโดยไม่บล็อกคำตอบปัจจุบัน
      schedulePrefetch(session, streamKey, blockIdx + 1);

      const relStart = start - blockStart;
      const maxAvailable = blockBytes.byteLength;
      const safeRelEnd = Math.min(maxAvailable, sliceEnd - blockStart + 1);
      if (relStart >= safeRelEnd) {
        return new Response('Upstream range mismatch', { status: 502 });
      }
      const bodySlice = blockBytes.subarray(relStart, safeRelEnd);
      const actualEnd = start + bodySlice.byteLength - 1;

      return new Response(bodySlice, {
        status: 206,
        headers: {
          'Content-Type': session.mimeType || 'video/mp4',
          'Content-Range': 'bytes ' + start + '-' + actualEnd + '/' + total,
          'Content-Length': String(bodySlice.byteLength),
          'Accept-Ranges': 'bytes',
          'Cache-Control': 'private, max-age=600'
        }
      });
    }
  }

  // กรณีดาวน์โหลด (?download=1), รูปภาพ, PDF หรือไม่มี Range: สตรีมตรงไม่กิน RAM
  const headers = new Headers();
  headers.set('Authorization', 'Bearer ' + session.accessToken);
  if (rangeHeader) {
    headers.set('Range', rangeHeader);
  }

  const driveUrl = 'https://www.googleapis.com/drive/v3/files/' + encodeURIComponent(fileId) + '?alt=media';
  let upstream;
  try {
    upstream = await fetch(driveUrl, {
      method: 'GET',
      mode: 'cors',
      credentials: 'omit',
      headers: headers
    });
  } catch (err) {
    return new Response('Upstream stream error', { status: 502 });
  }

  const outHeaders = new Headers();
  const upType = upstream.headers.get('Content-Type') || '';
  outHeaders.set('Content-Type', upType || session.mimeType || 'application/octet-stream');
  outHeaders.set('Accept-Ranges', 'bytes');
  outHeaders.set('Cache-Control', 'private, no-store');

  if (upstream.status === 206) {
    const upRange = upstream.headers.get('Content-Range');
    if (upRange) {
      outHeaders.set('Content-Range', upRange);
      const m = upRange.match(/bytes\s+(\d+)-(\d+)\/(\d+|\*)/i);
      if (m) {
        const s = parseInt(m[1], 10);
        const e = parseInt(m[2], 10);
        if (!isNaN(s) && !isNaN(e) && e >= s) {
          outHeaders.set('Content-Length', String(e - s + 1));
        }
      }
    } else if (rangeHeader && session.size > 0) {
      const rm = rangeHeader.match(/bytes=(\d*)-(\d*)/i);
      if (rm) {
        const total = session.size;
        let start = rm[1] !== '' ? parseInt(rm[1], 10) : 0;
        let end = rm[2] !== '' ? parseInt(rm[2], 10) : (total - 1);
        if (rm[1] === '' && rm[2] !== '') {
          const suffix = parseInt(rm[2], 10);
          start = Math.max(0, total - suffix);
          end = total - 1;
        }
        end = Math.min(end, total - 1);
        if (start >= 0 && start <= end) {
          outHeaders.set('Content-Range', 'bytes ' + start + '-' + end + '/' + total);
          outHeaders.set('Content-Length', String(end - start + 1));
        }
      }
    }
    const upLen206 = upstream.headers.get('Content-Length');
    if (upLen206 && !outHeaders.has('Content-Length')) {
      outHeaders.set('Content-Length', upLen206);
    }
  } else if (upstream.status === 200) {
    const upLen = upstream.headers.get('Content-Length');
    if (upLen) {
      outHeaders.set('Content-Length', upLen);
    } else if (session.size > 0) {
      outHeaders.set('Content-Length', String(session.size));
    }
  }

  if (isDownload) {
    const safeName = session.name || 'file';
    outHeaders.set('Content-Disposition', "attachment; filename*=UTF-8''" + encodeURIComponent(safeName));
  }

  return new Response(upstream.body, {
    status: upstream.status,
    statusText: upstream.statusText,
    headers: outHeaders
  });
}

self.addEventListener('backgroundfetchsuccess', function (event) {
  const bgFetch = event.registration;
  event.waitUntil(
    (async function () {
      const existing = await dbGet(bgFetch.id);
      const fileCount = existing && Array.isArray(existing.fileNames) ? existing.fileNames.length : 0;
      const countLabel = fileCount > 0 ? ' (' + fileCount + ' ไฟล์)' : '';

      if (existing) {
        existing.status = 'done';
        existing.updatedAt = Date.now();
        await dbPut(existing);
      }

      if (typeof event.updateUI === 'function') {
        try {
          await event.updateUI({
            title: 'สำรองข้อมูลเสร็จสิ้น' + countLabel,
            icons: [{ src: ICON_URL, sizes: '192x192', type: 'image/png' }]
          });
        } catch (err) {}
      }

      await notifyWindowClients({
        type: 'BG_UPLOAD_EVENT',
        event: 'success',
        id: bgFetch.id
      });
    })()
  );
});

self.addEventListener('backgroundfetchfail', function (event) {
  const bgFetch = event.registration;
  event.waitUntil(
    (async function () {
      const existing = await dbGet(bgFetch.id);
      if (existing) {
        existing.status = 'error';
        existing.failureReason = bgFetch.failureReason || '';
        existing.updatedAt = Date.now();
        await dbPut(existing);
      }

      if (typeof event.updateUI === 'function') {
        try {
          await event.updateUI({
            title: 'สำรองข้อมูลบางรายการไม่สำเร็จ',
            icons: [{ src: ICON_URL, sizes: '192x192', type: 'image/png' }]
          });
        } catch (err) {}
      }

      await notifyWindowClients({
        type: 'BG_UPLOAD_EVENT',
        event: 'fail',
        id: bgFetch.id,
        failureReason: bgFetch.failureReason || ''
      });
    })()
  );
});

self.addEventListener('backgroundfetchabort', function (event) {
  const bgFetch = event.registration;
  event.waitUntil(
    (async function () {
      await dbDelete(bgFetch.id);
      await notifyWindowClients({
        type: 'BG_UPLOAD_EVENT',
        event: 'abort',
        id: bgFetch.id
      });
    })()
  );
});

self.addEventListener('backgroundfetchclick', function (event) {
  event.waitUntil(
    (async function () {
      const scopeUrl = self.registration.scope;
      const clients = await self.clients.matchAll({ type: 'window', includeUncontrolled: true });
      for (let i = 0; i < clients.length; i++) {
        const client = clients[i];
        if (client.url && client.url.indexOf(scopeUrl) === 0 && 'focus' in client) {
          return client.focus();
        }
      }
      if (self.clients.openWindow) {
        return self.clients.openWindow('./');
      }
      return undefined;
    })()
  );
});
