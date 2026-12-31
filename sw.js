/* Service Worker สำหรับอัปโหลดพื้นหลัง (Background Fetch) เท่านั้น
 * ไม่แคชไฟล์หน้าเว็บ และไม่ดัก fetch เพื่อป้องกันโค้ดเก่าค้างแคชเมื่ออัปเดต GitHub Pages
 */
'use strict';

const BG_DB_NAME = 'pdrive_bg_uploads_v1';
const BG_STORE_NAME = 'jobs';
const ICON_URL = './icon-192.png';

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
