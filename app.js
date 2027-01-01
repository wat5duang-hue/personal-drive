(function () {
    'use strict';

    const STORAGE_KEY_TOKEN = 'pdrive_session_token';
    const STORAGE_KEY_THEME = 'pdrive_theme';
    const STORAGE_KEY_VIEW = 'pdrive_view_mode';
    const STORAGE_KEY_BG_UPLOAD = 'pdrive_bg_upload';
    const IS_GAS_IFRAME = false;
    const INTERNAL_DRAG_MIME = 'application/x-personal-drive-item';
    const UPLOAD_CHUNK_BYTES = 16 * 1024 * 1024; // 16 MB ต่อชิ้น (พหุคูณของ 256 KB ตาม Google Drive API v3)
    const MAX_DIRECT_UPLOAD_BYTES = 5 * 1024 * 1024 * 1024 * 1024; // 5 TB (ตามลิมิตจริงของ Google Drive)
    const MAX_FALLBACK_UPLOAD_BYTES = 25 * 1024 * 1024; // 25 MB (fallback ผ่าน Apps Script)
    const CHUNK_MAX_RETRIES = 5;
    const BG_FETCH_MAX_BATCH_FILES = 10;
    const BG_FETCH_MAX_BATCH_BYTES = 200 * 1024 * 1024; // 200 MB ต่อ 1 กลุ่ม Background Fetch
    const BG_DB_NAME = 'pdrive_bg_uploads_v1';
    const BG_STORE_NAME = 'jobs';
    const BG_META_MAX_AGE_MS = 7 * 24 * 60 * 60 * 1000;
    const THUMB_DB_NAME = 'pdrive_thumb_cache_v1';
    const THUMB_STORE_NAME = 'thumbs';
    const THUMB_MAX_ITEMS = 600;
    const THUMB_MAX_EDGE = 360;
    const MAX_UPLOAD_BYTES = MAX_DIRECT_UPLOAD_BYTES;
    const MAX_VAULT_FILE_BYTES = MAX_FALLBACK_UPLOAD_BYTES;
    const PBKDF2_ITERATIONS = 150000;
    const VAULT_MAGIC = [0x50, 0x56, 0x45, 0x31]; // "PVE1"

    const state = {
      // เก็บ token ใน RAM เท่านั้น เพื่อให้ถามรหัสผ่านใหม่ทุกครั้งที่เปิดหรือรีเฟรชหน้าเว็บ
      token: '',
      passwordEnabled: true,
      userEmail: '',
      rootFolderId: '',
      rootFolderName: 'ระบบสำรองข้อมูล',
      currentFolderId: '',
      breadcrumbs: [],
      mode: 'files', // 'files' | 'search' | 'trash'
      viewMode: localStorage.getItem(STORAGE_KEY_VIEW) || (window.innerWidth <= 768 ? 'grid' : 'list'),
      items: [],
      selectedMap: {},
      folderTree: null,
      searchQuery: '',
      typeFilter: 'all',
      searchTimer: null,
      dragDepth: 0,
      internalDragItems: null,
      moveItemsTarget: [],
      moveSelectedDestId: '',
      renameTarget: null,
      previewItem: null,
      previewObjectUrl: '',
      previewFiles: [],
      previewIndex: -1,
      imgZoom: 1,
      imgRotate: 0,
      videoRotate: 0,
      touchStartX: null,
      thumbCache: {},
      thumbLoadSeq: 0,
      activePreviewStreamKey: '',
      activeStreamInfo: null,
      streamKeepAliveTimer: null,
      confirmCallback: null,
      pendingUploadBatch: null,
      uploadQueue: [],
      uploading: false,
      // สถานะ Service Worker & อัปโหลดพื้นหลัง (ไม่เก็บ token หรือรหัสผ่านใน IndexedDB)
      swReg: null,
      bgUploadEnabled: localStorage.getItem(STORAGE_KEY_BG_UPLOAD) !== '0',
      bgActiveMap: {},
      bgAttachedIds: {},
      wakeLock: null,
      bgSyncRunning: false,
      // สถานะการล็อกรายโฟลเดอร์ (เก็บคีย์และ token ใน RAM เท่านั้น ไม่บันทึกลง storage)
      unlockedFolders: {}, // lockRootId -> { folderToken, dekKey, dekRaw, lockRootName }
      lockContext: { isInsideLocked: false, lockRootId: '', lockRootName: '' },
      setupLockTarget: null,
      unlockTarget: null, // { folderId, folderName, afterUnlockCallback }
      manageLockRootId: '',
      manageLockRootName: '',
      vaultBusy: false
    };

    // ================= Web Crypto Module (AES-256-GCM + PBKDF2) =================

    const VaultCrypto = {
      ensureSupported: function () {
        if (!window.crypto || !window.crypto.subtle) {
          throw new Error('เบราว์เซอร์นี้ไม่รองรับการเข้ารหัส Web Crypto API (กรุณาใช้งานผ่าน HTTPS หรือเบราว์เซอร์รุ่นใหม่)');
        }
      },

      uint8ToBase64: function (bytes) {
        const chunkSize = 32768;
        const parts = [];
        for (let i = 0; i < bytes.length; i += chunkSize) {
          const slice = bytes.subarray(i, Math.min(i + chunkSize, bytes.length));
          let s = '';
          for (let j = 0; j < slice.length; j++) {
            s += String.fromCharCode(slice[j]);
          }
          parts.push(s);
        }
        return btoa(parts.join(''));
      },

      base64ToUint8: function (b64) {
        const binary = atob(b64);
        const len = binary.length;
        const bytes = new Uint8Array(len);
        for (let i = 0; i < len; i++) {
          bytes[i] = binary.charCodeAt(i);
        }
        return bytes;
      },

      randomSaltB64: function () {
        const salt = new Uint8Array(16);
        crypto.getRandomValues(salt);
        return VaultCrypto.uint8ToBase64(salt);
      },

      deriveKek: function (password, kdfSaltB64) {
        VaultCrypto.ensureSupported();
        const enc = new TextEncoder();
        const saltBytes = VaultCrypto.base64ToUint8(kdfSaltB64);
        return crypto.subtle
          .importKey('raw', enc.encode(password), 'PBKDF2', false, ['deriveKey'])
          .then(function (baseKey) {
            return crypto.subtle.deriveKey(
              {
                name: 'PBKDF2',
                salt: saltBytes,
                iterations: PBKDF2_ITERATIONS,
                hash: 'SHA-256'
              },
              baseKey,
              { name: 'AES-GCM', length: 256 },
              false,
              ['encrypt', 'decrypt']
            );
          });
      },

      generateDekRaw: function () {
        VaultCrypto.ensureSupported();
        const raw = new Uint8Array(32);
        crypto.getRandomValues(raw);
        return raw;
      },

      importDek: function (rawBytes) {
        return crypto.subtle.importKey(
          'raw',
          rawBytes,
          { name: 'AES-GCM', length: 256 },
          false,
          ['encrypt', 'decrypt']
        );
      },

      wrapDek: function (dekRaw, kek) {
        const iv = new Uint8Array(12);
        crypto.getRandomValues(iv);
        return crypto.subtle
          .encrypt({ name: 'AES-GCM', iv: iv }, kek, dekRaw)
          .then(function (ctBuf) {
            return {
              dekIv: VaultCrypto.uint8ToBase64(iv),
              wrappedDek: VaultCrypto.uint8ToBase64(new Uint8Array(ctBuf))
            };
          });
      },

      unwrapDek: function (wrappedDekB64, dekIvB64, kek) {
        const iv = VaultCrypto.base64ToUint8(dekIvB64);
        const ct = VaultCrypto.base64ToUint8(wrappedDekB64);
        return crypto.subtle
          .decrypt({ name: 'AES-GCM', iv: iv }, kek, ct)
          .then(function (rawBuf) {
            const dekRaw = new Uint8Array(rawBuf);
            return VaultCrypto.importDek(dekRaw).then(function (dekKey) {
              return { dekRaw: dekRaw, dekKey: dekKey };
            });
          });
      },

      encryptFileBytes: function (arrayBuffer, dekKey) {
        const iv = new Uint8Array(12);
        crypto.getRandomValues(iv);
        return crypto.subtle
          .encrypt({ name: 'AES-GCM', iv: iv }, dekKey, arrayBuffer)
          .then(function (ctBuf) {
            const ct = new Uint8Array(ctBuf);
            const out = new Uint8Array(VAULT_MAGIC.length + iv.length + ct.length);
            out.set(VAULT_MAGIC, 0);
            out.set(iv, VAULT_MAGIC.length);
            out.set(ct, VAULT_MAGIC.length + iv.length);
            return out;
          });
      },

      decryptFileBytes: function (bytes, dekKey) {
        if (!bytes || bytes.length < 16) {
          return Promise.reject(new Error('ไฟล์เข้ารหัสไม่สมบูรณ์'));
        }
        for (let i = 0; i < VAULT_MAGIC.length; i++) {
          if (bytes[i] !== VAULT_MAGIC[i]) {
            return Promise.reject(new Error('รูปแบบไฟล์เข้ารหัสไม่ถูกต้อง'));
          }
        }
        const iv = bytes.subarray(VAULT_MAGIC.length, VAULT_MAGIC.length + 12);
        const ct = bytes.subarray(VAULT_MAGIC.length + 12);
        return crypto.subtle
          .decrypt({ name: 'AES-GCM', iv: iv }, dekKey, ct)
          .then(function (plainBuf) {
            return new Uint8Array(plainBuf);
          });
      },

      encryptMeta: function (metaObj, dekKey) {
        const iv = new Uint8Array(12);
        crypto.getRandomValues(iv);
        const encoded = new TextEncoder().encode(JSON.stringify(metaObj));
        return crypto.subtle
          .encrypt({ name: 'AES-GCM', iv: iv }, dekKey, encoded)
          .then(function (ctBuf) {
            return JSON.stringify({
              v: 1,
              iv: VaultCrypto.uint8ToBase64(iv),
              ct: VaultCrypto.uint8ToBase64(new Uint8Array(ctBuf))
            });
          });
      },

      decryptMeta: function (encMetaStr, dekKey) {
        if (!encMetaStr || !dekKey) return Promise.resolve(null);
        let parsed;
        try {
          parsed = JSON.parse(encMetaStr);
        } catch (err) {
          return Promise.resolve(null);
        }
        if (!parsed || parsed.v !== 1 || !parsed.iv || !parsed.ct) {
          return Promise.resolve(null);
        }
        const iv = VaultCrypto.base64ToUint8(parsed.iv);
        const ct = VaultCrypto.base64ToUint8(parsed.ct);
        return crypto.subtle
          .decrypt({ name: 'AES-GCM', iv: iv }, dekKey, ct)
          .then(function (plainBuf) {
            const text = new TextDecoder().decode(plainBuf);
            return JSON.parse(text);
          })
          .catch(function () {
            return null;
          });
      },

      randomVaultFileName: function () {
        const rand = new Uint8Array(6);
        crypto.getRandomValues(rand);
        let hex = '';
        for (let i = 0; i < rand.length; i++) {
          hex += rand[i].toString(16).padStart(2, '0');
        }
        return 'vault_' + Date.now() + '_' + hex + '.pvault';
      }
    };

    function getFolderTokensMap() {
      const map = {};
      Object.keys(state.unlockedFolders).forEach(function (lockRootId) {
        const info = state.unlockedFolders[lockRootId];
        if (info && info.folderToken) {
          map[lockRootId] = info.folderToken;
        }
      });
      return map;
    }

    function getUnlockedKeyFor(lockRootId) {
      if (!lockRootId) return null;
      const entry = state.unlockedFolders[lockRootId];
      return entry && entry.dekKey ? entry.dekKey : null;
    }

    function hydrateEncryptedItems(items, defaultLockRootId) {
      const tasks = items.map(function (item) {
        if (!item || item.isFolder || !item.isEncrypted || !item.encMeta) {
          return Promise.resolve(item);
        }
        const lockId = item.lockRootId || defaultLockRootId || '';
        const dekKey = getUnlockedKeyFor(lockId);
        if (!dekKey) {
          item.name = 'ไฟล์เข้ารหัส';
          item.mimeType = 'application/octet-stream';
          return Promise.resolve(item);
        }
        return VaultCrypto.decryptMeta(item.encMeta, dekKey).then(function (meta) {
          if (meta && meta.name) {
            item.rawVaultName = item.name;
            item.name = meta.name;
            item.mimeType = meta.mimeType || 'application/octet-stream';
            item.size = typeof meta.size === 'number' ? meta.size : item.size;
            item.metaDecrypted = true;
          }
          return item;
        });
      });
      return Promise.all(tasks);
    }

    function matchesClientTypeFilter(mimeType, name, isFolder, typeFilter) {
      if (!typeFilter || typeFilter === 'all') return true;
      if (typeFilter === 'folder') return isFolder;
      if (isFolder) return false;
      const mime = String(mimeType || '').toLowerCase();
      const extMatch = String(name || '').toLowerCase().match(/\.([a-z0-9]+)$/);
      const ext = extMatch ? extMatch[1] : '';
      if (typeFilter === 'image') return mime.indexOf('image/') === 0;
      if (typeFilter === 'pdf') return mime === 'application/pdf' || ext === 'pdf';
      if (typeFilter === 'doc') {
        return (
          mime.indexOf('application/vnd.google-apps.') === 0 ||
          mime.indexOf('text/') === 0 ||
          mime.indexOf('word') !== -1 ||
          mime.indexOf('excel') !== -1 ||
          mime.indexOf('spreadsheet') !== -1 ||
          mime.indexOf('presentation') !== -1 ||
          ['doc', 'docx', 'xls', 'xlsx', 'ppt', 'pptx', 'txt', 'csv', 'md', 'rtf', 'odt', 'ods'].indexOf(ext) !== -1
        );
      }
      if (typeFilter === 'video') return mime.indexOf('video/') === 0;
      if (typeFilter === 'audio') return mime.indexOf('audio/') === 0;
      if (typeFilter === 'other') {
        return (
          !matchesClientTypeFilter(mime, name, false, 'image') &&
          !matchesClientTypeFilter(mime, name, false, 'pdf') &&
          !matchesClientTypeFilter(mime, name, false, 'doc') &&
          !matchesClientTypeFilter(mime, name, false, 'video') &&
          !matchesClientTypeFilter(mime, name, false, 'audio')
        );
      }
      return true;
    }

    // ================= Helpers =================

    function $(id) {
      return document.getElementById(id);
    }

    function escapeHtml(str) {
      return String(str == null ? '' : str)
        .replace(/&/g, '&amp;')
        .replace(/</g, '&lt;')
        .replace(/>/g, '&gt;')
        .replace(/"/g, '&quot;')
        .replace(/'/g, '&#39;');
    }

    function formatBytes(bytes) {
      const num = Number(bytes) || 0;
      if (num <= 0) return '0 B';
      const units = ['B', 'KB', 'MB', 'GB', 'TB'];
      const idx = Math.min(units.length - 1, Math.floor(Math.log(num) / Math.log(1024)));
      const val = num / Math.pow(1024, idx);
      return (val >= 100 || idx === 0 ? val.toFixed(0) : val.toFixed(val >= 10 ? 1 : 2)) + ' ' + units[idx];
    }

    function formatDate(isoStr) {
      if (!isoStr) return '-';
      const d = new Date(isoStr);
      if (isNaN(d.getTime())) return '-';
      return d.toLocaleDateString('th-TH', {
        year: '2-digit',
        month: 'short',
        day: 'numeric'
      }) + ' ' + d.toLocaleTimeString('th-TH', {
        hour: '2-digit',
        minute: '2-digit'
      });
    }

    function isTextMimeOrExtClient(mimeType, fileName) {
      const mime = String(mimeType || '').toLowerCase();
      if (
        mime.indexOf('text/') === 0 ||
        mime === 'application/json' ||
        mime === 'application/xml' ||
        mime === 'application/javascript' ||
        mime === 'application/x-javascript' ||
        mime === 'application/sql' ||
        mime === 'application/csv'
      ) {
        return true;
      }
      const match = String(fileName || '').toLowerCase().match(/\.([a-z0-9]+)$/);
      if (!match) return false;
      return (
        ['txt', 'md', 'csv', 'tsv', 'json', 'xml', 'html', 'htm', 'css', 'js', 'ts', 'py', 'gs', 'sql', 'yaml', 'yml', 'ini', 'log'].indexOf(match[1]) !== -1
      );
    }

    function showToast(message, type) {
      const container = $('toastContainer');
      const el = document.createElement('div');
      el.className = 'toast' + (type ? ' ' + type : '');
      el.textContent = message;
      container.appendChild(el);
      setTimeout(function () {
        el.style.opacity = '0';
        el.style.transition = 'opacity 0.25s ease';
        setTimeout(function () {
          if (el.parentNode) el.parentNode.removeChild(el);
        }, 260);
      }, 3600);
    }

    function setModalOpen(modalId, isOpen) {
      const el = $(modalId);
      if (!el) return;
      if (isOpen) {
        el.classList.remove('hidden');
      } else {
        if (state.vaultBusy && (modalId === 'folderLockSetupModal' || modalId === 'folderLockManageModal')) {
          return;
        }
        el.classList.add('hidden');
        if (modalId === 'previewModal') {
          clearPreviewObjectUrl();
        }
      }
    }

    function inferMimeType(mimeType, fileName) {
      const mime = String(mimeType || '').trim().toLowerCase();
      if (mime && mime !== 'application/octet-stream' && mime !== 'binary/octet-stream') {
        if (mime === 'video/quicktime') return 'video/mp4';
        return mimeType;
      }
      const match = String(fileName || '').toLowerCase().match(/\.([a-z0-9]+)$/);
      const ext = match ? match[1] : '';
      const map = {
        jpg: 'image/jpeg',
        jpeg: 'image/jpeg',
        png: 'image/png',
        gif: 'image/gif',
        webp: 'image/webp',
        bmp: 'image/bmp',
        svg: 'image/svg+xml',
        avif: 'image/avif',
        mp4: 'video/mp4',
        m4v: 'video/mp4',
        mov: 'video/mp4',
        webm: 'video/webm',
        ogv: 'video/ogg',
        '3gp': 'video/3gpp',
        mkv: 'video/x-matroska',
        mp3: 'audio/mpeg',
        m4a: 'audio/mp4',
        wav: 'audio/wav',
        ogg: 'audio/ogg',
        aac: 'audio/aac',
        flac: 'audio/flac',
        pdf: 'application/pdf'
      };
      return map[ext] || mimeType || 'application/octet-stream';
    }

    function clearPreviewObjectUrl() {
      if (typeof stopStreamKeepAlive === 'function') {
        stopStreamKeepAlive();
      }
      if (state.activePreviewStreamKey) {
        const keyToRemove = state.activePreviewStreamKey;
        state.activePreviewStreamKey = '';
        state.activeStreamInfo = null;
        if (typeof removeStreamInSw === 'function') {
          removeStreamInSw(keyToRemove);
        }
      } else {
        state.activeStreamInfo = null;
      }
      const body = $('previewBody');
      if (body) {
        body.querySelectorAll('video, audio').forEach(function (el) {
          try {
            el.pause();
            el.removeAttribute('src');
            el.load();
          } catch (err) {}
        });
        body.innerHTML = '';
        body.classList.remove('media-dark');
      }
      const imgTools = $('previewImageTools');
      if (imgTools) imgTools.classList.add('hidden');
      const vidTools = $('previewVideoTools');
      if (vidTools) vidTools.classList.add('hidden');
      if (state.previewObjectUrl) {
        try {
          URL.revokeObjectURL(state.previewObjectUrl);
        } catch (err) {
          // ignore
        }
        state.previewObjectUrl = '';
      }
    }

    function applyPreviewImageTransform() {
      const img = $('previewBody') ? $('previewBody').querySelector('.preview-image') : null;
      if (!img) return;
      img.style.transform = 'scale(' + state.imgZoom + ') rotate(' + state.imgRotate + 'deg)';
      img.classList.toggle('zoomed', state.imgZoom > 1);
    }

    function applyPreviewVideoTransform() {
      const body = $('previewBody');
      const video = body ? body.querySelector('.preview-video') : null;
      const deg = ((Number(state.videoRotate) || 0) % 360 + 360) % 360;
      const resetBtn = $('previewVideoResetBtn');
      if (resetBtn) {
        resetBtn.textContent = deg + '°';
      }
      if (!video) return;

      if (deg === 90 || deg === 270) {
        const cw = Math.max(120, (body.clientWidth || 320) - 12);
        const ch = Math.max(120, (body.clientHeight || 320) - 12);
        const vw = video.videoWidth || video.clientWidth || 16;
        const vh = video.videoHeight || video.clientHeight || 9;
        const fitScale = Math.min(ch / vw, cw / vh);
        const cssW = Math.max(60, Math.round(vw * fitScale));
        const cssH = Math.max(60, Math.round(vh * fitScale));
        video.style.maxWidth = 'none';
        video.style.maxHeight = 'none';
        video.style.width = cssW + 'px';
        video.style.height = cssH + 'px';
        video.style.transform = 'rotate(' + deg + 'deg)';
      } else {
        video.style.maxWidth = '';
        video.style.maxHeight = '';
        video.style.width = '';
        video.style.height = '';
        video.style.transform = deg === 180 ? 'rotate(180deg)' : '';
      }
    }

    function updatePreviewNavUI() {
      const total = state.previewFiles.length;
      const idx = state.previewIndex;
      const hasNav = total > 1 && idx >= 0;
      const prevBtn = $('previewPrevBtn');
      const nextBtn = $('previewNextBtn');
      const counter = $('previewCounter');
      if (prevBtn) {
        prevBtn.classList.toggle('hidden', !hasNav);
        prevBtn.disabled = idx <= 0;
      }
      if (nextBtn) {
        nextBtn.classList.toggle('hidden', !hasNav);
        nextBtn.disabled = idx >= total - 1;
      }
      if (counter) {
        counter.classList.toggle('hidden', !hasNav);
        if (hasNav) counter.textContent = (idx + 1) + ' / ' + total;
      }
    }

    function stepPreview(delta) {
      if (state.previewFiles.length <= 1 || state.previewIndex < 0) return;
      const nextIdx = state.previewIndex + delta;
      if (nextIdx < 0 || nextIdx >= state.previewFiles.length) return;
      openPreview(state.previewFiles[nextIdx]);
    }

    function base64ToBlob(base64, mimeType) {
      const bytes = VaultCrypto.base64ToUint8(base64);
      return new Blob([bytes], { type: mimeType || 'application/octet-stream' });
    }

    function triggerDownloadBlob(blob, fileName) {
      const url = URL.createObjectURL(blob);
      const a = document.createElement('a');
      a.href = url;
      a.download = fileName || 'download';
      document.body.appendChild(a);
      a.click();
      document.body.removeChild(a);
      setTimeout(function () {
        URL.revokeObjectURL(url);
      }, 1500);
    }

    function getFileIconInfo(item) {
      if (item.isFolder) {
        if (item.isLocked) {
          const isUnlocked = Boolean(state.unlockedFolders[item.id]);
          if (isUnlocked) {
            return {
              cls: 'badge-folder-unlocked',
              svg: '<svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><rect x="3" y="11" width="18" height="11" rx="2" ry="2"/><path d="M7 11V7a5 5 0 0 1 9.9-1"/></svg>'
            };
          }
          return {
            cls: 'badge-folder-locked',
            svg: '<svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><rect x="3" y="11" width="18" height="11" rx="2" ry="2"/><path d="M7 11V7a5 5 0 0 1 10 0v4"/></svg>'
          };
        }
        return {
          cls: 'badge-folder',
          svg: '<svg width="19" height="19" viewBox="0 0 24 24" fill="currentColor" stroke="none"><path d="M10 4H4a2 2 0 0 0-2 2v12a2 2 0 0 0 2 2h16a2 2 0 0 0 2-2V8a2 2 0 0 0-2-2h-8l-2-2z"/></svg>'
        };
      }
      const mime = String(item.mimeType || '').toLowerCase();
      const name = String(item.name || '').toLowerCase();
      const extMatch = name.match(/\.([a-z0-9]+)$/);
      const ext = extMatch ? extMatch[1] : '';

      if (mime.indexOf('image/') === 0) {
        return {
          cls: 'badge-image',
          svg: '<svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><rect x="3" y="3" width="18" height="18" rx="2"/><circle cx="8.5" cy="8.5" r="1.5"/><polyline points="21 15 16 10 5 21"/></svg>'
        };
      }
      if (mime === 'application/pdf' || ext === 'pdf') {
        return {
          cls: 'badge-pdf',
          svg: '<svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M14 2H6a2 2 0 0 0-2 2v16a2 2 0 0 0 2 2h12a2 2 0 0 0 2-2V8z"/><polyline points="14 2 14 8 20 8"/><line x1="9" y1="15" x2="15" y2="15"/></svg>'
        };
      }
      if (mime.indexOf('spreadsheet') !== -1 || mime.indexOf('excel') !== -1 || ['xls', 'xlsx', 'csv', 'ods'].indexOf(ext) !== -1) {
        return {
          cls: 'badge-sheet',
          svg: '<svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><rect x="3" y="3" width="18" height="18" rx="2"/><line x1="3" y1="9" x2="21" y2="9"/><line x1="3" y1="15" x2="21" y2="15"/><line x1="9" y1="3" x2="9" y2="21"/></svg>'
        };
      }
      if (mime.indexOf('presentation') !== -1 || mime.indexOf('powerpoint') !== -1 || ['ppt', 'pptx', 'odp'].indexOf(ext) !== -1) {
        return {
          cls: 'badge-slide',
          svg: '<svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><rect x="2" y="3" width="20" height="14" rx="2"/><line x1="8" y1="21" x2="16" y2="21"/><line x1="12" y1="17" x2="12" y2="21"/></svg>'
        };
      }
      if (mime.indexOf('video/') === 0) {
        return {
          cls: 'badge-video',
          svg: '<svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><polygon points="23 7 16 12 23 17 23 7"/><rect x="1" y="5" width="15" height="14" rx="2"/></svg>'
        };
      }
      if (mime.indexOf('audio/') === 0) {
        return {
          cls: 'badge-audio',
          svg: '<svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M9 18V5l12-2v13"/><circle cx="6" cy="18" r="3"/><circle cx="18" cy="16" r="3"/></svg>'
        };
      }
      if (mime.indexOf('word') !== -1 || mime.indexOf('document') !== -1 || mime.indexOf('text/') === 0 || ['doc', 'docx', 'txt', 'md', 'rtf', 'json', 'xml', 'js', 'py', 'html', 'css', 'sql'].indexOf(ext) !== -1) {
        return {
          cls: 'badge-doc',
          svg: '<svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M14 2H6a2 2 0 0 0-2 2v16a2 2 0 0 0 2 2h12a2 2 0 0 0 2-2V8z"/><polyline points="14 2 14 8 20 8"/><line x1="8" y1="13" x2="16" y2="13"/><line x1="8" y1="17" x2="13" y2="17"/></svg>'
        };
      }
      return {
        cls: 'badge-other',
        svg: '<svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M13 2H6a2 2 0 0 0-2 2v16a2 2 0 0 0 2 2h12a2 2 0 0 0 2-2V9z"/><polyline points="13 2 13 9 20 9"/></svg>'
      };
    }

    function buildStatusPillHtml(item) {
      if (item.isFolder && item.isLocked) {
        if (state.unlockedFolders[item.id]) {
          return '<span class="lock-pill lock-pill-unlocked">ปลดล็อกแล้ว</span>';
        }
        return '<span class="lock-pill lock-pill-locked">ล็อกรหัสผ่าน</span>';
      }
      if (!item.isFolder && item.isEncrypted) {
        return '<span class="lock-pill lock-pill-enc">เข้ารหัสเดิม</span>';
      }
      return '';
    }

    // ================= Server Call Wrapper =================

    const GAS_API_URL = 'https://script.google.com/macros/s/AKfycbze1ysMVZ8pQqO5--LKh2W7RWrtuy7MBwHXAX315Ir3o0bdPBxGCvy-zCY5RSzJ-f1zvA/exec';

    function callServer(fnName) {
      const args = Array.prototype.slice.call(arguments, 1);
      return fetch(GAS_API_URL, {
        method: 'POST',
        credentials: 'omit',
        redirect: 'follow',
        headers: { 'Content-Type': 'text/plain;charset=utf-8' },
        body: JSON.stringify({ action: fnName, args: args })
      })
        .then(function (res) {
          return res.text();
        })
        .then(function (text) {
          let parsed;
          try {
            parsed = JSON.parse(text);
          } catch (err) {
            throw new Error('ไม่สามารถเชื่อมต่อเซิร์ฟเวอร์ Google Apps Script ได้ (ตรวจสอบว่าได้อนุญาตสิทธิ์เข้าถึง Drive ในบัญชีเจ้าของแล้ว)');
          }
          if (!parsed || !parsed.ok) {
            const msg = parsed && parsed.error ? String(parsed.error) : 'เกิดข้อผิดพลาดในการเชื่อมต่อ';
            const clean = msg.replace(/^Error:\s*/, '');
            if (clean.indexOf('UNAUTHORIZED') !== -1) {
              handleUnauthorized();
            }
            throw new Error(clean);
          }
          return parsed.data;
        });
    }

    function parseFolderLockedError(msg) {
      const m = String(msg || '').match(/FOLDER_LOCKED:([^:]+):([\s\S]*)/);
      if (!m) return null;
      return { lockRootId: m[1], lockRootName: m[2] || 'โฟลเดอร์สำรองข้อมูล' };
    }

    function handleUnauthorized() {
      if (typeof stopStreamKeepAlive === 'function') {
        stopStreamKeepAlive();
      }
      if (typeof clearAllSwStreams === 'function') {
        clearAllSwStreams();
      }
      state.activePreviewStreamKey = '';
      state.activeStreamInfo = null;
      state.token = '';
      sessionStorage.removeItem(STORAGE_KEY_TOKEN);
      state.unlockedFolders = {};
      state.passwordEnabled = true;
      showLockScreen();
    }

    // ================= Theme & View Mode =================

    function applyTheme(theme) {
      const next = theme === 'dark' ? 'dark' : 'light';
      document.documentElement.setAttribute('data-theme', next);
      localStorage.setItem(STORAGE_KEY_THEME, next);
      $('themeIconSun').classList.toggle('hidden', next !== 'dark');
      $('themeIconMoon').classList.toggle('hidden', next === 'dark');
    }

    function applyViewMode(mode) {
      state.viewMode = mode === 'grid' ? 'grid' : 'list';
      localStorage.setItem(STORAGE_KEY_VIEW, state.viewMode);
      $('viewListBtn').classList.toggle('active', state.viewMode === 'list');
      $('viewGridBtn').classList.toggle('active', state.viewMode === 'grid');
      renderItems();
    }

    // ================= Auth Screens =================

    function showSetupPassScreen() {
      $('bootScreen').classList.add('hidden');
      $('appShell').classList.add('hidden');
      $('lockScreen').classList.add('hidden');
      $('setupPassScreen').classList.remove('hidden');
      $('setupPassError').classList.add('hidden');
      $('setupPassInput').value = '';
      $('setupPassConfirmInput').value = '';
      setTimeout(function () {
        $('setupPassInput').focus();
      }, 50);
    }

    function showLockScreen() {
      $('bootScreen').classList.add('hidden');
      $('appShell').classList.add('hidden');
      $('setupPassScreen').classList.add('hidden');
      $('lockScreen').classList.remove('hidden');
      $('lockError').classList.add('hidden');
      $('lockPasswordInput').value = '';
      setTimeout(function () {
        $('lockPasswordInput').focus();
      }, 50);
    }

    function showAppShell() {
      $('bootScreen').classList.add('hidden');
      $('setupPassScreen').classList.add('hidden');
      $('lockScreen').classList.add('hidden');
      $('appShell').classList.remove('hidden');
      $('lockBtn').classList.remove('hidden');
    }

    // ================= Storage Info =================

    function updateStorageUI(storage) {
      const textEl = $('storageText');
      const pctEl = $('storagePercent');
      const fillEl = $('storageBarFill');

      if (!storage || !storage.available || !storage.limit) {
        pctEl.textContent = '-';
        fillEl.style.width = '0%';
        textEl.textContent = storage && storage.used
          ? 'ใช้งานไป ' + formatBytes(storage.used)
          : 'ไม่สามารถอ่านขนาดพื้นที่ได้';
        return;
      }

      const pct = Math.min(100, Math.round((storage.used / storage.limit) * 100));
      pctEl.textContent = pct + '%';
      fillEl.style.width = pct + '%';
      textEl.textContent = formatBytes(storage.used) + ' จาก ' + formatBytes(storage.limit);
    }

    function refreshStorage() {
      return callServer('getStorageInfo', state.token)
        .then(updateStorageUI)
        .catch(function () {});
    }

    // ================= Selection & Bulk Bar =================

    function clearSelection() {
      state.selectedMap = {};
      updateBulkBar();
    }

    function getSelectedItemsArray() {
      return Object.keys(state.selectedMap).map(function (k) {
        return state.selectedMap[k];
      });
    }

    function updateBulkBar() {
      const selected = getSelectedItemsArray();
      const bar = $('bulkBar');
      if (selected.length === 0) {
        bar.classList.add('hidden');
        return;
      }
      bar.classList.remove('hidden');
      $('bulkCountText').textContent = 'เลือกแล้ว ' + selected.length + ' รายการ';

      const isTrash = state.mode === 'trash';
      $('bulkMoveBtn').classList.toggle('hidden', isTrash);
      $('bulkTrashBtn').classList.toggle('hidden', isTrash);
      $('bulkRestoreBtn').classList.toggle('hidden', !isTrash);
    }

    function toggleSelectItem(item, checked) {
      if (checked) {
        state.selectedMap[item.id] = {
          id: item.id,
          isFolder: Boolean(item.isFolder),
          name: item.name
        };
      } else {
        delete state.selectedMap[item.id];
      }
      updateBulkBar();
      const row = document.querySelector('[data-item-card="' + item.id + '"]');
      if (row) row.classList.toggle('selected', checked);
      updateSelectAllCheckbox();
    }

    function updateSelectAllCheckbox() {
      const allCheck = $('selectAllCheckbox');
      if (!allCheck) return;
      if (state.items.length === 0) {
        allCheck.checked = false;
        allCheck.indeterminate = false;
        return;
      }
      const selectedCount = state.items.filter(function (it) {
        return Boolean(state.selectedMap[it.id]);
      }).length;
      allCheck.checked = selectedCount === state.items.length;
      allCheck.indeterminate = selectedCount > 0 && selectedCount < state.items.length;
    }

    // ================= Loading Views =================

    function renderLoading() {
      $('fileContainer').innerHTML =
        '<div class="empty-state" style="border-style: solid;">' +
        '<div class="spinner"></div>' +
        '<div style="font-weight: 500; margin-top: 6px;">กำลังโหลดข้อมูล...</div>' +
        '</div>';
    }

    function setSidebarNavActive() {
      $('navMyFiles').classList.toggle('active', state.mode === 'files' || state.mode === 'search');
      $('navTrash').classList.toggle('active', state.mode === 'trash');
      $('newFolderBtn').classList.toggle('hidden', state.mode === 'trash');
      $('uploadBtn').disabled = state.mode === 'trash';
    }

    function updateLockContextBanner() {
      const banner = $('lockContextBanner');
      if (state.mode === 'files' && state.lockContext && state.lockContext.isInsideLocked) {
        banner.classList.remove('hidden');
        $('lockBannerTitle').textContent = 'โฟลเดอร์ล็อกด้วยรหัสผ่าน: ' + state.lockContext.lockRootName;
        const hasLegacy = state.items.some(function (it) { return !it.isFolder && it.isEncrypted; });
        const legacyBtn = $('bannerDecryptLegacyBtn');
        if (legacyBtn) legacyBtn.classList.toggle('hidden', !hasLegacy);
      } else {
        banner.classList.add('hidden');
      }
    }

    function loadFolder(folderId) {
      state.mode = 'files';
      state.searchQuery = '';
      $('searchInput').value = '';
      $('searchClearBtn').classList.add('hidden');
      $('statusBanner').classList.add('hidden');
      clearSelection();
      setSidebarNavActive();
      renderLoading();
      closeMobileSidebar();

      return callServer('listFolderContents', state.token, folderId || '', getFolderTokensMap())
        .then(function (res) {
          state.rootFolderId = res.rootFolderId;
          state.rootFolderName = res.rootFolderName;
          state.currentFolderId = res.folder.id;
          state.breadcrumbs = res.breadcrumbs || [{ id: res.rootFolderId, name: res.rootFolderName }];
          state.lockContext = res.lockContext || { isInsideLocked: false, lockRootId: '', lockRootName: '' };
          $('sidebarRootName').textContent = state.rootFolderName;
          updateLockContextBanner();
          renderBreadcrumbs();
          const combined = (res.folders || []).concat(res.files || []);
          return hydrateEncryptedItems(combined, state.lockContext.lockRootId).then(function (hydrated) {
            state.items = hydrated;
            updateLockContextBanner();
            renderItems();
            renderQuickTree();
          });
        })
        .catch(function (err) {
          const lockErr = parseFolderLockedError(err.message);
          if (lockErr) {
            delete state.unlockedFolders[lockErr.lockRootId];
            updateLockContextBanner();
            openUnlockFolderModal(folderId || lockErr.lockRootId, lockErr.lockRootName, function () {
              loadFolder(folderId || lockErr.lockRootId);
            });
            if (state.rootFolderId && folderId !== state.rootFolderId) {
              // แสดงข้อความสั้น ๆ เผื่อผู้ใช้กดยกเลิก
              $('fileContainer').innerHTML =
                '<div class="empty-state"><h3>โฟลเดอร์นี้ถูกล็อกเข้ารหัส</h3><p>กรุณากรอกรหัสผ่านเพื่อเข้าถึงไฟล์ภายในโฟลเดอร์ ' +
                escapeHtml(lockErr.lockRootName) + '</p></div>';
            }
            return;
          }
          if (err.message !== 'UNAUTHORIZED') {
            showToast(err.message, 'error');
            $('fileContainer').innerHTML =
              '<div class="empty-state"><h3>โหลดข้อมูลไม่สำเร็จ</h3><p>' +
              escapeHtml(err.message) +
              '</p></div>';
          }
        });
    }

    function loadTrash() {
      state.mode = 'trash';
      clearSelection();
      setSidebarNavActive();
      updateLockContextBanner();
      $('statusBanner').classList.add('hidden');
      renderLoading();
      closeMobileSidebar();

      $('breadcrumbs').innerHTML = '<span class="crumb-btn current">ถังขยะ (รายการที่ลบจากเว็บแอป)</span>';

      return callServer('listTrash', state.token, getFolderTokensMap())
        .then(function (res) {
          return hydrateEncryptedItems(res.items || [], '');
        })
        .then(function (hydrated) {
          state.items = hydrated;
          renderItems();
        })
        .catch(function (err) {
          if (err.message !== 'UNAUTHORIZED') {
            showToast(err.message, 'error');
          }
        });
    }

    function runSearch() {
      const q = $('searchInput').value.trim();
      const filter = $('typeFilterSelect').value || 'all';
      state.searchQuery = q;
      state.typeFilter = filter;
      $('searchClearBtn').classList.toggle('hidden', q.length === 0);

      if (!q && filter === 'all') {
        loadFolder(state.currentFolderId || state.rootFolderId);
        return;
      }

      state.mode = 'search';
      clearSelection();
      setSidebarNavActive();
      updateLockContextBanner();
      renderLoading();
      $('breadcrumbs').innerHTML = '<span class="crumb-btn current">ผลการค้นหา</span>';

      return callServer('searchItems', state.token, q, filter, getFolderTokensMap())
        .then(function (res) {
          return hydrateEncryptedItems(res.items || [], '').then(function (hydrated) {
            const qLower = q.toLowerCase();
            // กรองไฟล์เข้ารหัสหลังถอดรหัส metadata แล้วฝั่งหน้าเว็บ
            const filtered = hydrated.filter(function (item) {
              if (!item.isEncrypted) return true;
              const matchName = !qLower || String(item.name || '').toLowerCase().indexOf(qLower) !== -1;
              const matchType = matchesClientTypeFilter(item.mimeType, item.name, false, filter);
              return matchName && matchType;
            });
            state.items = filtered;
            $('statusBanner').classList.remove('hidden');
            const msgParts = [];
            if (q) msgParts.push('คำค้นหา "' + q + '"');
            if (filter !== 'all') {
              const label = $('typeFilterSelect').options[$('typeFilterSelect').selectedIndex].text;
              msgParts.push('ประเภท: ' + label);
            }
            $('statusBannerText').textContent =
              'พบ ' + state.items.length + ' รายการ' +
              (msgParts.length ? ' (' + msgParts.join(', ') + ')' : '') +
              (res.truncated ? ' — แสดงผลสูงสุด 500 รายการแรก' : '');
            renderItems();
          });
        })
        .catch(function (err) {
          if (err.message !== 'UNAUTHORIZED') {
            showToast(err.message, 'error');
          }
        });
    }

    function loadFolderTree() {
      return callServer('getFolderTree', state.token, getFolderTokensMap())
        .then(function (res) {
          state.folderTree = res.tree || null;
          renderQuickTree();
        })
        .catch(function () {});
    }

    // ================= Rendering =================

    function renderBreadcrumbs() {
      const wrap = $('breadcrumbs');
      if (state.mode !== 'files') return;
      wrap.innerHTML = '';

      state.breadcrumbs.forEach(function (crumb, idx) {
        if (idx > 0) {
          const sep = document.createElement('span');
          sep.className = 'crumb-sep';
          sep.textContent = '›';
          wrap.appendChild(sep);
        }
        const btn = document.createElement('button');
        btn.type = 'button';
        const isLast = idx === state.breadcrumbs.length - 1;
        btn.className = 'crumb-btn' + (isLast ? ' current' : '');
        btn.innerHTML = '<span>' + escapeHtml(crumb.name) + '</span>';
        btn.title = crumb.name;
        btn.addEventListener('click', function () {
          loadFolder(crumb.id);
        });
        attachFolderDropTarget(btn, crumb.id);
        wrap.appendChild(btn);
      });
    }

    function renderQuickTree() {
      const container = $('quickTree');
      container.innerHTML = '';
      if (!state.folderTree) return;

      function renderNode(node, depth) {
        const isLocked = Boolean(node.isLocked);
        const isUnlocked = isLocked && Boolean(state.unlockedFolders[node.id]);
        let iconColor = '#d97706';
        let iconSvg = '<svg width="14" height="14" viewBox="0 0 24 24" fill="currentColor" style="color: ' + iconColor + '; flex-shrink: 0;"><path d="M10 4H4a2 2 0 0 0-2 2v12a2 2 0 0 0 2 2h16a2 2 0 0 0 2-2V8a2 2 0 0 0-2-2h-8l-2-2z"/></svg>';

        if (isLocked && !isUnlocked) {
          iconSvg = '<svg width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" style="color: #7c3aed; flex-shrink: 0;"><rect x="3" y="11" width="18" height="11" rx="2"/><path d="M7 11V7a5 5 0 0 1 10 0v4"/></svg>';
        } else if (isLocked && isUnlocked) {
          iconSvg = '<svg width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" style="color: #16a34a; flex-shrink: 0;"><rect x="3" y="11" width="18" height="11" rx="2"/><path d="M7 11V7a5 5 0 0 1 9.9-1"/></svg>';
        }

        const row = document.createElement('div');
        row.className =
          'tree-node-row' +
          (state.mode === 'files' && state.currentFolderId === node.id ? ' active' : '');
        row.style.paddingLeft = 10 + depth * 14 + 'px';
        row.innerHTML = iconSvg + '<span class="tree-node-name">' + escapeHtml(node.name) + '</span>';
        row.title = node.name + (isLocked ? (isUnlocked ? ' (ปลดล็อกแล้ว)' : ' (ล็อกเข้ารหัส)') : '');
        row.addEventListener('click', function () {
          if (isLocked && !isUnlocked) {
            openUnlockFolderModal(node.id, node.name, function () {
              loadFolder(node.id);
              loadFolderTree();
            });
          } else {
            loadFolder(node.id);
          }
        });
        attachFolderDropTarget(row, node.id);
        container.appendChild(row);

        if (Array.isArray(node.children)) {
          node.children.forEach(function (child) {
            renderNode(child, depth + 1);
          });
        }
      }

      renderNode(state.folderTree, 0);
    }

    function renderItems() {
      const container = $('fileContainer');
      if (state.items.length === 0) {
        let title = 'โฟลเดอร์นี้ยังไม่มีไฟล์';
        let desc = state.lockContext && state.lockContext.isInsideLocked
          ? 'อัปโหลดหรือลากไฟล์มาวางที่นี่ได้เลย (เก็บไฟล์ปกติ เปิดรูป/วิดีโอได้ไว แบ่งส่งอัตโนมัติทีละ 16 MB สำหรับไฟล์ใหญ่)'
          : 'กดปุ่ม "อัปโหลดไฟล์" หรือลากไฟล์และวิดีโอมาวางที่นี่ได้เลย (แบ่งส่งอัตโนมัติทีละ 16 MB สำหรับไฟล์ใหญ่)';
        if (state.mode === 'trash') {
          title = 'ถังขยะว่างเปล่า';
          desc = 'รายการที่คุณลบจากเว็บแอปนี้จะมาปรากฏที่นี่เพื่อให้กู้คืนได้';
        } else if (state.mode === 'search') {
          title = 'ไม่พบรายการที่ค้นหา';
          desc = 'ลองเปลี่ยนคำค้นหาหรือเลือกประเภทไฟล์อื่นดูครับ';
        }
        container.innerHTML =
          '<div class="empty-state">' +
          '<svg width="46" height="46" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round" style="opacity: 0.55;"><path d="M22 19a2 2 0 0 1-2 2H4a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h5l2 3h9a2 2 0 0 1 2 2z"/></svg>' +
          '<h3>' + escapeHtml(title) + '</h3>' +
          '<p>' + escapeHtml(desc) + '</p>' +
          '</div>';
        return;
      }

      if (state.viewMode === 'grid') {
        renderGridView(container);
      } else {
        renderListView(container);
      }
    }

    function buildActionButtonsHtml(item) {
      if (state.mode === 'trash') {
        return (
          '<button type="button" class="btn btn-sm btn-primary" data-action="restore" data-id="' + escapeHtml(item.id) + '">กู้คืน</button>'
        );
      }
      const parts = [];
      if (item.isFolder) {
        if (item.isLocked) {
          if (state.unlockedFolders[item.id]) {
            parts.push(
              '<button type="button" class="icon-btn" data-action="manage-lock" data-id="' + escapeHtml(item.id) + '" title="จัดการการล็อกโฟลเดอร์">' +
              '<svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M12 22s8-4 8-10V5l-8-3-8 3v7c0 6 8 10 8 10z"/></svg>' +
              '</button>'
            );
            parts.push(
              '<button type="button" class="icon-btn" data-action="relock" data-id="' + escapeHtml(item.id) + '" title="ล็อกโฟลเดอร์ทันที">' +
              '<svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><rect x="3" y="11" width="18" height="11" rx="2"/><path d="M7 11V7a5 5 0 0 1 10 0v4"/></svg>' +
              '</button>'
            );
          } else {
            parts.push(
              '<button type="button" class="btn btn-sm" data-action="unlock-folder" data-id="' + escapeHtml(item.id) + '">ปลดล็อก</button>'
            );
            return parts.join('');
          }
        } else if (!(state.lockContext && state.lockContext.isInsideLocked) && item.id !== state.rootFolderId) {
          parts.push(
            '<button type="button" class="icon-btn" data-action="setup-lock" data-id="' + escapeHtml(item.id) + '" title="ล็อกและเข้ารหัสโฟลเดอร์">' +
            '<svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><rect x="3" y="11" width="18" height="11" rx="2"/><path d="M7 11V7a5 5 0 0 1 10 0v4"/></svg>' +
            '</button>'
          );
        }
      } else {
        parts.push(
          '<button type="button" class="icon-btn" data-action="preview" data-id="' + escapeHtml(item.id) + '" title="ดูตัวอย่าง">' +
          '<svg width="16" height="16" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M1 12s4-8 11-8 11 8 11 8-4 8-11 8-11-8-11-8z"/><circle cx="12" cy="12" r="3"/></svg>' +
          '</button>'
        );
        parts.push(
          '<button type="button" class="icon-btn" data-action="download" data-id="' + escapeHtml(item.id) + '" title="ดาวน์โหลด">' +
          '<svg width="16" height="16" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M21 15v4a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2v-4"/><polyline points="7 10 12 15 17 10"/><line x1="12" y1="15" x2="12" y2="3"/></svg>' +
          '</button>'
        );
      }

      parts.push(
        '<button type="button" class="icon-btn" data-action="rename" data-id="' + escapeHtml(item.id) + '" title="เปลี่ยนชื่อ">' +
        '<svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M11 4H4a2 2 0 0 0-2 2v14a2 2 0 0 0 2 2h14a2 2 0 0 0 2-2v-7"/><path d="M18.5 2.5a2.121 2.121 0 0 1 3 3L12 15l-4 1 1-4 9.5-9.5z"/></svg>' +
        '</button>'
      );
      parts.push(
        '<button type="button" class="icon-btn" data-action="move" data-id="' + escapeHtml(item.id) + '" title="ย้าย">' +
        '<svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M22 19a2 2 0 0 1-2 2H4a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h5l2 3h9a2 2 0 0 1 2 2z"/><polyline points="12 11 15 14 12 17"/><line x1="9" y1="14" x2="15" y2="14"/></svg>' +
        '</button>'
      );
      if (!(item.isFolder && item.isLocked)) {
        parts.push(
          '<button type="button" class="icon-btn danger" data-action="trash" data-id="' + escapeHtml(item.id) + '" title="ย้ายไปถังขยะ">' +
          '<svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><polyline points="3 6 5 6 21 6"/><path d="M19 6l-1 14a2 2 0 0 1-2 2H8a2 2 0 0 1-2-2L5 6"/><path d="M10 11v6"/><path d="M14 11v6"/></svg>' +
          '</button>'
        );
      }
      return parts.join('');
    }

    function renderListView(container) {
      const dateHeader = state.mode === 'trash' ? 'วันที่ลบ' : 'แก้ไขล่าสุด';
      const wrap = document.createElement('div');
      wrap.className = 'file-table-wrap';
      wrap.innerHTML =
        '<table class="file-table">' +
        '<thead><tr>' +
        '<th class="col-check"><input type="checkbox" id="selectAllCheckbox" class="item-checkbox" title="เลือกทั้งหมด" /></th>' +
        '<th class="col-name">ชื่อ</th>' +
        '<th class="col-size">ขนาด</th>' +
        '<th class="col-date">' + dateHeader + '</th>' +
        '<th class="col-actions">จัดการ</th>' +
        '</tr></thead>' +
        '<tbody id="fileTableBody"></tbody>' +
        '</table>';

      container.innerHTML = '';
      container.appendChild(wrap);

      const tbody = $('fileTableBody');
      const pendingMediaItems = [];
      state.items.forEach(function (item) {
        const icon = getFileIconInfo(item);
        const isSelected = Boolean(state.selectedMap[item.id]);
        const tr = document.createElement('tr');
        tr.className = 'file-row' + (isSelected ? ' selected' : '');
        tr.setAttribute('data-item-card', item.id);

        const sizeText = item.isFolder ? '-' : (item.size > 0 ? formatBytes(item.size) : '-');
        const dateText = formatDate(state.mode === 'trash' ? item.deletedAt : item.updatedAt);
        const subText = state.mode === 'search' && item.parentName ? item.parentName : '';
        const pillHtml = buildStatusPillHtml(item);
        const mime = inferMimeType(item.mimeType, item.name).toLowerCase();
        const isMedia = !item.isFolder && !item.isEncrypted && (mime.indexOf('image/') === 0 || mime.indexOf('video/') === 0);
        const isVideo = isMedia && mime.indexOf('video/') === 0;
        const cachedThumb = isMedia ? state.thumbCache[item.id] : '';

        let iconHtml;
        if (isMedia && cachedThumb) {
          iconHtml =
            '<span class="list-thumb-wrap" data-list-thumb-slot="' + escapeHtml(item.id) + '" data-is-video="' + (isVideo ? '1' : '0') + '">' +
            '<img class="list-thumb-img" src="' + cachedThumb + '" alt="' + escapeHtml(item.name) + '" loading="lazy" />' +
            (isVideo ? '<span class="list-play-badge"><svg width="9" height="9" viewBox="0 0 24 24" fill="currentColor"><polygon points="6 4 20 12 6 20 6 4"/></svg></span>' : '') +
            '</span>';
        } else {
          if (isMedia && state.thumbCache[item.id] === undefined) {
            pendingMediaItems.push({ id: item.id, updatedAt: item.updatedAt || '' });
          }
          iconHtml =
            '<span class="file-badge ' + icon.cls + '"' +
            (isMedia ? ' data-list-thumb-slot="' + escapeHtml(item.id) + '" data-is-video="' + (isVideo ? '1' : '0') + '"' : '') +
            '>' + icon.svg + '</span>';
        }

        tr.innerHTML =
          '<td class="cell-check"><input type="checkbox" class="item-checkbox" data-check-id="' + escapeHtml(item.id) + '" ' + (isSelected ? 'checked' : '') + ' /></td>' +
          '<td>' +
          '<button type="button" class="item-name-btn" data-open-id="' + escapeHtml(item.id) + '">' +
          iconHtml +
          '<span class="item-name-meta">' +
          '<span class="item-name-line">' +
          '<span class="item-name-text" title="' + escapeHtml(item.name) + '">' + escapeHtml(item.name) + '</span>' +
          pillHtml +
          '</span>' +
          (subText ? '<span class="item-sub-text" title="' + escapeHtml(subText) + '">ใน: ' + escapeHtml(subText) + '</span>' : '') +
          '</span>' +
          '</button>' +
          '</td>' +
          '<td class="cell-meta col-size">' + escapeHtml(sizeText) + '</td>' +
          '<td class="cell-meta col-date">' + escapeHtml(dateText) + '</td>' +
          '<td class="cell-actions"><div class="row-actions">' + buildActionButtonsHtml(item) + '</div></td>';

        wireItemEvents(tr, item);
        tbody.appendChild(tr);
      });

      if (pendingMediaItems.length > 0 && state.mode !== 'trash') {
        hydrateAndLoadThumbnails(pendingMediaItems);
      }

      const selectAll = $('selectAllCheckbox');
      if (selectAll) {
        selectAll.addEventListener('change', function () {
          const checked = selectAll.checked;
          state.items.forEach(function (it) {
            if (checked) {
              state.selectedMap[it.id] = { id: it.id, isFolder: Boolean(it.isFolder), name: it.name };
            } else {
              delete state.selectedMap[it.id];
            }
          });
          updateBulkBar();
          renderItems();
        });
        updateSelectAllCheckbox();
      }
    }

    function renderGridView(container) {
      const grid = document.createElement('div');
      grid.className = 'file-grid';
      const pendingMediaItems = [];

      state.items.forEach(function (item) {
        const icon = getFileIconInfo(item);
        const isSelected = Boolean(state.selectedMap[item.id]);
        const card = document.createElement('div');
        card.className = 'file-card' + (isSelected ? ' selected' : '');
        card.setAttribute('data-item-card', item.id);

        const sizeText = item.isFolder ? 'โฟลเดอร์' : (item.size > 0 ? formatBytes(item.size) : 'เอกสาร');
        const dateText = formatDate(state.mode === 'trash' ? item.deletedAt : item.updatedAt);
        const pillHtml = buildStatusPillHtml(item);
        const mime = inferMimeType(item.mimeType, item.name).toLowerCase();
        const isMedia = !item.isFolder && !item.isEncrypted && (mime.indexOf('image/') === 0 || mime.indexOf('video/') === 0);
        const isVideo = isMedia && mime.indexOf('video/') === 0;
        const cachedThumb = isMedia ? state.thumbCache[item.id] : '';

        let topHtml;
        if (isMedia && cachedThumb) {
          topHtml =
            '<div class="file-card-thumb-wrap" data-thumb-slot="' + escapeHtml(item.id) + '">' +
            '<span class="file-card-thumb-check"><input type="checkbox" class="item-checkbox" data-check-id="' + escapeHtml(item.id) + '" ' + (isSelected ? 'checked' : '') + ' /></span>' +
            '<img class="file-card-thumb-img" src="' + cachedThumb + '" alt="' + escapeHtml(item.name) + '" loading="lazy" />' +
            (isVideo ? '<span class="file-card-play-badge"><svg width="14" height="14" viewBox="0 0 24 24" fill="currentColor"><polygon points="6 4 20 12 6 20 6 4"/></svg></span>' : '') +
            '</div>';
        } else {
          if (isMedia && state.thumbCache[item.id] === undefined) {
            pendingMediaItems.push({ id: item.id, updatedAt: item.updatedAt || '' });
          }
          topHtml =
            '<div class="file-card-top" data-thumb-slot="' + escapeHtml(item.id) + '" data-is-video="' + (isVideo ? '1' : '0') + '">' +
            '<span class="file-badge file-card-icon ' + icon.cls + '">' + icon.svg + '</span>' +
            '<input type="checkbox" class="item-checkbox" data-check-id="' + escapeHtml(item.id) + '" ' + (isSelected ? 'checked' : '') + ' />' +
            '</div>';
        }

        card.innerHTML =
          topHtml +
          '<div class="file-card-name" data-open-id="' + escapeHtml(item.id) + '" title="' + escapeHtml(item.name) + '">' + escapeHtml(item.name) + '</div>' +
          (pillHtml ? '<div>' + pillHtml + '</div>' : '') +
          '<div class="file-card-meta"><span>' + escapeHtml(sizeText) + '</span><span>' + escapeHtml(dateText.split(' ')[0]) + '</span></div>' +
          '<div class="file-card-actions">' + buildActionButtonsHtml(item) + '</div>';

        wireItemEvents(card, item);
        grid.appendChild(card);
      });

      container.innerHTML = '';
      container.appendChild(grid);

      if (pendingMediaItems.length > 0 && state.mode !== 'trash') {
        hydrateAndLoadThumbnails(pendingMediaItems);
      }
    }

    // ================= Persistent Thumbnail Cache (IndexedDB) =================

    const ThumbCacheStore = {
      open: function () {
        return new Promise(function (resolve, reject) {
          try {
            if (typeof indexedDB === 'undefined') {
              reject(new Error('IndexedDB unavailable'));
              return;
            }
            const req = indexedDB.open(THUMB_DB_NAME, 1);
            req.onupgradeneeded = function (event) {
              const db = event.target.result;
              if (!db.objectStoreNames.contains(THUMB_STORE_NAME)) {
                const store = db.createObjectStore(THUMB_STORE_NAME, { keyPath: 'id' });
                store.createIndex('lastUsedAt', 'lastUsedAt', { unique: false });
              }
            };
            req.onsuccess = function () { resolve(req.result); };
            req.onerror = function () { reject(req.error || new Error('Thumb DB open failed')); };
          } catch (err) {
            reject(err);
          }
        });
      },
      getMany: function (ids) {
        if (!Array.isArray(ids) || ids.length === 0) return Promise.resolve({});
        return ThumbCacheStore.open().then(function (db) {
          return new Promise(function (resolve) {
            const out = {};
            let done = 0;
            let tx;
            try {
              tx = db.transaction(THUMB_STORE_NAME, 'readonly');
            } catch (err) {
              db.close();
              resolve(out);
              return;
            }
            const store = tx.objectStore(THUMB_STORE_NAME);
            ids.forEach(function (id) {
              const req = store.get(id);
              req.onsuccess = function () {
                if (req.result && req.result.dataUrl) {
                  out[id] = req.result;
                }
                done++;
              };
              req.onerror = function () { done++; };
            });
            tx.oncomplete = function () {
              db.close();
              resolve(out);
            };
            tx.onerror = function () {
              db.close();
              resolve(out);
            };
          });
        }).catch(function () { return {}; });
      },
      put: function (record) {
        if (!record || !record.id || !record.dataUrl) return Promise.resolve(false);
        return ThumbCacheStore.open().then(function (db) {
          return new Promise(function (resolve) {
            try {
              const tx = db.transaction(THUMB_STORE_NAME, 'readwrite');
              tx.objectStore(THUMB_STORE_NAME).put(record);
              tx.oncomplete = function () { db.close(); resolve(true); };
              tx.onerror = function () { db.close(); resolve(false); };
            } catch (err) {
              db.close();
              resolve(false);
            }
          });
        }).catch(function () { return false; });
      },
      count: function () {
        return ThumbCacheStore.open().then(function (db) {
          return new Promise(function (resolve) {
            try {
              const tx = db.transaction(THUMB_STORE_NAME, 'readonly');
              const req = tx.objectStore(THUMB_STORE_NAME).count();
              req.onsuccess = function () { resolve(req.result || 0); };
              req.onerror = function () { resolve(0); };
              tx.oncomplete = function () { db.close(); };
            } catch (err) {
              db.close();
              resolve(0);
            }
          });
        }).catch(function () { return 0; });
      },
      clear: function () {
        return ThumbCacheStore.open().then(function (db) {
          return new Promise(function (resolve) {
            try {
              const tx = db.transaction(THUMB_STORE_NAME, 'readwrite');
              tx.objectStore(THUMB_STORE_NAME).clear();
              tx.oncomplete = function () { db.close(); resolve(true); };
              tx.onerror = function () { db.close(); resolve(false); };
            } catch (err) {
              db.close();
              resolve(false);
            }
          });
        }).catch(function () { return false; });
      },
      pruneIfNeeded: function (maxItems) {
        const cap = maxItems || THUMB_MAX_ITEMS;
        return ThumbCacheStore.open().then(function (db) {
          return new Promise(function (resolve) {
            try {
              const tx = db.transaction(THUMB_STORE_NAME, 'readwrite');
              const store = tx.objectStore(THUMB_STORE_NAME);
              const countReq = store.count();
              countReq.onsuccess = function () {
                let toDelete = (countReq.result || 0) - cap;
                if (toDelete <= 0) return;
                const idx = store.index('lastUsedAt');
                const cursorReq = idx.openCursor();
                cursorReq.onsuccess = function (e) {
                  const cursor = e.target.result;
                  if (cursor && toDelete > 0) {
                    cursor.delete();
                    toDelete--;
                    cursor.continue();
                  }
                };
              };
              tx.oncomplete = function () { db.close(); resolve(true); };
              tx.onerror = function () { db.close(); resolve(false); };
            } catch (err) {
              db.close();
              resolve(false);
            }
          });
        }).catch(function () { return false; });
      }
    };

    function compressThumbDataUrl(dataUrl) {
      if (!dataUrl || dataUrl.length <= 45000) {
        return Promise.resolve(dataUrl);
      }
      return new Promise(function (resolve) {
        const img = new Image();
        img.onload = function () {
          try {
            const w = img.naturalWidth || img.width;
            const h = img.naturalHeight || img.height;
            if (!w || !h) { resolve(dataUrl); return; }
            const maxEdge = THUMB_MAX_EDGE;
            const scale = Math.min(1, maxEdge / Math.max(w, h));
            const tw = Math.max(1, Math.round(w * scale));
            const th = Math.max(1, Math.round(h * scale));
            const canvas = document.createElement('canvas');
            canvas.width = tw;
            canvas.height = th;
            const ctx = canvas.getContext('2d');
            if (!ctx) { resolve(dataUrl); return; }
            ctx.drawImage(img, 0, 0, tw, th);
            let out = '';
            try {
              out = canvas.toDataURL('image/webp', 0.78);
              if (out.indexOf('data:image/webp') !== 0) {
                out = '';
              }
            } catch (err) {
              out = '';
            }
            if (!out) {
              out = canvas.toDataURL('image/jpeg', 0.78);
            }
            resolve(out && out.length < dataUrl.length ? out : dataUrl);
          } catch (err) {
            resolve(dataUrl);
          }
        };
        img.onerror = function () { resolve(dataUrl); };
        img.src = dataUrl;
      });
    }

    function applyThumbToDom(id, dataUrl) {
      if (!dataUrl) return;
      const item = state.items.find(function (it) { return it.id === id; });
      if (!item) return;

      // อัปเดตมุมมองการ์ด (Grid)
      const slot = document.querySelector('[data-thumb-slot="' + id + '"]');
      if (slot && slot.classList.contains('file-card-top')) {
        const chk = slot.querySelector('[data-check-id]');
        const isChecked = chk ? chk.checked : false;
        const isVideo = slot.getAttribute('data-is-video') === '1';
        slot.className = 'file-card-thumb-wrap';
        slot.innerHTML =
          '<span class="file-card-thumb-check"><input type="checkbox" class="item-checkbox" data-check-id="' + escapeHtml(id) + '" ' + (isChecked ? 'checked' : '') + ' /></span>' +
          '<img class="file-card-thumb-img" src="' + dataUrl + '" alt="' + escapeHtml(item.name) + '" loading="lazy" />' +
          (isVideo ? '<span class="file-card-play-badge"><svg width="14" height="14" viewBox="0 0 24 24" fill="currentColor"><polygon points="6 4 20 12 6 20 6 4"/></svg></span>' : '');
        const newChk = slot.querySelector('[data-check-id]');
        if (newChk) {
          newChk.addEventListener('click', function (e) { e.stopPropagation(); });
          newChk.addEventListener('change', function () { toggleSelectItem(item, newChk.checked); });
        }
      }

      // อัปเดตมุมมองตาราง (List)
      const listSlot = document.querySelector('[data-list-thumb-slot="' + id + '"]');
      if (listSlot && !listSlot.classList.contains('list-thumb-wrap')) {
        const isListVideo = listSlot.getAttribute('data-is-video') === '1';
        listSlot.className = 'list-thumb-wrap';
        listSlot.innerHTML =
          '<img class="list-thumb-img" src="' + dataUrl + '" alt="' + escapeHtml(item.name) + '" loading="lazy" />' +
          (isListVideo ? '<span class="list-play-badge"><svg width="9" height="9" viewBox="0 0 24 24" fill="currentColor"><polygon points="6 4 20 12 6 20 6 4"/></svg></span>' : '');
      }
    }

    function hydrateAndLoadThumbnails(mediaItems) {
      if (!Array.isArray(mediaItems) || mediaItems.length === 0) return;
      state.thumbLoadSeq++;
      const seq = state.thumbLoadSeq;
      const ids = mediaItems.map(function (m) { return m.id; });
      const updatedMap = {};
      mediaItems.forEach(function (m) {
        updatedMap[m.id] = m.updatedAt || '';
      });

      ThumbCacheStore.getMany(ids).then(function (cachedMap) {
        if (seq !== state.thumbLoadSeq) return;
        const missingIds = [];
        const now = Date.now();
        mediaItems.forEach(function (m) {
          const cached = cachedMap[m.id];
          const isFresh = cached && cached.dataUrl && (!m.updatedAt || cached.updatedAt === m.updatedAt);
          if (isFresh) {
            state.thumbCache[m.id] = cached.dataUrl;
            applyThumbToDom(m.id, cached.dataUrl);
            // อัปเดต lastUsedAt เบื้องหลังเพื่อ LRU
            ThumbCacheStore.put({
              id: m.id,
              updatedAt: cached.updatedAt || m.updatedAt || '',
              dataUrl: cached.dataUrl,
              lastUsedAt: now
            });
          } else {
            missingIds.push(m.id);
          }
        });

        if (missingIds.length > 0) {
          loadThumbnailsQueue(missingIds, seq, updatedMap);
        }
      });
    }

    function loadThumbnailsQueue(fileIds, existingSeq, updatedAtMap) {
      if (!fileIds || fileIds.length === 0) return;
      const seq = existingSeq !== undefined ? existingSeq : (++state.thumbLoadSeq);
      const batchSize = 6;
      const batches = [];
      for (let i = 0; i < fileIds.length; i += batchSize) {
        batches.push(fileIds.slice(i, i + batchSize));
      }

      fileIds.forEach(function (id) {
        if (state.thumbCache[id] === undefined) state.thumbCache[id] = null;
      });

      let cursor = 0;
      const concurrency = Math.min(2, batches.length);

      function runWorker() {
        if (seq !== state.thumbLoadSeq || cursor >= batches.length) return Promise.resolve();
        const batch = batches[cursor++];
        return callServer('getThumbnailsBatch', state.token, batch, getFolderTokensMap())
          .then(function (res) {
            if (seq !== state.thumbLoadSeq) return;
            const map = (res && res.thumbnails) || {};
            const now = Date.now();
            const savePromises = [];
            batch.forEach(function (id) {
              const dataUrl = map[id] || '';
              if (dataUrl) {
                state.thumbCache[id] = dataUrl;
                applyThumbToDom(id, dataUrl);
                const itemRef = state.items.find(function (it) { return it.id === id; });
                const itemUpdatedAt = (updatedAtMap && updatedAtMap[id]) || (itemRef && itemRef.updatedAt) || '';
                savePromises.push(
                  compressThumbDataUrl(dataUrl).then(function (smallUrl) {
                    if (smallUrl && smallUrl !== dataUrl && state.thumbCache[id] === dataUrl) {
                      state.thumbCache[id] = smallUrl;
                    }
                    return ThumbCacheStore.put({
                      id: id,
                      updatedAt: itemUpdatedAt,
                      dataUrl: smallUrl || dataUrl,
                      lastUsedAt: now
                    });
                  })
                );
              } else {
                state.thumbCache[id] = '';
              }
            });
            if (savePromises.length > 0) {
              Promise.all(savePromises).then(function () {
                ThumbCacheStore.pruneIfNeeded(THUMB_MAX_ITEMS);
              });
            }
          })
          .catch(function () {
            if (seq !== state.thumbLoadSeq) return;
            batch.forEach(function (id) {
              if (!state.thumbCache[id]) {
                delete state.thumbCache[id];
              }
            });
          })
          .then(function () {
            return runWorker();
          });
      }

      for (let w = 0; w < concurrency; w++) {
        runWorker();
      }
    }

    function updateThumbCacheSettingsUI() {
      const infoEl = $('settingsThumbCacheInfo');
      if (!infoEl) return;
      ThumbCacheStore.count().then(function (cnt) {
        infoEl.textContent = cnt > 0
          ? 'บันทึกรูปตัวอย่างไว้ในเครื่องแล้ว ' + cnt + ' รายการ (สูงสุด ' + THUMB_MAX_ITEMS + ' รายการ)'
          : 'ยังไม่มีแคชรูปตัวอย่างในเครื่อง';
      });
    }

    function handleOpenItem(item) {
      if (state.mode === 'trash') return;
      if (item.isFolder) {
        if (item.isLocked && !state.unlockedFolders[item.id]) {
          openUnlockFolderModal(item.id, item.name, function () {
            loadFolder(item.id);
            loadFolderTree();
          });
          return;
        }
        loadFolder(item.id);
      } else {
        openPreview(item);
      }
    }

    function wireItemEvents(el, item) {
      const chk = el.querySelector('[data-check-id]');
      if (chk) {
        chk.addEventListener('click', function (e) {
          e.stopPropagation();
        });
        chk.addEventListener('change', function () {
          toggleSelectItem(item, chk.checked);
        });
      }

      const openTrigger = el.querySelector('[data-open-id]');
      if (openTrigger) {
        openTrigger.addEventListener('click', function (e) {
          e.stopPropagation();
          handleOpenItem(item);
        });
      }

      if (state.viewMode === 'grid') {
        el.addEventListener('click', function (e) {
          if (e.target.closest('button') || e.target.closest('input')) return;
          handleOpenItem(item);
        });
      }

      const actionBtns = el.querySelectorAll('[data-action]');
      actionBtns.forEach(function (btn) {
        btn.addEventListener('click', function (e) {
          e.stopPropagation();
          const act = btn.getAttribute('data-action');
          if (act === 'preview') openPreview(item);
          else if (act === 'download') downloadFile(item);
          else if (act === 'rename') openRenameModal(item);
          else if (act === 'move') openMoveModal([{ id: item.id, isFolder: Boolean(item.isFolder), name: item.name }]);
          else if (act === 'trash') confirmTrash([{ id: item.id, isFolder: Boolean(item.isFolder), name: item.name }]);
          else if (act === 'restore') restoreItems([{ id: item.id, isFolder: Boolean(item.isFolder), name: item.name }]);
          else if (act === 'setup-lock') openSetupFolderLockModal(item);
          else if (act === 'unlock-folder') {
            openUnlockFolderModal(item.id, item.name, function () {
              loadFolder(item.id);
              loadFolderTree();
            });
          } else if (act === 'relock') relockFolder(item.id);
          else if (act === 'manage-lock') openManageLockModal(item.id, item.name);
        });
      });

      if (state.mode !== 'trash') {
        el.setAttribute('draggable', 'true');
        el.addEventListener('dragstart', function (e) {
          let dragPayload;
          if (state.selectedMap[item.id]) {
            dragPayload = getSelectedItemsArray();
          } else {
            dragPayload = [{ id: item.id, isFolder: Boolean(item.isFolder), name: item.name }];
          }
          state.internalDragItems = dragPayload;
          e.dataTransfer.setData(INTERNAL_DRAG_MIME, JSON.stringify(dragPayload));
          e.dataTransfer.effectAllowed = 'move';
        });
        el.addEventListener('dragend', function () {
          state.internalDragItems = null;
          document.querySelectorAll('.drop-target').forEach(function (n) {
            n.classList.remove('drop-target');
          });
        });

        if (item.isFolder) {
          attachFolderDropTarget(el, item.id);
        }
      }
    }

    function isInternalDrag(e) {
      if (state.internalDragItems) return true;
      if (!e.dataTransfer || !e.dataTransfer.types) return false;
      for (let i = 0; i < e.dataTransfer.types.length; i++) {
        if (e.dataTransfer.types[i] === INTERNAL_DRAG_MIME) return true;
      }
      return false;
    }

    function hasExternalFiles(e) {
      if (isInternalDrag(e)) return false;
      if (!e.dataTransfer || !e.dataTransfer.types) return false;
      for (let i = 0; i < e.dataTransfer.types.length; i++) {
        if (e.dataTransfer.types[i] === 'Files') return true;
      }
      return false;
    }

    function attachFolderDropTarget(el, destFolderId) {
      el.addEventListener('dragover', function (e) {
        if (!isInternalDrag(e)) return;
        e.preventDefault();
        e.stopPropagation();
        e.dataTransfer.dropEffect = 'move';
        el.classList.add('drop-target');
      });
      el.addEventListener('dragleave', function () {
        el.classList.remove('drop-target');
      });
      el.addEventListener('drop', function (e) {
        if (!isInternalDrag(e)) return;
        e.preventDefault();
        e.stopPropagation();
        el.classList.remove('drop-target');
        let items = state.internalDragItems;
        if (!items) {
          try {
            items = JSON.parse(e.dataTransfer.getData(INTERNAL_DRAG_MIME));
          } catch (err) {
            items = null;
          }
        }
        state.internalDragItems = null;
        if (!Array.isArray(items) || items.length === 0) return;
        if (items.some(function (it) { return it.isFolder && it.id === destFolderId; })) {
          showToast('ไม่สามารถย้ายโฟลเดอร์เข้าไปในตัวเองได้', 'error');
          return;
        }
        performMoveItems(items, destFolderId);
      });
    }

    // ================= Folder Lock & Encryption Flows =================

    function openSetupFolderLockModal(folderItem) {
      state.setupLockTarget = folderItem;
      $('setupLockFolderName').textContent = 'โฟลเดอร์: ' + folderItem.name;
      $('setupLockPassword').value = '';
      $('setupLockPasswordConfirm').value = '';
      $('setupLockError').classList.add('hidden');
      $('setupLockSubmitBtn').disabled = false;
      $('setupLockCancelBtn').disabled = false;
      setModalOpen('folderLockSetupModal', true);
      setTimeout(function () {
        $('setupLockPassword').focus();
      }, 60);
    }

    function openUnlockFolderModal(folderId, folderName, afterUnlockCallback) {
      state.unlockTarget = {
        folderId: folderId,
        folderName: folderName || 'โฟลเดอร์สำรองข้อมูล',
        afterUnlockCallback: afterUnlockCallback || null
      };
      $('unlockFolderTitle').textContent = state.unlockTarget.folderName;
      $('unlockFolderPassword').value = '';
      $('unlockFolderError').classList.add('hidden');
      $('unlockFolderSubmitBtn').disabled = false;
      setModalOpen('folderUnlockModal', true);
      setTimeout(function () {
        $('unlockFolderPassword').focus();
      }, 60);
    }

    function relockFolder(lockRootId) {
      const info = state.unlockedFolders[lockRootId];
      delete state.unlockedFolders[lockRootId];
      const promise = info && info.folderToken
        ? callServer('lockFolderSession', state.token, info.folderToken).catch(function () {})
        : Promise.resolve();

      promise.then(function () {
        showToast('ล็อกโฟลเดอร์เรียบร้อยแล้ว', 'success');
        if (state.lockContext && state.lockContext.lockRootId === lockRootId) {
          state.lockContext = { isInsideLocked: false, lockRootId: '', lockRootName: '' };
          loadFolder(state.rootFolderId);
        } else {
          refreshCurrentView();
        }
        loadFolderTree();
      });
    }

    function openManageLockModal(lockRootId, lockRootName) {
      state.manageLockRootId = lockRootId;
      state.manageLockRootName = lockRootName || (state.unlockedFolders[lockRootId] && state.unlockedFolders[lockRootId].lockRootName) || 'โฟลเดอร์ที่ล็อก';
      $('manageLockFolderLabel').textContent = 'โฟลเดอร์: ' + state.manageLockRootName;
      $('manageCurrentPass').value = '';
      $('manageNewPass').value = '';
      $('manageNewPassConfirm').value = '';
      $('manageRemovePass').value = '';
      $('manageLockError').classList.add('hidden');
      $('manageBatchProgress').classList.add('hidden');
      const unlocked = state.unlockedFolders[lockRootId];
      const hasLegacy = Boolean(unlocked && unlocked.dekKey);
      const legacySec = $('manageLegacySection');
      if (legacySec) legacySec.classList.toggle('hidden', !hasLegacy);
      setModalOpen('folderLockManageModal', true);
    }

    function encryptPlainFilesBatch(files, dekKey, labelEl, fillEl) {
      let done = 0;
      let skipped = 0;
      let failed = 0;
      const total = files.length;

      function updateProgress(msg) {
        const pct = total > 0 ? Math.round((done / total) * 100) : 100;
        labelEl.textContent = msg + ' (' + done + '/' + total + ')';
        fillEl.style.width = pct + '%';
      }

      function next(idx) {
        if (idx >= total) {
          return Promise.resolve({ encrypted: total - skipped - failed, skipped: skipped, failed: failed });
        }
        const f = files[idx];
        if (f.mimeType && f.mimeType.indexOf('application/vnd.google-apps.') === 0) {
          skipped++;
          done++;
          updateProgress('ข้ามเอกสาร Google Docs: ' + f.name);
          return next(idx + 1);
        }
        if (f.size > MAX_VAULT_FILE_BYTES) {
          skipped++;
          done++;
          updateProgress('ข้ามไฟล์ใหญ่เกิน 25 MB: ' + f.name);
          return next(idx + 1);
        }

        updateProgress('กำลังเข้ารหัส: ' + f.name);
        return callServer('getFilePreviewData', state.token, f.id, getFolderTokensMap())
          .then(function (data) {
            if (data.tooLarge || data.isGoogleDoc || !data.base64) {
              skipped++;
              return null;
            }
            const rawBytes = VaultCrypto.base64ToUint8(data.base64);
            const meta = {
              name: data.name || f.name,
              mimeType: data.mimeType || f.mimeType || 'application/octet-stream',
              size: rawBytes.length
            };
            return Promise.all([
              VaultCrypto.encryptFileBytes(rawBytes.buffer, dekKey),
              VaultCrypto.encryptMeta(meta, dekKey)
            ]).then(function (pair) {
              const vaultName = VaultCrypto.randomVaultFileName();
              const encBase64 = VaultCrypto.uint8ToBase64(pair[0]);
              return callServer('replaceWithEncryptedFile', state.token, f.id, vaultName, encBase64, pair[1], getFolderTokensMap());
            });
          })
          .catch(function () {
            failed++;
          })
          .then(function () {
            done++;
            updateProgress('ดำเนินการแล้ว');
            return next(idx + 1);
          });
      }

      return next(0);
    }

    function decryptAllFilesBatch(files, dekKey, labelEl, fillEl) {
      let done = 0;
      let failed = 0;
      const total = files.length;

      function updateProgress(msg) {
        const pct = total > 0 ? Math.round((done / total) * 100) : 100;
        labelEl.textContent = msg + ' (' + done + '/' + total + ')';
        fillEl.style.width = pct + '%';
      }

      function next(idx) {
        if (idx >= total) {
          return Promise.resolve({ decrypted: total - failed, failed: failed });
        }
        const f = files[idx];
        updateProgress('กำลังถอดรหัสไฟล์ที่ ' + (idx + 1));
        return callServer('getFilePreviewData', state.token, f.id, getFolderTokensMap())
          .then(function (data) {
            if (!data.base64) {
              throw new Error('ไม่พบข้อมูลไฟล์');
            }
            const encBytes = VaultCrypto.base64ToUint8(data.base64);
            return Promise.all([
              VaultCrypto.decryptFileBytes(encBytes, dekKey),
              VaultCrypto.decryptMeta(data.encMeta || f.encMeta, dekKey)
            ]).then(function (pair) {
              const plainBytes = pair[0];
              const meta = pair[1] || { name: 'decrypted_' + idx, mimeType: 'application/octet-stream' };
              const plainBase64 = VaultCrypto.uint8ToBase64(plainBytes);
              return callServer(
                'replaceWithDecryptedFile',
                state.token,
                f.id,
                meta.name,
                meta.mimeType || 'application/octet-stream',
                plainBase64,
                getFolderTokensMap()
              );
            });
          })
          .catch(function () {
            failed++;
          })
          .then(function () {
            done++;
            updateProgress('ดำเนินการแล้ว');
            return next(idx + 1);
          });
      }

      return next(0);
    }

    function runEncryptExistingInCurrentLock(lockRootId, labelEl, fillEl, progressBox, onDone) {
      const unlocked = state.unlockedFolders[lockRootId];
      if (!unlocked || !unlocked.dekKey) {
        showToast('กรุณาปลดล็อกโฟลเดอร์ก่อน', 'error');
        return;
      }
      state.vaultBusy = true;
      progressBox.classList.remove('hidden');
      labelEl.textContent = 'กำลังสแกนหาไฟล์ที่ยังไม่เข้ารหัส...';
      fillEl.style.width = '10%';

      callServer('listFolderFilesByEncryption', state.token, lockRootId, false, getFolderTokensMap())
        .then(function (res) {
          const files = res.files || [];
          if (files.length === 0) {
            fillEl.style.width = '100%';
            labelEl.textContent = 'ทุกไฟล์ในโฟลเดอร์นี้ถูกเข้ารหัสเรียบร้อยแล้ว';
            showToast('ไม่มีไฟล์ที่ต้องเข้ารหัสเพิ่มเติม', 'success');
            return { encrypted: 0, skipped: 0, failed: 0 };
          }
          return encryptPlainFilesBatch(files, unlocked.dekKey, labelEl, fillEl);
        })
        .then(function (summary) {
          if (summary.encrypted > 0) {
            showToast(
              'เข้ารหัสสำเร็จ ' + summary.encrypted + ' ไฟล์' +
              (summary.skipped ? ' (ข้าม ' + summary.skipped + ')' : '') +
              (summary.failed ? ' (ล้มเหลว ' + summary.failed + ')' : '') +
              ' — ไฟล์เดิมถูกย้ายไปถังขยะ Drive',
              'success'
            );
          } else if (summary.skipped > 0 || summary.failed > 0) {
            showToast('ข้าม ' + summary.skipped + ' ไฟล์, ล้มเหลว ' + summary.failed + ' ไฟล์', 'error');
          }
        })
        .catch(function (err) {
          showToast(err.message, 'error');
        })
        .then(function () {
          state.vaultBusy = false;
          if (typeof onDone === 'function') onDone();
        });
    }

    // ================= Background Upload Store (IndexedDB) & SW =================

    const BgUploadStore = {
      open: function () {
        return new Promise(function (resolve, reject) {
          try {
            if (typeof indexedDB === 'undefined') {
              reject(new Error('IndexedDB unavailable'));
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
          } catch (err) {
            reject(err);
          }
        });
      },
      put: function (record) {
        return BgUploadStore.open().then(function (db) {
          return new Promise(function (resolve, reject) {
            const tx = db.transaction(BG_STORE_NAME, 'readwrite');
            const req = tx.objectStore(BG_STORE_NAME).put(record);
            req.onsuccess = function () { resolve(record); };
            req.onerror = function () { reject(req.error); };
            tx.oncomplete = function () { db.close(); };
          });
        }).catch(function () { return null; });
      },
      get: function (id) {
        return BgUploadStore.open().then(function (db) {
          return new Promise(function (resolve, reject) {
            const tx = db.transaction(BG_STORE_NAME, 'readonly');
            const req = tx.objectStore(BG_STORE_NAME).get(id);
            req.onsuccess = function () { resolve(req.result || null); };
            req.onerror = function () { reject(req.error); };
            tx.oncomplete = function () { db.close(); };
          });
        }).catch(function () { return null; });
      },
      getAll: function () {
        return BgUploadStore.open().then(function (db) {
          return new Promise(function (resolve, reject) {
            const tx = db.transaction(BG_STORE_NAME, 'readonly');
            const req = tx.objectStore(BG_STORE_NAME).getAll();
            req.onsuccess = function () { resolve(Array.isArray(req.result) ? req.result : []); };
            req.onerror = function () { reject(req.error); };
            tx.oncomplete = function () { db.close(); };
          });
        }).catch(function () { return []; });
      },
      remove: function (id) {
        return BgUploadStore.open().then(function (db) {
          return new Promise(function (resolve, reject) {
            const tx = db.transaction(BG_STORE_NAME, 'readwrite');
            const req = tx.objectStore(BG_STORE_NAME).delete(id);
            req.onsuccess = function () { resolve(true); };
            req.onerror = function () { reject(req.error); };
            tx.oncomplete = function () { db.close(); };
          });
        }).catch(function () { return false; });
      }
    };

    function isBackgroundFetchSupported() {
      return !IS_GAS_IFRAME && Boolean(state.swReg && 'backgroundFetch' in state.swReg);
    }

    function isBackgroundFetchEnabled() {
      return isBackgroundFetchSupported() && state.bgUploadEnabled;
    }

    function updateBgUploadSettingsUI() {
      const toggle = $('settingsBgUploadToggle');
      const statusEl = $('settingsBgUploadStatus');
      const notifyBtn = $('requestNotifyBtn');
      if (!toggle || !statusEl || !notifyBtn) return;

      toggle.checked = state.bgUploadEnabled;

      if (IS_GAS_IFRAME) {
        toggle.disabled = true;
        statusEl.textContent = 'หน้าต่าง Apps Script ไม่รองรับอัปโหลดพื้นหลัง กรุณาใช้งานผ่านลิงก์ GitHub Pages (ระบบจะใช้โหมดแบ่งส่งทีละ 16 MB แทน)';
      } else if (!('serviceWorker' in navigator) || !window.isSecureContext) {
        toggle.disabled = true;
        statusEl.textContent = 'เบราว์เซอร์นี้ไม่รองรับ Service Worker ระบบจะใช้โหมดแบ่งส่งทีละ 16 MB และหยุดรอ/ต่อจุดเดิมอัตโนมัติ';
      } else if (!isBackgroundFetchSupported()) {
        toggle.disabled = false;
        statusEl.textContent = 'เบราว์เซอร์นี้ไม่รองรับ Background Fetch (เช่น Safari/iOS) ระบบจะใช้โหมดแบ่งส่งทีละ 16 MB พร้อม Screen Wake Lock และต่อจุดเดิมอัตโนมัติเมื่อกลับมาเปิดหน้าจอ';
      } else if (state.bgUploadEnabled) {
        toggle.disabled = false;
        statusEl.textContent = 'พร้อมใช้งาน: รองรับการอัปโหลดพื้นหลัง ปิดหน้าจอหรือสลับแอปได้เลย (แนะนำ "เพิ่มลงในหน้าจอหลัก" บน Android เพื่อความเสถียรสูงสุด)';
      } else {
        toggle.disabled = false;
        statusEl.textContent = 'ปิดโหมดอัปโหลดพื้นหลังอยู่ (จะใช้โหมดแบ่งส่งทีละ 16 MB และหยุดรอ/ต่อจุดเดิมแทน)';
      }

      if (typeof Notification === 'undefined') {
        notifyBtn.disabled = true;
        notifyBtn.textContent = 'เบราว์เซอร์นี้ไม่รองรับการแจ้งเตือน';
      } else if (Notification.permission === 'granted') {
        notifyBtn.disabled = true;
        notifyBtn.textContent = 'อนุญาตการแจ้งเตือนแล้ว';
      } else if (Notification.permission === 'denied') {
        notifyBtn.disabled = true;
        notifyBtn.textContent = 'การแจ้งเตือนถูกปิดในตั้งค่าเบราว์เซอร์';
      } else {
        notifyBtn.disabled = false;
        notifyBtn.textContent = 'อนุญาตแจ้งเตือนสถานะอัปโหลด';
      }
    }

    function registerServiceWorker() {
      if (IS_GAS_IFRAME || !('serviceWorker' in navigator) || !window.isSecureContext) {
        return;
      }
      navigator.serviceWorker.register('./sw.js', { scope: './' })
        .then(function (reg) {
          if (reg && typeof reg.update === 'function') {
            reg.update().catch(function () {});
          }
          return navigator.serviceWorker.ready;
        })
        .then(function (reg) {
          state.swReg = reg;
          updateBgUploadSettingsUI();
          if (state.token) {
            syncBackgroundUploads();
          }
        })
        .catch(function () {});

      navigator.serviceWorker.addEventListener('message', function (event) {
        const data = event && event.data;
        if (!data || data.type !== 'BG_UPLOAD_EVENT') return;
        if (state.token) {
          syncBackgroundUploads();
          if (state.mode === 'files') {
            loadFolder(state.currentFolderId || state.rootFolderId);
          }
          refreshStorage();
        }
      });
    }

    function ensureSwController() {
      if (IS_GAS_IFRAME || !('serviceWorker' in navigator) || !window.isSecureContext) {
        return Promise.resolve(null);
      }
      if (navigator.serviceWorker.controller) {
        return Promise.resolve(navigator.serviceWorker.controller);
      }
      return new Promise(function (resolve) {
        let settled = false;
        const timer = setTimeout(function () {
          if (settled) return;
          settled = true;
          navigator.serviceWorker.removeEventListener('controllerchange', onChange);
          resolve(navigator.serviceWorker.controller || null);
        }, 2000);
        function onChange() {
          if (settled) return;
          settled = true;
          clearTimeout(timer);
          navigator.serviceWorker.removeEventListener('controllerchange', onChange);
          resolve(navigator.serviceWorker.controller || null);
        }
        navigator.serviceWorker.addEventListener('controllerchange', onChange);
        navigator.serviceWorker.ready.then(function (reg) {
          if (settled) return;
          if (navigator.serviceWorker.controller) {
            settled = true;
            clearTimeout(timer);
            navigator.serviceWorker.removeEventListener('controllerchange', onChange);
            resolve(navigator.serviceWorker.controller);
          } else if (reg && reg.active) {
            // รอ controllerchange อีกครู่ก่อน timeout
          }
        }).catch(function () {
          if (!settled) {
            settled = true;
            clearTimeout(timer);
            navigator.serviceWorker.removeEventListener('controllerchange', onChange);
            resolve(null);
          }
        });
      });
    }

    function sendSwMessageWithAck(controller, payload) {
      if (!controller) return Promise.resolve(false);
      return new Promise(function (resolve) {
        let settled = false;
        const timer = setTimeout(function () {
          if (!settled) {
            settled = true;
            resolve(false);
          }
        }, 2000);
        try {
          const ch = new MessageChannel();
          ch.port1.onmessage = function () {
            if (!settled) {
              settled = true;
              clearTimeout(timer);
              resolve(true);
            }
          };
          controller.postMessage(payload, [ch.port2]);
        } catch (err) {
          try {
            controller.postMessage(payload);
            if (!settled) {
              settled = true;
              clearTimeout(timer);
              resolve(true);
            }
          } catch (err2) {
            if (!settled) {
              settled = true;
              clearTimeout(timer);
              resolve(false);
            }
          }
        }
      });
    }

    function registerStreamInSw(info) {
      return ensureSwController().then(function (controller) {
        if (!controller) return false;
        return sendSwMessageWithAck(controller, {
          type: 'REGISTER_STREAM',
          streamKey: info.streamKey,
          fileId: info.fileId,
          accessToken: info.accessToken,
          mimeType: info.mimeType,
          name: info.name,
          size: info.size,
          expiresAt: info.expiresAt
        });
      });
    }

    function removeStreamInSw(streamKey) {
      if (!streamKey || IS_GAS_IFRAME || !('serviceWorker' in navigator)) return;
      const ctrl = navigator.serviceWorker.controller;
      if (!ctrl) return;
      try {
        ctrl.postMessage({ type: 'REMOVE_STREAM', streamKey: streamKey });
      } catch (err) {}
    }

    function startStreamKeepAlive(streamInfo) {
      stopStreamKeepAlive();
      if (IS_GAS_IFRAME || !streamInfo || !('serviceWorker' in navigator)) return;
      state.streamKeepAliveTimer = setInterval(function () {
        const info = state.activeStreamInfo;
        if (!info || Date.now() >= info.expiresAt) {
          stopStreamKeepAlive();
          return;
        }
        const ctrl = navigator.serviceWorker.controller;
        if (!ctrl) return;
        try {
          ctrl.postMessage({
            type: 'PING_STREAM',
            streamKey: info.streamKey,
            fileId: info.fileId,
            accessToken: info.accessToken,
            mimeType: info.mimeType,
            name: info.name,
            size: info.size,
            expiresAt: info.expiresAt
          });
        } catch (err) {}
      }, 20000);
    }

    function stopStreamKeepAlive() {
      if (state.streamKeepAliveTimer) {
        clearInterval(state.streamKeepAliveTimer);
        state.streamKeepAliveTimer = null;
      }
    }

    function clearAllSwStreams() {
      if (IS_GAS_IFRAME || !('serviceWorker' in navigator)) return;
      const ctrl = navigator.serviceWorker.controller;
      if (!ctrl) return;
      try {
        ctrl.postMessage({ type: 'CLEAR_STREAMS' });
      } catch (err) {}
    }

    function triggerStreamDownload(streamInfo) {
      return registerStreamInSw(streamInfo).then(function (ok) {
        if (!ok) return false;
        const url =
          './__stream__/' +
          encodeURIComponent(streamInfo.streamKey) +
          '/' +
          encodeURIComponent(streamInfo.fileId) +
          '?download=1';
        const a = document.createElement('a');
        a.href = url;
        a.download = streamInfo.name || 'file';
        document.body.appendChild(a);
        a.click();
        setTimeout(function () {
          if (a.parentNode) a.parentNode.removeChild(a);
        }, 1500);
        return true;
      });
    }

    function acquireWakeLock() {
      if (state.wakeLock || !('wakeLock' in navigator) || !navigator.wakeLock || document.hidden) return;
      navigator.wakeLock.request('screen')
        .then(function (sentinel) {
          state.wakeLock = sentinel;
          sentinel.addEventListener('release', function () {
            if (state.wakeLock === sentinel) {
              state.wakeLock = null;
            }
          });
        })
        .catch(function () {});
    }

    function releaseWakeLock() {
      if (!state.wakeLock) return;
      const sentinel = state.wakeLock;
      state.wakeLock = null;
      try {
        sentinel.release().catch(function () {});
      } catch (err) {}
    }

    function waitUntilVisibleAndOnline() {
      if (!document.hidden && navigator.onLine !== false) {
        return Promise.resolve();
      }
      return new Promise(function (resolve) {
        let done = false;
        function check() {
          if (done) return;
          if (!document.hidden && navigator.onLine !== false) {
            done = true;
            document.removeEventListener('visibilitychange', check);
            window.removeEventListener('online', check);
            resolve();
          }
        }
        document.addEventListener('visibilitychange', check);
        window.addEventListener('online', check);
      });
    }

    // ================= Upload Queue =================

    function handleFilesUpload(fileList) {
      if (state.mode === 'trash') {
        showToast('กรุณาออกจากหน้าถังขยะก่อนอัปโหลดไฟล์', 'error');
        return;
      }
      const files = Array.prototype.slice.call(fileList || []);
      if (files.length === 0) return;

      const targetFolderId = state.currentFolderId || state.rootFolderId;
      const existingNames = {};
      state.items.forEach(function (it) {
        if (!it.isFolder && it.name) {
          existingNames[String(it.name).trim().toLowerCase()] = true;
        }
      });
      state.uploadQueue.forEach(function (j) {
        if (
          j.targetFolderId === targetFolderId &&
          (j.status === 'pending' || j.status === 'running' || j.status === 'done') &&
          j.name
        ) {
          existingNames[String(j.name).trim().toLowerCase()] = true;
        }
      });

      const seenInBatch = {};
      const duplicateNames = [];
      const dupAdded = {};
      files.forEach(function (f) {
        const key = String(f.name || '').trim().toLowerCase();
        if (existingNames[key] || seenInBatch[key]) {
          if (!dupAdded[key]) {
            dupAdded[key] = true;
            duplicateNames.push(f.name);
          }
        }
        seenInBatch[key] = true;
      });

      if (duplicateNames.length > 0) {
        state.pendingUploadBatch = {
          files: files,
          targetFolderId: targetFolderId,
          existingNames: existingNames
        };
        $('dupSummaryText').textContent =
          'พบไฟล์ชื่อซ้ำ ' + duplicateNames.length + ' รายการ จากทั้งหมด ' + files.length + ' ไฟล์ที่เลือก';
        $('dupFileList').innerHTML = duplicateNames
          .map(function (name) {
            return '<div class="dup-file-row"><span>•</span><span>' + escapeHtml(name) + '</span></div>';
          })
          .join('');
        setModalOpen('duplicateUploadModal', true);
        return;
      }

      enqueueUploadFiles(files, targetFolderId, 'skip', existingNames);
    }

    function enqueueUploadFiles(files, targetFolderId, conflictMode, existingNames) {
      const seen = {};
      const existing = existingNames || {};
      let skippedCount = 0;
      const pendingJobs = [];

      files.forEach(function (file) {
        const key = String(file.name || '').trim().toLowerCase();
        const isDup = Boolean(existing[key] || seen[key]);
        seen[key] = true;

        if (conflictMode === 'skip' && isDup) {
          skippedCount++;
          state.uploadQueue.push({
            id: 'up_' + Date.now() + '_' + Math.random().toString(36).slice(2, 7),
            file: file,
            name: file.name,
            targetFolderId: targetFolderId,
            conflictMode: 'skip',
            status: 'skipped',
            progress: 100,
            message: 'ข้าม (ชื่อซ้ำ)'
          });
          return;
        }

        const tooBig = file.size > MAX_DIRECT_UPLOAD_BYTES;
        const job = {
          id: 'up_' + Date.now() + '_' + Math.random().toString(36).slice(2, 7),
          file: file,
          name: file.name,
          targetFolderId: targetFolderId,
          conflictMode: conflictMode || 'skip',
          status: tooBig ? 'error' : 'pending',
          progress: tooBig ? 100 : 0,
          message: tooBig ? 'ไฟล์ใหญ่เกินขีดจำกัด' : 'รอคิว'
        };
        state.uploadQueue.push(job);
        if (!tooBig) {
          pendingJobs.push(job);
        }
      });

      if (skippedCount > 0) {
        showToast('ข้ามไฟล์ที่ชื่อซ้ำ ' + skippedCount + ' รายการ', 'success');
      }

      renderUploadPanel();
      if (pendingJobs.length > 0 && isBackgroundFetchEnabled()) {
        const bgCandidates = pendingJobs.filter(function (j) { return j.file && j.file.size > 0; });
        const zeroByteJobs = pendingJobs.filter(function (j) { return !j.file || j.file.size === 0; });
        if (bgCandidates.length > 0) {
          startBackgroundUploadJobs(bgCandidates);
        }
        if (zeroByteJobs.length > 0 && !state.uploading) {
          processUploadQueue();
        }
        return;
      }
      if (!state.uploading) {
        processUploadQueue();
      }
    }

    function finalizeReplaceDuplicatesSafe(fileIds) {
      if (!Array.isArray(fileIds) || fileIds.length === 0 || !state.token) {
        return Promise.resolve();
      }
      return callServer('finalizeReplaceDuplicates', state.token, fileIds, getFolderTokensMap())
        .catch(function () {});
    }

    function attachBgFetchListeners(bgFetch, meta, entries) {
      const batchId = bgFetch.id;
      state.bgActiveMap[batchId] = bgFetch;
      if (state.bgAttachedIds[batchId]) {
        return;
      }
      state.bgAttachedIds[batchId] = true;

      function getBatchJobs() {
        return state.uploadQueue.filter(function (j) { return j.bgFetchId === batchId; });
      }

      function handleBgProgress() {
        const total = bgFetch.uploadTotal || (meta && meta.totalSize) || 0;
        const uploaded = bgFetch.uploaded || 0;
        const pct = total > 0 ? Math.min(99, Math.max(1, Math.round((uploaded / total) * 100))) : 1;
        const jobs = getBatchJobs();
        jobs.forEach(function (j) {
          if (j.status === 'bg_running') {
            j.progress = pct;
            j.message =
              pct + '% • ' + formatBytes(uploaded) + ' / ' + formatBytes(total) + ' (พื้นหลัง)';
          }
        });
        renderUploadPanel();
      }

      function handleBgFinish() {
        const result = bgFetch.result;
        if (!result) return;

        delete state.bgActiveMap[batchId];
        delete state.bgAttachedIds[batchId];
        const jobs = getBatchJobs();

        if (result === 'success') {
          jobs.forEach(function (j) {
            j.status = 'done';
            j.progress = 100;
            j.message = 'สำเร็จ (พื้นหลัง)';
          });
          const replaceIds = (meta && Array.isArray(meta.pendingReplaceFileIds)) ? meta.pendingReplaceFileIds : [];
          finalizeReplaceDuplicatesSafe(replaceIds)
            .then(function () {
              return BgUploadStore.remove(batchId);
            })
            .then(function () {
              renderUploadPanel();
              if (state.mode === 'files' && state.token) {
                loadFolder(state.currentFolderId || state.rootFolderId);
              }
              if (state.token) refreshStorage();
            });
          return;
        }

        // กรณีล้มเหลวหรือถูกยกเลิก
        const reason = bgFetch.failureReason || '';
        if (reason === 'cancelled-from-ui') {
          jobs.forEach(function (j) {
            j.status = 'error';
            j.progress = 100;
            j.message = 'ยกเลิกแล้ว';
          });
          BgUploadStore.remove(batchId);
          renderUploadPanel();
          return;
        }

        // หากยังมี File อยู่ใน RAM ให้ตรวจสอบไฟล์ที่สำเร็จแล้ว และส่งเฉพาะไฟล์ที่พลาดกลับไปแบ่งส่งทีละ 16 MB อัตโนมัติ
        if (Array.isArray(entries) && entries.length > 0 && typeof bgFetch.matchAll === 'function') {
          bgFetch.matchAll()
            .then(function (records) {
              const okByUrl = {};
              if (Array.isArray(records)) {
                return Promise.all(records.map(function (rec) {
                  return Promise.resolve(rec.responseReady)
                    .then(function (res) {
                      if (res && res.ok && rec.request && rec.request.url) {
                        okByUrl[rec.request.url] = true;
                      }
                    })
                    .catch(function () {});
                })).then(function () { return okByUrl; });
              }
              return okByUrl;
            })
            .catch(function () { return {}; })
            .then(function (okByUrl) {
              let fallbackCount = 0;
              const doneReplaceIds = [];
              entries.forEach(function (entry) {
                if (okByUrl[entry.uploadUrl]) {
                  entry.job.status = 'done';
                  entry.job.progress = 100;
                  entry.job.message = 'สำเร็จ (พื้นหลัง)';
                  if (Array.isArray(entry.replaceFileIds)) {
                    entry.replaceFileIds.forEach(function (rid) { doneReplaceIds.push(rid); });
                  }
                } else {
                  entry.job.status = 'pending';
                  entry.job.bgFetchId = '';
                  entry.job.progress = 0;
                  entry.job.message = 'สลับเป็นโหมดแบ่งส่ง...';
                  fallbackCount++;
                }
              });
              return finalizeReplaceDuplicatesSafe(doneReplaceIds)
                .then(function () { return BgUploadStore.remove(batchId); })
                .then(function () {
                  renderUploadPanel();
                  if (fallbackCount > 0) {
                    showToast('โหมดพื้นหลังขัดข้อง กำลังอัปโหลดต่อด้วยโหมดแบ่งส่งทีละ 16 MB (' + fallbackCount + ' ไฟล์)', 'error');
                    if (!state.uploading) processUploadQueue();
                  }
                });
            });
          return;
        }

        // ไม่มี File ใน RAM (เช่น เพิ่งเปิดหน้าเว็บกลับมาใหม่)
        jobs.forEach(function (j) {
          j.status = 'error';
          j.progress = 100;
          j.message = 'อัปโหลดพื้นหลังไม่สำเร็จ กรุณาลองใหม่';
        });
        BgUploadStore.remove(batchId);
        renderUploadPanel();
      }

      bgFetch.addEventListener('progress', function () {
        if (bgFetch.result) {
          handleBgFinish();
        } else {
          handleBgProgress();
        }
      });

      if (bgFetch.result) {
        handleBgFinish();
      } else {
        handleBgProgress();
      }
    }

    function startBackgroundUploadJobs(jobs) {
      if (!Array.isArray(jobs) || jobs.length === 0) return;

      // แยกกลุ่มตามโฟลเดอร์ปลายทางและ conflictMode (ปกติจะเหมือนกันทั้งชุด)
      const groups = {};
      jobs.forEach(function (job) {
        job.status = 'preparing';
        job.progress = 1;
        job.message = 'กำลังเตรียมส่งขึ้นพื้นหลัง...';
        const gKey = (job.targetFolderId || '') + '||' + (job.conflictMode || 'skip');
        if (!groups[gKey]) {
          groups[gKey] = {
            targetFolderId: job.targetFolderId,
            conflictMode: job.conflictMode || 'skip',
            jobs: []
          };
        }
        groups[gKey].jobs.push(job);
      });
      renderUploadPanel();

      let announcedBg = false;
      let fallbackToastShown = false;

      function announceBgStarted() {
        if (announcedBg) return;
        announcedBg = true;
        showToast('เริ่มอัปโหลดพื้นหลังแล้ว ปิดหน้าจอหรือสลับแอปได้เลย', 'success');
      }

      function revertJobsToForeground(targetJobs, notifyMsg) {
        if (!targetJobs || targetJobs.length === 0) return;
        targetJobs.forEach(function (j) {
          j.status = 'pending';
          j.bgFetchId = '';
          j.progress = 0;
          j.message = 'รอคิว (แบ่งส่ง)';
        });
        renderUploadPanel();
        if (notifyMsg && !fallbackToastShown) {
          fallbackToastShown = true;
          showToast(notifyMsg, 'error');
        }
        if (!state.uploading) {
          processUploadQueue();
        }
      }

      function launchBgBatch(batchEntries, targetFolderId) {
        const batchId = 'bg_' + Date.now() + '_' + Math.random().toString(36).slice(2, 8);
        const totalSize = batchEntries.reduce(function (sum, e) { return sum + (e.job.file.size || 0); }, 0);
        const fileNames = batchEntries.map(function (e) { return e.finalName || e.job.name; });
        const pendingReplaceFileIds = [];
        batchEntries.forEach(function (e) {
          if (Array.isArray(e.replaceFileIds)) {
            e.replaceFileIds.forEach(function (rid) { pendingReplaceFileIds.push(rid); });
          }
        });

        const requests = batchEntries.map(function (entry) {
          return new Request(entry.uploadUrl, {
            method: 'PUT',
            mode: 'cors',
            credentials: 'omit',
            headers: {
              'Content-Type': entry.mimeType
            },
            body: entry.job.file
          });
        });

        const title = batchEntries.length === 1
          ? 'กำลังสำรอง ' + fileNames[0]
          : 'กำลังสำรองข้อมูล ' + batchEntries.length + ' ไฟล์';
        const now = Date.now();
        const meta = {
          id: batchId,
          title: title,
          fileNames: fileNames,
          totalSize: totalSize,
          targetFolderId: targetFolderId,
          pendingReplaceFileIds: pendingReplaceFileIds,
          status: 'running',
          failureReason: '',
          createdAt: now,
          updatedAt: now
        };

        return BgUploadStore.put(meta)
          .then(function () {
            // ห้ามระบุ downloadTotal เพื่อไม่ให้เบราว์เซอร์ตัดงานเมื่อ response size เกิน
            return state.swReg.backgroundFetch.fetch(batchId, requests, {
              title: title,
              icons: [{ src: './icon-192.png', sizes: '192x192', type: 'image/png' }]
            });
          })
          .then(function (bgFetch) {
            batchEntries.forEach(function (entry) {
              entry.job.status = 'bg_running';
              entry.job.bgFetchId = batchId;
              entry.job.progress = 1;
              entry.job.message = 'กำลังอัปโหลดพื้นหลัง (ปิดจอได้)';
            });
            attachBgFetchListeners(bgFetch, meta, batchEntries);
            renderUploadPanel();
            announceBgStarted();
          })
          .catch(function (err) {
            BgUploadStore.remove(batchId);
            const fallbackJobs = batchEntries.map(function (e) { return e.job; });
            const reason = (err && err.name === 'QuotaExceededError')
              ? 'พื้นที่จัดเก็บเบราว์เซอร์ไม่พอสำหรับโหมดพื้นหลัง สลับเป็นแบ่งส่งทีละ 16 MB อัตโนมัติ'
              : 'เริ่มอัปโหลดพื้นหลังไม่ได้ สลับเป็นโหมดแบ่งส่งทีละ 16 MB อัตโนมัติ';
            revertJobsToForeground(fallbackJobs, reason);
          });
      }

      Object.keys(groups).forEach(function (gKey) {
        const group = groups[gKey];
        const slices = [];
        for (let i = 0; i < group.jobs.length; i += 20) {
          slices.push(group.jobs.slice(i, i + 20));
        }

        slices.reduce(function (chain, sliceJobs) {
          return chain.then(function () {
            const payloadItems = sliceJobs.map(function (job, idx) {
              return {
                index: idx,
                name: job.name,
                mimeType: inferMimeType(job.file.type, job.name),
                size: job.file.size
              };
            });

            return callServer(
              'createResumableUploadUrlsBatch',
              state.token,
              group.targetFolderId,
              payloadItems,
              window.location.origin,
              getFolderTokensMap(),
              group.conflictMode
            )
              .then(function (res) {
                const results = (res && Array.isArray(res.results)) ? res.results : [];
                const resultMap = {};
                results.forEach(function (r) {
                  if (r && r.index !== undefined) resultMap[r.index] = r;
                });

                const readyEntries = [];
                const fallbackJobs = [];

                sliceJobs.forEach(function (job, idx) {
                  const r = resultMap[idx];
                  if (r && r.skipped) {
                    job.status = 'skipped';
                    job.progress = 100;
                    job.message = 'ข้าม (ชื่อซ้ำ)';
                    return;
                  }
                  if (!r || !r.ok || !r.uploadUrl) {
                    fallbackJobs.push(job);
                    return;
                  }
                  readyEntries.push({
                    job: job,
                    uploadUrl: r.uploadUrl,
                    mimeType: r.mimeType || inferMimeType(job.file.type, job.name),
                    finalName: r.finalName || job.name,
                    replaceFileIds: Array.isArray(r.replaceFileIds) ? r.replaceFileIds : []
                  });
                });

                renderUploadPanel();
                if (fallbackJobs.length > 0) {
                  revertJobsToForeground(fallbackJobs);
                }

                // จัดกลุ่มไม่เกิน 10 ไฟล์และขนาดรวมไม่เกิน 200 MB (ไฟล์เดี่ยว > 200 MB แยกกลุ่มเดี่ยว)
                const batches = [];
                let curBatch = [];
                let curBytes = 0;

                readyEntries.forEach(function (entry) {
                  const fSize = entry.job.file.size || 0;
                  if (fSize > BG_FETCH_MAX_BATCH_BYTES) {
                    if (curBatch.length > 0) {
                      batches.push(curBatch);
                      curBatch = [];
                      curBytes = 0;
                    }
                    batches.push([entry]);
                    return;
                  }
                  if (
                    curBatch.length >= BG_FETCH_MAX_BATCH_FILES ||
                    (curBatch.length > 0 && curBytes + fSize > BG_FETCH_MAX_BATCH_BYTES)
                  ) {
                    batches.push(curBatch);
                    curBatch = [];
                    curBytes = 0;
                  }
                  curBatch.push(entry);
                  curBytes += fSize;
                });
                if (curBatch.length > 0) {
                  batches.push(curBatch);
                }

                return batches.reduce(function (bChain, batchEntries) {
                  return bChain.then(function () {
                    return launchBgBatch(batchEntries, group.targetFolderId);
                  });
                }, Promise.resolve());
              })
              .catch(function () {
                revertJobsToForeground(sliceJobs, 'เตรียมโหมดพื้นหลังไม่สำเร็จ สลับเป็นโหมดแบ่งส่งทีละ 16 MB อัตโนมัติ');
              });
          });
        }, Promise.resolve());
      });
    }

    function syncBackgroundUploads() {
      if (!isBackgroundFetchSupported() || state.bgSyncRunning || !state.token) return;
      state.bgSyncRunning = true;

      Promise.all([
        BgUploadStore.getAll(),
        state.swReg.backgroundFetch.getIds().catch(function () { return []; })
      ])
        .then(function (pair) {
          const metas = pair[0] || [];
          const activeIds = pair[1] || [];
          const activeSet = {};
          activeIds.forEach(function (id) { activeSet[id] = true; });
          const now = Date.now();
          let finishedFilesTotal = 0;
          let shouldRefresh = false;

          const tasks = metas.map(function (meta) {
            if (!meta || !meta.id) return Promise.resolve();

            // ล้างรายการเก่าเกิน 7 วัน
            if (meta.createdAt && now - meta.createdAt > BG_META_MAX_AGE_MS && !activeSet[meta.id]) {
              return BgUploadStore.remove(meta.id);
            }

            if (activeSet[meta.id]) {
              return state.swReg.backgroundFetch.get(meta.id)
                .then(function (bgFetch) {
                  if (!bgFetch) return;
                  const existsInQueue = state.uploadQueue.some(function (j) { return j.bgFetchId === meta.id; });
                  if (!existsInQueue) {
                    const count = Array.isArray(meta.fileNames) ? meta.fileNames.length : 1;
                    const label = count === 1 ? (meta.fileNames[0] || 'ไฟล์สำรอง') : ('กลุ่มไฟล์พื้นหลัง (' + count + ' ไฟล์)');
                    state.uploadQueue.push({
                      id: 'bgrow_' + meta.id,
                      bgFetchId: meta.id,
                      file: null,
                      name: label,
                      targetFolderId: meta.targetFolderId || '',
                      conflictMode: 'skip',
                      status: 'bg_running',
                      progress: 1,
                      message: 'กำลังอัปโหลดพื้นหลัง (ปิดจอได้)'
                    });
                  }
                  attachBgFetchListeners(bgFetch, meta, null);
                })
                .catch(function () {});
            }

            if (meta.status === 'done') {
              const fileCount = Array.isArray(meta.fileNames) ? meta.fileNames.length : 1;
              finishedFilesTotal += fileCount;
              shouldRefresh = true;
              const existingRows = state.uploadQueue.filter(function (j) { return j.bgFetchId === meta.id; });
              existingRows.forEach(function (j) {
                j.status = 'done';
                j.progress = 100;
                j.message = 'สำเร็จ (พื้นหลัง)';
              });
              return finalizeReplaceDuplicatesSafe(meta.pendingReplaceFileIds || [])
                .then(function () {
                  return BgUploadStore.remove(meta.id);
                });
            }

            if (meta.status === 'error') {
              const existingErrRows = state.uploadQueue.filter(function (j) { return j.bgFetchId === meta.id; });
              existingErrRows.forEach(function (j) {
                j.status = 'error';
                j.progress = 100;
                j.message = 'อัปโหลดพื้นหลังไม่สำเร็จ กรุณาลองใหม่';
              });
              return BgUploadStore.remove(meta.id);
            }

            // กรณี status === 'running' แต่หายไปจาก getIds() แล้ว (เช่น ถูกยกเลิกนอกแอป)
            return BgUploadStore.remove(meta.id);
          });

          return Promise.all(tasks).then(function () {
            renderUploadPanel();
            if (finishedFilesTotal > 0) {
              showToast('อัปโหลดพื้นหลังเสร็จสิ้น ' + finishedFilesTotal + ' ไฟล์', 'success');
            }
            if (shouldRefresh) {
              if (state.mode === 'files') {
                loadFolder(state.currentFolderId || state.rootFolderId);
              }
              refreshStorage();
            }
          });
        })
        .catch(function () {})
        .then(function () {
          state.bgSyncRunning = false;
        });
    }

    function renderUploadPanel() {
      const panel = $('uploadPanel');
      const body = $('uploadPanelBody');
      const badge = $('uploadBgBadge');
      if (state.uploadQueue.length === 0) {
        panel.classList.add('hidden');
        if (badge) badge.classList.add('hidden');
        return;
      }
      panel.classList.remove('hidden');

      const doneCount = state.uploadQueue.filter(function (j) {
        return j.status === 'done' || j.status === 'skipped' || j.status === 'error';
      }).length;
      const hasBgActive = state.uploadQueue.some(function (j) {
        return j.status === 'bg_running' || j.status === 'preparing';
      });
      const hasFgActive = state.uploadQueue.some(function (j) {
        return j.status === 'running' || j.status === 'pending';
      });
      const total = state.uploadQueue.length;
      $('uploadPanelTitle').textContent =
        doneCount === total
          ? 'อัปโหลดเสร็จสิ้น (' + doneCount + '/' + total + ')'
          : 'กำลังอัปโหลด (' + doneCount + '/' + total + ')';

      if (badge) {
        if (hasBgActive) {
          badge.textContent = 'พื้นหลัง • ปิดจอได้';
          badge.className = 'upload-bg-badge bg-active';
        } else if (hasFgActive) {
          badge.textContent = 'แบ่งส่ง • เปิดจอไว้';
          badge.className = 'upload-bg-badge fg-active';
        } else {
          badge.className = 'upload-bg-badge hidden';
        }
      }

      body.innerHTML = state.uploadQueue
        .map(function (job) {
          let cls = 'upload-status-run';
          let barCls = '';
          if (job.status === 'done') { cls = 'upload-status-ok'; barCls = ' done'; }
          else if (job.status === 'skipped') { cls = 'upload-status-skip'; barCls = ' skip'; }
          else if (job.status === 'error') { cls = 'upload-status-err'; barCls = ' error'; }

          const cancelBtnHtml = (job.status === 'bg_running' && job.bgFetchId)
            ? '<button type="button" class="upload-cancel-btn" data-cancel-bg="' + escapeHtml(job.bgFetchId) + '">ยกเลิก</button>'
            : '';

          return (
            '<div class="upload-item">' +
            '<div class="upload-item-row">' +
            '<span class="upload-item-name" title="' + escapeHtml(job.name) + '">' + escapeHtml(job.name) + '</span>' +
            '<span class="upload-item-meta"><span class="' + cls + '">' + escapeHtml(job.message) + '</span>' + cancelBtnHtml + '</span>' +
            '</div>' +
            '<div class="progress-track"><div class="progress-fill' + barCls + '" style="width:' + job.progress + '%"></div></div>' +
            '</div>'
          );
        })
        .join('');

      body.querySelectorAll('[data-cancel-bg]').forEach(function (btn) {
        btn.addEventListener('click', function () {
          const bgId = btn.getAttribute('data-cancel-bg');
          const bgFetch = state.bgActiveMap[bgId];
          if (bgFetch && typeof bgFetch.abort === 'function') {
            btn.disabled = true;
            bgFetch.abort().catch(function () {});
          }
        });
      });
    }

    function readFileAsBase64(file) {
      return new Promise(function (resolve, reject) {
        const reader = new FileReader();
        reader.onload = function () {
          const result = String(reader.result || '');
          const idx = result.indexOf('base64,');
          resolve(idx !== -1 ? result.slice(idx + 7) : result);
        };
        reader.onerror = function () {
          reject(new Error('อ่านไฟล์ไม่สำเร็จ'));
        };
        reader.readAsDataURL(file);
      });
    }

    function readFileAsArrayBuffer(file) {
      return new Promise(function (resolve, reject) {
        const reader = new FileReader();
        reader.onload = function () {
          resolve(reader.result);
        };
        reader.onerror = function () {
          reject(new Error('อ่านไฟล์ไม่สำเร็จ'));
        };
        reader.readAsArrayBuffer(file);
      });
    }

    function parseDriveRangeNextOffset(xhr) {
      try {
        const range = xhr.getResponseHeader('Range') || xhr.getResponseHeader('range') || '';
        const match = String(range).match(/bytes=\d+-(\d+)/i);
        if (match && match[1]) {
          return parseInt(match[1], 10) + 1;
        }
      } catch (err) {}
      return null;
    }

    function queryDriveUploadOffset(uploadUrl, total) {
      return new Promise(function (resolve) {
        const xhr = new XMLHttpRequest();
        xhr.open('PUT', uploadUrl, true);
        xhr.setRequestHeader('Content-Range', 'bytes */' + total);
        xhr.onload = function () {
          if (xhr.status === 200 || xhr.status === 201) {
            resolve({ done: true, offset: total });
          } else if (xhr.status === 308) {
            const next = parseDriveRangeNextOffset(xhr);
            resolve({ done: false, offset: next });
          } else {
            resolve({ done: false, offset: null });
          }
        };
        xhr.onerror = function () {
          resolve({ done: false, offset: null });
        };
        xhr.send();
      });
    }

    function sendDriveChunk(uploadUrl, chunk, offset, end, total, mimeType, job, chunkIdx, totalChunks) {
      return new Promise(function (resolve, reject) {
        const xhr = new XMLHttpRequest();
        xhr.open('PUT', uploadUrl, true);
        xhr.setRequestHeader('Content-Type', mimeType);
        if (total > UPLOAD_CHUNK_BYTES) {
          xhr.setRequestHeader('Content-Range', 'bytes ' + offset + '-' + (end - 1) + '/' + total);
        }
        xhr.upload.onprogress = function (e) {
          if (e.lengthComputable && total > 0) {
            const uploaded = Math.min(total, offset + e.loaded);
            const pct = Math.min(99, Math.max(2, Math.round((uploaded / total) * 100)));
            job.progress = pct;
            job.message =
              pct + '% • ' + formatBytes(uploaded) + ' / ' + formatBytes(total) +
              (totalChunks > 1 ? ' (ส่วน ' + chunkIdx + '/' + totalChunks + ')' : '');
            renderUploadPanel();
          }
        };
        xhr.onload = function () {
          if (xhr.status === 200 || xhr.status === 201) {
            resolve({ done: true, nextOffset: total });
            return;
          }
          if (xhr.status === 308) {
            const serverNext = parseDriveRangeNextOffset(xhr);
            resolve({ done: false, nextOffset: serverNext !== null ? serverNext : end });
            return;
          }
          if (xhr.status === 403) {
            const err403 = new Error('ไม่สามารถบันทึกไฟล์ได้ (อาจพื้นที่ Google Drive เต็มหรือไม่มีสิทธิ์)');
            err403.noRetry = true;
            reject(err403);
            return;
          }
          if (xhr.status === 404 || xhr.status === 410) {
            const errExpired = new Error('เซสชันอัปโหลดหมดอายุ กรุณาลองอัปโหลดไฟล์นี้อีกครั้ง');
            errExpired.noRetry = true;
            reject(errExpired);
            return;
          }
          if (xhr.status >= 400 && xhr.status < 500) {
            const err4xx = new Error('อัปโหลดไฟล์ไม่สำเร็จ (HTTP ' + xhr.status + ')');
            err4xx.noRetry = true;
            reject(err4xx);
            return;
          }
          reject(new Error('เซิร์ฟเวอร์ขัดข้องชั่วคราว (HTTP ' + xhr.status + ')'));
        };
        xhr.onerror = function () {
          reject(new Error('เครือข่ายขัดข้องระหว่างอัปโหลดไฟล์'));
        };
        xhr.send(chunk);
      });
    }

    function uploadViaResumable(job) {
      const total = job.file.size;
      if (total === 0) {
        const zeroErr = new Error('ไฟล์ว่าง 0 ไบต์ ใช้การอัปโหลดมาตรฐานแทน');
        zeroErr.isInitError = true;
        return Promise.reject(zeroErr);
      }

      const resolvedMime = inferMimeType(job.file.type, job.name);
      return callServer(
        'createResumableUploadUrl',
        state.token,
        job.targetFolderId,
        job.name,
        resolvedMime,
        total,
        window.location.origin,
        getFolderTokensMap(),
        job.conflictMode || 'skip'
      )
        .catch(function (err) {
          err.isInitError = true;
          throw err;
        })
        .then(function (initRes) {
          if (initRes && initRes.skipped) {
            return { skipped: true };
          }
          if (!initRes || !initRes.uploadUrl) {
            const noUrlErr = new Error('ไม่ได้รับลิงก์สำหรับอัปโหลดตรงเข้า Google Drive');
            noUrlErr.isInitError = true;
            throw noUrlErr;
          }
          const uploadUrl = initRes.uploadUrl;
          const mimeType = initRes.mimeType || resolvedMime;
          const replaceFileIds = Array.isArray(initRes.replaceFileIds) ? initRes.replaceFileIds : [];
          const totalChunks = Math.ceil(total / UPLOAD_CHUNK_BYTES);
          let offset = 0;

          function uploadNextChunk(attempt) {
            if (offset >= total) return Promise.resolve(true);
            const end = Math.min(offset + UPLOAD_CHUNK_BYTES, total);
            const chunkIdx = Math.floor(offset / UPLOAD_CHUNK_BYTES) + 1;
            const chunk = total > UPLOAD_CHUNK_BYTES ? job.file.slice(offset, end) : job.file;

            return sendDriveChunk(uploadUrl, chunk, offset, end, total, mimeType, job, chunkIdx, totalChunks)
              .then(function (res) {
                if (res.done) return true;
                offset = res.nextOffset;
                return uploadNextChunk(0);
              })
              .catch(function (err) {
                if (err.noRetry) {
                  throw err;
                }
                if (document.hidden || navigator.onLine === false) {
                  job.message = 'หยุดชั่วคราว (จะอัปโหลดต่ออัตโนมัติเมื่อเปิดหน้าจอ/ออนไลน์)...';
                  renderUploadPanel();
                  return waitUntilVisibleAndOnline()
                    .then(function () {
                      return queryDriveUploadOffset(uploadUrl, total);
                    })
                    .then(function (status) {
                      if (status.done) return true;
                      if (status.offset !== null && status.offset >= 0 && status.offset <= total) {
                        offset = status.offset;
                      }
                      return uploadNextChunk(attempt);
                    });
                }
                if (attempt >= CHUNK_MAX_RETRIES) {
                  throw err;
                }
                const nextAttempt = attempt + 1;
                job.message =
                  'เน็ตสะดุด กำลังลองส่งส่วนที่ ' + chunkIdx + '/' + totalChunks +
                  ' ใหม่ (ครั้งที่ ' + nextAttempt + '/' + CHUNK_MAX_RETRIES + ')...';
                renderUploadPanel();
                return new Promise(function (r) {
                  setTimeout(r, 2000 * nextAttempt);
                })
                  .then(function () {
                    return queryDriveUploadOffset(uploadUrl, total);
                  })
                  .then(function (status) {
                    if (status.done) return true;
                    if (status.offset !== null && status.offset >= 0 && status.offset <= total) {
                      offset = status.offset;
                    }
                    return uploadNextChunk(nextAttempt);
                  });
              });
          }

          return uploadNextChunk(0).then(function () {
            if (replaceFileIds.length > 0) {
              return callServer('finalizeReplaceDuplicates', state.token, replaceFileIds, getFolderTokensMap())
                .catch(function () {})
                .then(function () { return { skipped: false }; });
            }
            return { skipped: false };
          });
        });
    }

    function processUploadQueue() {
      const next = state.uploadQueue.find(function (j) { return j.status === 'pending'; });
      if (!next) {
        state.uploading = false;
        releaseWakeLock();
        renderUploadPanel();
        if (state.mode === 'files') {
          loadFolder(state.currentFolderId || state.rootFolderId);
        }
        refreshStorage();
        return;
      }

      state.uploading = true;
      acquireWakeLock();
      next.status = 'running';
      next.progress = 2;
      next.message = next.file.size > UPLOAD_CHUNK_BYTES ? 'กำลังเตรียมแบ่งส่งไฟล์...' : 'กำลังเตรียมอัปโหลด...';
      renderUploadPanel();

      uploadViaResumable(next)
        .catch(function (directErr) {
          // หากไฟล์ไม่เกิน 25 MB ให้ fallback ไปใช้อัปโหลดผ่าน Apps Script อัตโนมัติ
          if (next.file.size <= MAX_FALLBACK_UPLOAD_BYTES) {
            next.progress = 35;
            next.message = 'กำลังอัปโหลด...';
            renderUploadPanel();
            return readFileAsBase64(next.file).then(function (base64) {
              next.progress = 70;
              renderUploadPanel();
              return callServer(
                'uploadFile',
                state.token,
                next.targetFolderId,
                next.name,
                inferMimeType(next.file.type, next.name),
                base64,
                getFolderTokensMap(),
                '',
                next.conflictMode || 'skip'
              );
            });
          }
          if (directErr && directErr.isInitError) {
            throw new Error('กรุณากดเรียกใช้ authorizePermissions ในหน้าแก้ไข Apps Script 1 ครั้งเพื่ออัปโหลดไฟล์เกิน 25 MB');
          }
          throw directErr;
        })
        .then(function (res) {
          if (res && res.skipped) {
            next.status = 'skipped';
            next.progress = 100;
            next.message = 'ข้าม (ชื่อซ้ำ)';
          } else {
            next.status = 'done';
            next.progress = 100;
            next.message = 'สำเร็จ';
          }
        })
        .catch(function (err) {
          next.status = 'error';
          next.progress = 100;
          next.message = err.message || 'ผิดพลาด';
        })
        .then(function () {
          renderUploadPanel();
          processUploadQueue();
        });
    }

    // ================= Actions: Create / Rename / Move / Trash / Restore =================

    function openNewFolderModal() {
      if (state.mode === 'trash') return;
      $('newFolderNameInput').value = '';
      setModalOpen('newFolderModal', true);
      setTimeout(function () {
        $('newFolderNameInput').focus();
      }, 60);
    }

    function openRenameModal(item) {
      state.renameTarget = item;
      $('renameInput').value = item.name;
      setModalOpen('renameModal', true);
      setTimeout(function () {
        const input = $('renameInput');
        input.focus();
        input.select();
      }, 60);
    }

    function openMoveModal(items) {
      state.moveItemsTarget = items;
      state.moveSelectedDestId = state.rootFolderId;
      $('moveSummaryText').textContent = 'กำลังจะย้าย ' + items.length + ' รายการ เลือกโฟลเดอร์ปลายทางด้านล่าง:';
      $('moveTreeBox').innerHTML = '<div style="padding: 18px; text-align: center;"><div class="spinner spinner-sm" style="margin: 0 auto 8px;"></div>กำลังโหลดโฟลเดอร์...</div>';
      setModalOpen('moveModal', true);

      callServer('getFolderTree', state.token, getFolderTokensMap())
        .then(function (res) {
          state.folderTree = res.tree || null;
          renderQuickTree();
          renderMoveTree(state.folderTree);
        })
        .catch(function (err) {
          $('moveTreeBox').innerHTML = '<div class="form-error" style="padding: 12px;">' + escapeHtml(err.message) + '</div>';
        });
    }

    function renderMoveTree(rootNode) {
      const box = $('moveTreeBox');
      box.innerHTML = '';
      if (!rootNode) return;

      const movingFolderIds = {};
      state.moveItemsTarget.forEach(function (it) {
        if (it.isFolder) movingFolderIds[it.id] = true;
      });

      function walk(node, depth, insideMovedFolder) {
        const isLockedAndClosed = Boolean(node.isLocked && !state.unlockedFolders[node.id]);
        const disabled = insideMovedFolder || Boolean(movingFolderIds[node.id]) || isLockedAndClosed;
        const row = document.createElement('div');
        row.className =
          'move-tree-item' +
          (state.moveSelectedDestId === node.id ? ' selected' : '') +
          (disabled ? ' disabled' : '');
        row.style.paddingLeft = 10 + depth * 18 + 'px';
        row.innerHTML =
          '<svg width="16" height="16" viewBox="0 0 24 24" fill="currentColor" style="color: ' + (node.isLocked ? '#7c3aed' : '#d97706') + '; flex-shrink: 0;"><path d="M10 4H4a2 2 0 0 0-2 2v12a2 2 0 0 0 2 2h16a2 2 0 0 0 2-2V8a2 2 0 0 0-2-2h-8l-2-2z"/></svg>' +
          '<span>' + escapeHtml(node.name) + (isLockedAndClosed ? ' (ล็อกอยู่)' : '') + '</span>';

        if (!disabled) {
          row.addEventListener('click', function () {
            state.moveSelectedDestId = node.id;
            box.querySelectorAll('.move-tree-item').forEach(function (el) {
              el.classList.remove('selected');
            });
            row.classList.add('selected');
          });
        }
        box.appendChild(row);

        if (Array.isArray(node.children)) {
          node.children.forEach(function (child) {
            walk(child, depth + 1, disabled);
          });
        }
      }

      walk(rootNode, 0, false);
    }

    function performMoveItems(items, targetFolderId) {
      return callServer('moveItems', state.token, items, targetFolderId, getFolderTokensMap())
        .then(function (res) {
          if (res.movedCount > 0) {
            showToast('ย้ายสำเร็จ ' + res.movedCount + ' รายการ', 'success');
          }
          if (res.errors && res.errors.length > 0) {
            showToast(res.errors[0], 'error');
          }
          clearSelection();
          loadFolderTree();
          return refreshCurrentView();
        })
        .catch(function (err) {
          showToast(err.message, 'error');
        });
    }

    function confirmTrash(items) {
      const label =
        items.length === 1
          ? 'ต้องการย้าย "' + items[0].name + '" ไปยังถังขยะใช่หรือไม่?'
          : 'ต้องการย้ายทั้ง ' + items.length + ' รายการไปยังถังขยะใช่หรือไม่?';

      $('confirmTitle').textContent = 'ย้ายไปถังขยะ';
      $('confirmMessage').textContent = label + ' (คุณสามารถกู้คืนได้จากเมนูถังขยะ)';
      state.confirmCallback = function () {
        return callServer('trashItems', state.token, items, getFolderTokensMap())
          .then(function (res) {
            if (res.trashedCount > 0) {
              showToast('ย้ายลงถังขยะแล้ว ' + res.trashedCount + ' รายการ', 'success');
            }
            if (res.errors && res.errors.length > 0) {
              showToast(res.errors[0], 'error');
            }
            clearSelection();
            loadFolderTree();
            return refreshCurrentView();
          })
          .catch(function (err) {
            showToast(err.message, 'error');
          });
      };
      setModalOpen('confirmModal', true);
    }

    function restoreItems(items) {
      return callServer('restoreFromTrash', state.token, items, getFolderTokensMap())
        .then(function (res) {
          if (res.restoredCount > 0) {
            showToast('กู้คืนแล้ว ' + res.restoredCount + ' รายการ', 'success');
          }
          if (res.errors && res.errors.length > 0) {
            showToast(res.errors[0], 'error');
          }
          clearSelection();
          loadFolderTree();
          return loadTrash();
        })
        .catch(function (err) {
          showToast(err.message, 'error');
        });
    }

    function refreshCurrentView() {
      if (state.mode === 'trash') return loadTrash();
      if (state.mode === 'search') return runSearch();
      return loadFolder(state.currentFolderId || state.rootFolderId);
    }

    // ================= Preview & Download (รองรับไฟล์เข้ารหัส) =================

    function decryptServerFileData(data) {
      const dekKey = getUnlockedKeyFor(data.lockRootId || (state.lockContext && state.lockContext.lockRootId));
      if (!dekKey) {
        return Promise.reject(new Error('กรุณาปลดล็อกโฟลเดอร์ก่อนเปิดไฟล์นี้'));
      }
      const encBytes = VaultCrypto.base64ToUint8(data.base64);
      return Promise.all([
        VaultCrypto.decryptFileBytes(encBytes, dekKey),
        VaultCrypto.decryptMeta(data.encMeta, dekKey)
      ]).then(function (pair) {
        const plainBytes = pair[0];
        const meta = pair[1] || { name: data.name || 'file', mimeType: 'application/octet-stream', size: plainBytes.length };
        return {
          bytes: plainBytes,
          name: meta.name || data.name,
          mimeType: meta.mimeType || 'application/octet-stream',
          size: plainBytes.length,
          url: data.url
        };
      });
    }

    function openPreview(item) {
      state.previewItem = item;
      state.previewFiles = state.items.filter(function (it) { return !it.isFolder; });
      state.previewIndex = state.previewFiles.findIndex(function (it) { return it.id === item.id; });
      state.imgZoom = 1;
      state.imgRotate = 0;
      state.videoRotate = 0;
      clearPreviewObjectUrl();
      $('previewImageTools').classList.add('hidden');
      $('previewVideoTools').classList.add('hidden');
      updatePreviewNavUI();

      $('previewTitle').textContent = item.name;
      $('previewMeta').textContent = (item.size > 0 ? formatBytes(item.size) + ' • ' : '') + inferMimeType(item.mimeType, item.name);
      $('previewDriveLink').href = item.url || '#';
      $('previewDriveLink').classList.toggle('hidden', Boolean(item.isEncrypted));
      $('previewBody').innerHTML =
        '<div style="text-align:center;"><div class="spinner" style="margin: 0 auto 10px;"></div><div>' +
        (item.isEncrypted ? 'กำลังดาวน์โหลดและถอดรหัส AES-256...' : 'กำลังโหลดตัวอย่างไฟล์...') +
        '</div></div>';
      setModalOpen('previewModal', true);

      callServer('getFilePreviewData', state.token, item.id, getFolderTokensMap())
        .then(function (data) {
          if (state.previewItem !== item) return;
          if (data.isEncrypted && data.base64) {
            return decryptServerFileData(data).then(function (plain) {
              if (state.previewItem !== item) return;
              const realMime = inferMimeType(plain.mimeType, plain.name);
              const blob = new Blob([plain.bytes], { type: realMime });
              $('previewTitle').textContent = plain.name;
              $('previewMeta').textContent = formatBytes(plain.size) + ' • ' + realMime + ' • เข้ารหัส AES-256';
              renderPreviewFromBlob(blob, plain.name, realMime, plain.size, plain.bytes, data.url);
            });
          }

          const body = $('previewBody');
          const realMime = inferMimeType(data.mimeType, data.name || item.name);
          $('previewDriveLink').href = data.url || item.url || '#';

          if (data.isGoogleDoc) {
            body.innerHTML =
              '<div class="preview-fallback">' +
              '<h3>เอกสาร Google Workspace</h3>' +
              '<p style="color: var(--text-muted); margin: 0;">ไฟล์ประเภทนี้สามารถเปิดแก้ไขหรือดูตัวอย่างได้อย่างสมบูรณ์บน Google Drive</p>' +
              '<a href="' + escapeHtml(data.url) + '" target="_blank" rel="noopener" class="btn btn-primary">เปิดดูใน Google Drive</a>' +
              '</div>';
            return;
          }

          if (data.tooLarge) {
            if (!data.isEncrypted && data.streamAccessToken) {
              openLargeFilePreview(data, realMime, item);
              return;
            }
            if (data.isEncrypted) {
              body.innerHTML =
                '<div class="preview-fallback">' +
                '<h3>ไฟล์มีขนาดใหญ่เกิน 25 MB</h3>' +
                '<p style="color: var(--text-muted); margin: 0;">ขนาดไฟล์ ' + escapeHtml(formatBytes(data.size)) + ' กรุณาถอดรหัสไฟล์เก่า (.pvault) หรือเปิดผ่าน Google Drive</p>' +
                '<a href="' + escapeHtml(data.url) + '" target="_blank" rel="noopener" class="btn btn-primary">เปิดใน Google Drive</a>' +
                '</div>';
              return;
            }
            body.innerHTML =
              '<div class="preview-fallback">' +
              '<h3>ยังไม่ได้เปิดสิทธิ์สตรีมไฟล์ขนาดใหญ่</h3>' +
              '<p style="color: var(--text-muted); margin: 0;">กรุณากดเรียกใช้ฟังก์ชัน authorizePermissions ในหน้าแก้ไข Apps Script 1 ครั้ง หรือเปิดผ่าน Google Drive</p>' +
              '<a href="' + escapeHtml(data.url) + '" target="_blank" rel="noopener" class="btn btn-primary">เปิดใน Google Drive</a>' +
              '</div>';
            return;
          }

          if (data.isText) {
            const pre = document.createElement('pre');
            pre.className = 'preview-text';
            pre.textContent = data.textContent;
            body.innerHTML = '';
            body.appendChild(pre);
            return;
          }

          if (data.base64) {
            const blob = base64ToBlob(data.base64, realMime);
            renderPreviewFromBlob(blob, data.name, realMime, data.size, null, data.url);
            return;
          }

          body.innerHTML =
            '<div class="preview-fallback">' +
            '<h3>ไม่รองรับการแสดงตัวอย่างไฟล์ประเภทนี้</h3>' +
            '<p style="color: var(--text-muted); margin: 0;">กดปุ่มดาวน์โหลดเพื่อเปิดใช้งานบนเครื่องของคุณ</p>' +
            '</div>';
        })
        .catch(function (err) {
          $('previewBody').innerHTML =
            '<div class="preview-fallback"><h3>โหลดตัวอย่างไม่สำเร็จ</h3><p style="color: var(--danger); margin: 0;">' +
            escapeHtml(err.message) +
            '</p></div>';
        });
    }

    function renderPreviewFromBlob(blob, name, mimeType, size, plainBytes, driveUrl) {
      const body = $('previewBody');
      const resolvedMime = inferMimeType(mimeType, name);
      const mime = String(resolvedMime || '').toLowerCase();
      $('previewImageTools').classList.add('hidden');
      $('previewVideoTools').classList.add('hidden');
      body.classList.remove('media-dark');

      if (mime.indexOf('image/') === 0) {
        state.previewObjectUrl = URL.createObjectURL(blob);
        body.classList.add('media-dark');
        body.innerHTML = '';
        const img = document.createElement('img');
        img.className = 'preview-image';
        img.src = state.previewObjectUrl;
        img.alt = name;
        img.addEventListener('click', function () {
          state.imgZoom = state.imgZoom > 1 ? 1 : 2;
          applyPreviewImageTransform();
        });
        img.addEventListener('error', function () {
          $('previewImageTools').classList.add('hidden');
          body.classList.remove('media-dark');
          body.innerHTML =
            '<div class="preview-fallback"><h3>เบราว์เซอร์ไม่รองรับรูปแบบรูปภาพนี้</h3>' +
            '<p style="color: var(--text-muted); margin: 0;">กดปุ่มดาวน์โหลดเพื่อเปิดดูในแอปแกลเลอรีของเครื่อง</p></div>';
        });
        body.appendChild(img);
        $('previewImageTools').classList.remove('hidden');
        applyPreviewImageTransform();
        return;
      }

      if (mime === 'application/pdf') {
        state.previewObjectUrl = URL.createObjectURL(new Blob([blob], { type: 'application/pdf' }));
        body.innerHTML = '<iframe class="preview-frame" src="' + state.previewObjectUrl + '" title="' + escapeHtml(name) + '"></iframe>';
        return;
      }

      if (plainBytes && isTextMimeOrExtClient(resolvedMime, name) && size <= 1024 * 1024) {
        const pre = document.createElement('pre');
        pre.className = 'preview-text';
        pre.textContent = new TextDecoder().decode(plainBytes);
        body.innerHTML = '';
        body.appendChild(pre);
        return;
      }

      if (mime.indexOf('audio/') === 0) {
        state.previewObjectUrl = URL.createObjectURL(blob);
        body.innerHTML = '<audio controls playsinline src="' + state.previewObjectUrl + '" style="width: 100%; max-width: 480px;"></audio>';
        return;
      }

      if (mime.indexOf('video/') === 0) {
        state.previewObjectUrl = URL.createObjectURL(new Blob([blob], { type: resolvedMime }));
        body.classList.add('media-dark');
        body.innerHTML = '';
        const video = document.createElement('video');
        video.className = 'preview-video';
        video.controls = true;
        video.setAttribute('playsinline', '');
        video.setAttribute('webkit-playsinline', '');
        video.preload = 'auto';
        video.src = state.previewObjectUrl;
        video.addEventListener('loadedmetadata', applyPreviewVideoTransform);
        video.addEventListener('error', function () {
          $('previewVideoTools').classList.add('hidden');
          body.classList.remove('media-dark');
          const driveBtn = driveUrl && !(state.previewItem && state.previewItem.isEncrypted)
            ? '<a href="' + escapeHtml(driveUrl) + '" target="_blank" rel="noopener" class="btn btn-primary btn-sm">เปิดเล่นใน Google Drive</a>'
            : '';
          body.innerHTML =
            '<div class="preview-fallback"><h3>เบราว์เซอร์ไม่รองรับโค้ดเดกวิดีโอนี้</h3>' +
            '<p style="color: var(--text-muted); margin: 0;">กดปุ่มดาวน์โหลดเพื่อเปิดเล่นด้วยแอปวิดีโอในเครื่อง</p>' +
            driveBtn + '</div>';
        });
        body.appendChild(video);
        $('previewVideoTools').classList.remove('hidden');
        applyPreviewVideoTransform();
        return;
      }

      body.innerHTML =
        '<div class="preview-fallback">' +
        '<h3>ไม่รองรับการแสดงตัวอย่างไฟล์ประเภทนี้</h3>' +
        '<p style="color: var(--text-muted); margin: 0;">ขนาด ' + escapeHtml(formatBytes(size)) + ' • กดปุ่มดาวน์โหลดเพื่อเปิดใช้งานบนเครื่องของคุณ</p>' +
        '</div>';
    }

    function openLargeFilePreview(data, realMime, item) {
      const body = $('previewBody');
      const fileId = data.fileId || (item && item.id) || '';
      const resolvedMime = inferMimeType(realMime, data.name || (item && item.name) || '');
      const mime = String(resolvedMime || '').toLowerCase();
      const streamKey = 'st_' + Date.now() + '_' + Math.random().toString(36).slice(2, 9);
      const streamInfo = {
        streamKey: streamKey,
        fileId: fileId,
        accessToken: data.streamAccessToken,
        mimeType: resolvedMime,
        name: data.name || (item && item.name) || 'file',
        size: Number(data.size) || 0,
        expiresAt: Date.now() + 50 * 60 * 1000
      };

      function showLargeDownloadFallback(heading, desc) {
        $('previewVideoTools').classList.add('hidden');
        body.classList.remove('media-dark');
        body.innerHTML =
          '<div class="preview-fallback">' +
          '<h3>' + escapeHtml(heading) + '</h3>' +
          '<p style="color: var(--text-muted); margin: 0;">' + escapeHtml(desc) + '</p>' +
          '<div style="display:flex; gap:8px; flex-wrap:wrap; justify-content:center;">' +
          '<button type="button" id="largeStreamDlBtn" class="btn btn-primary btn-sm">ดาวน์โหลดไฟล์</button>' +
          (data.url ? '<a href="' + escapeHtml(data.url) + '" target="_blank" rel="noopener" class="btn btn-sm">เปิดใน Google Drive</a>' : '') +
          '</div></div>';
        const dlBtn = $('largeStreamDlBtn');
        if (dlBtn) {
          dlBtn.addEventListener('click', function () {
            downloadFile(item);
          });
        }
      }

      registerStreamInSw(streamInfo).then(function (registered) {
        if (state.previewItem !== item) {
          if (registered) removeStreamInSw(streamKey);
          return;
        }

        if (registered) {
          state.activePreviewStreamKey = streamKey;
          state.activeStreamInfo = streamInfo;
          const streamUrl =
            './__stream__/' +
            encodeURIComponent(streamKey) +
            '/' +
            encodeURIComponent(fileId);

          if (mime.indexOf('video/') === 0) {
            startStreamKeepAlive(streamInfo);
            body.classList.add('media-dark');
            body.innerHTML = '';
            const bufferPill = document.createElement('div');
            bufferPill.className = 'preview-buffer-pill hidden';
            bufferPill.innerHTML = '<span class="spinner spinner-sm"></span><span>กำลังโหลดข้อมูลวิดีโอ...</span>';
            const video = document.createElement('video');
            video.className = 'preview-video';
            video.controls = true;
            video.setAttribute('playsinline', '');
            video.setAttribute('webkit-playsinline', '');
            video.preload = 'auto';

            function showBufferPill() { bufferPill.classList.remove('hidden'); }
            function hideBufferPill() { bufferPill.classList.add('hidden'); }
            video.addEventListener('waiting', showBufferPill);
            video.addEventListener('stalled', showBufferPill);
            video.addEventListener('seeking', showBufferPill);
            video.addEventListener('playing', hideBufferPill);
            video.addEventListener('canplay', hideBufferPill);
            video.addEventListener('pause', hideBufferPill);
            video.addEventListener('ended', hideBufferPill);
            video.addEventListener('loadedmetadata', applyPreviewVideoTransform);

            let retried = false;
            video.addEventListener('error', function () {
              hideBufferPill();
              if (!retried && state.previewItem === item) {
                retried = true;
                const resumeTime = Number(video.currentTime) || 0;
                showBufferPill();
                callServer('getFileStreamAccess', state.token, fileId, getFolderTokensMap())
                  .then(function (fresh) {
                    if (fresh && fresh.accessToken) {
                      streamInfo.accessToken = fresh.accessToken;
                      streamInfo.expiresAt = Date.now() + 50 * 60 * 1000;
                    }
                  })
                  .catch(function () {})
                  .then(function () {
                    return registerStreamInSw(streamInfo);
                  })
                  .then(function (ok) {
                    if (ok && state.previewItem === item) {
                      state.activeStreamInfo = streamInfo;
                      startStreamKeepAlive(streamInfo);
                      if (resumeTime > 0) {
                        const onMeta = function () {
                          video.removeEventListener('loadedmetadata', onMeta);
                          try { video.currentTime = resumeTime; } catch (e) {}
                        };
                        video.addEventListener('loadedmetadata', onMeta);
                      }
                      video.src = streamUrl + '?r=' + Date.now();
                      video.load();
                    } else if (state.previewItem === item) {
                      hideBufferPill();
                      showLargeDownloadFallback(
                        'เบราว์เซอร์ไม่รองรับรูปแบบวิดีโอนี้',
                        'กดดาวน์โหลดเพื่อเปิดเล่นด้วยแอปวิดีโอในเครื่อง (ไม่ต้องลงชื่อเข้าใช้ Google)'
                      );
                    }
                  });
                return;
              }
              if (state.previewItem === item) {
                showLargeDownloadFallback(
                  'เบราว์เซอร์ไม่รองรับรูปแบบวิดีโอนี้',
                  'กดดาวน์โหลดเพื่อเปิดเล่นด้วยแอปวิดีโอในเครื่อง (ไม่ต้องลงชื่อเข้าใช้ Google)'
                );
              }
            });
            video.src = streamUrl;
            body.appendChild(video);
            body.appendChild(bufferPill);
            $('previewVideoTools').classList.remove('hidden');
            applyPreviewVideoTransform();
            return;
          }

          if (mime.indexOf('audio/') === 0) {
            body.innerHTML = '<audio controls playsinline preload="metadata" src="' + streamUrl + '" style="width: 100%; max-width: 480px;"></audio>';
            return;
          }

          if (mime.indexOf('image/') === 0) {
            body.classList.add('media-dark');
            body.innerHTML = '';
            const img = document.createElement('img');
            img.className = 'preview-image';
            img.alt = streamInfo.name;
            img.addEventListener('click', function () {
              state.imgZoom = state.imgZoom > 1 ? 1 : 2;
              applyPreviewImageTransform();
            });
            img.addEventListener('error', function () {
              $('previewImageTools').classList.add('hidden');
              if (state.previewItem === item) {
                showLargeDownloadFallback(
                  'แสดงตัวอย่างรูปภาพขนาดใหญ่ไม่สำเร็จ',
                  'กดดาวน์โหลดเพื่อเปิดดูในแอปแกลเลอรีของเครื่อง'
                );
              }
            });
            img.src = streamUrl;
            body.appendChild(img);
            $('previewImageTools').classList.remove('hidden');
            applyPreviewImageTransform();
            return;
          }

          if (mime === 'application/pdf') {
            body.innerHTML = '<iframe class="preview-frame" src="' + streamUrl + '" title="' + escapeHtml(streamInfo.name) + '"></iframe>';
            return;
          }

          showLargeDownloadFallback(
            'ไฟล์ขนาดใหญ่ (' + formatBytes(streamInfo.size) + ')',
            'กดดาวน์โหลดตรงลงเครื่องได้ทันทีโดยไม่ต้องลงชื่อเข้าใช้ Google'
          );
          return;
        }

        // กรณีไม่มี SW controller (เช่น เปิดผ่าน GAS iframe หรือยังไม่รีเฟรชหลังอัปเดต)
        const maxDirectBlob = 100 * 1024 * 1024;
        if (
          streamInfo.size <= maxDirectBlob &&
          (mime.indexOf('image/') === 0 || mime.indexOf('audio/') === 0 || mime === 'application/pdf')
        ) {
          fetch('https://www.googleapis.com/drive/v3/files/' + encodeURIComponent(fileId) + '?alt=media', {
            method: 'GET',
            mode: 'cors',
            credentials: 'omit',
            headers: { Authorization: 'Bearer ' + streamInfo.accessToken }
          })
            .then(function (res) {
              if (!res.ok) throw new Error('HTTP ' + res.status);
              return res.blob();
            })
            .then(function (blob) {
              if (state.previewItem !== item) return;
              renderPreviewFromBlob(blob, streamInfo.name, resolvedMime, streamInfo.size, null, data.url);
            })
            .catch(function () {
              if (state.previewItem !== item) return;
              showLargeDownloadFallback(
                'ไม่สามารถแสดงตัวอย่างโดยตรงได้',
                'กรุณารีเฟรชหน้าเว็บ 1 ครั้งเพื่อให้ตัวสตรีมทำงาน หรือกดดาวน์โหลดไฟล์'
              );
            });
          return;
        }

        if (data.previewUrl) {
          body.classList.add('media-dark');
          body.innerHTML =
            '<iframe class="preview-frame" src="' + escapeHtml(data.previewUrl) + '" allow="autoplay; fullscreen" allowfullscreen title="' + escapeHtml(streamInfo.name) + '"></iframe>';
        } else {
          showLargeDownloadFallback(
            'ไฟล์ขนาดใหญ่ (' + formatBytes(streamInfo.size) + ')',
            'กรุณารีเฟรชหน้าเว็บ 1 ครั้งเพื่อให้ตัวสตรีมทำงาน หรือกดดาวน์โหลด'
          );
        }
      });
    }

    function downloadFile(item) {
      if (item.mimeType && item.mimeType.indexOf('application/vnd.google-apps.') === 0) {
        window.open(item.downloadUrl || item.url, '_blank', 'noopener');
        return;
      }

      // ไฟล์ขนาดใหญ่ (> 25 MB) ที่ไม่เข้ารหัส ดาวน์โหลดแบบ streaming ผ่าน SW โดยไม่ต้องล็อกอิน Google
      if (!item.isEncrypted && item.size > MAX_FALLBACK_UPLOAD_BYTES) {
        showToast('กำลังเตรียมลิงก์ดาวน์โหลดไฟล์ขนาดใหญ่...');
        callServer('getFileStreamAccess', state.token, item.id, getFolderTokensMap())
          .then(function (access) {
            if (!access || !access.accessToken) {
              throw new Error('ไม่สามารถออกสิทธิ์ดาวน์โหลดได้');
            }
            const dlInfo = {
              streamKey: 'dl_' + Date.now() + '_' + Math.random().toString(36).slice(2, 9),
              fileId: access.fileId || item.id,
              accessToken: access.accessToken,
              mimeType: access.mimeType || inferMimeType(item.mimeType, item.name),
              name: access.name || item.name,
              size: Number(access.size) || Number(item.size) || 0,
              expiresAt: Date.now() + 15 * 60 * 1000
            };
            return triggerStreamDownload(dlInfo).then(function (started) {
              if (started) {
                showToast('เริ่มดาวน์โหลดไฟล์แล้ว', 'success');
                return;
              }
              if (dlInfo.size <= 150 * 1024 * 1024) {
                return fetch('https://www.googleapis.com/drive/v3/files/' + encodeURIComponent(dlInfo.fileId) + '?alt=media', {
                  method: 'GET',
                  mode: 'cors',
                  credentials: 'omit',
                  headers: { Authorization: 'Bearer ' + dlInfo.accessToken }
                })
                  .then(function (res) {
                    if (!res.ok) throw new Error('ดาวน์โหลดไม่สำเร็จ (HTTP ' + res.status + ')');
                    return res.blob();
                  })
                  .then(function (blob) {
                    triggerDownloadBlob(blob, dlInfo.name);
                  });
              }
              window.open(access.downloadUrl || access.url || item.url, '_blank', 'noopener');
            });
          })
          .catch(function (err) {
            showToast(err.message, 'error');
          });
        return;
      }

      showToast(item.isEncrypted ? 'กำลังถอดรหัสไฟล์เพื่อดาวน์โหลด...' : 'กำลังเตรียมไฟล์ดาวน์โหลด...');
      callServer('getFilePreviewData', state.token, item.id, getFolderTokensMap())
        .then(function (data) {
          if (data.isEncrypted && data.base64) {
            return decryptServerFileData(data).then(function (plain) {
              const blob = new Blob([plain.bytes], { type: plain.mimeType });
              triggerDownloadBlob(blob, plain.name);
            });
          }
          if (data.tooLarge || data.isGoogleDoc || !data.base64) {
            window.open(data.downloadUrl || data.url || item.url, '_blank', 'noopener');
            return;
          }
          const blob = base64ToBlob(data.base64, data.mimeType);
          triggerDownloadBlob(blob, data.name || item.name);
        })
        .catch(function (err) {
          showToast(err.message, 'error');
        });
    }

    // ================= Settings =================

    function openSettingsModal() {
      $('settingsCurrentPass').value = '';
      $('settingsNewPass').value = '';
      $('settingsNewPassConfirm').value = '';
      $('settingsRootFolderInput').value = '';
      $('settingsCurrentRootText').textContent = 'โฟลเดอร์ปัจจุบัน: ' + state.rootFolderName + ' (' + state.rootFolderId + ')';
      updateBgUploadSettingsUI();
      updateThumbCacheSettingsUI();
      setModalOpen('settingsModal', true);
    }

    // ================= Mobile Sidebar =================

    function openMobileSidebar() {
      $('sidebar').classList.add('open');
      $('sidebarBackdrop').classList.add('open');
    }

    function closeMobileSidebar() {
      $('sidebar').classList.remove('open');
      $('sidebarBackdrop').classList.remove('open');
    }

    // ================= Init & Event Listeners =================

    function bindEvents() {
      document.querySelectorAll('[data-close-modal]').forEach(function (btn) {
        btn.addEventListener('click', function () {
          setModalOpen(btn.getAttribute('data-close-modal'), false);
        });
      });

      document.querySelectorAll('.modal-backdrop').forEach(function (backdrop) {
        backdrop.addEventListener('click', function (e) {
          if (e.target === backdrop) {
            setModalOpen(backdrop.id, false);
          }
        });
      });

      document.addEventListener('keydown', function (e) {
        if (e.key === 'Escape') {
          document.querySelectorAll('.modal-backdrop:not(.hidden)').forEach(function (m) {
            setModalOpen(m.id, false);
          });
        } else if (!$('previewModal').classList.contains('hidden')) {
          if (e.key === 'ArrowLeft') stepPreview(-1);
          else if (e.key === 'ArrowRight') stepPreview(1);
        }
      });

      // Preview gallery navigation, zoom/rotate & touch swipe
      $('previewPrevBtn').addEventListener('click', function () { stepPreview(-1); });
      $('previewNextBtn').addEventListener('click', function () { stepPreview(1); });
      $('previewZoomInBtn').addEventListener('click', function () {
        state.imgZoom = Math.min(4, +(state.imgZoom + 0.5).toFixed(1));
        applyPreviewImageTransform();
      });
      $('previewZoomOutBtn').addEventListener('click', function () {
        state.imgZoom = Math.max(0.5, +(state.imgZoom - 0.5).toFixed(1));
        applyPreviewImageTransform();
      });
      $('previewRotateBtn').addEventListener('click', function () {
        state.imgRotate = (state.imgRotate + 90) % 360;
        applyPreviewImageTransform();
      });
      $('previewResetViewBtn').addEventListener('click', function () {
        state.imgZoom = 1;
        state.imgRotate = 0;
        applyPreviewImageTransform();
      });
      $('previewVideoRotateLeftBtn').addEventListener('click', function () {
        state.videoRotate = (state.videoRotate + 270) % 360;
        applyPreviewVideoTransform();
      });
      $('previewVideoRotateRightBtn').addEventListener('click', function () {
        state.videoRotate = (state.videoRotate + 90) % 360;
        applyPreviewVideoTransform();
      });
      $('previewVideoResetBtn').addEventListener('click', function () {
        state.videoRotate = 0;
        applyPreviewVideoTransform();
      });
      window.addEventListener('resize', function () {
        if (!$('previewModal').classList.contains('hidden') && state.videoRotate % 180 !== 0) {
          applyPreviewVideoTransform();
        }
      });
      $('previewBody').addEventListener('touchstart', function (e) {
        if (e.touches && e.touches.length === 1 && state.imgZoom <= 1) {
          state.touchStartX = e.touches[0].clientX;
        } else {
          state.touchStartX = null;
        }
      }, { passive: true });
      $('previewBody').addEventListener('touchend', function (e) {
        if (state.touchStartX === null || !e.changedTouches || e.changedTouches.length === 0) return;
        const dx = e.changedTouches[0].clientX - state.touchStartX;
        state.touchStartX = null;
        if (Math.abs(dx) > 60) {
          stepPreview(dx > 0 ? -1 : 1);
        }
      }, { passive: true });

      // Setup initial password form (first time)
      $('setupPassForm').addEventListener('submit', function (e) {
        e.preventDefault();
        const pass = $('setupPassInput').value;
        const confirm = $('setupPassConfirmInput').value;
        const errEl = $('setupPassError');
        const btn = $('setupPassSubmitBtn');
        errEl.classList.add('hidden');

        if (pass.length < 4) {
          errEl.textContent = 'กรุณาตั้งรหัสผ่านอย่างน้อย 4 ตัวอักษร';
          errEl.classList.remove('hidden');
          return;
        }
        if (pass !== confirm) {
          errEl.textContent = 'รหัสผ่านทั้งสองช่องไม่ตรงกัน';
          errEl.classList.remove('hidden');
          return;
        }

        btn.disabled = true;
        callServer('setupInitialPassword', pass)
          .then(function (res) {
            state.token = res.token || '';
            showToast('ตั้งรหัสผ่านเริ่มต้นเรียบร้อยแล้ว', 'success');
            bootstrapApp();
          })
          .catch(function (err) {
            errEl.textContent = err.message;
            errEl.classList.remove('hidden');
          })
          .then(function () {
            btn.disabled = false;
          });
      });

      // Lock screen form
      $('lockForm').addEventListener('submit', function (e) {
        e.preventDefault();
        const pass = $('lockPasswordInput').value;
        const btn = $('lockSubmitBtn');
        btn.disabled = true;
        $('lockError').classList.add('hidden');

        callServer('unlockWithPassword', pass)
          .then(function (res) {
            if (res.needsSetup) {
              showSetupPassScreen();
              return;
            }
            if (!res.ok) {
              $('lockError').textContent = res.message || 'รหัสผ่านไม่ถูกต้อง';
              $('lockError').classList.remove('hidden');
              return;
            }
            state.token = res.token || '';
            bootstrapApp();
          })
          .catch(function (err) {
            $('lockError').textContent = err.message;
            $('lockError').classList.remove('hidden');
          })
          .then(function () {
            btn.disabled = false;
          });
      });

      // Folder Lock Context Banner
      $('bannerDecryptLegacyBtn').addEventListener('click', function () {
        if (!state.lockContext || !state.lockContext.lockRootId) return;
        openManageLockModal(state.lockContext.lockRootId, state.lockContext.lockRootName);
        const btn = $('manageDecryptLegacyBtn');
        if (btn) btn.click();
      });
      $('bannerManageLockBtn').addEventListener('click', function () {
        if (!state.lockContext || !state.lockContext.lockRootId) return;
        openManageLockModal(state.lockContext.lockRootId, state.lockContext.lockRootName);
      });
      $('bannerLockNowBtn').addEventListener('click', function () {
        if (!state.lockContext || !state.lockContext.lockRootId) return;
        relockFolder(state.lockContext.lockRootId);
      });

      // Setup Folder Lock Form (แบบเร็ว ใช้รหัสผ่านอย่างเดียว ไม่เข้ารหัสไฟล์)
      $('folderLockSetupForm').addEventListener('submit', function (e) {
        e.preventDefault();
        if (!state.setupLockTarget) return;
        const pass = $('setupLockPassword').value;
        const confirm = $('setupLockPasswordConfirm').value;
        const errEl = $('setupLockError');
        errEl.classList.add('hidden');

        if (pass.length < 4) {
          errEl.textContent = 'กรุณาตั้งรหัสผ่านอย่างน้อย 4 ตัวอักษร';
          errEl.classList.remove('hidden');
          return;
        }
        if (pass !== confirm) {
          errEl.textContent = 'รหัสผ่านทั้งสองช่องไม่ตรงกัน';
          errEl.classList.remove('hidden');
          return;
        }

        const targetFolder = state.setupLockTarget;
        const submitBtn = $('setupLockSubmitBtn');
        const cancelBtn = $('setupLockCancelBtn');
        submitBtn.disabled = true;
        cancelBtn.disabled = true;

        callServer(
          'setupFolderLock',
          state.token,
          targetFolder.id,
          { password: pass },
          getFolderTokensMap()
        )
          .then(function (res) {
            state.unlockedFolders[res.lockRootId] = {
              folderToken: res.folderToken,
              dekKey: null,
              dekRaw: null,
              lockRootName: res.lockRootName
            };
            setModalOpen('folderLockSetupModal', false);
            showToast('ล็อกโฟลเดอร์ด้วยรหัสผ่านเรียบร้อยแล้ว', 'success');
            loadFolderTree();
            loadFolder(targetFolder.id);
          })
          .catch(function (err) {
            errEl.textContent = err.message;
            errEl.classList.remove('hidden');
          })
          .then(function () {
            submitBtn.disabled = false;
            cancelBtn.disabled = false;
          });
      });

      // Unlock Folder Form
      $('folderUnlockForm').addEventListener('submit', function (e) {
        e.preventDefault();
        if (!state.unlockTarget) return;
        const pass = $('unlockFolderPassword').value;
        const btn = $('unlockFolderSubmitBtn');
        const errEl = $('unlockFolderError');
        btn.disabled = true;
        errEl.classList.add('hidden');

        callServer('unlockFolder', state.token, state.unlockTarget.folderId, pass)
          .then(function (res) {
            if (!res.ok) {
              errEl.textContent = res.message || 'รหัสผ่านโฟลเดอร์ไม่ถูกต้อง';
              errEl.classList.remove('hidden');
              return;
            }
            if (res.hasLegacyCrypto && res.kdfSalt && res.dekIv && res.wrappedDek) {
              return VaultCrypto.deriveKek(pass, res.kdfSalt)
                .then(function (kek) {
                  return VaultCrypto.unwrapDek(res.wrappedDek, res.dekIv, kek);
                })
                .then(function (unwrapped) {
                  state.unlockedFolders[res.lockRootId] = {
                    folderToken: res.folderToken,
                    dekKey: unwrapped.dekKey,
                    dekRaw: unwrapped.dekRaw,
                    lockRootName: res.lockRootName
                  };
                  const cb = state.unlockTarget.afterUnlockCallback;
                  setModalOpen('folderUnlockModal', false);
                  showToast('ปลดล็อกโฟลเดอร์ ' + res.lockRootName + ' แล้ว', 'success');
                  if (typeof cb === 'function') cb();
                });
            }
            state.unlockedFolders[res.lockRootId] = {
              folderToken: res.folderToken,
              dekKey: null,
              dekRaw: null,
              lockRootName: res.lockRootName
            };
            const cb = state.unlockTarget.afterUnlockCallback;
            setModalOpen('folderUnlockModal', false);
            showToast('ปลดล็อกโฟลเดอร์ ' + res.lockRootName + ' แล้ว', 'success');
            if (typeof cb === 'function') cb();
          })
          .catch(function (err) {
            errEl.textContent = err.message;
            errEl.classList.remove('hidden');
          })
          .then(function () {
            btn.disabled = false;
          });
      });

      // Manage Folder Lock: Change Password
      $('manageChangePassBtn').addEventListener('click', function () {
        const lockRootId = state.manageLockRootId;
        const unlocked = state.unlockedFolders[lockRootId];
        const errEl = $('manageLockError');
        errEl.classList.add('hidden');

        const curPass = $('manageCurrentPass').value;
        const newPass = $('manageNewPass').value;
        const confirmPass = $('manageNewPassConfirm').value;

        if (!unlocked) {
          errEl.textContent = 'กรุณาปลดล็อกโฟลเดอร์ก่อนเปลี่ยนรหัสผ่าน';
          errEl.classList.remove('hidden');
          return;
        }
        if (!curPass) {
          errEl.textContent = 'กรุณากรอกรหัสผ่านเดิม';
          errEl.classList.remove('hidden');
          return;
        }
        if (newPass.length < 4) {
          errEl.textContent = 'กรุณาตั้งรหัสผ่านใหม่อย่างน้อย 4 ตัวอักษร';
          errEl.classList.remove('hidden');
          return;
        }
        if (newPass !== confirmPass) {
          errEl.textContent = 'รหัสผ่านใหม่ทั้งสองช่องไม่ตรงกัน';
          errEl.classList.remove('hidden');
          return;
        }

        const btn = $('manageChangePassBtn');
        btn.disabled = true;

        let reqPromise;
        if (unlocked.dekRaw) {
          const newKdfSalt = VaultCrypto.randomSaltB64();
          reqPromise = VaultCrypto.deriveKek(newPass, newKdfSalt)
            .then(function (newKek) {
              return VaultCrypto.wrapDek(unlocked.dekRaw, newKek);
            })
            .then(function (wrapped) {
              return callServer(
                'changeFolderPassword',
                state.token,
                lockRootId,
                {
                  currentPassword: curPass,
                  newPassword: newPass,
                  kdfSalt: newKdfSalt,
                  dekIv: wrapped.dekIv,
                  wrappedDek: wrapped.wrappedDek
                },
                getFolderTokensMap()
              );
            });
        } else {
          reqPromise = callServer(
            'changeFolderPassword',
            state.token,
            lockRootId,
            { currentPassword: curPass, newPassword: newPass },
            getFolderTokensMap()
          );
        }

        reqPromise
          .then(function () {
            $('manageCurrentPass').value = '';
            $('manageNewPass').value = '';
            $('manageNewPassConfirm').value = '';
            showToast('เปลี่ยนรหัสผ่านโฟลเดอร์เรียบร้อยแล้ว', 'success');
          })
          .catch(function (err) {
            errEl.textContent = err.message;
            errEl.classList.remove('hidden');
          })
          .then(function () {
            btn.disabled = false;
          });
      });

      // Manage Folder Lock: Decrypt Legacy .pvault Files
      $('manageDecryptLegacyBtn').addEventListener('click', function () {
        const lockRootId = state.manageLockRootId;
        const unlocked = state.unlockedFolders[lockRootId];
        const errEl = $('manageLockError');
        errEl.classList.add('hidden');
        if (!unlocked || !unlocked.dekKey) {
          errEl.textContent = 'ไม่พบคีย์ถอดรหัสไฟล์เก่าในเซสชันนี้ กรุณาล็อกแล้วปลดล็อกโฟลเดอร์ใหม่อีกครั้ง';
          errEl.classList.remove('hidden');
          return;
        }
        const btn = $('manageDecryptLegacyBtn');
        btn.disabled = true;
        state.vaultBusy = true;
        $('manageBatchProgress').classList.remove('hidden');
        $('manageBatchLabel').textContent = 'กำลังสแกนไฟล์เข้ารหัสเก่า...';
        $('manageBatchFill').style.width = '10%';

        callServer('listFolderFilesByEncryption', state.token, lockRootId, true, getFolderTokensMap())
          .then(function (res) {
            const encFiles = res.files || [];
            if (encFiles.length === 0) {
              $('manageBatchFill').style.width = '100%';
              $('manageBatchLabel').textContent = 'ไม่พบไฟล์เข้ารหัสเก่าเหลืออยู่แล้ว';
              showToast('ไม่มีไฟล์ .pvault เก่าให้ถอดรหัสแล้ว', 'success');
              return { decrypted: 0, failed: 0 };
            }
            return decryptAllFilesBatch(encFiles, unlocked.dekKey, $('manageBatchLabel'), $('manageBatchFill'));
          })
          .then(function (summary) {
            if (summary.decrypted > 0) {
              showToast('ถอดรหัสไฟล์เก่ากลับเป็นไฟล์ปกติแล้ว ' + summary.decrypted + ' ไฟล์', 'success');
            }
            if (summary.failed > 0) {
              showToast('ถอดรหัสไม่สำเร็จ ' + summary.failed + ' ไฟล์', 'error');
            }
          })
          .catch(function (err) {
            errEl.textContent = err.message;
            errEl.classList.remove('hidden');
          })
          .then(function () {
            state.vaultBusy = false;
            btn.disabled = false;
            refreshCurrentView();
          });
      });

      // Manage Folder Lock: Remove Lock Permanently (เร็วใน 1 คลิกถ้าไม่มีไฟล์ .pvault เก่า)
      $('manageRemoveLockBtn').addEventListener('click', function () {
        const lockRootId = state.manageLockRootId;
        const unlocked = state.unlockedFolders[lockRootId];
        const pass = $('manageRemovePass').value;
        const errEl = $('manageLockError');
        errEl.classList.add('hidden');

        if (!unlocked) {
          errEl.textContent = 'กรุณาปลดล็อกโฟลเดอร์ก่อน';
          errEl.classList.remove('hidden');
          return;
        }
        if (!pass) {
          errEl.textContent = 'กรุณากรอกรหัสผ่านโฟลเดอร์เพื่อยืนยัน';
          errEl.classList.remove('hidden');
          return;
        }

        const btn = $('manageRemoveLockBtn');
        const closeBtn = $('manageLockCloseBtn');
        btn.disabled = true;
        closeBtn.disabled = true;
        state.vaultBusy = true;

        $('manageBatchProgress').classList.remove('hidden');
        $('manageBatchLabel').textContent = 'กำลังตรวจสอบรหัสผ่าน...';
        $('manageBatchFill').style.width = '25%';

        callServer('unlockFolder', state.token, lockRootId, pass)
          .then(function (checkRes) {
            if (!checkRes.ok) {
              throw new Error(checkRes.message || 'รหัสผ่านโฟลเดอร์ไม่ถูกต้อง');
            }
            if (!unlocked.dekKey) {
              return { decrypted: 0, failed: 0 };
            }
            return callServer('listFolderFilesByEncryption', state.token, lockRootId, true, getFolderTokensMap())
              .then(function (res) {
                const encFiles = res.files || [];
                if (encFiles.length === 0) return { decrypted: 0, failed: 0 };
                return decryptAllFilesBatch(encFiles, unlocked.dekKey, $('manageBatchLabel'), $('manageBatchFill'));
              });
          })
          .then(function (summary) {
            if (summary.failed > 0) {
              throw new Error('ถอดรหัสไฟล์เก่าไม่สำเร็จ ' + summary.failed + ' ไฟล์ จึงยังไม่ปลดล็อกถาวรเพื่อป้องกันข้อมูลสูญหาย');
            }
            $('manageBatchLabel').textContent = 'กำลังยกเลิกการล็อกโฟลเดอร์...';
            $('manageBatchFill').style.width = '90%';
            return callServer('removeFolderLock', state.token, lockRootId, pass, getFolderTokensMap());
          })
          .then(function () {
            delete state.unlockedFolders[lockRootId];
            state.vaultBusy = false;
            setModalOpen('folderLockManageModal', false);
            showToast('ยกเลิกการล็อกโฟลเดอร์เรียบร้อยแล้ว', 'success');
            loadFolderTree();
            refreshCurrentView();
          })
          .catch(function (err) {
            state.vaultBusy = false;
            errEl.textContent = err.message;
            errEl.classList.remove('hidden');
          })
          .then(function () {
            btn.disabled = false;
            closeBtn.disabled = false;
          });
      });

      // Sidebar & Mobile
      $('mobileMenuBtn').addEventListener('click', openMobileSidebar);
      $('sidebarBackdrop').addEventListener('click', closeMobileSidebar);
      $('navMyFiles').addEventListener('click', function () {
        loadFolder(state.rootFolderId);
      });
      $('navTrash').addEventListener('click', loadTrash);

      // Upload button
      $('uploadBtn').addEventListener('click', function () {
        if (state.mode === 'trash') return;
        $('fileInput').click();
      });
      $('fileInput').addEventListener('change', function (e) {
        handleFilesUpload(e.target.files);
        e.target.value = '';
      });
      $('uploadPanelCloseBtn').addEventListener('click', function () {
        const hasAnyActive = state.uploadQueue.some(function (j) {
          return j.status === 'pending' || j.status === 'running' || j.status === 'preparing' || j.status === 'bg_running';
        });
        if (!state.uploading && !hasAnyActive) {
          state.uploadQueue = [];
        }
        $('uploadPanel').classList.add('hidden');
      });

      // Background upload settings & Wake Lock resume
      $('settingsBgUploadToggle').addEventListener('change', function (e) {
        state.bgUploadEnabled = Boolean(e.target.checked);
        try {
          localStorage.setItem(STORAGE_KEY_BG_UPLOAD, state.bgUploadEnabled ? '1' : '0');
        } catch (err) {}
        updateBgUploadSettingsUI();
      });
      $('requestNotifyBtn').addEventListener('click', function () {
        if (typeof Notification === 'undefined') return;
        Notification.requestPermission()
          .then(function (perm) {
            updateBgUploadSettingsUI();
            if (perm === 'granted') {
              showToast('อนุญาตแจ้งเตือนสถานะอัปโหลดแล้ว', 'success');
            }
          })
          .catch(function () {});
      });
      $('clearThumbCacheBtn').addEventListener('click', function () {
        ThumbCacheStore.clear().then(function () {
          state.thumbCache = {};
          updateThumbCacheSettingsUI();
          showToast('ล้างแคชรูปตัวอย่างในเครื่องเรียบร้อยแล้ว', 'success');
          if (state.mode !== 'trash') {
            renderItems();
          }
        });
      });
      document.addEventListener('visibilitychange', function () {
        if (!document.hidden && state.uploading) {
          acquireWakeLock();
        }
        if (!document.hidden && state.activeStreamInfo && Date.now() < state.activeStreamInfo.expiresAt) {
          registerStreamInSw(state.activeStreamInfo);
        }
      });

      // Duplicate file resolution modal
      function resolveDuplicateBatch(mode) {
        const batch = state.pendingUploadBatch;
        state.pendingUploadBatch = null;
        setModalOpen('duplicateUploadModal', false);
        if (!batch) return;
        enqueueUploadFiles(batch.files, batch.targetFolderId, mode, batch.existingNames);
      }
      $('dupSkipBtn').addEventListener('click', function () { resolveDuplicateBatch('skip'); });
      $('dupReplaceBtn').addEventListener('click', function () { resolveDuplicateBatch('replace'); });
      $('dupRenameBtn').addEventListener('click', function () { resolveDuplicateBatch('rename'); });

      // Topbar
      $('searchInput').addEventListener('input', function () {
        clearTimeout(state.searchTimer);
        state.searchTimer = setTimeout(runSearch, 400);
      });
      $('searchClearBtn').addEventListener('click', function () {
        $('searchInput').value = '';
        $('typeFilterSelect').value = 'all';
        runSearch();
      });
      $('typeFilterSelect').addEventListener('change', runSearch);
      $('statusBannerBtn').addEventListener('click', function () {
        $('searchInput').value = '';
        $('typeFilterSelect').value = 'all';
        loadFolder(state.currentFolderId || state.rootFolderId);
      });

      $('viewListBtn').addEventListener('click', function () { applyViewMode('list'); });
      $('viewGridBtn').addEventListener('click', function () { applyViewMode('grid'); });
      $('themeToggleBtn').addEventListener('click', function () {
        const cur = document.documentElement.getAttribute('data-theme');
        applyTheme(cur === 'dark' ? 'light' : 'dark');
      });
      $('lockBtn').addEventListener('click', function () {
        callServer('lockSession', state.token).catch(function () {});
        handleUnauthorized();
      });
      $('settingsBtn').addEventListener('click', openSettingsModal);

      // Action bar
      $('newFolderBtn').addEventListener('click', openNewFolderModal);
      $('refreshBtn').addEventListener('click', function () {
        Object.keys(state.thumbCache).forEach(function (k) {
          if (!state.thumbCache[k]) delete state.thumbCache[k];
        });
        refreshCurrentView();
        loadFolderTree();
        refreshStorage();
      });

      // Bulk bar
      $('bulkClearBtn').addEventListener('click', function () {
        clearSelection();
        renderItems();
      });
      $('bulkMoveBtn').addEventListener('click', function () {
        const items = getSelectedItemsArray();
        if (items.length > 0) openMoveModal(items);
      });
      $('bulkTrashBtn').addEventListener('click', function () {
        const items = getSelectedItemsArray();
        if (items.length > 0) confirmTrash(items);
      });
      $('bulkRestoreBtn').addEventListener('click', function () {
        const items = getSelectedItemsArray();
        if (items.length > 0) restoreItems(items);
      });

      // New folder form
      $('newFolderForm').addEventListener('submit', function (e) {
        e.preventDefault();
        const name = $('newFolderNameInput').value.trim();
        if (!name) return;
        const btn = $('newFolderSubmitBtn');
        btn.disabled = true;
        callServer('createFolder', state.token, state.currentFolderId || state.rootFolderId, name, getFolderTokensMap())
          .then(function () {
            setModalOpen('newFolderModal', false);
            showToast('สร้างโฟลเดอร์สำเร็จ', 'success');
            loadFolderTree();
            return loadFolder(state.currentFolderId || state.rootFolderId);
          })
          .catch(function (err) {
            showToast(err.message, 'error');
          })
          .then(function () {
            btn.disabled = false;
          });
      });

      // Rename form
      $('renameForm').addEventListener('submit', function (e) {
        e.preventDefault();
        if (!state.renameTarget) return;
        const target = state.renameTarget;
        const name = $('renameInput').value.trim();
        if (!name) return;
        const btn = $('renameSubmitBtn');
        btn.disabled = true;

        let renamePromise;
        if (!target.isFolder && target.isEncrypted) {
          const lockId = target.lockRootId || (state.lockContext && state.lockContext.lockRootId);
          const dekKey = getUnlockedKeyFor(lockId);
          if (!dekKey) {
            renamePromise = Promise.reject(new Error('กรุณาปลดล็อกโฟลเดอร์ก่อนเปลี่ยนชื่อไฟล์นี้'));
          } else {
            const newMeta = {
              name: name,
              mimeType: target.mimeType || 'application/octet-stream',
              size: target.size || 0
            };
            renamePromise = VaultCrypto.encryptMeta(newMeta, dekKey).then(function (encMeta) {
              return callServer('renameItem', state.token, target.id, false, name, getFolderTokensMap(), encMeta);
            });
          }
        } else {
          renamePromise = callServer('renameItem', state.token, target.id, Boolean(target.isFolder), name, getFolderTokensMap());
        }

        renamePromise
          .then(function () {
            setModalOpen('renameModal', false);
            showToast('เปลี่ยนชื่อสำเร็จ', 'success');
            loadFolderTree();
            return refreshCurrentView();
          })
          .catch(function (err) {
            showToast(err.message, 'error');
          })
          .then(function () {
            btn.disabled = false;
          });
      });

      // Move confirm
      $('moveConfirmBtn').addEventListener('click', function () {
        if (!state.moveSelectedDestId || state.moveItemsTarget.length === 0) return;
        const btn = $('moveConfirmBtn');
        btn.disabled = true;
        performMoveItems(state.moveItemsTarget, state.moveSelectedDestId).then(function () {
          setModalOpen('moveModal', false);
          btn.disabled = false;
        });
      });

      // Preview download
      $('previewDownloadBtn').addEventListener('click', function () {
        if (state.previewItem) {
          downloadFile(state.previewItem);
        }
      });

      // Confirm modal
      $('confirmOkBtn').addEventListener('click', function () {
        const cb = state.confirmCallback;
        state.confirmCallback = null;
        setModalOpen('confirmModal', false);
        if (typeof cb === 'function') cb();
      });

      // Settings: เปลี่ยนรหัสผ่านเข้าเว็บแอป
      $('saveSecurityBtn').addEventListener('click', function () {
        const curPass = $('settingsCurrentPass').value;
        const newPass = $('settingsNewPass').value;
        const confirmPass = $('settingsNewPassConfirm').value;

        if (!curPass) {
          showToast('กรุณากรอกรหัสผ่านเดิม', 'error');
          return;
        }
        if (newPass.length < 4) {
          showToast('กรุณาตั้งรหัสผ่านใหม่อย่างน้อย 4 ตัวอักษร', 'error');
          return;
        }
        if (newPass !== confirmPass) {
          showToast('รหัสผ่านใหม่ทั้งสองช่องไม่ตรงกัน', 'error');
          return;
        }

        const payload = {
          enabled: true,
          currentPassword: curPass,
          newPassword: newPass
        };
        const btn = $('saveSecurityBtn');
        btn.disabled = true;
        callServer('updateSecuritySettings', state.token, payload)
          .then(function (res) {
            state.passwordEnabled = true;
            state.token = res.token || '';
            $('settingsCurrentPass').value = '';
            $('settingsNewPass').value = '';
            $('settingsNewPassConfirm').value = '';
            showToast('เปลี่ยนรหัสผ่านเข้าเว็บแอปเรียบร้อย', 'success');
          })
          .catch(function (err) {
            showToast(err.message, 'error');
          })
          .then(function () {
            btn.disabled = false;
          });
      });

      $('saveRootFolderBtn').addEventListener('click', function () {
        const val = $('settingsRootFolderInput').value.trim();
        if (!val) {
          showToast('กรุณากรอกรหัสหรือลิงก์โฟลเดอร์', 'error');
          return;
        }
        const btn = $('saveRootFolderBtn');
        btn.disabled = true;
        callServer('updateRootFolder', state.token, val)
          .then(function (res) {
            state.rootFolderId = res.rootFolderId;
            state.rootFolderName = res.rootFolderName;
            state.unlockedFolders = {};
            $('sidebarRootName').textContent = res.rootFolderName;
            $('settingsRootFolderInput').value = '';
            $('settingsCurrentRootText').textContent = 'โฟลเดอร์ปัจจุบัน: ' + res.rootFolderName + ' (' + res.rootFolderId + ')';
            showToast('เปลี่ยนโฟลเดอร์หลักเรียบร้อย', 'success');
            loadFolderTree();
            return loadFolder(res.rootFolderId);
          })
          .catch(function (err) {
            showToast(err.message, 'error');
          })
          .then(function () {
            btn.disabled = false;
          });
      });

      // External file drag-and-drop overlay
      const mainArea = $('mainArea');
      mainArea.addEventListener('dragenter', function (e) {
        if (!hasExternalFiles(e) || state.mode === 'trash') return;
        e.preventDefault();
        state.dragDepth++;
        $('dropzoneOverlay').classList.remove('hidden');
      });
      mainArea.addEventListener('dragover', function (e) {
        if (!hasExternalFiles(e) || state.mode === 'trash') return;
        e.preventDefault();
        e.dataTransfer.dropEffect = 'copy';
      });
      mainArea.addEventListener('dragleave', function (e) {
        if (!hasExternalFiles(e)) return;
        state.dragDepth = Math.max(0, state.dragDepth - 1);
        if (state.dragDepth === 0) {
          $('dropzoneOverlay').classList.add('hidden');
        }
      });
      mainArea.addEventListener('drop', function (e) {
        if (!hasExternalFiles(e)) return;
        e.preventDefault();
        state.dragDepth = 0;
        $('dropzoneOverlay').classList.add('hidden');
        if (state.mode === 'trash') return;
        if (e.dataTransfer && e.dataTransfer.files && e.dataTransfer.files.length > 0) {
          handleFilesUpload(e.dataTransfer.files);
        }
      });
    }

    function bootstrapApp() {
      callServer('getAppStatus', state.token)
        .then(function (status) {
          state.passwordEnabled = true;
          if (status.needsSetup) {
            showSetupPassScreen();
            return;
          }
          if (!status.authenticated) {
            showLockScreen();
            return;
          }
          state.userEmail = status.userEmail || '';
          state.rootFolderId = status.rootFolderId || '';
          state.rootFolderName = status.rootFolderName || 'ระบบสำรองข้อมูล';
          $('sidebarRootName').textContent = state.rootFolderName;
          $('userEmailText').textContent = state.userEmail ? 'บัญชี: ' + state.userEmail : '';
          updateStorageUI(status.storage);
          showAppShell();
          loadFolder(state.rootFolderId);
          loadFolderTree();
          syncBackgroundUploads();
        })
        .catch(function (err) {
          $('bootScreen').innerHTML =
            '<div class="lock-card">' +
            '<h1 style="color: var(--danger);">เชื่อมต่อไม่สำเร็จ</h1>' +
            '<p>' + escapeHtml(err.message) + '</p>' +
            '<button type="button" class="btn btn-primary" onclick="location.reload()">ลองใหม่อีกครั้ง</button>' +
            '</div>';
        });
    }

    // เริ่มทำงาน (ล้าง token เก่าที่อาจค้างใน sessionStorage เสมอ)
    try {
      sessionStorage.removeItem(STORAGE_KEY_TOKEN);
    } catch (e) {}
    applyTheme(localStorage.getItem(STORAGE_KEY_THEME) || 'light');
    applyViewMode(state.viewMode);
    registerServiceWorker();
    bindEvents();
    bootstrapApp();
  })();
