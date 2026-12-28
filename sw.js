// 离线支持：应用外壳预缓存。书稿数据在 IndexedDB、图片在 media-v1，都由应用自己管理，这里不碰。
const V = '543f2b7b25c0', BASE = '/translation/', FILES = ["/translation/","/translation/manifest.webmanifest","/translation/icon.svg","/translation/assets/index-BssSvGGN.js","/translation/assets/KaTeX_AMS-Regular-BQhdFMY1.woff2","/translation/assets/KaTeX_Caligraphic-Bold-Dq_IR9rO.woff2","/translation/assets/KaTeX_Caligraphic-Regular-Di6jR-x-.woff2","/translation/assets/KaTeX_Fraktur-Bold-CL6g_b3V.woff2","/translation/assets/KaTeX_Fraktur-Regular-CTYiF6lA.woff2","/translation/assets/KaTeX_Main-Bold-Cx986IdX.woff2","/translation/assets/KaTeX_Main-BoldItalic-DxDJ3AOS.woff2","/translation/assets/KaTeX_Main-Italic-NWA7e6Wa.woff2","/translation/assets/KaTeX_Main-Regular-B22Nviop.woff2","/translation/assets/KaTeX_Math-BoldItalic-CZnvNsCZ.woff2","/translation/assets/KaTeX_Math-Italic-t53AETM-.woff2","/translation/assets/KaTeX_SansSerif-Bold-D1sUS0GD.woff2","/translation/assets/KaTeX_SansSerif-Italic-C3H0VqGB.woff2","/translation/assets/KaTeX_SansSerif-Regular-DDBCnlJ7.woff2","/translation/assets/KaTeX_Script-Regular-D3wIWfF6.woff2","/translation/assets/KaTeX_Size1-Regular-mCD8mA8B.woff2","/translation/assets/KaTeX_Size2-Regular-Dy4dx90m.woff2","/translation/assets/KaTeX_Size3-Regular-gV2CO0n9.woff2","/translation/assets/KaTeX_Size4-Regular-Dl5lxZxV.woff2","/translation/assets/KaTeX_Typewriter-Regular-CO6r4hn1.woff2","/translation/assets/index-D2LTt50J.css"], SHELL = 'shell-' + V;
self.addEventListener('install', e => e.waitUntil(caches.open(SHELL).then(c => c.addAll(FILES)).then(() => self.skipWaiting())));
self.addEventListener('activate', e => e.waitUntil((async () => {
  const old = (await caches.keys()).filter(n => n.startsWith('shell-') && n !== SHELL); await Promise.all(old.map(n => caches.delete(n))); await self.clients.claim();
  if (old.length) for (const c of await self.clients.matchAll({ type: 'window' })) renew(c); // 不放进 waitUntil：页面重新载入要等这里先结束
})()));
/** 告诉已打开的页面有新版本，由它挑时机换上；不认识这条消息的旧版页面直接重新载入（草稿每次按键都已存在本机）。 */
async function renew(c) {
  const known = await new Promise(f => { const m = new MessageChannel(); m.port1.onmessage = () => f(true); setTimeout(() => f(false), 1500); c.postMessage('new-version', [m.port2]); });
  if (!known) await c.navigate(c.url).catch(() => { });
}
self.addEventListener('fetch', e => {
  const u = new URL(e.request.url); if (e.request.method !== 'GET' || u.origin !== location.origin || !u.pathname.startsWith(BASE) || u.pathname.endsWith('/access.json')) return;
  if (e.request.mode === 'navigate') return e.respondWith(caches.match(BASE, { cacheName: SHELL }).then(r => r || fetch(e.request)));
  e.respondWith(caches.match(e.request).then(r => r || fetch(e.request)));
});
