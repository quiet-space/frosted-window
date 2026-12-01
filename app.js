/* 서리창 — a fogged bus window you can write on.
 *
 * Layers (bottom → top), all the same pixel size:
 *   clear : the view through wiped glass (sharp photo, contrast-adjusted)
 *   frost : the fogged glass (blurred photo + uneven fog + grain +
 *           condensation drops), with the wipe mask punched out of it
 *   rim   : the wet edge that forms around every wiped line
 *   beads : water left behind on the wiped glass (and by running drops)
 *   fx    : drops that are swelling or running right now, and breath haze
 *
 * The wipe mask is rebuilt from a history of items, oldest first:
 *   stroke  – one finger stroke (cached as a small bitmap)
 *   drip    – the clear channel a running drop leaves behind
 *   fog     – a breath over part of the glass (erases what came before it)
 *   fogAll  – the whole window fogged over again
 * That makes undo exact, lets each stroke age on its own clock, and lets a
 * breath fog over old writing without touching what you write afterwards.
 *
 * Every drop is drawn as a tiny lens: it shows the scene behind it flipped
 * upside down, with a dark refracting edge, a bright caustic at the bottom
 * and a specular glint at the top.
 *
 * Bright-photo problem: when the photo is nearly white, the frost (whitish)
 * and the wiped glass (white photo) look the same, so writing disappears.
 * We solve it per pixel with a "minimum contrast guarantee":
 *   1. frost is always at least ~0.22 lighter than the local scene, when
 *      there is room to be lighter;
 *   2. where there is no room (the scene is already bright), the view through
 *      the wiped glass is dimmed until it sits ~0.22 below the frost —
 *      like looking through clean, slightly tinted window glass;
 *   3. the wet rim around strokes gets darker as the photo gets brighter,
 *      so letters keep an outline even on pure white.
 */
(() => {
  'use strict';

  const $ = (id) => document.getElementById(id);
  const glass = $('glass');
  const win = $('window');
  const cClear = $('clear'), cFrost = $('frost'), cRim = $('rim'), cBeads = $('beads'), cFx = $('fx');
  const xClear = cClear.getContext('2d');
  const xFrost = cFrost.getContext('2d');
  const xRim = cRim.getContext('2d');
  const xBeads = cBeads.getContext('2d');
  const xFx = cFx.getContext('2d');

  const mk = (w, h) => {
    const c = document.createElement('canvas');
    c.width = Math.max(1, w); c.height = Math.max(1, h);
    return c;
  };
  const frostSrc = mk(1, 1);
  const xFrostSrc = frostSrc.getContext('2d');
  const mask = mk(1, 1);
  const xMask = mask.getContext('2d', { willReadFrequently: true });
  const live = mk(1, 1);               // the stroke being drawn right now
  const xLive = live.getContext('2d');
  const liveTmp = mk(1, 1);
  const xLiveTmp = liveTmp.getContext('2d');

  const MIN_GAP = 0.22;            // guaranteed luminance gap frost ↔ clear
  const FOG = [226, 233, 241];     // cool condensation white
  const HOLD = 6;                  // seconds a stroke stays crisp…
  const FADE = 40;                 // …then this long to fog over completely
  const MAX_BEADS = 420;
  const TAU = Math.PI * 2;
  const R = Math.random;           // all water is truly random, every time

  const S = {
    img: null,
    W: 0, H: 0, dpr: 1,
    brush: 22,
    density: 1,
    pressure: true,
    timeFade: true,
    drips: true,
    mode: 'finger',
    globalLum: 0.5,
    rimAlpha: 0.45,
    clock: 0,           // advances only while "시간 흐름 반영" is on
    seq: 0,
    // history
    items: [],
    byId: new Map(),
    history: [],
    // pen
    pointerId: null,
    drawing: false,
    liveId: null,
    liveBox: null,
    lanes: null,
    last: null,
    curW: 0,
    vel: 0,
    beadAcc: 0,
    strokePts: [],
    // breath
    breathing: null,
    breathPos: null,
    hazes: [],
    // water
    drops: [],
    pending: [],
    beads: [],
    bigDew: [],
    beadsDirty: null,
    fxDirty: false,
    // render bookkeeping
    dirty: null,
    maskDirty: null,
    fadeAcc: 0,
    wrote: false,
    recorder: null,
    busy: false,
  };

  /* ---------------- settings persistence ---------------- */
  const store = {
    get(k, d) { try { const v = localStorage.getItem('seori.' + k); return v == null ? d : JSON.parse(v); } catch { return d; } },
    set(k, v) { try { localStorage.setItem('seori.' + k, JSON.stringify(v)); } catch { /* private mode */ } },
  };
  S.brush = store.get('brush', 22);
  S.density = store.get('density', 1);
  S.pressure = store.get('pressure', true);
  S.timeFade = store.get('timeFade', true);
  S.drips = store.get('drips', true);

  /* ---------------- small utils ---------------- */
  let seed = 1234567;
  const rnd = () => ((seed = (seed * 1664525 + 1013904223) >>> 0) / 4294967296);
  const lum = (r, g, b) => 0.2126 * r + 0.7152 * g + 0.0722 * b;
  const clamp = (v, a, b) => (v < a ? a : v > b ? b : v);
  const gauss = () => Math.sqrt(-2 * Math.log(1 - R())) * Math.cos(TAU * R());
  const logn = (median, sigma) => median * Math.exp(gauss() * sigma);
  const box = (x0, y0, x1, y1) => ({ x0, y0, x1, y1 });
  const grow = (b, x0, y0, x1, y1) => {
    if (!b) return box(x0, y0, x1, y1);
    if (x0 < b.x0) b.x0 = x0; if (y0 < b.y0) b.y0 = y0;
    if (x1 > b.x1) b.x1 = x1; if (y1 > b.y1) b.y1 = y1;
    return b;
  };
  const hits = (b, x, y, w, h) => b && b.x1 > x && b.x0 < x + w && b.y1 > y && b.y0 < y + h;

  function toast(msg, ms = 2600) {
    const t = $('toast');
    t.textContent = msg;
    t.classList.add('show');
    clearTimeout(toast._t);
    toast._t = setTimeout(() => t.classList.remove('show'), ms);
  }

  // soft, low-frequency unevenness of the fog (two octaves of value noise)
  function densityNoise(W, H) {
    const out = mk(W, H), x = out.getContext('2d', { willReadFrequently: true });
    x.fillStyle = '#808080'; x.fillRect(0, 0, W, H);
    x.imageSmoothingEnabled = true;
    x.imageSmoothingQuality = 'high';
    for (const [gw, a] of [[5, 0.75], [13, 0.4]]) {
      const gh = Math.max(2, Math.round((gw * H) / W)), n = mk(gw, gh), nx = n.getContext('2d');
      const id = nx.createImageData(gw, gh);
      for (let i = 0; i < id.data.length; i += 4) { const v = R() * 255; id.data[i] = id.data[i + 1] = id.data[i + 2] = v; id.data[i + 3] = 255; }
      nx.putImageData(id, 0, 0);
      x.globalAlpha = a;
      x.drawImage(n, -W / gw / 2, -H / gh / 2, W + W / gw, H + H / gh);
    }
    return x.getImageData(0, 0, W, H).data;
  }

  function boxBlur(px, w, h, r, passes) {
    const tmp = new Uint8ClampedArray(px.length);
    const div = 2 * r + 1;
    for (let p = 0; p < passes; p++) {
      for (let y = 0; y < h; y++) {
        const row = y * w;
        let sr = 0, sg = 0, sb = 0;
        for (let k = -r; k <= r; k++) {
          const o = (row + clamp(k, 0, w - 1)) * 4;
          sr += px[o]; sg += px[o + 1]; sb += px[o + 2];
        }
        for (let x = 0; x < w; x++) {
          const o = (row + x) * 4;
          tmp[o] = sr / div; tmp[o + 1] = sg / div; tmp[o + 2] = sb / div; tmp[o + 3] = 255;
          const a = (row + Math.min(w - 1, x + r + 1)) * 4;
          const s = (row + Math.max(0, x - r)) * 4;
          sr += px[a] - px[s]; sg += px[a + 1] - px[s + 1]; sb += px[a + 2] - px[s + 2];
        }
      }
      for (let x = 0; x < w; x++) {
        let sr = 0, sg = 0, sb = 0;
        for (let k = -r; k <= r; k++) {
          const o = (clamp(k, 0, h - 1) * w + x) * 4;
          sr += tmp[o]; sg += tmp[o + 1]; sb += tmp[o + 2];
        }
        for (let y = 0; y < h; y++) {
          const o = (y * w + x) * 4;
          px[o] = sr / div; px[o + 1] = sg / div; px[o + 2] = sb / div; px[o + 3] = 255;
          const a = (Math.min(h - 1, y + r + 1) * w + x) * 4;
          const s = (Math.max(0, y - r) * w + x) * 4;
          sr += tmp[a] - tmp[s]; sg += tmp[a + 1] - tmp[s + 1]; sb += tmp[a + 2] - tmp[s + 2];
        }
      }
    }
  }

  function drawCover(ctx, src, W, H) {
    const iw = src.naturalWidth || src.width, ih = src.naturalHeight || src.height;
    const s = Math.max(W / iw, H / ih);
    const dw = iw * s, dh = ih * s;
    ctx.imageSmoothingEnabled = true;
    ctx.imageSmoothingQuality = 'high';
    ctx.drawImage(src, (W - dw) / 2, (H - dh) / 2, dw, dh);
  }

  function downscale(src, tw, th) {
    let cur = src, cw = src.width, ch = src.height;
    while (cw / 2 > tw && ch / 2 > th) {
      cw = Math.max(tw, Math.round(cw / 2));
      ch = Math.max(th, Math.round(ch / 2));
      const n = mk(cw, ch), x = n.getContext('2d');
      x.imageSmoothingQuality = 'high';
      x.drawImage(cur, 0, 0, cw, ch);
      cur = n;
    }
    const out = mk(tw, th), xo = out.getContext('2d');
    xo.imageSmoothingQuality = 'high';
    xo.drawImage(cur, 0, 0, tw, th);
    return out;
  }

  /* ---------------- water drop rendering (lens) ---------------- */
  // d: { x, y, r, sx?, sy?, rot?, pts?, tail? }
  function dropPath(ctx, d, scale, oy) {
    const x = d.x, y = d.y + (oy || 0);
    const rx = d.r * (d.sx || 1) * scale, ry = d.r * (d.sy || 1) * scale;
    ctx.beginPath();
    if (d.tail > 0.5) {
      // teardrop: heavy round bottom, tapering where it came from
      const top = y - ry - d.tail * scale;
      ctx.moveTo(x, top);
      ctx.bezierCurveTo(x + rx * 0.25, top + (y - top) * 0.35, x + rx, y - ry * 0.55, x + rx, y);
      ctx.arc(x, y, rx, 0, Math.PI);
      ctx.bezierCurveTo(x - rx, y - ry * 0.55, x - rx * 0.25, top + (y - top) * 0.35, x, top);
    } else if (d.pts) {
      // irregular blob (merged condensation)
      const n = d.pts.length;
      const P = (i) => {
        const a = (i / n) * TAU + (d.rot || 0), k = d.pts[i % n];
        return [x + Math.cos(a) * rx * k, y + Math.sin(a) * ry * k];
      };
      const m0 = P(0), m1 = P(1);
      ctx.moveTo((m0[0] + m1[0]) / 2, (m0[1] + m1[1]) / 2);
      for (let i = 1; i <= n; i++) {
        const p = P(i), q = P(i + 1);
        ctx.quadraticCurveTo(p[0], p[1], (p[0] + q[0]) / 2, (p[1] + q[1]) / 2);
      }
      ctx.closePath();
    } else {
      ctx.ellipse(x, y, rx, ry, d.rot || 0, 0, TAU);
    }
  }

  function drawDrop(ctx, d, alpha = 1, soft = false) {
    const { x, y, r } = d;
    const dpr = S.dpr;
    if (r < 1.5 * dpr) {
      // too small to see a picture inside: just a glint and a shade
      ctx.fillStyle = `rgba(6,12,20,${(0.2 * alpha).toFixed(3)})`;
      ctx.beginPath(); ctx.arc(x, y + r * 0.3, r, 0, TAU); ctx.fill();
      ctx.fillStyle = `rgba(255,255,255,${(0.55 * alpha).toFixed(3)})`;
      ctx.beginPath(); ctx.arc(x - r * 0.25, y - r * 0.3, r * 0.5, 0, TAU); ctx.fill();
      return;
    }
    const rx = r * (d.sx || 1), ry = r * (d.sy || 1), tail = d.tail || 0;
    const bw = rx * 2.3, bh = ry * 2.3 + tail, cy = y - tail / 2;
    ctx.save();
    ctx.globalAlpha = alpha;

    // contact shade: water darkens the glass right around it
    ctx.fillStyle = 'rgba(6,12,20,0.10)';
    dropPath(ctx, d, 1.1, r * 0.12);
    ctx.fill();

    dropPath(ctx, d, 1, 0);
    ctx.save();
    ctx.clip();

    // refraction: a wide patch of the scene behind, flipped upside down
    const W = S.W, H = S.H;
    const sw = Math.min(W, bw * 3.2), sh = Math.min(H, bh * 3.2);
    const sx = clamp(x - sw / 2, 0, W - sw), sy = clamp(cy - sh / 2, 0, H - sh);
    ctx.save();
    ctx.translate(x, cy);
    ctx.scale(-1, -1);
    ctx.drawImage(cClear, sx, sy, sw, sh, -bw / 2, -bh / 2, bw, bh);
    ctx.restore();
    // water scatters a little light, so the picture inside is never pitch dark
    ctx.fillStyle = 'rgba(214,224,236,0.16)';
    ctx.fillRect(x - bw, y - ry - tail - bw, bw * 2, bh + bw * 2);

    const big = Math.max(rx, ry);
    // dark refracting rim
    let g = ctx.createRadialGradient(x, y - ry * 0.12, 0, x, y - ry * 0.12, big * 1.08);
    g.addColorStop(0, 'rgba(255,255,255,0.06)');
    g.addColorStop(0.55, 'rgba(255,255,255,0)');
    g.addColorStop(0.78, `rgba(4,10,18,${soft ? 0.07 : 0.12})`);
    g.addColorStop(1, `rgba(4,10,18,${soft ? 0.26 : 0.42})`);
    ctx.fillStyle = g;
    ctx.fillRect(x - bw, y - ry - tail - big, bw * 2, bh + big * 2);
    // caustic: light focused through the drop pools at the bottom
    g = ctx.createRadialGradient(x, y + ry * 0.62, 0, x, y + ry * 0.62, rx * 0.75);
    g.addColorStop(0, 'rgba(255,250,240,0.34)');
    g.addColorStop(1, 'rgba(255,250,240,0)');
    ctx.fillStyle = g;
    ctx.fillRect(x - rx, y, rx * 2, ry * 1.2);
    ctx.restore(); // un-clip

    // specular glint (light from above, a little left)
    const hx = x - rx * 0.32, hy = y - ry * 0.42, hr = Math.max(0.7 * dpr, big * 0.26);
    g = ctx.createRadialGradient(hx, hy, 0, hx, hy, hr);
    g.addColorStop(0, `rgba(255,255,255,${soft ? 0.6 : 0.95})`);
    g.addColorStop(0.35, `rgba(255,255,255,${soft ? 0.28 : 0.5})`);
    g.addColorStop(1, 'rgba(255,255,255,0)');
    ctx.fillStyle = g;
    ctx.beginPath(); ctx.ellipse(hx, hy, hr, hr * 0.72, -0.5, 0, TAU); ctx.fill();
    // faint secondary glint, bottom right
    ctx.fillStyle = 'rgba(255,255,255,0.22)';
    ctx.beginPath(); ctx.arc(x + rx * 0.4, y + ry * 0.45, Math.max(0.5 * dpr, big * 0.1), 0, TAU); ctx.fill();
    ctx.restore();
  }

  /* ---------------- sizing ---------------- */
  function layout() {
    const r = glass.getBoundingClientRect();
    let dpr = Math.min(window.devicePixelRatio || 1, 2);
    const maxPx = 3.2e6;
    if (r.width * r.height * dpr * dpr > maxPx) dpr = Math.sqrt(maxPx / (r.width * r.height));
    const W = Math.max(2, Math.round(r.width * dpr));
    const H = Math.max(2, Math.round(r.height * dpr));
    const changed = W !== S.W || H !== S.H;
    S.W = W; S.H = H; S.dpr = dpr;
    return changed;
  }

  // keep: rescale the whole history to the new size instead of losing it
  function sizeCanvases(keep) {
    const oldW = cClear.width, oldH = cClear.height;
    const { W, H } = S;
    for (const c of [cClear, cFrost, cRim, cBeads, cFx, frostSrc, mask, live, liveTmp]) { c.width = W; c.height = H; }
    S.drops.length = 0; S.pending.length = 0; S.hazes.length = 0; S.fxDirty = true;
    if (keep && oldW > 2) {
      const kx = W / oldW, ky = H / oldH, kr = (kx + ky) / 2;
      const sb = (b) => b && box(b.x0 * kx, b.y0 * ky, b.x1 * kx, b.y1 * ky);
      for (const it of S.items) {
        it.bbox = sb(it.bbox);
        if (it.cv) { it.bx *= kx; it.by *= ky; it.dw *= kx; it.dh *= ky; }
        if (it.pts) for (const p of it.pts) { p.x *= kx; p.y *= ky; if (p.r) p.r *= kr; if (p.w) p.w *= kr; }
        if (it.low) for (const p of it.low) { p.x *= kx; p.y *= ky; p.w *= kr; }
      }
      for (const b of S.beads) { b.x *= kx; b.y *= ky; b.r *= kr; }
    } else {
      S.items.length = 0; S.byId.clear(); S.history.length = 0; S.beads.length = 0;
    }
    S.beadsDirty = box(0, 0, W, H);
    S.maskDirty = box(0, 0, W, H);
    updateUndo();
  }

  /* ---------------- building the glass ---------------- */
  function buildGlass() {
    if (!S.img) return;
    const { W, H } = S;

    // 1. sharp view, cover-fit
    const sharp = mk(W, H);
    const xs = sharp.getContext('2d', { willReadFrequently: true });
    drawCover(xs, S.img, W, H);
    const sd = xs.getImageData(0, 0, W, H).data;

    // 2. heavy blur on a small copy, then scale back up (smooth & cheap)
    const sw = Math.max(24, Math.round(W / 8)), sh = Math.max(24, Math.round(H / 8));
    const small = downscale(sharp, sw, sh);
    const xsm = small.getContext('2d', { willReadFrequently: true });
    const smd = xsm.getImageData(0, 0, sw, sh);
    boxBlur(smd.data, sw, sh, Math.max(2, Math.round(Math.min(sw, sh) * 0.03)), 3);
    xsm.putImageData(smd, 0, 0);
    const big = mk(W, H);
    const xb = big.getContext('2d', { willReadFrequently: true });
    xb.imageSmoothingQuality = 'high';
    xb.drawImage(small, 0, 0, W, H);
    const bd = xb.getImageData(0, 0, W, H).data;

    // 3. per-pixel: frost + clear with the minimum contrast guarantee
    const clearImg = xClear.createImageData(W, H);
    const frostImg = xFrostSrc.createImageData(W, H);
    const cd = clearImg.data, fd = frostImg.data;
    const fr = FOG[0] / 255, fg = FOG[1] / 255, fb = FOG[2] / 255;
    const LF = lum(fr, fg, fb);
    const dens = S.density;
    let lumSum = 0;
    seed = (R() * 4294967296) >>> 0;
    const fogNoise = densityNoise(W, H);
    const edgeSpan = Math.min(W, H) * 0.2;

    for (let y = 0; y < H; y++) {
      const yN = y / H;
      // condensation gathers toward the bottom of the pane
      const rowA = 0.22 + 0.15 * yN * yN;
      const dy = Math.min(y, H - 1 - y);
      let i = y * W * 4;
      for (let x = 0; x < W; x++, i += 4) {
        // …and toward the frame, and it is never perfectly even
        const e = Math.min(dy, x, W - 1 - x) / edgeSpan;
        const edge = e >= 1 ? 0 : (1 - e) * (1 - e);
        const baseA = Math.min(0.9, dens * (rowA + 0.13 * edge + 0.12 * (fogNoise[i] / 255 - 0.5)));
        const br = bd[i] / 255, bg = bd[i + 1] / 255, bb = bd[i + 2] / 255;
        const Lb = lum(br, bg, bb);
        lumSum += Lb;

        // frost: lighter than the scene by at least MIN_GAP where possible
        let a = baseA;
        if (LF > Lb + 0.01) {
          const need = (Math.min(Lb + MIN_GAP, 0.94) - Lb) / (LF - Lb);
          if (need > a) a = need;
        }
        if (a > 0.92) a = 0.92;
        const Lf = Lb + (LF - Lb) * a;
        const n = (rnd() - 0.5) * 0.04;
        fd[i] = (br + (fr - br) * a + n) * 255;
        fd[i + 1] = (bg + (fg - bg) * a + n) * 255;
        fd[i + 2] = (bb + (fb - bb) * a + n) * 255;
        fd[i + 3] = 255;

        // clear: dim the view where it would be as bright as the frost.
        // k uses the *local* (blurred) brightness so fine detail survives.
        let k = Lb > 0.02 ? (Lf - MIN_GAP) / Lb : 1;
        if (k > 1) k = 1; else if (k < 0.5) k = 0.5;
        const r = sd[i] / 255, g = sd[i + 1] / 255, b = sd[i + 2] / 255;
        const Ls = lum(r, g, b);
        const sat = 1.12, gk = k * 0.985;
        cd[i] = (Ls + (r - Ls) * sat) * gk * 255;
        cd[i + 1] = (Ls + (g - Ls) * sat) * gk * 255;
        cd[i + 2] = (Ls + (b - Ls) * sat) * gk * 255;
        cd[i + 3] = 255;
      }
    }
    xClear.putImageData(clearImg, 0, 0);
    xFrostSrc.putImageData(frostImg, 0, 0);
    addCondensation();

    S.globalLum = lumSum / (W * H);
    // brighter photo → darker wet rim, so letters always keep an outline
    S.rimAlpha = 0.26 + 0.46 * clamp((S.globalLum - 0.25) / 0.65, 0, 1);

    markDirty(0, 0, W, H);
  }

  /* Condensation on the frost: a fine mist of specks, a field of small
   * lens drops of every size (log-normal, never overlapping), and a few
   * big merged blobs that gather toward the bottom of the pane. */
  function addCondensation() {
    const { W, H, dpr } = S;
    const x = xFrostSrc;
    const area = (W * H) / (dpr * dpr);

    // fine mist
    const mist = Math.round(area / 110);
    for (let k = 0; k < mist; k++) {
      const px = R() * W, py = R() * H, r = (0.3 + R() * R() * 0.7) * dpr;
      x.fillStyle = `rgba(10,18,28,${(0.03 + R() * 0.05).toFixed(3)})`;
      x.beginPath(); x.arc(px, py + r * 0.4, r, 0, TAU); x.fill();
      x.fillStyle = `rgba(255,255,255,${(0.06 + R() * 0.1).toFixed(3)})`;
      x.beginPath(); x.arc(px - r * 0.2, py - r * 0.2, r * 0.75, 0, TAU); x.fill();
    }

    // spatial hash so drops never overlap (touching drops would merge)
    const cell = 16 * dpr, gw = Math.ceil(W / cell) + 1;
    const grid = new Map();
    const placed = [];
    const fits = (px, py, r) => {
      const cx = Math.floor(px / cell), cy = Math.floor(py / cell), span = Math.ceil((r + 13 * dpr) / cell);
      for (let j = cy - span; j <= cy + span; j++) for (let i = cx - span; i <= cx + span; i++) {
        const list = grid.get(j * gw + i);
        if (!list) continue;
        for (const o of list) { const dx = o.x - px, dy = o.y - py, m = o.r + r + 1.2 * dpr; if (dx * dx + dy * dy < m * m) return false; }
      }
      return true;
    };
    const add = (d) => {
      const key = Math.floor(d.y / cell) * gw + Math.floor(d.x / cell);
      if (!grid.has(key)) grid.set(key, []);
      grid.get(key).push(d);
      placed.push(d);
    };

    S.bigDew = [];
    // big merged blobs — more of them low on the pane
    const nBig = Math.round(area / 110000);
    for (let k = 0, tries = 0; k < nBig && tries < nBig * 30; tries++) {
      const py = R() * H;
      if (R() > 0.15 + 0.85 * Math.pow(py / H, 1.4)) continue;
      const px = R() * W, r = clamp(logn(3.6, 0.25), 2.6, 6) * dpr;
      if (!fits(px, py, r)) continue;
      const n = 7 + ((R() * 4) | 0), pts = [];
      for (let i = 0; i < n; i++) pts.push(0.86 + R() * 0.22);
      const d = { x: px, y: py, r, sx: 0.92 + R() * 0.16, sy: 0.95 + R() * 0.16, rot: R() * TAU, pts };
      add(d); S.bigDew.push(d); k++;
    }
    // small & medium drops, every size in between
    const nMed = Math.round(area / 2400);
    for (let k = 0, tries = 0; k < nMed && tries < nMed * 6; tries++) {
      const px = R() * W, py = R() * H, r = clamp(logn(0.95, 0.5), 0.5, 3) * dpr;
      if (!fits(px, py, r)) continue;
      add({ x: px, y: py, r, sx: 0.9 + R() * 0.18, sy: 0.92 + R() * 0.18, rot: R() * TAU });
      k++;
    }
    // drops sitting in the fog are a little out of focus and muted
    const layer = mk(W, H), xl = layer.getContext('2d');
    for (const d of placed) drawDrop(xl, d, 1, true);
    x.save();
    x.globalAlpha = 0.62;
    if ('filter' in x) x.filter = `blur(${(0.45 * dpr).toFixed(2)}px)`;
    x.drawImage(layer, 0, 0);
    x.restore();
  }


  /* ---------------- rendering ---------------- */
  function markDirty(x0, y0, x1, y1) { S.dirty = grow(S.dirty, x0, y0, x1, y1); }
  function maskDirty(x0, y0, x1, y1) { S.maskDirty = grow(S.maskDirty, x0, y0, x1, y1); }
  function beadsDirty(x0, y0, x1, y1) { S.beadsDirty = grow(S.beadsDirty, x0, y0, x1, y1); }
  const intRect = (b, pad) => {
    const x = Math.max(0, Math.floor(b.x0 - pad)), y = Math.max(0, Math.floor(b.y0 - pad));
    return [x, y, Math.min(S.W, Math.ceil(b.x1 + pad)) - x, Math.min(S.H, Math.ceil(b.y1 + pad)) - y];
  };

  // the breath profile, shared by the fog gradient and the bead fading
  const fogG = (t) => (t >= 1 ? 0 : Math.pow(1 - t * t, 1.4));
  function fogFill(ctx, p) {
    const g = ctx.createRadialGradient(p.x, p.y, 0, p.x, p.y, p.r);
    for (const t of [0, 0.2, 0.4, 0.6, 0.8, 1]) g.addColorStop(t, `rgba(255,255,255,${(p.s * fogG(t)).toFixed(3)})`);
    ctx.fillStyle = g;
    ctx.fillRect(p.x - p.r, p.y - p.r, p.r * 2, p.r * 2);
  }

  const ageAlpha = (born) => clamp(1 - (S.clock - born - HOLD) / FADE, 0, 1);
  const alphaOf = (it) => (it.kind === 'fog' || it.kind === 'fogAll' ? 1 : ageAlpha(it.born));

  function drawDripPath(ctx, it, ox, oy) {
    const p = it.pts;
    ctx.lineCap = 'round';
    ctx.strokeStyle = '#fff';
    for (let i = 1; i < p.length; i++) {
      ctx.lineWidth = p[i].w;
      ctx.beginPath(); ctx.moveTo(p[i - 1].x - ox, p[i - 1].y - oy); ctx.lineTo(p[i].x - ox, p[i].y - oy); ctx.stroke();
    }
  }

  // rebuild the wipe mask inside a region from the history
  function composite(rg) {
    const [x, y, w, h] = intRect(rg, 2);
    if (w <= 0 || h <= 0) return;
    xMask.save();
    xMask.beginPath(); xMask.rect(x, y, w, h); xMask.clip();
    xMask.clearRect(x, y, w, h);
    for (const it of S.items) {
      if (!hits(it.bbox, x, y, w, h)) continue;
      const a = alphaOf(it);
      if (a <= 0.002) continue;
      if (it.kind === 'fog') {
        xMask.globalCompositeOperation = 'destination-out';
        xMask.globalAlpha = 1;
        for (const p of it.pts) if (p.s > 0.004 && hits(box(p.x - p.r, p.y - p.r, p.x + p.r, p.y + p.r), x, y, w, h)) fogFill(xMask, p);
      } else if (it.kind === 'fogAll') {
        xMask.globalCompositeOperation = 'destination-out';
        xMask.globalAlpha = it.s;
        xMask.fillStyle = '#fff';
        xMask.fillRect(x, y, w, h);
      } else {
        xMask.globalCompositeOperation = 'source-over';
        xMask.globalAlpha = a;
        if (it.cv) xMask.drawImage(it.cv, it.bx, it.by, it.dw, it.dh);
        else drawDripPath(xMask, it, 0, 0);
      }
    }
    if (S.liveBox && hits(S.liveBox, x, y, w, h)) {
      xLiveTmp.save();
      xLiveTmp.beginPath(); xLiveTmp.rect(x, y, w, h); xLiveTmp.clip();
      xLiveTmp.clearRect(x, y, w, h);
      xLiveTmp.drawImage(live, x, y, w, h, x, y, w, h);
      drawLanes(xLiveTmp, S.strokePts, S.lanes);
      xLiveTmp.restore();
      xMask.globalCompositeOperation = 'source-over';
      xMask.globalAlpha = 1;
      xMask.drawImage(liveTmp, x, y, w, h, x, y, w, h);
    }
    xMask.restore();
    markDirty(x, y, x + w, y + h);
  }

  function beadAlpha(b) {
    let a;
    if (b.owner != null) { const o = S.byId.get(b.owner); a = o ? alphaOf(o) : (b.owner === S.liveId ? 1 : 0); }
    else a = ageAlpha(b.born);
    if (a <= 0) return 0;
    for (const it of S.items) {
      if (it.seq <= b.seq) continue;
      if (it.kind === 'fogAll') a *= 1 - it.s;
      else if (it.kind === 'fog') {
        for (const p of it.pts) {
          const dx = b.x - p.x, dy = b.y - p.y;
          if (dx * dx + dy * dy < p.r * p.r) a *= 1 - p.s * fogG(Math.sqrt(dx * dx + dy * dy) / p.r);
        }
      }
      if (a < 0.01) return 0;
    }
    return a;
  }

  function drawBeads(rg) {
    const [x, y, w, h] = intRect(rg, 6 * S.dpr);
    if (w <= 0 || h <= 0) return;
    xBeads.save();
    xBeads.beginPath(); xBeads.rect(x, y, w, h); xBeads.clip();
    xBeads.clearRect(x, y, w, h);
    for (const b of S.beads) {
      const m = b.r * 2;
      if (b.x + m < x || b.x - m > x + w || b.y + m < y || b.y - m > y + h) continue;
      const a = beadAlpha(b);
      if (a > 0.01) drawDrop(xBeads, b, a);
    }
    xBeads.restore();
  }

  function render() {
    if (S.maskDirty) { const m = S.maskDirty; S.maskDirty = null; composite(m); }
    if (S.beadsDirty) { const b = S.beadsDirty; S.beadsDirty = null; drawBeads(b); }
    const d = S.dirty;
    if (!d) return;
    S.dirty = null;
    const { W, H, dpr } = S;
    const pad = Math.ceil(14 * dpr);
    const [x, y, w, h] = intRect(d, pad);
    if (w <= 0 || h <= 0) return;

    // frost = frost source minus the wipe mask
    xFrost.globalCompositeOperation = 'source-over';
    xFrost.clearRect(x, y, w, h);
    xFrost.drawImage(frostSrc, x, y, w, h, x, y, w, h);
    xFrost.globalCompositeOperation = 'destination-out';
    xFrost.drawImage(mask, x, y, w, h, x, y, w, h);
    xFrost.globalCompositeOperation = 'source-over';

    // wet rim: a soft dark halo hugging the outside of every wiped line,
    // and a thin bright meniscus where the water edge catches the light.
    // Trick: draw the mask far off-canvas and let only its shadow land here.
    const ex = Math.max(0, x - pad), ey = Math.max(0, y - pad);
    const ew = Math.min(W, x + w + pad) - ex, eh = Math.min(H, y + h + pad) - ey;
    const OFF = W + ew + 64;
    xRim.save();
    xRim.beginPath(); xRim.rect(x, y, w, h); xRim.clip();
    xRim.clearRect(x, y, w, h);
    xRim.shadowOffsetX = OFF;
    xRim.shadowColor = `rgba(10,16,24,${S.rimAlpha.toFixed(3)})`;
    xRim.shadowBlur = 6 * dpr;
    xRim.shadowOffsetY = 1.6 * dpr;
    xRim.drawImage(mask, ex, ey, ew, eh, ex - OFF, ey, ew, eh);
    xRim.shadowColor = `rgba(10,16,24,${(S.rimAlpha * 0.7).toFixed(3)})`;
    xRim.shadowBlur = 1.4 * dpr;
    xRim.shadowOffsetY = 0.6 * dpr;
    xRim.drawImage(mask, ex, ey, ew, eh, ex - OFF, ey, ew, eh);
    xRim.shadowColor = 'rgba(255,255,255,0.26)';
    xRim.shadowBlur = 1 * dpr;
    xRim.shadowOffsetY = -1.2 * dpr;
    xRim.drawImage(mask, ex, ey, ew, eh, ex - OFF, ey, ew, eh);
    xRim.shadowColor = 'transparent';
    xRim.globalCompositeOperation = 'destination-out';
    xRim.drawImage(mask, x, y, w, h, x, y, w, h);
    xRim.restore();
  }

  /* ---------------- history ---------------- */
  function addItem(it) {
    S.items.push(it);
    S.items.sort((a, b) => a.seq - b.seq);
    S.byId.set(it.id, it);
  }
  function maskBox() {
    let b = null;
    for (const it of S.items) if (it.bbox && it.kind !== 'fog' && it.kind !== 'fogAll') b = grow(b, it.bbox.x0, it.bbox.y0, it.bbox.x1, it.bbox.y1);
    return b;
  }
  function updateUndo() { $('btnUndo').disabled = S.history.length === 0; }

  function removeOwned(id) {
    S.items = S.items.filter((it) => {
      if (it.id === id || (it.kind === 'drip' && it.owner === id)) { S.byId.delete(it.id); return false; }
      return true;
    });
    S.drops = S.drops.filter((d) => d.owner !== id);
    S.pending = S.pending.filter((p) => p.owner !== id);
    S.beads = S.beads.filter((b) => b.owner !== id);
    S.fxDirty = true;
  }

  function undo() {
    if (S.drawing || S.breathing || S.busy) return;
    const id = S.history.pop();
    if (id == null) return;
    const it = S.byId.get(id);
    const before = maskBox();
    removeOwned(id);
    const all = box(0, 0, S.W, S.H);
    const b = it && it.kind === 'fogAll' ? all : before || all;
    S.maskDirty = grow(S.maskDirty, b.x0, b.y0, b.x1, b.y1);
    S.beadsDirty = all;
    updateUndo();
  }

  // drop what has completely faded, and breaths with nothing left under them
  function collect() {
    let changed = false;
    const dead = new Set();
    for (const it of S.items) if (it.kind !== 'fog' && it.kind !== 'fogAll' && alphaOf(it) <= 0) dead.add(it.id);
    let firstInk = Infinity;
    for (const it of S.items) if (!dead.has(it.id) && it.kind !== 'fog' && it.kind !== 'fogAll') firstInk = Math.min(firstInk, it.seq);
    if (S.liveId != null) firstInk = Math.min(firstInk, S.liveId);
    for (const it of S.items) if ((it.kind === 'fog' || it.kind === 'fogAll') && it.seq < firstInk && !it.anim && it !== (S.breathing && S.breathing.item)) dead.add(it.id);
    if (!dead.size) return;
    S.items = S.items.filter((it) => { if (dead.has(it.id)) { S.byId.delete(it.id); changed = true; return false; } return true; });
    S.history = S.history.filter((id) => !dead.has(id));
    S.beads = S.beads.filter((b) => (b.owner == null ? ageAlpha(b.born) > 0 : S.byId.has(b.owner) || b.owner === S.liveId));
    if (changed) updateUndo();
  }

  /* ---------------- writing ---------------- */
  const brushW = () => S.brush * S.dpr * (0.8 + 0.4 * clamp(Math.min(S.W, S.H) / (700 * S.dpr), 0, 1));

  function pt(e) {
    const r = glass.getBoundingClientRect();
    return { x: (e.clientX - r.left) * (S.W / r.width), y: (e.clientY - r.top) * (S.H / r.height), t: e.timeStamp };
  }

  /* Line width follows how you touch the glass:
   *  - stylus / force-touch screens: real pressure
   *  - touch screens that report the finger's contact size: a flatter,
   *    harder press is a wider finger
   *  - everything (mouse too): a quick swipe thins out, a slow press widens */
  function targetWidth(e, p) {
    const base = brushW();
    if (!S.pressure) return base;
    let f = 1;
    const pr = e.pressure;
    if (e.pointerType === 'pen' || (e.pointerType === 'touch' && pr > 0.01 && pr < 0.99 && Math.abs(pr - 0.5) > 0.002)) {
      f = 0.4 + 1.2 * pr;
    } else if (e.pointerType === 'touch' && e.width > 3) {
      f = clamp(((e.width + e.height) / 2) / 26, 0.65, 1.6);
    }
    if (S.last && p.t > S.last.t) {
      const v = Math.hypot(p.x - S.last.x, p.y - S.last.y) / S.dpr / (p.t - S.last.t); // css px / ms
      S.vel = S.vel * 0.8 + Math.min(v, 6) * 0.2;
    }
    f *= clamp(1.2 - S.vel * 0.24, 0.6, 1.2);
    return base * f;
  }

  function addBead(b) {
    b.seq = ++S.seq;
    b.born = S.clock;
    S.beads.push(b);
    if (S.beads.length > MAX_BEADS) S.beads.splice(0, S.beads.length - MAX_BEADS);
    beadsDirty(b.x - b.r * 3, b.y - b.r * 3, b.x + b.r * 3, b.y + b.r * 3);
  }

  /* A finger never wipes perfectly: a thin film stays behind, and the skin
   * ridges drag faint lanes of fog along the stroke. */
  function makeLanes() {
    const n = 4 + ((R() * 5) | 0), lanes = [];
    for (let i = 0; i < n; i++) lanes.push({ o: (R() - 0.5) * 0.8, a: 0.05 + R() * 0.1, w: 0.03 + R() * 0.07, ph: R() * TAU, f: 0.08 + R() * 0.12 });
    return lanes;
  }

  // finger-ridge lanes, drawn as one continuous path along the whole stroke
  function drawLanes(ctx, pts, lanes) {
    if (pts.length < 2) return;
    ctx.save();
    ctx.globalCompositeOperation = 'destination-out';
    ctx.strokeStyle = '#fff';
    ctx.lineCap = 'butt';
    ctx.lineJoin = 'round';
    if ('filter' in ctx) ctx.filter = `blur(${(0.9 * S.dpr).toFixed(2)}px)`;
    let wSum = 0;
    for (const p of pts) wSum += p.w;
    const wAvg = wSum / pts.length;
    for (const l of lanes) {
      ctx.globalAlpha = l.a;
      ctx.lineWidth = Math.max(0.6 * S.dpr, l.w * wAvg);
      ctx.beginPath();
      for (let i = 0; i < pts.length; i++) {
        const a = pts[Math.max(0, i - 1)], b = pts[Math.min(pts.length - 1, i + 1)];
        const dx = b.x - a.x, dy = b.y - a.y, len = Math.hypot(dx, dy) || 1;
        const o = (pts[i].w / 2) * (l.o + 0.07 * Math.sin(i * l.f + l.ph));
        const x = pts[i].x - (dy / len) * o, y = pts[i].y + (dx / len) * o;
        if (i) ctx.lineTo(x, y); else ctx.moveTo(x, y);
      }
      ctx.stroke();
    }
    ctx.restore();
  }

  function inkSegment(a, b, wa, wb) {
    const ra = wa / 2, rb = wb / 2;
    const x = xLive;
    x.save();
    x.fillStyle = 'rgba(255,255,255,0.95)';
    x.shadowColor = '#fff';
    x.shadowBlur = Math.max(ra, rb) * 0.32;
    const dx = b.x - a.x, dy = b.y - a.y, len = Math.hypot(dx, dy);
    const nx = len > 0.5 ? -dy / len : 0, ny = len > 0.5 ? dx / len : 1;
    if (len > 0.5) {
      // a quad between two circles of different size = tapered segment
      x.beginPath();
      x.moveTo(a.x + nx * ra, a.y + ny * ra);
      x.lineTo(b.x + nx * rb, b.y + ny * rb);
      x.lineTo(b.x - nx * rb, b.y - ny * rb);
      x.lineTo(a.x - nx * ra, a.y - ny * ra);
      x.closePath();
      x.fill();
    }
    x.beginPath(); x.arc(b.x, b.y, rb, 0, TAU); x.fill();
    x.restore();

    const m = Math.max(wa, wb);
    const x0 = Math.min(a.x, b.x) - m, y0 = Math.min(a.y, b.y) - m;
    const x1 = Math.max(a.x, b.x) + m, y1 = Math.max(a.y, b.y) + m;
    S.liveBox = grow(S.liveBox, x0, y0, x1, y1);
    maskDirty(x0, y0, x1, y1);
    S.strokePts.push({ x: b.x, y: b.y, w: wb });

    // the finger pushes water to the edges of the line and leaves beads
    S.beadAcc += len;
    const dpr = S.dpr;
    while (S.beadAcc > 0) {
      S.beadAcc -= (11 + R() * 26) * dpr;
      const t = R(), side = R() < 0.5 ? -1 : 1;
      const px = a.x + dx * t, py = a.y + dy * t;
      const edge = R() < 0.82;
      const off = edge ? (ra + (rb - ra) * t) * (0.62 + R() * 0.42) : (ra + (rb - ra) * t) * R() * 0.5;
      const br = clamp(logn(edge ? 0.85 : 0.6, 0.45), 0.4, 2.4) * dpr;
      addBead({ x: px + nx * off * side, y: py + ny * off * side, r: br, sx: 0.88 + R() * 0.2, sy: 0.92 + R() * 0.2, rot: R() * TAU, owner: S.liveId });
    }
  }

  function finishStroke() {
    const b = S.liveBox;
    const id = S.liveId;
    S.drawing = false;
    S.last = null;
    if (!b) { S.liveId = null; return; }
    const [x, y, w, h] = intRect(b, 2);
    drawLanes(xLive, S.strokePts, S.lanes);
    const cv = mk(w, h);
    cv.getContext('2d').drawImage(live, x, y, w, h, 0, 0, w, h);
    xLive.clearRect(x, y, w, h);
    const low = lowPoints(S.strokePts);
    addItem({ id, seq: id, kind: 'stroke', born: S.clock, cv, bx: x, by: y, dw: w, dh: h, bbox: box(x, y, x + w, y + h), low });
    S.history.push(id);
    S.liveBox = null;
    S.liveId = null;
    updateUndo();
    scheduleDrips(low, id);
    S.strokePts = [];
  }

  /* ---------------- breath ----------------
   * Hold on the glass and the fog thickens there — over your old writing.
   * A brighter haze blooms where you breathe and slowly settles. */
  const breathR = () => Math.max(46 * S.dpr, brushW() * 2.4);

  function breathTick(dt) {
    const B = S.breathing;
    if (!B || !S.breathPos) return;
    const p = S.breathPos, base = breathR();
    let last = B.item.pts[B.item.pts.length - 1];
    if (!last || Math.hypot(last.x - p.x, last.y - p.y) > base * 0.3) {
      last = { x: p.x, y: p.y, r: base * 0.75, s: 0 };
      B.item.pts.push(last);
    }
    last.s = Math.min(1, last.s + dt * 0.85);
    last.r = Math.min(base * 1.35, last.r + dt * base * 0.45);
    B.item.bbox = grow(B.item.bbox, last.x - last.r, last.y - last.r, last.x + last.r, last.y + last.r);
    maskDirty(last.x - last.r, last.y - last.r, last.x + last.r, last.y + last.r);
    beadsDirty(last.x - last.r, last.y - last.r, last.x + last.r, last.y + last.r);
    let hz = S.hazes.find((h) => h.hold && Math.hypot(h.x - p.x, h.y - p.y) < base * 0.3);
    if (!hz) { hz = { x: p.x, y: p.y, r: base, a: 0, hold: true }; S.hazes.push(hz); }
    hz.a = Math.min(0.5, hz.a + dt * 0.7);
    hz.r = last.r * 1.25;
    S.fxDirty = true;
  }

  function startBreath(p) {
    const id = ++S.seq;
    const item = { id, seq: id, kind: 'fog', pts: [], bbox: null };
    addItem(item);
    S.breathing = { item };
    S.breathPos = p;
  }
  function endBreath() {
    const B = S.breathing;
    S.breathing = null;
    S.breathPos = null;
    for (const h of S.hazes) h.hold = false;
    if (!B) return;
    if (!B.item.pts.length || !S.byId.has(B.item.id)) { removeOwned(B.item.id); return; }
    S.history.push(B.item.id);
    updateUndo();
  }

  function fogAll() {
    if (S.busy) return;
    const id = ++S.seq;
    addItem({ id, seq: id, kind: 'fogAll', s: 0, anim: true, bbox: box(0, 0, S.W, S.H) });
    S.history.push(id);
    S.drops.length = 0; S.pending.length = 0;
    S.hazes.push({ full: true, a: 0.0, rise: true });
    updateUndo();
    toast('후— 창문이 다시 뿌옇게 흐려져요');
  }

  /* ---------------- pointer input ---------------- */
  function onDown(e) {
    if (e.button > 0 || !S.img || S.pointerId != null || S.busy) return;
    e.preventDefault();
    closeSheets();
    S.pointerId = e.pointerId;
    try { glass.setPointerCapture(e.pointerId); } catch { /* noop */ }
    const p = pt(e);
    if (S.mode === 'breath') { startBreath(p); return; }
    S.drawing = true;
    S.liveId = ++S.seq;
    S.lanes = makeLanes();
    S.vel = 0;
    S.strokePts = [];
    S.beadAcc = -R() * 10 * S.dpr;
    S.last = null;
    S.curW = targetWidth(e, p) * (S.pressure ? 1.08 : 1); // touching down spreads a touch wider
    S.last = p;
    inkSegment(p, p, S.curW, S.curW);
    if (!S.wrote) { S.wrote = true; $('subtitle').classList.add('gone'); }
  }
  function onMove(e) {
    if (e.pointerId !== S.pointerId) return;
    e.preventDefault();
    if (S.breathing) { S.breathPos = pt(e); return; }
    if (!S.drawing) return;
    const evs = (e.getCoalescedEvents && e.getCoalescedEvents()) || [];
    const list = evs.length ? evs : [e];
    for (const ev of list) {
      const p = pt(ev);
      if (Math.hypot(p.x - S.last.x, p.y - S.last.y) < 0.6 * S.dpr) continue;
      const tw = targetWidth(ev, p);
      const w0 = S.curW;
      S.curW += (tw - S.curW) * 0.3;
      inkSegment(S.last, p, w0, S.curW);
      S.last = p;
    }
  }
  function onUp(e) {
    if (e && e.pointerId !== S.pointerId) return;
    S.pointerId = null;
    if (S.breathing) endBreath();
    if (S.drawing) finishStroke();
  }

  glass.addEventListener('pointerdown', onDown);
  glass.addEventListener('pointermove', onMove);
  glass.addEventListener('pointerup', onUp);
  glass.addEventListener('pointercancel', onUp);
  glass.addEventListener('lostpointercapture', onUp);
  glass.addEventListener('contextmenu', (e) => e.preventDefault());

  /* ---------------- running drops ----------------
   * Water collects at the lowest points of a fresh line. After a while a bead
   * there swells, breaks loose and runs: stick–slip motion, a wandering
   * path, a clear channel behind it that breaks into tiny beads, growing as
   * it sweeps up condensation, shrinking as it wets the glass, and finally
   * coming to rest as a round bead. */
  const rCrit = () => 2.5 * S.dpr;

  function lowPoints(pts) {
    const cands = [];
    const win = 8;
    for (let i = 0; i < pts.length; i++) {
      const p = pts[i];
      let low = true;
      for (let j = Math.max(0, i - win); j <= Math.min(pts.length - 1, i + win); j++) if (pts[j].y > p.y) { low = false; break; }
      if (low && !cands.some((c) => Math.hypot(c.x - p.x, c.y - p.y) < p.w * 2)) cands.push({ x: p.x, y: p.y, w: p.w });
    }
    return cands;
  }

  function scheduleDrips(cands, owner) {
    if (!S.drips || !cands.length) return;
    const c = cands.slice();
    for (let i = c.length - 1; i > 0; i--) { const j = (R() * (i + 1)) | 0; [c[i], c[j]] = [c[j], c[i]]; }
    const odds = [0.45, 0.18, 0.06];
    const now = performance.now();
    c.slice(0, 3).forEach((p, i) => {
      if (R() > odds[i]) return;
      S.pending.push({ ...dripSeed(p), at: now + 700 + R() * R() * 7000, owner });
    });
  }
  const dripSeed = (p) => ({
    x: p.x + (R() - 0.5) * p.w * 0.3,
    y: p.y + p.w * (0.36 + R() * 0.08),
    r: Math.max(rCrit() * 1.35, p.w * (0.19 + R() * 0.1)),
  });

  function startDrop(x, y, r, swell, owner, quick) {
    if (S.drops.length >= 10) return;
    S.drops.push({
      x, y, r, owner,
      swell: swell ? 0 : 1, swellT: quick ? 0.35 : 0.6 + R() * 1.4,
      v: 0, dir: (R() - 0.5) * 0.3,
      stuck: swell ? 0 : 0.3 + R() * 0.6,
      loss: 0.018 * (0.6 + R() * 0.8),
      gain: 0.008 * (0.5 + R() * 0.7),
      beadAt: (8 + R() * 30) * S.dpr,
      tail: 0, sx: 1, sy: 1,
      item: null,
    });
  }

  function maskAlphaAt(x, y) {
    if (x < 0 || y < 0 || x >= S.W || y >= S.H) return 0;
    return xMask.getImageData(x | 0, y | 0, 1, 1).data[3];
  }

  function bakeDrip(it) {
    if (!it || it.pts.length < 2) { if (it) removeItemOnly(it); return; }
    const [x, y, w, h] = intRect(it.bbox, 2);
    const cv = mk(w, h);
    drawDripPath(cv.getContext('2d'), it, x, y);
    Object.assign(it, { cv, bx: x, by: y, dw: w, dh: h });
  }
  function removeItemOnly(it) { S.items = S.items.filter((i) => i !== it); S.byId.delete(it.id); }

  function updateDrops(dt, now) {
    for (let i = S.pending.length - 1; i >= 0; i--) {
      const p = S.pending[i];
      if (now >= p.at) { S.pending.splice(i, 1); startDrop(p.x, p.y, p.r, true, p.owner); }
    }
    // now and then, a heavy condensation drop rolls on its own
    if (S.bigDew.length && R() < dt / 28) {
      const k = (R() * S.bigDew.length) | 0, d = S.bigDew[k];
      S.bigDew.splice(k, 1);
      if (d.y < S.H * 0.92) startDrop(d.x, d.y, d.r * 1.15, false, null);
    }

    const drops = S.drops;
    const { dpr, H } = S, rc = rCrit();

    for (let i = drops.length - 1; i >= 0; i--) {
      const d = drops[i];
      if (d.swell < 1) { d.swell = Math.min(1, d.swell + dt / d.swellT); continue; }
      if (!d.item) {
        const id = ++S.seq;
        d.item = { id, seq: id, kind: 'drip', owner: d.owner, born: S.clock, pts: [], bbox: null };
        addItem(d.item);
      }

      const drive = Math.max(0, d.r / rc - 1);
      if (d.stuck > 0) {
        d.stuck -= dt;
        d.v *= Math.max(0, 1 - dt * 14);
      } else {
        const vT = Math.min(320 * dpr, 70 * dpr * Math.pow(drive, 1.25));
        d.v += (vT - d.v) * Math.min(1, dt * 3.5);
        // stick–slip: small drops snag on the glass far more often
        if (R() < dt * (0.5 + 3 / (1 + drive * 2.5))) d.stuck = (0.05 + R() * 0.55) / (1 + drive);
      }
      // a wandering path: direction drifts at random, pulled back toward straight down
      d.dir += (R() - 0.5) * dt * 5;
      d.dir *= 1 - dt * 0.9;
      d.dir = clamp(d.dir, -0.5, 0.5);

      const dy = d.v * dt, dx = dy * d.dir, dist = Math.hypot(dx, dy);
      if (dist > 0.01) {
        const ox = d.x, oy = d.y;
        d.x += dx; d.y += dy;
        // the clear channel it leaves behind (a little narrower than the drop)
        const it = d.item, tw = d.r * (0.7 + R() * 0.3);
        if (!it.pts.length) it.pts.push({ x: ox, y: oy - d.r * 0.2, w: tw });
        it.pts.push({ x: d.x, y: d.y - d.r * 0.2, w: tw });
        const m = d.r * 2.5;
        it.bbox = grow(it.bbox, Math.min(ox, d.x) - m, oy - m, Math.max(ox, d.x) + m, d.y + m);
        maskDirty(Math.min(ox, d.x) - m, oy - m, Math.max(ox, d.x) + m, d.y + m);

        // sweeps up condensation over frost, wets the glass as it goes
        const fog = 1 - maskAlphaAt(d.x, d.y + d.r * 1.2) / 255;
        d.r += dist * (d.gain * fog - d.loss);
        d.r = Math.min(d.r, 10 * dpr);

        // the channel breaks up into tiny beads
        d.beadAt -= dist;
        if (d.beadAt <= 0) {
          d.beadAt = (6 + R() * 34) * dpr;
          const br = clamp(d.r * (0.16 + R() * 0.22), 0.5 * dpr, 2.6 * dpr);
          addBead({ x: d.x + (R() - 0.5) * d.r * 0.6, y: d.y - d.r * (1.3 + R() * 0.6), r: br, sx: 0.9 + R() * 0.2, sy: 0.95 + R() * 0.2, owner: d.owner });
          d.r = Math.cbrt(Math.max(0, d.r ** 3 - br ** 3));
        }
        // runs into resting beads and swallows them
        for (let k = S.beads.length - 1; k >= 0; k--) {
          const b = S.beads[k];
          if (b.y < d.y - d.r * 0.2) continue;
          const ddx = b.x - d.x, ddy = b.y - d.y;
          if (ddx * ddx + ddy * ddy < (d.r + b.r * 0.6) ** 2) {
            d.r = Math.min(10 * dpr, Math.cbrt(d.r ** 3 + b.r ** 3 * 0.9));
            S.beads.splice(k, 1);
            beadsDirty(b.x - b.r * 3, b.y - b.r * 3, b.x + b.r * 3, b.y + b.r * 3);
          }
        }
      }

      // shape: moving drops pull into a teardrop, resting ones round up
      const tT = d.stuck > 0 ? 0 : Math.min(d.r * 1.8, (d.v / (60 * dpr)) * d.r * 0.9);
      d.tail += (tT - d.tail) * Math.min(1, dt * 10);
      d.sx = 1 - Math.min(0.12, d.tail / (d.r * 12));

      if (d.r < rc * 0.92 || d.y > H + d.r * 3) {
        drops.splice(i, 1);
        bakeDrip(d.item);
        if (d.y < H) addBead({ x: d.x, y: d.y, r: Math.max(d.r, 1.6 * dpr), sx: 1, sy: 1.06, owner: d.owner });
      }
    }
  }

  function drawFx() {
    if (!S.drops.length && !S.hazes.length && !S.fxDirty) return;
    xFx.clearRect(0, 0, S.W, S.H);
    S.fxDirty = S.drops.length > 0 || S.hazes.length > 0;
    for (const h of S.hazes) {
      if (h.full) {
        xFx.fillStyle = `rgba(${FOG[0]},${FOG[1]},${FOG[2]},${h.a.toFixed(3)})`;
        xFx.fillRect(0, 0, S.W, S.H);
        continue;
      }
      const g = xFx.createRadialGradient(h.x, h.y, 0, h.x, h.y, h.r);
      g.addColorStop(0, `rgba(${FOG[0]},${FOG[1]},${FOG[2]},${h.a.toFixed(3)})`);
      g.addColorStop(0.55, `rgba(${FOG[0]},${FOG[1]},${FOG[2]},${(h.a * 0.55).toFixed(3)})`);
      g.addColorStop(1, `rgba(${FOG[0]},${FOG[1]},${FOG[2]},0)`);
      xFx.fillStyle = g;
      xFx.fillRect(h.x - h.r, h.y - h.r, h.r * 2, h.r * 2);
    }
    for (const d of S.drops) {
      if (d.swell < 1) {
        const e = 1 - Math.pow(1 - d.swell, 3);
        drawDrop(xFx, { x: d.x, y: d.y, r: d.r * (0.35 + 0.65 * e), sy: 1 + 0.08 * e });
      } else drawDrop(xFx, d);
    }
  }

  /* ---------------- main loop ---------------- */
  let prev = performance.now();
  function frame(now) {
    const dt = Math.min(0.05, (now - prev) / 1000);
    prev = now;
    if (S.timeFade) S.clock += dt;

    if (S.drips || S.recorder) updateDrops(dt, now);
    else if (S.drops.length || S.pending.length) {
      for (const d of S.drops) bakeDrip(d.item);
      S.drops.length = 0; S.pending.length = 0; S.fxDirty = true;
    }

    breathTick(dt);

    // breath haze settles; "fog all" animates in
    for (let i = S.hazes.length - 1; i >= 0; i--) {
      const h = S.hazes[i];
      if (h.full) {
        if (h.rise) { h.a += dt * 1.1; if (h.a >= 0.55) h.rise = false; }
        else h.a -= dt * 0.35;
      } else if (!h.hold) h.a -= dt * 0.22;
      if (h.a <= 0 && !h.rise) S.hazes.splice(i, 1);
    }
    for (const it of S.items) {
      if (it.kind === 'fogAll' && it.anim) {
        it.s = Math.min(1, it.s + dt * 1.2);
        if (it.s >= 1) it.anim = false;
        S.maskDirty = box(0, 0, S.W, S.H);
        S.beadsDirty = box(0, 0, S.W, S.H);
      }
    }

    // ageing: old writing slowly fogs over
    S.fadeAcc += dt;
    if (S.fadeAcc >= 0.5) {
      S.fadeAcc = 0;
      if (S.timeFade && S.items.some((it) => it.born != null && S.clock - it.born > HOLD)) {
        const b = maskBox();
        if (b) { maskDirty(b.x0, b.y0, b.x1, b.y1); beadsDirty(b.x0, b.y0, b.x1, b.y1); }
        collect();
      } else if (!S.timeFade) collect();
    }

    drawFx();
    render();
    if (S.recorder) captureFrame(now);
    requestAnimationFrame(frame);
  }

  /* ---------------- scenes (built-in photos) ---------------- */
  function sceneNight() {
    const w = 1600, h = 1066, c = mk(w, h), x = c.getContext('2d');
    seed = 42;
    const sky = x.createLinearGradient(0, 0, 0, h);
    sky.addColorStop(0, '#0a101c');
    sky.addColorStop(0.38, '#1c2740');
    sky.addColorStop(0.6, '#5a4150');
    sky.addColorStop(0.66, '#7b5148');
    sky.addColorStop(0.7, '#1d1b1f');
    sky.addColorStop(1, '#0f1013');
    x.fillStyle = sky; x.fillRect(0, 0, w, h);

    for (let i = 0; i < 46; i++) {
      const bw = 30 + rnd() * 90, bh = 60 + rnd() * 260, bx = rnd() * w, by = h * 0.69 - bh;
      x.fillStyle = `rgb(${14 + rnd() * 10},${18 + rnd() * 10},${28 + rnd() * 12})`;
      x.fillRect(bx, by, bw, bh);
      for (let k = 0; k < bh / 14; k++) {
        if (rnd() < 0.5) continue;
        x.fillStyle = rnd() < 0.8 ? 'rgba(255,196,120,0.75)' : 'rgba(190,220,255,0.6)';
        x.fillRect(bx + 4 + rnd() * (bw - 10), by + 6 + k * 14, 3, 4);
      }
    }
    const road = x.createLinearGradient(0, h * 0.7, 0, h);
    road.addColorStop(0, '#191a1f'); road.addColorStop(1, '#0c0d10');
    x.fillStyle = road; x.fillRect(0, h * 0.7, w, h * 0.3);

    x.globalCompositeOperation = 'lighter';
    const bokeh = (bx, by, r, col, a) => {
      const g = x.createRadialGradient(bx, by, 0, bx, by, r);
      g.addColorStop(0, `rgba(${col},${a})`);
      g.addColorStop(0.75, `rgba(${col},${a * 0.8})`);
      g.addColorStop(1, `rgba(${col},0)`);
      x.fillStyle = g;
      x.beginPath(); x.arc(bx, by, r, 0, TAU); x.fill();
    };
    for (let i = 0; i < 14; i++) {
      const t = i / 13, px = w * (0.04 + 0.5 * Math.pow(t, 0.7)), py = h * (0.35 + 0.3 * t);
      const r = 70 * (1 - t * 0.8);
      bokeh(px, py, r, '255,178,96', 0.55);
      bokeh(w - px * 0.7, py + 10, r * 0.8, '255,204,140', 0.4);
      const rg = x.createLinearGradient(0, h * 0.72, 0, h);
      rg.addColorStop(0, 'rgba(255,170,90,0.18)'); rg.addColorStop(1, 'rgba(255,170,90,0)');
      x.fillStyle = rg; x.fillRect(px - r * 0.12, h * 0.72, r * 0.24, h * 0.28);
    }
    const cols = ['255,90,72', '255,180,90', '255,244,226', '120,205,215', '255,120,90'];
    for (let i = 0; i < 70; i++) {
      bokeh(rnd() * w, h * (0.45 + rnd() * 0.35), 10 + rnd() * 55, cols[(rnd() * cols.length) | 0], 0.18 + rnd() * 0.3);
    }
    x.globalCompositeOperation = 'source-over';
    return c;
  }

  function sceneSnow() {
    const w = 1600, h = 1066, c = mk(w, h), x = c.getContext('2d');
    seed = 7;
    const sky = x.createLinearGradient(0, 0, 0, h);
    sky.addColorStop(0, '#e9edf1'); sky.addColorStop(0.55, '#f6f7f8'); sky.addColorStop(1, '#fdfdfd');
    x.fillStyle = sky; x.fillRect(0, 0, w, h);
    x.fillStyle = '#dde3e9';
    x.beginPath(); x.moveTo(0, h * 0.58);
    for (let i = 0; i <= 16; i++) x.lineTo((w * i) / 16, h * (0.52 + Math.sin(i * 1.3) * 0.025 + rnd() * 0.02));
    x.lineTo(w, h); x.lineTo(0, h); x.fill();
    for (let i = 0; i < 90; i++) {
      const tx = rnd() * w, th = 40 + rnd() * 90, ty = h * 0.6;
      x.fillStyle = `rgba(${150 + rnd() * 30},${160 + rnd() * 30},${172 + rnd() * 30},0.8)`;
      x.beginPath(); x.moveTo(tx, ty - th); x.lineTo(tx - th * 0.25, ty); x.lineTo(tx + th * 0.25, ty); x.fill();
    }
    x.fillStyle = '#fbfbfc'; x.fillRect(0, h * 0.6, w, h * 0.4);
    x.fillStyle = '#c9b2a6'; x.fillRect(w * 0.62, h * 0.53, 120, 70);
    x.fillStyle = '#f4f4f5';
    x.beginPath(); x.moveTo(w * 0.62 - 14, h * 0.535); x.lineTo(w * 0.62 + 60, h * 0.47); x.lineTo(w * 0.62 + 134, h * 0.535); x.fill();
    x.fillStyle = '#e8c27a'; x.fillRect(w * 0.62 + 20, h * 0.56, 18, 18);
    x.strokeStyle = '#8c949d'; x.lineCap = 'round';
    for (let i = 0; i < 5; i++) {
      const bx = w * (0.08 + i * 0.11 + rnd() * 0.04), by = h * (0.72 + rnd() * 0.08);
      x.lineWidth = 5;
      x.beginPath(); x.moveTo(bx, by); x.lineTo(bx, by - 180); x.stroke();
      x.lineWidth = 2;
      for (let k = 0; k < 7; k++) {
        const yy = by - 50 - k * 18, dir = k % 2 ? 1 : -1;
        x.beginPath(); x.moveTo(bx, yy); x.lineTo(bx + dir * (20 + rnd() * 30), yy - 20 - rnd() * 20); x.stroke();
      }
    }
    for (let i = 0; i < 260; i++) {
      x.fillStyle = `rgba(255,255,255,${0.6 + rnd() * 0.4})`;
      x.beginPath(); x.arc(rnd() * w, rnd() * h, 1 + rnd() * 3.5, 0, TAU); x.fill();
    }
    return c;
  }


  /* ---------------- image in ---------------- */
  function setImage(img, announce) {
    S.img = img;
    cFrost.classList.remove('on');
    if (S.drawing) finishStroke();
    layout();
    sizeCanvases(false);
    buildGlass();
    render();
    requestAnimationFrame(() => requestAnimationFrame(() => cFrost.classList.add('on')));
    if (announce) {
      if (S.globalLum > 0.68) toast('밝은 풍경이라, 닦인 자리를 조금 더 짙게 보여드릴게요', 3400);
      else toast('창문에 김이 서리고 있어요');
    }
  }

  function loadFile(file) {
    if (!file) return;
    if (file.type && !file.type.startsWith('image/')) { toast('사진 파일만 올릴 수 있어요'); return; }
    const url = URL.createObjectURL(file);
    const img = new Image();
    img.decoding = 'async';
    img.onload = () => { setImage(img, true); URL.revokeObjectURL(url); };
    img.onerror = () => { toast('이 사진은 열 수 없어요 (JPG·PNG를 써주세요)'); URL.revokeObjectURL(url); };
    img.src = url;
  }

  $('btnPhoto').addEventListener('click', () => $('file').click());
  $('file').addEventListener('change', (e) => { loadFile(e.target.files[0]); e.target.value = ''; });

  ['dragenter', 'dragover'].forEach((t) => win.addEventListener(t, (e) => { e.preventDefault(); win.classList.add('dragging'); }));
  ['dragleave', 'drop'].forEach((t) => win.addEventListener(t, (e) => { e.preventDefault(); if (t === 'dragleave' && win.contains(e.relatedTarget)) return; win.classList.remove('dragging'); }));
  win.addEventListener('drop', (e) => loadFile(e.dataTransfer && e.dataTransfer.files[0]));
  window.addEventListener('paste', (e) => {
    const item = [...((e.clipboardData && e.clipboardData.items) || [])].find((i) => i.type.startsWith('image/'));
    if (item) loadFile(item.getAsFile());
  });

  /* ---------------- save ---------------- */
  const stamp = () => {
    const d = new Date(), p2 = (n) => String(n).padStart(2, '0');
    return `${d.getFullYear()}${p2(d.getMonth() + 1)}${p2(d.getDate())}-${p2(d.getHours())}${p2(d.getMinutes())}`;
  };
  function download(blob, name) {
    const a = document.createElement('a');
    a.href = URL.createObjectURL(blob);
    a.download = name;
    document.body.appendChild(a); a.click(); a.remove();
    setTimeout(() => URL.revokeObjectURL(a.href), 8000);
  }
  function flatten(ctx, w, h) {
    ctx.imageSmoothingQuality = 'high';
    for (const c of [cClear, cFrost, cRim, cBeads, cFx]) ctx.drawImage(c, 0, 0, w, h);
  }

  function savePng() {
    if (!S.img) return;
    const out = mk(S.W, S.H);
    flatten(out.getContext('2d'), S.W, S.H);
    out.toBlob(async (blob) => {
      if (!blob) { toast('저장하지 못했어요'); return; }
      const name = `seorichang-${stamp()}.png`;
      const file = new File([blob], name, { type: 'image/png' });
      if (matchMedia('(pointer: coarse)').matches && navigator.canShare && navigator.canShare({ files: [file] })) {
        try { await navigator.share({ files: [file], title: '서리창' }); return; }
        catch (err) { if (err && err.name === 'AbortError') return; }
      }
      download(blob, name);
      toast('창문 한 장을 간직했어요');
    }, 'image/png');
  }

  /* GIF: set a few drops loose, film the window for 4 s, encode, download. */
  const GIF_SECONDS = 4, GIF_FPS = 12.5, GIF_MAX_W = 480;
  const rec = $('rec'), recText = $('recText');

  function kickDrips() {
    const strokes = S.items.filter((it) => it.kind === 'stroke' && alphaOf(it) > 0.35 && it.low && it.low.length);
    const seeds = [];
    for (const it of strokes) for (const p of it.low) seeds.push({ p, owner: it.id });
    for (let i = seeds.length - 1; i > 0; i--) { const j = (R() * (i + 1)) | 0; [seeds[i], seeds[j]] = [seeds[j], seeds[i]]; }
    let n = 0;
    for (const s of seeds.slice(0, 3)) {
      const d = dripSeed(s.p);
      startDrop(d.x, d.y, d.r * 1.15, true, s.owner, true);
      n++;
    }
    // nothing written yet: let some of the condensation roll instead
    for (let k = n; k < 2 && S.bigDew.length; k++) {
      const i = (R() * S.bigDew.length) | 0, d = S.bigDew.splice(i, 1)[0];
      startDrop(d.x, d.y, Math.max(d.r * 1.3, rCrit() * 1.8), false, null);
      S.drops[S.drops.length - 1] && (S.drops[S.drops.length - 1].stuck = 0.1);
    }
    if (!S.drops.length) {
      // no condensation left either: a drop runs from the top
      startDrop(S.W * (0.3 + R() * 0.4), S.H * 0.12, rCrit() * 2.2, true, null, true);
    }
  }

  function saveGif() {
    if (!S.img || S.busy) return;
    if (S.drawing) finishStroke();
    S.busy = true;
    $('saveGif').disabled = true;
    kickDrips();
    const w = Math.min(GIF_MAX_W, Math.round(S.W / S.dpr));
    const h = Math.round((S.H / S.W) * w);
    const cv = mk(w, h);
    S.recorder = {
      w, h, cv, ctx: cv.getContext('2d', { willReadFrequently: true }),
      frames: [], next: 0, start: performance.now(),
    };
    rec.hidden = false;
    recText.textContent = '물방울을 담는 중';
  }

  function captureFrame(now) {
    const r = S.recorder;
    if (now < r.next) return;
    r.next = now + 1000 / GIF_FPS;
    r.ctx.clearRect(0, 0, r.w, r.h);
    flatten(r.ctx, r.w, r.h);
    r.frames.push(r.ctx.getImageData(0, 0, r.w, r.h).data);
    const left = Math.ceil(GIF_SECONDS - (now - r.start) / 1000);
    recText.textContent = `물방울을 담는 중 · ${Math.max(1, left)}`;
    if (r.frames.length >= GIF_SECONDS * GIF_FPS) { S.recorder = null; encodeGif(r); }
  }

  async function encodeGif(r) {
    recText.textContent = 'GIF로 만드는 중…';
    try {
      const { GIFEncoder, quantize, applyPalette } = await import('./vendor/gifenc.esm.js');
      // one shared palette from a few frames, so colors don't flicker
      const picks = [0, r.frames.length >> 1, r.frames.length - 1].map((i) => r.frames[i]);
      const sample = new Uint8ClampedArray(picks.reduce((s, f) => s + f.length, 0));
      let o = 0;
      for (const f of picks) { sample.set(f, o); o += f.length; }
      const palette = quantize(sample, 256);
      const gif = GIFEncoder();
      const delay = Math.round(1000 / GIF_FPS);
      for (let i = 0; i < r.frames.length; i++) {
        const index = applyPalette(r.frames[i], palette);
        gif.writeFrame(index, r.w, r.h, { palette: i === 0 ? palette : undefined, delay });
        if (i % 6 === 5) {
          recText.textContent = `GIF로 만드는 중… ${Math.round(((i + 1) / r.frames.length) * 100)}%`;
          await new Promise((res) => setTimeout(res, 0));
        }
      }
      gif.finish();
      download(new Blob([gif.bytes()], { type: 'image/gif' }), `seorichang-${stamp()}.gif`);
      toast('물방울 흐르는 GIF를 저장했어요');
    } catch (err) {
      console.error(err);
      toast('GIF를 만들지 못했어요');
    } finally {
      rec.hidden = true;
      S.busy = false;
      $('saveGif').disabled = false;
    }
  }

  /* ---------------- tools ---------------- */
  function setMode(m) {
    S.mode = m;
    $('modeFinger').setAttribute('aria-pressed', String(m === 'finger'));
    $('modeBreath').setAttribute('aria-pressed', String(m === 'breath'));
    glass.classList.toggle('breath', m === 'breath');
  }
  $('modeFinger').addEventListener('click', () => setMode('finger'));
  $('modeBreath').addEventListener('click', () => {
    if (S.mode !== 'breath') toast('글씨 위를 꾹 누르거나 문지르면 입김에 흐려져요', 3000);
    setMode('breath');
  });
  $('btnUndo').addEventListener('click', undo);
  document.addEventListener('keydown', (e) => {
    if ((e.ctrlKey || e.metaKey) && !e.shiftKey && e.key.toLowerCase() === 'z') { e.preventDefault(); undo(); }
  });

  /* ---------------- sheets ---------------- */
  const sheets = [[$('sheet'), $('btnSettings')], [$('saveSheet'), $('btnSave')]];
  function closeSheets() {
    for (const [s, b] of sheets) if (!s.hidden) { s.hidden = true; b.setAttribute('aria-expanded', 'false'); }
  }
  for (const [s, b] of sheets) {
    b.addEventListener('click', (e) => {
      e.stopPropagation();
      const open = s.hidden;
      closeSheets();
      s.hidden = !open;
      b.setAttribute('aria-expanded', String(open));
    });
  }
  document.addEventListener('pointerdown', (e) => {
    if (!sheets.some(([s, b]) => s.contains(e.target) || b.contains(e.target))) closeSheets();
  });
  document.addEventListener('keydown', (e) => { if (e.key === 'Escape') closeSheets(); });
  $('savePng').addEventListener('click', () => { closeSheets(); savePng(); });
  $('saveGif').addEventListener('click', () => { closeSheets(); saveGif(); });
  $('fogAll').addEventListener('click', () => { closeSheets(); fogAll(); });

  /* ---------------- settings ---------------- */
  const iBrush = $('brush'), iDens = $('density'), iPress = $('pressure'), iTime = $('timeFade'), iDrips = $('drips');
  iBrush.value = S.brush; iDens.value = Math.round(S.density * 100);
  iPress.checked = S.pressure; iTime.checked = S.timeFade; iDrips.checked = S.drips;
  const ring = $('brushRing');
  let ringT;
  const showRing = () => {
    const px = (S.mode === 'breath' ? breathR() * 2 : brushW()) / S.dpr; // css px on screen
    ring.style.width = ring.style.height = px.toFixed(1) + 'px';
    ring.classList.add('on');
    clearTimeout(ringT);
    ringT = setTimeout(() => ring.classList.remove('on'), 700);
  };
  iBrush.addEventListener('input', () => { S.brush = +iBrush.value; store.set('brush', S.brush); showRing(); });
  let densT;
  iDens.addEventListener('input', () => {
    S.density = +iDens.value / 100; store.set('density', S.density);
    clearTimeout(densT); densT = setTimeout(() => { buildGlass(); }, 120);
  });
  iPress.addEventListener('change', () => { S.pressure = iPress.checked; store.set('pressure', S.pressure); });
  iTime.addEventListener('change', () => {
    S.timeFade = iTime.checked; store.set('timeFade', S.timeFade);
    toast(S.timeFade ? '이제 오래된 글씨부터 천천히 옅어져요' : '시간이 멈췄어요. 글씨가 그대로 남아요');
  });
  iDrips.addEventListener('change', () => { S.drips = iDrips.checked; store.set('drips', S.drips); });
  document.querySelectorAll('.chip[data-scene]').forEach((b) => b.addEventListener('click', () => {
    setImage(b.dataset.scene === 'snow' ? sceneSnow() : sceneNight(), true);
    closeSheets();
  }));

  /* ---------------- resize ---------------- */
  let rzT;
  new ResizeObserver(() => {
    clearTimeout(rzT);
    rzT = setTimeout(() => {
      if (!S.img || S.busy) return;
      if (S.drawing) finishStroke();
      if (S.breathing) endBreath();
      if (layout()) { sizeCanvases(true); buildGlass(); render(); }
    }, 180);
  }).observe(glass);

  /* ---------------- boot ---------------- */
  setImage(sceneNight(), false);
  requestAnimationFrame(frame);

  if ('serviceWorker' in navigator && (location.protocol === 'https:' || location.hostname === 'localhost')) {
    window.addEventListener('load', () => navigator.serviceWorker.register('sw.js').catch(() => {}));
  }

  // test hook (harmless in production)
  window.__seori = { S, loadImage: (img) => setImage(img, true), sceneSnow, sceneNight, undo, fogAll, saveGif };
})();
