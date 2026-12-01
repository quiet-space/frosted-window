/* 서리창 — a fogged bus window you can write on.
 *
 * Layers (bottom → top), all the same pixel size:
 *   clear : the view through wiped glass (sharp photo, contrast-adjusted)
 *   frost : the fogged glass (blurred photo + fog + grain + dew), with the
 *           wipe mask punched out of it
 *   rim   : the wet edge that forms around every wiped line
 *   fx    : droplets sliding down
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
  const cClear = $('clear'), cFrost = $('frost'), cRim = $('rim'), cFx = $('fx');
  const xClear = cClear.getContext('2d');
  const xFrost = cFrost.getContext('2d');
  const xRim = cRim.getContext('2d');
  const xFx = cFx.getContext('2d');

  const mk = (w, h) => {
    const c = document.createElement('canvas');
    c.width = w; c.height = h;
    return c;
  };
  const frostSrc = mk(1, 1);
  const xFrostSrc = frostSrc.getContext('2d');
  const mask = mk(1, 1);
  const xMask = mask.getContext('2d', { willReadFrequently: true });

  const MIN_GAP = 0.22;            // guaranteed luminance gap frost ↔ clear
  const FOG = [226, 233, 241];     // cool condensation white
  const REFOG_SECONDS = 55;        // time for writing to fully fog over

  const S = {
    img: null,
    W: 0, H: 0, dpr: 1,
    brush: 22,
    density: 1,
    refog: true,
    drips: true,
    globalLum: 0.5,
    rimAlpha: 0.45,
    drawing: false,
    last: null,
    travel: 0,
    lastInk: 0,
    droplets: [],
    dirty: null,
    maskBox: null,      // area of the mask that may hold ink
    breath: 0,          // >0 while the "입김" fast refog runs
    refogAcc: 0,
    wrote: false,
    fxDirty: false,
  };

  /* ---------------- settings persistence ---------------- */
  const store = {
    get(k, d) { try { const v = localStorage.getItem('seori.' + k); return v == null ? d : JSON.parse(v); } catch { return d; } },
    set(k, v) { try { localStorage.setItem('seori.' + k, JSON.stringify(v)); } catch { /* private mode */ } },
  };
  S.brush = store.get('brush', 22);
  S.density = store.get('density', 1);
  S.refog = store.get('refog', true);
  S.drips = store.get('drips', true);

  /* ---------------- small utils ---------------- */
  let seed = 1234567;
  const rnd = () => ((seed = (seed * 1664525 + 1013904223) >>> 0) / 4294967296);
  const lum = (r, g, b) => 0.2126 * r + 0.7152 * g + 0.0722 * b;
  const clamp = (v, a, b) => (v < a ? a : v > b ? b : v);

  function toast(msg, ms = 2600) {
    const t = $('toast');
    t.textContent = msg;
    t.classList.add('show');
    clearTimeout(toast._t);
    toast._t = setTimeout(() => t.classList.remove('show'), ms);
  }

  function boxBlur(px, w, h, r, passes) {
    const tmp = new Uint8ClampedArray(px.length);
    const div = 2 * r + 1;
    for (let p = 0; p < passes; p++) {
      // horizontal px -> tmp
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
      // vertical tmp -> px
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

  function sizeCanvases(keepMask) {
    const { W, H } = S;
    let old = null;
    if (keepMask && mask.width > 2) { old = mk(mask.width, mask.height); old.getContext('2d').drawImage(mask, 0, 0); }
    for (const c of [cClear, cFrost, cRim, cFx, frostSrc, mask]) { c.width = W; c.height = H; }
    if (old) {
      xMask.drawImage(old, 0, 0, W, H);
      S.maskBox = { x0: 0, y0: 0, x1: W, y1: H };
    } else {
      S.maskBox = null;
    }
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
    seed = 987654321;

    for (let y = 0; y < H; y++) {
      const yN = y / H;
      // condensation gathers a little more toward the bottom of the pane
      const baseA = Math.min(0.9, dens * (0.27 + 0.16 * yN * yN));
      let i = y * W * 4;
      for (let x = 0; x < W; x++, i += 4) {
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
    addDew();

    S.globalLum = lumSum / (W * H);
    // brighter photo → darker wet rim, so letters always keep an outline
    S.rimAlpha = 0.26 + 0.46 * clamp((S.globalLum - 0.25) / 0.65, 0, 1);

    markDirty(0, 0, W, H);
  }

  // tiny condensation beads scattered over the frost
  function addDew() {
    const { W, H, dpr } = S;
    const x = xFrostSrc;
    const count = Math.round((W * H) / (2600 * dpr));
    for (let k = 0; k < count; k++) {
      const px = rnd() * W, py = rnd() * H;
      const big = rnd() < 0.06 + 0.1 * (py / H);
      const r = (big ? 1.4 + rnd() * 2.2 : 0.5 + rnd() * 0.9) * dpr;
      x.fillStyle = 'rgba(20,28,38,0.10)';
      x.beginPath(); x.arc(px, py + r * 0.35, r, 0, 6.2832); x.fill();
      x.fillStyle = 'rgba(255,255,255,0.20)';
      x.beginPath(); x.arc(px, py, r * 0.8, 0, 6.2832); x.fill();
      if (big) {
        x.fillStyle = 'rgba(255,255,255,0.55)';
        x.beginPath(); x.arc(px - r * 0.3, py - r * 0.35, r * 0.28, 0, 6.2832); x.fill();
      }
    }
  }

  /* ---------------- rendering ---------------- */
  function markDirty(x0, y0, x1, y1) {
    const d = S.dirty;
    if (!d) S.dirty = { x0, y0, x1, y1 };
    else { d.x0 = Math.min(d.x0, x0); d.y0 = Math.min(d.y0, y0); d.x1 = Math.max(d.x1, x1); d.y1 = Math.max(d.y1, y1); }
  }
  function growMaskBox(x0, y0, x1, y1) {
    const m = S.maskBox;
    if (!m) S.maskBox = { x0, y0, x1, y1 };
    else { m.x0 = Math.min(m.x0, x0); m.y0 = Math.min(m.y0, y0); m.x1 = Math.max(m.x1, x1); m.y1 = Math.max(m.y1, y1); }
  }

  function render() {
    const d = S.dirty;
    if (!d) return;
    S.dirty = null;
    const { W, H, dpr } = S;
    const pad = Math.ceil(14 * dpr);
    const x = Math.max(0, Math.floor(d.x0 - pad)), y = Math.max(0, Math.floor(d.y0 - pad));
    const w = Math.min(W, Math.ceil(d.x1 + pad)) - x, h = Math.min(H, Math.ceil(d.y1 + pad)) - y;
    if (w <= 0 || h <= 0) return;

    // frost = frost source minus the wipe mask
    xFrost.globalCompositeOperation = 'source-over';
    xFrost.clearRect(x, y, w, h);
    xFrost.drawImage(frostSrc, x, y, w, h, x, y, w, h);
    xFrost.globalCompositeOperation = 'destination-out';
    xFrost.drawImage(mask, x, y, w, h, x, y, w, h);
    xFrost.globalCompositeOperation = 'source-over';

    // wet rim: a soft dark halo hugging the outside of every wiped line.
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
    xRim.shadowColor = 'rgba(255,255,255,0.20)';
    xRim.shadowBlur = 1.2 * dpr;
    xRim.shadowOffsetY = -1.1 * dpr;
    xRim.drawImage(mask, ex, ey, ew, eh, ex - OFF, ey, ew, eh);
    xRim.shadowColor = 'transparent';
    xRim.globalCompositeOperation = 'destination-out';
    xRim.drawImage(mask, x, y, w, h, x, y, w, h);
    xRim.restore();
  }

  /* ---------------- writing ---------------- */
  const brushW = () => S.brush * S.dpr * (0.8 + 0.4 * clamp(Math.min(S.W, S.H) / (700 * S.dpr), 0, 1));

  function pt(e) {
    const r = glass.getBoundingClientRect();
    return { x: (e.clientX - r.left) * (S.W / r.width), y: (e.clientY - r.top) * (S.H / r.height) };
  }

  function inkSegment(a, b) {
    const w = brushW();
    xMask.save();
    xMask.fillStyle = xMask.strokeStyle = '#fff';
    xMask.shadowColor = '#fff';
    xMask.shadowBlur = w * 0.16;
    xMask.lineCap = 'round';
    xMask.lineJoin = 'round';
    xMask.lineWidth = w;
    if (a.x === b.x && a.y === b.y) {
      xMask.beginPath(); xMask.arc(a.x, a.y, w / 2, 0, 6.2832); xMask.fill();
    } else {
      xMask.beginPath(); xMask.moveTo(a.x, a.y); xMask.lineTo(b.x, b.y); xMask.stroke();
    }
    xMask.restore();
    const m = w;
    const x0 = Math.min(a.x, b.x) - m, y0 = Math.min(a.y, b.y) - m;
    const x1 = Math.max(a.x, b.x) + m, y1 = Math.max(a.y, b.y) + m;
    markDirty(x0, y0, x1, y1);
    growMaskBox(x0, y0, x1, y1);
    S.lastInk = performance.now();

    // water gathers as you wipe; now and then a drop breaks loose
    S.travel += Math.hypot(b.x - a.x, b.y - a.y);
    if (S.drips && S.travel > 120 * S.dpr) {
      S.travel = 0;
      if (rnd() < 0.42 && S.droplets.length < 28) spawnDrop(b.x + (rnd() - 0.5) * w * 0.3, b.y + w * 0.35, w);
    }
  }

  function onDown(e) {
    if (e.button > 0 || !S.img) return;
    e.preventDefault();
    closeSheet();
    try { glass.setPointerCapture(e.pointerId); } catch { /* noop */ }
    S.drawing = true;
    S.last = pt(e);
    inkSegment(S.last, S.last);
    if (!S.wrote) { S.wrote = true; $('subtitle').classList.add('gone'); }
  }
  function onMove(e) {
    if (!S.drawing) return;
    e.preventDefault();
    const evs = (e.getCoalescedEvents && e.getCoalescedEvents()) || [];
    const list = evs.length ? evs : [e];
    for (const ev of list) {
      const p = pt(ev);
      inkSegment(S.last, p);
      S.last = p;
    }
  }
  function onUp() {
    if (!S.drawing) return;
    S.drawing = false;
    S.last = null;
  }

  glass.addEventListener('pointerdown', onDown);
  glass.addEventListener('pointermove', onMove);
  glass.addEventListener('pointerup', onUp);
  glass.addEventListener('pointercancel', onUp);
  glass.addEventListener('lostpointercapture', onUp);
  glass.addEventListener('contextmenu', (e) => e.preventDefault());

  /* ---------------- droplets ---------------- */
  function spawnDrop(x, y, w) {
    S.droplets.push({
      x, y, x0: x,
      r: w * (0.14 + rnd() * 0.12),
      vy: 0,
      wait: 0.3 + rnd() * 2.2,
      travel: 0,
      max: S.H * (0.06 + rnd() * 0.4),
      phase: rnd() * 6.28,
    });
  }

  function updateDrops(dt) {
    const drops = S.droplets;
    if (!drops.length && !S.fxDirty) return;
    const { dpr, H } = S;
    xFx.clearRect(0, 0, S.W, S.H);
    S.fxDirty = drops.length > 0;

    xMask.save();
    xMask.fillStyle = '#fff';
    for (let i = drops.length - 1; i >= 0; i--) {
      const d = drops[i];
      if (d.wait > 0) {
        d.wait -= dt;
      } else {
        d.vy = Math.min(d.vy + 900 * dpr * dt, 260 * dpr * (d.r / (8 * dpr)));
        const dy = d.vy * dt;
        d.y += dy;
        d.travel += dy;
        d.x = d.x0 + Math.sin(d.phase + d.travel * 0.035 / dpr) * d.r * 0.25;
        d.r -= dy * 0.012;                         // leaves water behind as it goes
        if (rnd() < dt * 0.9) { d.wait = 0.15 + rnd() * 0.9; d.vy = 0; }   // sticks for a moment
        // the trail clears the frost
        xMask.beginPath(); xMask.arc(d.x, d.y - d.r * 0.2, Math.max(0.6 * dpr, d.r * 0.62), 0, 6.2832); xMask.fill();
        markDirty(d.x - d.r * 2, d.y - d.r * 2 - dy, d.x + d.r * 2, d.y + d.r * 2);
        growMaskBox(d.x - d.r * 2, d.y - d.r * 2 - dy, d.x + d.r * 2, d.y + d.r * 2);
      }
      if (d.r < 1.1 * dpr || d.travel > d.max || d.y > H + 20) { drops.splice(i, 1); continue; }
      drawDrop(d);
    }
    xMask.restore();
    if (drops.length) S.lastInk = Math.max(S.lastInk, performance.now() - 2000);
  }

  function drawDrop(d) {
    const x = xFx, r = d.r;
    const stretch = 1 + Math.min(0.45, d.vy / (900 * S.dpr));
    x.save();
    x.translate(d.x, d.y);
    x.scale(1 / Math.sqrt(stretch), stretch);
    const g = x.createRadialGradient(0, r * 0.25, r * 0.1, 0, 0, r);
    g.addColorStop(0, 'rgba(255,255,255,0.10)');
    g.addColorStop(0.7, 'rgba(255,255,255,0.04)');
    g.addColorStop(1, 'rgba(8,14,22,0.42)');
    x.fillStyle = g;
    x.beginPath(); x.arc(0, 0, r, 0, 6.2832); x.fill();
    x.fillStyle = 'rgba(255,255,255,0.75)';
    x.beginPath(); x.arc(-r * 0.32, -r * 0.38, r * 0.22, 0, 6.2832); x.fill();
    x.fillStyle = 'rgba(255,255,255,0.18)';
    x.beginPath(); x.ellipse(0, r * 0.55, r * 0.55, r * 0.22, 0, 0, 6.2832); x.fill();
    x.restore();
  }

  /* ---------------- fogging back over ---------------- */
  function fadeMask(step) {
    const m = S.maskBox;
    if (!m) return;
    const { W, H } = S;
    const x = Math.max(0, Math.floor(m.x0)), y = Math.max(0, Math.floor(m.y0));
    const w = Math.min(W, Math.ceil(m.x1)) - x, h = Math.min(H, Math.ceil(m.y1)) - y;
    if (w <= 0 || h <= 0) { S.maskBox = null; return; }
    const img = xMask.getImageData(x, y, w, h);
    const p = img.data;
    let any = false;
    for (let i = 3; i < p.length; i += 4) {
      const a = p[i];
      if (a) { p[i] = a > step ? a - step : 0; any = true; }
    }
    xMask.putImageData(img, x, y);
    markDirty(x, y, x + w, y + h);
    if (!any) S.maskBox = null;
  }

  function breathe() {
    if (!S.maskBox && !S.droplets.length) { toast('후— 창문이 뿌옇게 흐려졌어요'); return; }
    S.breath = 1;
    S.droplets.length = 0;
    S.fxDirty = true;
    toast('후—');
  }

  /* ---------------- main loop ---------------- */
  let prev = performance.now();
  function frame(now) {
    const dt = Math.min(0.05, (now - prev) / 1000);
    prev = now;

    if (S.drips) updateDrops(dt);
    else if (S.droplets.length || S.fxDirty) { S.droplets.length = 0; xFx.clearRect(0, 0, S.W, S.H); S.fxDirty = false; }

    if (S.breath > 0) {
      fadeMask(26);
      if (!S.maskBox) S.breath = 0;
    } else if (S.refog && S.maskBox && !S.drawing && now - S.lastInk > 2500) {
      S.refogAcc += dt;
      if (S.refogAcc >= 0.4) {
        fadeMask(Math.max(1, Math.round((255 / REFOG_SECONDS) * S.refogAcc)));
        S.refogAcc = 0;
      }
    }

    render();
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

    // far skyline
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
    // wet road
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
      x.beginPath(); x.arc(bx, by, r, 0, 6.2832); x.fill();
    };
    // street lamps receding to the vanishing point
    for (let i = 0; i < 14; i++) {
      const t = i / 13, px = w * (0.04 + 0.5 * Math.pow(t, 0.7)), py = h * (0.35 + 0.3 * t);
      const r = 70 * (1 - t * 0.8);
      bokeh(px, py, r, '255,178,96', 0.55);
      bokeh(w - px * 0.7, py + 10, r * 0.8, '255,204,140', 0.4);
      // reflections on the wet road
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
    // distant hills
    x.fillStyle = '#dde3e9';
    x.beginPath(); x.moveTo(0, h * 0.58);
    for (let i = 0; i <= 16; i++) x.lineTo((w * i) / 16, h * (0.52 + Math.sin(i * 1.3) * 0.025 + rnd() * 0.02));
    x.lineTo(w, h); x.lineTo(0, h); x.fill();
    // tree line
    for (let i = 0; i < 90; i++) {
      const tx = rnd() * w, th = 40 + rnd() * 90, ty = h * 0.6;
      x.fillStyle = `rgba(${150 + rnd() * 30},${160 + rnd() * 30},${172 + rnd() * 30},0.8)`;
      x.beginPath(); x.moveTo(tx, ty - th); x.lineTo(tx - th * 0.25, ty); x.lineTo(tx + th * 0.25, ty); x.fill();
    }
    // snowy field
    x.fillStyle = '#fbfbfc'; x.fillRect(0, h * 0.6, w, h * 0.4);
    // a small house
    x.fillStyle = '#c9b2a6'; x.fillRect(w * 0.62, h * 0.53, 120, 70);
    x.fillStyle = '#f4f4f5';
    x.beginPath(); x.moveTo(w * 0.62 - 14, h * 0.535); x.lineTo(w * 0.62 + 60, h * 0.47); x.lineTo(w * 0.62 + 134, h * 0.535); x.fill();
    x.fillStyle = '#e8c27a'; x.fillRect(w * 0.62 + 20, h * 0.56, 18, 18);
    // bare trees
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
    // falling snow
    for (let i = 0; i < 260; i++) {
      x.fillStyle = `rgba(255,255,255,${0.6 + rnd() * 0.4})`;
      x.beginPath(); x.arc(rnd() * w, rnd() * h, 1 + rnd() * 3.5, 0, 6.2832); x.fill();
    }
    return c;
  }

  /* ---------------- image in ---------------- */
  function setImage(img, announce) {
    S.img = img;
    cFrost.classList.remove('on');
    layout();
    sizeCanvases(false);
    S.droplets.length = 0;
    S.fxDirty = true;
    buildGlass();
    render();
    // let the pane fog over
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

  // drag & drop / paste
  ['dragenter', 'dragover'].forEach((t) => win.addEventListener(t, (e) => { e.preventDefault(); win.classList.add('dragging'); }));
  ['dragleave', 'drop'].forEach((t) => win.addEventListener(t, (e) => { e.preventDefault(); if (t === 'dragleave' && win.contains(e.relatedTarget)) return; win.classList.remove('dragging'); }));
  win.addEventListener('drop', (e) => loadFile(e.dataTransfer && e.dataTransfer.files[0]));
  window.addEventListener('paste', (e) => {
    const item = [...((e.clipboardData && e.clipboardData.items) || [])].find((i) => i.type.startsWith('image/'));
    if (item) loadFile(item.getAsFile());
  });

  /* ---------------- save ---------------- */
  $('btnSave').addEventListener('click', () => {
    if (!S.img) return;
    const out = mk(S.W, S.H), x = out.getContext('2d');
    x.drawImage(cClear, 0, 0);
    x.drawImage(cFrost, 0, 0);
    x.drawImage(cRim, 0, 0);
    x.drawImage(cFx, 0, 0);
    out.toBlob(async (blob) => {
      if (!blob) { toast('저장하지 못했어요'); return; }
      const d = new Date();
      const name = `seorichang-${d.getFullYear()}${String(d.getMonth() + 1).padStart(2, '0')}${String(d.getDate()).padStart(2, '0')}-${String(d.getHours()).padStart(2, '0')}${String(d.getMinutes()).padStart(2, '0')}.png`;
      const file = new File([blob], name, { type: 'image/png' });
      const touch = matchMedia('(pointer: coarse)').matches;
      if (touch && navigator.canShare && navigator.canShare({ files: [file] })) {
        try { await navigator.share({ files: [file], title: '서리창' }); return; }
        catch (err) { if (err && err.name === 'AbortError') return; }
      }
      const a = document.createElement('a');
      a.href = URL.createObjectURL(blob);
      a.download = name;
      document.body.appendChild(a); a.click(); a.remove();
      setTimeout(() => URL.revokeObjectURL(a.href), 4000);
      toast('창문 한 장을 간직했어요');
    }, 'image/png');
  });

  $('btnBreath').addEventListener('click', breathe);

  /* ---------------- settings sheet ---------------- */
  const sheet = $('sheet'), btnSet = $('btnSettings');
  function closeSheet() { if (!sheet.hidden) { sheet.hidden = true; btnSet.setAttribute('aria-expanded', 'false'); } }
  btnSet.addEventListener('click', (e) => {
    e.stopPropagation();
    sheet.hidden = !sheet.hidden;
    btnSet.setAttribute('aria-expanded', String(!sheet.hidden));
  });
  document.addEventListener('pointerdown', (e) => { if (!sheet.contains(e.target) && !btnSet.contains(e.target)) closeSheet(); });
  document.addEventListener('keydown', (e) => { if (e.key === 'Escape') closeSheet(); });

  const iBrush = $('brush'), iDens = $('density'), iRefog = $('refog'), iDrips = $('drips');
  iBrush.value = S.brush; iDens.value = Math.round(S.density * 100); iRefog.checked = S.refog; iDrips.checked = S.drips;
  iBrush.addEventListener('input', () => { S.brush = +iBrush.value; store.set('brush', S.brush); });
  let densT;
  iDens.addEventListener('input', () => {
    S.density = +iDens.value / 100; store.set('density', S.density);
    clearTimeout(densT); densT = setTimeout(() => { buildGlass(); }, 120);
  });
  iRefog.addEventListener('change', () => { S.refog = iRefog.checked; store.set('refog', S.refog); });
  iDrips.addEventListener('change', () => { S.drips = iDrips.checked; store.set('drips', S.drips); });
  document.querySelectorAll('.chip').forEach((b) => b.addEventListener('click', () => {
    setImage(b.dataset.scene === 'snow' ? sceneSnow() : sceneNight(), true);
    closeSheet();
  }));

  /* ---------------- resize ---------------- */
  let rzT;
  new ResizeObserver(() => {
    clearTimeout(rzT);
    rzT = setTimeout(() => {
      if (!S.img) return;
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
  window.__seori = { S, loadImage: (img) => setImage(img, true), sceneSnow, sceneNight };
})();
