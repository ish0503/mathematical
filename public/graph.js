// 함수 그래프 (SVG). 마우스를 올리면 좌표, 휠로 확대/축소, 끌어서 이동.
const NS = "http://www.w3.org/2000/svg";
const W = 640;
const H = 400;
const PAD = 28;
const COLORS = ["var(--c1)", "var(--c2)", "var(--c3)", "var(--c4)", "var(--c5)"];

function el(tag, attrs = {}, parent) {
  const e = document.createElementNS(NS, tag);
  for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, v);
  if (parent) parent.appendChild(e);
  return e;
}

function niceStep(span, target = 8) {
  const raw = span / target;
  const p = Math.pow(10, Math.floor(Math.log10(raw)));
  for (const m of [1, 2, 5, 10]) if (raw <= m * p) return m * p;
  return 10 * p;
}

const fmt = (x) => {
  if (Math.abs(x) < 1e-10) return "0";
  const s = Math.abs(x) >= 1e5 || Math.abs(x) < 1e-3 ? x.toExponential(1) : String(Number(x.toPrecision(6)));
  return s.replace("-", "−");
};

/** π 의 배수 눈금: 간격(라디안)과 이름 */
function piStep(span, target = 8) {
  const raw = span / target / Math.PI;
  for (const [num, den] of [[1, 6], [1, 4], [1, 3], [1, 2], [1, 1], [2, 1], [4, 1], [8, 1], [16, 1]]) if (raw <= num / den) return { num, den };
  return { num: Math.ceil(raw), den: 1 };
}
function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return Math.abs(a);
}
function piLabel(k, den) {
  // k·π/den
  if (k === 0) return "0";
  const g = gcd(k, den);
  const n = k / g;
  const d = den / g;
  const sign = n < 0 ? "−" : "";
  const a = Math.abs(n);
  const num = a === 1 ? "π" : `${a}π`;
  return sign + (d === 1 ? num : `${num}/${d}`);
}

function autoY(fns, xmin, xmax) {
  const ys = [];
  for (const { f } of fns)
    for (let i = 0; i <= 300; i++) {
      const y = f(xmin + ((xmax - xmin) * i) / 300);
      if (isFinite(y)) ys.push(y);
    }
  if (!ys.length) return [-5, 5];
  ys.sort((a, b) => a - b);
  let lo = ys[Math.floor(ys.length * 0.03)];
  let hi = ys[Math.ceil(ys.length * 0.97) - 1];
  if (lo > 0 && lo < (hi - lo) * 0.5) lo = 0;
  if (hi < 0 && -hi < (hi - lo) * 0.5) hi = 0;
  if (hi - lo < 1e-9) {
    lo -= 1;
    hi += 1;
  }
  const pad = (hi - lo) * 0.12;
  return [lo - pad, hi + pad];
}

export function renderGraph(container, g) {
  let xmin = g.xmin;
  let xmax = g.xmax;
  if (xmin === null) {
    const xs = g.points.filter((p) => p.y === 0).map((p) => p.x);
    if (xs.length) {
      const lo = Math.min(...xs, 0);
      const hi = Math.max(...xs, 0);
      const m = Math.max(2, (hi - lo) * 0.4);
      xmin = Math.max(lo - m, -100);
      xmax = Math.min(hi + m, 100);
    } else {
      xmin = -10;
      xmax = 10;
    }
  }
  const initial = { xmin, xmax };
  let [ymin, ymax] = autoY(g.fns, xmin, xmax);

  const wrap = document.createElement("div");
  wrap.className = "graph";
  const legend = document.createElement("div");
  legend.className = "legend";
  g.fns.forEach((f, i) => {
    const s = document.createElement("span");
    s.className = "lg";
    s.style.setProperty("--c", COLORS[i % COLORS.length]);
    s.innerHTML = "y = " + f.html;
    legend.appendChild(s);
  });
  wrap.appendChild(legend);
  const svg = el("svg", { viewBox: `0 0 ${W} ${H}`, role: "img", "aria-label": "함수 그래프" });
  wrap.appendChild(svg);
  const tools = document.createElement("div");
  tools.className = "tools";
  tools.innerHTML = `<button type="button" data-z="0.7" aria-label="확대">＋</button><button type="button" data-z="1.4" aria-label="축소">－</button><button type="button" data-reset>원래대로</button><span class="readout"></span>`;
  wrap.appendChild(tools);
  container.appendChild(wrap);
  const readout = tools.querySelector(".readout");

  const sx = (x) => PAD + ((x - xmin) / (xmax - xmin)) * (W - 2 * PAD);
  const sy = (y) => H - PAD - ((y - ymin) / (ymax - ymin)) * (H - 2 * PAD);
  const ix = (px) => xmin + ((px - PAD) / (W - 2 * PAD)) * (xmax - xmin);

  let hoverLayer;
  function draw() {
    svg.textContent = "";
    const grid = el("g", {}, svg);
    const sty = niceStep(ymax - ymin, 6);
    const tickY = Math.min(Math.max(sy(0) + 13, PAD + 10), H - 6);
    if (g.piTicks) {
      const { num, den } = piStep(xmax - xmin);
      const step = (num * Math.PI) / den;
      for (let k = Math.ceil(xmin / step); k * step <= xmax; k++) {
        const x = k * step;
        el("line", { x1: sx(x), x2: sx(x), y1: PAD, y2: H - PAD, class: "gl" }, grid);
        const t = el("text", { x: sx(x), y: tickY, class: "tick", "text-anchor": "middle" }, grid);
        if (k !== 0) t.textContent = piLabel(k * num, den);
      }
    } else {
      const stx = niceStep(xmax - xmin);
      for (let x = Math.ceil(xmin / stx) * stx; x <= xmax; x += stx) {
        el("line", { x1: sx(x), x2: sx(x), y1: PAD, y2: H - PAD, class: "gl" }, grid);
        const t = el("text", { x: sx(x), y: tickY, class: "tick", "text-anchor": "middle" }, grid);
        if (Math.abs(x) > stx / 2) t.textContent = fmt(x);
      }
    }
    for (let y = Math.ceil(ymin / sty) * sty; y <= ymax; y += sty) {
      el("line", { x1: PAD, x2: W - PAD, y1: sy(y), y2: sy(y), class: "gl" }, grid);
      const t = el("text", { x: Math.min(Math.max(sx(0) - 5, PAD + 22), W - 4), y: sy(y) + 3, class: "tick", "text-anchor": "end" }, grid);
      if (Math.abs(y) > sty / 2) t.textContent = fmt(y);
    }
    if (ymin < 0 && ymax > 0) el("line", { x1: PAD, x2: W - PAD, y1: sy(0), y2: sy(0), class: "ax" }, grid);
    if (xmin < 0 && xmax > 0) el("line", { x1: sx(0), x2: sx(0), y1: PAD, y2: H - PAD, class: "ax" }, grid);

    const clip = el("clipPath", { id: "c" + uid }, svg);
    el("rect", { x: PAD, y: PAD, width: W - 2 * PAD, height: H - 2 * PAD }, clip);
    const curves = el("g", { "clip-path": `url(#c${uid})` }, svg);
    const N = 700;
    const span = ymax - ymin;
    g.fns.forEach((fn, i) => {
      let d = "";
      let prev = null;
      for (let k = 0; k <= N; k++) {
        const x = xmin + ((xmax - xmin) * k) / N;
        const y = fn.f(x);
        if (!isFinite(y) || (prev !== null && Math.abs(y - prev) > span * 2)) {
          prev = isFinite(y) ? y : null;
          if (isFinite(y)) d += `M${sx(x).toFixed(1)},${clampY(sy(y))}`;
          continue;
        }
        d += `${prev === null ? "M" : "L"}${sx(x).toFixed(1)},${clampY(sy(y))}`;
        prev = y;
      }
      el("path", { d, class: "curve", stroke: COLORS[i % COLORS.length] }, curves);
    });
    for (const p of g.points) {
      if (p.x < xmin || p.x > xmax || p.y < ymin || p.y > ymax) continue;
      el("circle", { cx: sx(p.x), cy: sy(p.y), r: 4, class: "pt-dot", fill: p.kind === "ext" ? "var(--c2)" : "var(--ink)" }, svg);
      const t = el("text", { x: sx(p.x) + 6, y: sy(p.y) - 6, class: "pt-label" }, svg);
      t.textContent = p.label;
    }
    hoverLayer = el("g", {}, svg);
  }
  const clampY = (v) => Math.max(-5000, Math.min(5000, v)).toFixed(1);
  const uid = Math.random().toString(36).slice(2, 8);

  function toLocal(evt) {
    const r = svg.getBoundingClientRect();
    return [((evt.clientX - r.left) / r.width) * W, ((evt.clientY - r.top) / r.height) * H];
  }
  function hover(evt) {
    const [px] = toLocal(evt);
    hoverLayer.textContent = "";
    if (px < PAD || px > W - PAD) return;
    const x = ix(px);
    el("line", { x1: px, x2: px, y1: PAD, y2: H - PAD, class: "hover-line" }, hoverLayer);
    // 표시된 점(근·꼭짓점) 가까이면 정확한 값으로
    const near = g.points.find((p) => Math.abs(sx(p.x) - px) < 7 && p.y >= ymin && p.y <= ymax);
    if (near) {
      readout.textContent = `${near.kind === "root" ? "근" : near.kind === "ext" ? "꼭짓점(극값)" : "y절편"} ${near.label}`;
      el("circle", { cx: sx(near.x), cy: sy(near.y), r: 6, fill: "none", stroke: "var(--accent)", "stroke-width": 2 }, hoverLayer);
      return;
    }
    let xs = fmt(x);
    if (g.piTicks) {
      const k = Math.round((x / Math.PI) * 12);
      if (k !== 0 && Math.abs(sx((k * Math.PI) / 12) - px) < 4) xs = `${piLabel(k, 12)} ≈ ${fmt(x)}`;
    }
    const parts = [`x = ${xs}`];
    g.fns.forEach((fn, i) => {
      const y = fn.f(x);
      if (!isFinite(y)) return;
      parts.push(`y${g.fns.length > 1 ? i + 1 : ""} = ${fmt(y)}`);
      if (y >= ymin && y <= ymax) el("circle", { cx: px, cy: sy(y), r: 4, fill: COLORS[i % COLORS.length] }, hoverLayer);
    });
    readout.textContent = parts.join("   ");
  }
  function zoom(factor, cx = (xmin + xmax) / 2) {
    xmin = cx - (cx - xmin) * factor;
    xmax = cx + (xmax - cx) * factor;
    [ymin, ymax] = autoY(g.fns, xmin, xmax);
    draw();
  }
  let drag = null;
  svg.addEventListener("pointermove", (e) => {
    if (drag) {
      const [px, py] = toLocal(e);
      const dx = ((px - drag.px) / (W - 2 * PAD)) * (drag.xmax - drag.xmin);
      const dy = ((py - drag.py) / (H - 2 * PAD)) * (drag.ymax - drag.ymin);
      xmin = drag.xmin - dx;
      xmax = drag.xmax - dx;
      ymin = drag.ymin + dy;
      ymax = drag.ymax + dy;
      draw();
    }
    hover(e);
  });
  svg.addEventListener("pointerdown", (e) => {
    const [px, py] = toLocal(e);
    drag = { px, py, xmin, xmax, ymin, ymax };
    svg.setPointerCapture(e.pointerId);
  });
  svg.addEventListener("pointerup", () => (drag = null));
  svg.addEventListener("pointerleave", () => {
    if (hoverLayer) hoverLayer.textContent = "";
  });
  svg.addEventListener(
    "wheel",
    (e) => {
      e.preventDefault();
      const [px] = toLocal(e);
      zoom(e.deltaY > 0 ? 1.15 : 0.87, ix(px));
    },
    { passive: false },
  );
  tools.addEventListener("click", (e) => {
    e.stopPropagation();
    const b = e.target.closest("button");
    if (!b) return;
    if (b.dataset.z) zoom(Number(b.dataset.z));
    if (b.hasAttribute("data-reset")) {
      ({ xmin, xmax } = initial);
      [ymin, ymax] = autoY(g.fns, xmin, xmax);
      draw();
    }
  });
  wrap.addEventListener("click", (e) => e.stopPropagation());
  draw();
}
