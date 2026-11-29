import { run } from "./engine/interpreter.js";
import { toLean, leanWebUrl } from "./engine/lean.js";
import { EXAMPLES } from "./examples.js";
import { renderGraph } from "./graph.js";

const $ = (s) => document.querySelector(s);
const src = $("#src");
const out = $("#out");
const gutter = $("#gutter");
const blocksEl = $("#blocks");
const OLD_STORE = "mathnote:v1";
const NOTES = "mathnote:notes";
const CUR = "mathnote:current";
const VIEW = "mathnote:view";

const KEYS = ["²", "³", "√", "π", "i", "·", "÷", "≤", "≥", "≠", "→", "∞", "|x|", "n!"];
const KEY_INSERT = { "|x|": "|", "n!": "!" };

// ---------- 저장 ----------
const safeGet = (k) => {
  try {
    return localStorage.getItem(k);
  } catch {
    return null;
  }
};
const safeSet = (k, v) => {
  try {
    localStorage.setItem(k, v);
  } catch {
    /* 저장 불가 환경 */
  }
};
const b64enc = (s) => btoa(String.fromCharCode(...new TextEncoder().encode(s))).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
const b64dec = (s) => new TextDecoder().decode(Uint8Array.from(atob(s.replace(/-/g, "+").replace(/_/g, "/")), (c) => c.charCodeAt(0)));
const uid = () => Math.random().toString(36).slice(2, 9);

let notes = [];
let cur = null;
try {
  notes = JSON.parse(safeGet(NOTES) || "[]");
} catch {
  notes = [];
}
if (!Array.isArray(notes)) notes = [];
if (!notes.length) {
  const old = safeGet(OLD_STORE);
  notes.push({ id: uid(), title: old ? "내 노트" : "처음 노트", code: old ?? EXAMPLES[0].code, updated: Date.now() });
}
{
  const m = /[#&]c=([^&]+)/.exec(location.hash);
  if (m) {
    try {
      const code = b64dec(m[1]);
      const t = /[#&]t=([^&]+)/.exec(location.hash);
      const n = { id: uid(), title: t ? decodeURIComponent(t[1]) : "받은 노트", code, updated: Date.now() };
      notes.unshift(n);
      safeSet(CUR, n.id);
      history.replaceState(null, "", location.pathname);
    } catch {
      /* 잘못된 링크 */
    }
  }
}
cur = notes.find((n) => n.id === safeGet(CUR)) || notes[0];
const saveNotes = () => {
  safeSet(NOTES, JSON.stringify(notes));
  safeSet(CUR, cur.id);
};

const notesSel = $("#notes");
function renderNoteList() {
  notesSel.innerHTML = notes.map((n) => `<option value="${n.id}"${n.id === cur.id ? " selected" : ""}>${esc(n.title)}</option>`).join("");
  $("#docTitle").textContent = cur.title;
  document.title = `${cur.title} · 수학노트`;
}
notesSel.addEventListener("change", () => openNote(notesSel.value));
function openNote(id) {
  flush();
  cur = notes.find((n) => n.id === id) || notes[0];
  saveNotes();
  renderNoteList();
  loadCode(cur.code);
}
$("#newNote").addEventListener("click", () => {
  flush();
  const n = { id: uid(), title: `새 노트 ${notes.length + 1}`, code: "> # 새 노트\n> 아래에 식을 써 보세요.\n\n계산 1/2 + 1/3", updated: Date.now() };
  notes.unshift(n);
  cur = n;
  saveNotes();
  renderNoteList();
  loadCode(n.code);
});
$("#renameNote").addEventListener("click", () => {
  const t = $("#docTitle");
  if (view !== "doc") setView("doc");
  t.focus();
  document.getSelection()?.selectAllChildren(t);
});
$("#deleteNote").addEventListener("click", (e) => {
  const btn = e.currentTarget;
  // 두 번 눌러야 지워짐 (실수 방지, 브라우저 확인창은 쓰지 않음)
  if (btn.dataset.armed !== "1") {
    btn.dataset.armed = "1";
    btn.textContent = "한 번 더 누르면 지워요";
    setTimeout(() => {
      btn.dataset.armed = "";
      btn.textContent = "지우기";
    }, 2500);
    return;
  }
  btn.dataset.armed = "";
  btn.textContent = "지우기";
  notes = notes.filter((n) => n.id !== cur.id);
  if (!notes.length) notes.push({ id: uid(), title: "새 노트", code: "", updated: Date.now() });
  cur = notes[0];
  saveNotes();
  renderNoteList();
  loadCode(cur.code);
});
const docTitle = $("#docTitle");
docTitle.addEventListener("input", () => {
  cur.title = docTitle.textContent.trim() || "제목 없음";
  saveNotes();
  notesSel.querySelector(`option[value="${cur.id}"]`).textContent = cur.title;
  document.title = `${cur.title} · 수학노트`;
});
docTitle.addEventListener("keydown", (e) => {
  if (e.key === "Enter") {
    e.preventDefault();
    docTitle.blur();
  }
});

// ---------- 예제 / 기호 ----------
const sel = $("#examples");
sel.innerHTML = `<option value="">예제 불러오기…</option>` + EXAMPLES.map((e, i) => `<option value="${i}">${e.title}</option>`).join("");
sel.addEventListener("change", () => {
  if (sel.value === "") return;
  const ex = EXAMPLES[Number(sel.value)];
  sel.value = "";
  flush();
  // 예제는 새 노트로 열어서 내 노트를 덮어쓰지 않음
  const n = { id: uid(), title: ex.title.replace(/^\d+\.\s*/, ""), code: ex.code, updated: Date.now() };
  notes.unshift(n);
  cur = n;
  saveNotes();
  renderNoteList();
  loadCode(n.code);
});

const keys = $("#keys");
for (const k of KEYS) {
  const b = document.createElement("button");
  b.type = "button";
  b.textContent = k;
  b.title = `${k} 넣기`;
  b.addEventListener("mousedown", (e) => e.preventDefault());
  b.addEventListener("click", () => insertAtCursor(lastField || src, KEY_INSERT[k] ?? k));
  keys.appendChild(b);
}
let lastField = null;

function insertAtCursor(el, text) {
  const { selectionStart: a, selectionEnd: b, value } = el;
  el.value = value.slice(0, a) + text + value.slice(b);
  el.selectionStart = el.selectionEnd = a + text.length;
  el.focus();
  el.dispatchEvent(new Event("input"));
}

$("#helpBtn").addEventListener("click", (e) => {
  const h = $("#help");
  h.hidden = !h.hidden;
  e.currentTarget.setAttribute("aria-expanded", String(!h.hidden));
});

// ---------- 보기 전환 ----------
let view = safeGet(VIEW) === "split" ? "split" : "doc";
function setView(v) {
  flush();
  view = v;
  safeSet(VIEW, v);
  $("#docView").hidden = v !== "doc";
  $("#splitView").hidden = v !== "split";
  $("#viewDoc").setAttribute("aria-pressed", String(v === "doc"));
  $("#viewSplit").setAttribute("aria-pressed", String(v === "split"));
  // 기호 버튼은 지금 보이는 쪽으로 옮김
  (v === "doc" ? $("#docKeysSlot") : $("#splitKeysSlot")).appendChild($("#keys"));
  if (v === "doc") buildBlocks(src.value);
  update(true);
}
$("#viewDoc").addEventListener("click", () => setView("doc"));
$("#viewSplit").addEventListener("click", () => setView("split"));

// ---------- 나란히 보기: 편집기 ----------
function smartKeys(el) {
  el.addEventListener("keydown", (e) => {
    if (e.key === "Tab" && !e.shiftKey) {
      e.preventDefault();
      insertAtCursor(el, "  ");
    }
    if (e.key === "Enter" && !e.isComposing) {
      const { selectionStart: a, value } = el;
      const lineStart = value.lastIndexOf("\n", a - 1) + 1;
      const indent = /^\s*(> )?/.exec(value.slice(lineStart, a))[0];
      if (indent) {
        e.preventDefault();
        insertAtCursor(el, "\n" + indent);
      }
    }
  });
  el.addEventListener("focus", () => (lastField = el));
}
smartKeys(src);
src.addEventListener("scroll", () => (gutter.scrollTop = src.scrollTop));
src.addEventListener("keyup", renderGutter);
src.addEventListener("click", renderGutter);
src.addEventListener("input", () => {
  cur.code = src.value;
  update();
});

let errLines = new Set();
function renderGutter() {
  const n = src.value.split("\n").length;
  const curLine = src.value.slice(0, src.selectionStart).split("\n").length;
  let html = "";
  for (let i = 1; i <= n; i++) html += `<span class="${i === curLine ? "on" : ""}">${errLines.has(i) ? "●" : ""}${i}</span>\n`;
  gutter.innerHTML = html;
  gutter.scrollTop = src.scrollTop;
}

function goToLine(line) {
  if (view === "doc") {
    const b = blocks.find((x) => line >= x.from && line <= x.to);
    if (b && b.ta) {
      b.ta.focus();
      const lines = b.ta.value.split("\n");
      let pos = 0;
      for (let i = 0; i < line - b.from; i++) pos += lines[i].length + 1;
      b.ta.setSelectionRange(pos, pos + (lines[line - b.from] || "").length);
    }
    return;
  }
  const lines = src.value.split("\n");
  let pos = 0;
  for (let i = 0; i < line - 1; i++) pos += lines[i].length + 1;
  src.focus();
  src.setSelectionRange(pos, pos + (lines[line - 1] || "").length);
  const lh = parseFloat(getComputedStyle(src).lineHeight) || 22;
  src.scrollTop = Math.max(0, (line - 3) * lh);
  renderGutter();
}

function replaceLines(from, to, text) {
  const lines = src.value.split("\n");
  lines.splice(from - 1, to - from + 1, ...text.split("\n"));
  loadCode(lines.join("\n"));
}

// ---------- 노트 보기: 블록 ----------
// 빈 줄로 나뉜 덩어리가 블록. '> ' 로만 이루어진 블록은 글 블록.
let blocks = [];
const isTextBlock = (t) => t.split("\n").every((l) => /^\s*>/.test(l));

function splitBlocks(text) {
  const out = [];
  let buf = [];
  const push = () => {
    if (buf.length) out.push(buf.join("\n"));
    buf = [];
  };
  for (const line of text.split("\n")) {
    if (!line.trim()) push();
    else {
      // 글 줄과 식 줄이 붙어 있으면 다른 블록으로
      if (buf.length && /^\s*>/.test(buf[buf.length - 1]) !== /^\s*>/.test(line)) push();
      buf.push(line);
    }
  }
  push();
  return out;
}

function joinBlocks() {
  return blocks.map((b) => b.text).join("\n\n");
}

function computeRanges() {
  let line = 1;
  for (const b of blocks) {
    const n = b.text.split("\n").length;
    b.from = line;
    b.to = line + n - 1;
    line += n + 1;
  }
}

function autoGrow(ta) {
  ta.style.height = "auto";
  ta.style.height = ta.scrollHeight + 2 + "px";
}

function mdInline(s) {
  return esc(s)
    .replace(/`([^`]+)`/g, "<code>$1</code>")
    .replace(/\*\*([^*]+)\*\*/g, "<b>$1</b>")
    .replace(/(^|[^*])\*([^*]+)\*/g, "$1<i>$2</i>");
}
function renderProse(text) {
  const lines = text.split("\n").map((l) => l.replace(/^\s*> ?/, ""));
  let html = "";
  let list = null;
  for (const l of lines) {
    const h = /^(#{1,3})\s+(.*)$/.exec(l);
    const li = /^\s*[-*]\s+(.*)$/.exec(l);
    if (li) {
      if (!list) html += "<ul>";
      list = true;
      html += `<li>${mdInline(li[1])}</li>`;
      continue;
    }
    if (list) {
      html += "</ul>";
      list = null;
    }
    if (h) html += `<h${h[1].length + 2}>${mdInline(h[2])}</h${h[1].length + 2}>`;
    else if (l.trim()) html += `<p>${mdInline(l)}</p>`;
  }
  if (list) html += "</ul>";
  return html || `<p class="muted">(빈 글 블록)</p>`;
}

function buildBlocks(text) {
  blocks = splitBlocks(text).map((t) => ({ id: uid(), text: t }));
  // 블록 사이를 빈 줄 하나로 맞춰야 줄 번호가 결과와 맞음
  const norm = joinBlocks();
  if (norm !== text) {
    cur.code = norm;
    src.value = norm;
  }
  renderBlocks();
}

function renderBlocks(focus) {
  blocksEl.textContent = "";
  computeRanges();
  for (const b of blocks) {
    const el = document.createElement("section");
    el.className = "block";
    b.el = el;
    b.ta = null;
    const tools = `<div class="block-tools"><button type="button" data-act="up" title="위로">↑</button><button type="button" data-act="down" title="아래로">↓</button><button type="button" data-act="del" title="블록 지우기">✕</button></div>`;
    if (isTextBlock(b.text) && !(focus && focus.id === b.id)) {
      el.classList.add("text");
      el.innerHTML = `${tools}<div class="prose" tabindex="0" title="눌러서 고치기">${renderProse(b.text)}</div>`;
      const pr = el.querySelector(".prose");
      const edit = () => {
        renderBlocks({ id: b.id, pos: b.text.length });
      };
      pr.addEventListener("click", edit);
      pr.addEventListener("keydown", (e) => e.key === "Enter" && edit());
    } else {
      el.classList.add(isTextBlock(b.text) ? "text" : "code");
      el.innerHTML = `${tools}<textarea class="block-src" spellcheck="false" autocomplete="off" autocapitalize="off" aria-label="블록 ${b.from}줄"></textarea><div class="block-out"></div>`;
      const ta = el.querySelector("textarea");
      b.ta = ta;
      ta.value = b.text;
      smartKeys(ta);
      ta.addEventListener("input", () => {
        b.text = ta.value;
        autoGrow(ta);
        cur.code = joinBlocks();
        src.value = cur.code;
        update();
      });
      // 빈 줄이 생겼으면 블록을 나누고, 글 블록이면 다시 글로 보이게
      ta.addEventListener("blur", () => setTimeout(restructure, 0));
      requestAnimationFrame(() => autoGrow(ta));
      if (focus && focus.id === b.id)
        requestAnimationFrame(() => {
          ta.focus();
          const p = Math.min(focus.pos ?? ta.value.length, ta.value.length);
          ta.setSelectionRange(p, p);
        });
    }
    el.querySelector(".block-tools").addEventListener("click", (e) => {
      const act = e.target.closest("button")?.dataset.act;
      if (!act) return;
      const i = blocks.indexOf(b);
      if (act === "del") blocks.splice(i, 1);
      if (act === "up" && i > 0) [blocks[i - 1], blocks[i]] = [blocks[i], blocks[i - 1]];
      if (act === "down" && i < blocks.length - 1) [blocks[i + 1], blocks[i]] = [blocks[i], blocks[i + 1]];
      cur.code = joinBlocks();
      src.value = cur.code;
      renderBlocks();
      update(true);
    });
    blocksEl.appendChild(el);
  }
  if (!blocks.length) blocksEl.innerHTML = `<div class="empty">아래 <b>+ 식 블록</b> 을 눌러 시작해 보세요. 예: <code>계산 1/2 + 1/3</code></div>`;
  if (lastResults) renderBlockResults(lastResults);
}

function restructure() {
  const active = document.activeElement;
  const ab = blocks.find((b) => b.ta === active);
  const pos = ab ? active.selectionStart : 0;
  const text = joinBlocks();
  const newTexts = splitBlocks(text);
  const changed = newTexts.length !== blocks.length || newTexts.some((t, i) => t !== blocks[i].text);
  const needsProse = blocks.some((b) => b.ta && isTextBlock(b.text) && b.ta !== active);
  if (!changed && !needsProse) return;
  // 블록 id 를 최대한 유지
  const old = blocks;
  blocks = newTexts.map((t, i) => ({ id: old[i] && (old[i].text === t || i < old.length) ? old[i].id : uid(), text: t }));
  cur.code = joinBlocks();
  src.value = cur.code;
  renderBlocks(ab ? { id: ab.id, pos } : null);
  update(true);
}

function addBlock(text, focusPos) {
  flush();
  const b = { id: uid(), text };
  blocks.push(b);
  cur.code = joinBlocks();
  src.value = cur.code;
  renderBlocks({ id: b.id, pos: focusPos ?? text.length });
  update(true);
}
$("#addCode").addEventListener("click", () => addBlock("계산 "));
$("#addText").addEventListener("click", () => addBlock("> ", 2));

function renderBlockResults(results) {
  computeRanges();
  for (const b of blocks) {
    if (!b.el) continue;
    const box = b.el.querySelector(".block-out");
    if (!box) continue;
    box.textContent = "";
    for (const r of results.filter((r) => r.line >= b.from && r.line <= b.to)) box.appendChild(renderCard(r, true));
  }
}

// ---------- 결과 카드 ----------
const STATUS_LABEL = { ok: "맞아요", warn: "확인 필요", err: "문제 있음", info: "정보" };
const KIND_LABEL = {
  define: "정의",
  compute: "계산",
  expand: "전개",
  factor: "인수분해",
  primefactor: "소인수분해",
  solve: "풀기",
  diff: "미분",
  integral: "적분",
  limit: "극한",
  check: "확인",
  proof: "증명",
  theorem: "정리",
  plot: "그래프",
  search: "찾기",
  color: "색칠",
  error: "오류",
  info: "안내",
};
const TRUST = {
  kernel: ["커널 검증", "증명서를 작은 검증 코드(커널)가 다시 계산해서 확인했어요."],
  numeric: ["수치 확인", "여러 값을 넣어 확인했어요. 기호로 끝까지 증명한 것은 아니에요."],
};

function esc(s) {
  return String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
}

function renderCard(r, compact = false) {
  const card = document.createElement("article");
  card.className = `card ${r.status}${compact ? " compact" : ""}`;
  const lines = r.endLine > r.line ? `${r.line}–${r.endLine}줄` : `${r.line}줄`;
  const trust = r.trust && TRUST[r.trust] ? `<span class="badge trust ${r.trust}" title="${TRUST[r.trust][1]}">${TRUST[r.trust][0]}</span>` : "";
  let html = `<div class="meta"><span class="badge">${KIND_LABEL[r.kind] || r.kind}</span>${compact ? "" : `<span>${lines}</span>`}<span class="badge st">${STATUS_LABEL[r.status]}</span>${trust}</div>`;
  html += `<div class="title">${r.title}</div>`;
  if (r.kind === "error" && r.code) {
    const raw = cur.code.split("\n")[r.line - 1] || r.code;
    html += `<div class="caret">${esc(raw)}</div>`;
  }
  const hasDetail = (r.steps && r.steps.length) || r.body.length > 1;
  if (r.steps && r.steps.length) {
    html += `<ol class="steps">${r.steps
      .map(
        (s) =>
          `<li class="step ${s.status}"><span class="ex">${s.html}</span>${s.reason ? `<span class="why">${esc(s.reason)}</span>` : ""}${s.how ? `<span class="why">(${esc(s.how)})</span>` : ""}${s.hint ? `<span class="bad">${s.hint}</span>` : ""}${s.state ? `<span class="state">${s.state}</span>` : ""}</li>`,
      )
      .join("")}</ol>`;
  }
  // '답:' 은 과정을 접어 두어도 보이게
  const ansIdx = r.body.findIndex((b) => b.startsWith("<b>답:</b>"));
  if (ansIdx >= 0) html += `<div class="answer">${r.body[ansIdx]}</div>`;
  const rest = r.body.filter((_, i) => i !== ansIdx);
  if (rest.length) html += `<div class="body">${rest.map((b) => `<p>${b}</p>`).join("")}</div>`;
  if (r.hint) html += `<div class="hint">💡 ${esc(r.hint)}</div>`;
  if (r.code) html += `<div class="code-box"><pre>${esc(r.code)}</pre><button type="button" class="primary" data-insert>이 증명을 노트에 넣기</button></div>`;
  card.innerHTML = html;
  if (compact && hasDetail && r.status === "ok" && r.steps && r.steps.length > 4) card.classList.add("folded");
  card.addEventListener("click", (e) => {
    if (e.target.closest("[data-insert]")) {
      e.stopPropagation();
      flush();
      if (r.autoLine) replaceLines(r.autoLine, r.autoLine, r.code);
      else if (r.autoCmd) replaceLines(r.line, r.line, `정리 자동${r.line}: ${r.autoCmd}\n${r.code}`);
      return;
    }
    if (e.target.closest(".graph")) return;
    if (card.classList.contains("folded")) {
      card.classList.remove("folded");
      return;
    }
    goToLine(r.errLine || r.line);
  });
  if (r.graph) renderGraph(card, r.graph);
  if (r.coloring) card.appendChild(coloringSvg(r.coloring));
  return card;
}

const PALETTE = ["#e2483d", "#4f46e5", "#0f9d74", "#eab308", "#9333ea", "#ea7a16", "#0891b2", "#db2777"];
function coloringSvg({ names, edges, col }) {
  const W = 360;
  const R = 130;
  const n = names.length;
  // 모두와 이웃한 꼭짓점(바퀴의 중심)이 하나면 가운데에
  const deg = names.map((_, i) => new Set(edges.filter((e) => e.includes(i)).map((e) => e[0] + e[1] - i)).size);
  const hubs = deg.map((d, i) => (d === n - 1 && n > 3 ? i : -1)).filter((i) => i >= 0);
  const hub = hubs.length === 1 ? hubs[0] : -1;
  const ring = names.map((_, i) => i).filter((i) => i !== hub);
  const pos = [];
  ring.forEach((i, j) => (pos[i] = [W / 2 + R * Math.cos((2 * Math.PI * j) / ring.length - Math.PI / 2), W / 2 + R * Math.sin((2 * Math.PI * j) / ring.length - Math.PI / 2)]));
  if (hub >= 0) pos[hub] = [W / 2, W / 2];
  let s = `<svg class="coloring" viewBox="0 0 ${W} ${W}" role="img" aria-label="그래프 색칠">`;
  for (const [a, b] of edges) s += `<line x1="${pos[a][0]}" y1="${pos[a][1]}" x2="${pos[b][0]}" y2="${pos[b][1]}" class="ce"/>`;
  names.forEach((nm, i) => {
    const fill = col ? PALETTE[col[i] % PALETTE.length] : "var(--code-bg)";
    s += `<circle cx="${pos[i][0]}" cy="${pos[i][1]}" r="16" fill="${fill}" class="cv"/><text x="${pos[i][0]}" y="${pos[i][1] + 4}" text-anchor="middle" class="ct">${esc(nm.slice(0, 3))}</text>`;
  });
  const d = document.createElement("div");
  d.innerHTML = s + "</svg>";
  return d.firstChild;
}

function renderResults(results) {
  lastResults = results;
  errLines = new Set(results.filter((r) => r.status === "err").map((r) => r.errLine || r.line));
  const n = { ok: 0, warn: 0, err: 0 };
  for (const r of results) n[r.status] = (n[r.status] || 0) + 1;
  const sum = results.length ? `✓ ${n.ok}  ·  ⚠ ${n.warn}  ·  ✗ ${n.err}` : "";
  $("#summary").textContent = sum;
  $("#docSummary").textContent = sum;
  if (view === "doc") {
    renderBlockResults(results);
    return;
  }
  out.textContent = "";
  if (!results.length) {
    out.innerHTML = `<div class="empty">왼쪽에 식을 써 보세요. 예: <code>계산 1/2 + 1/3</code><br>막히면 위의 <b>예제</b>나 <b>도움말</b>을 눌러 보세요.</div>`;
  }
  for (const r of results) out.appendChild(renderCard(r));
  renderGutter();
}

// ---------- 실행 ----------
let lastResults = null;
let timer = null;
function compute() {
  cur.updated = Date.now();
  saveNotes();
  let results;
  try {
    results = run(cur.code);
  } catch (e) {
    results = [{ line: 1, endLine: 1, kind: "error", status: "err", title: "예상하지 못한 오류가 났어요.", body: [esc(e.message)] }];
  }
  renderResults(results);
}
function update(now = false) {
  clearTimeout(timer);
  timer = null;
  if (now) compute();
  else timer = setTimeout(() => ((timer = null), compute()), 250);
}
function flush() {
  if (timer) update(true);
}
function loadCode(code) {
  cur.code = code;
  src.value = code;
  if (view === "doc") buildBlocks(code);
  update(true);
}

// ---------- 내보내기 ----------
function htmlToText(h) {
  const d = document.createElement("div");
  d.innerHTML = String(h)
    .replace(/<sup>(.*?)<\/sup>/g, "^($1)")
    .replace(/<sub>(.*?)<\/sub>/g, "_($1)")
    .replace(/<span class="frac"><span>(.*?)<\/span><span>(.*?)<\/span><\/span>/g, "($1)/($2)")
    .replace(/<br\s*\/?>/g, "\n");
  return d.textContent.replace(/\^\((\w)\)/g, "^$1");
}

function toMarkdown() {
  flush();
  const res = lastResults || run(cur.code);
  const parts = [`# ${cur.title}`, ""];
  let line = 1;
  for (const t of splitBlocks(cur.code)) {
    const n = t.split("\n").length;
    const from = line;
    const to = line + n - 1;
    line += n + 1;
    if (isTextBlock(t)) {
      parts.push(t.split("\n").map((l) => l.replace(/^\s*> ?/, "")).join("\n"), "");
      continue;
    }
    parts.push("```", t, "```", "");
    for (const r of res.filter((r) => r.line >= from && r.line <= to)) {
      const mark = r.status === "ok" ? "✓" : r.status === "warn" ? "⚠" : "✗";
      const tr = r.trust === "kernel" ? " _(커널 검증)_" : r.trust === "numeric" ? " _(수치 확인)_" : "";
      parts.push(`> ${mark} ${htmlToText(r.title)}${tr}`);
      for (const s of r.steps || []) parts.push(`>   - ${htmlToText(s.html)}${s.reason ? ` — ${s.reason}` : ""}`);
      for (const b of r.body) parts.push(`>   ${htmlToText(b).replace(/\n/g, "\n>   ")}`);
      parts.push("");
    }
  }
  parts.push("---", "수학노트에서 내보냄");
  return parts.join("\n");
}

function download(name, text, type) {
  const blob = new Blob([text], { type });
  const a = document.createElement("a");
  a.href = URL.createObjectURL(blob);
  a.download = name;
  document.body.appendChild(a);
  a.click();
  setTimeout(() => {
    URL.revokeObjectURL(a.href);
    a.remove();
  }, 500);
}
const fileName = (ext) => (cur.title || "수학노트").replace(/[\\/:*?"<>|]+/g, "_").slice(0, 60) + ext;

const leanDlg = $("#leanDlg");
let leanCode = "";
function showLean() {
  flush();
  const res = lastResults || run(cur.code);
  const { code, sorries } = toLean(res, { title: cur.title });
  leanCode = code;
  $("#leanCode").textContent = code;
  $("#leanOpen").href = leanWebUrl(code);
  $("#leanNote").textContent =
    "Mathlib 을 쓰는 Lean 4 코드예요. 수학노트가 찾은 증명서(가정의 결합 계수, 제곱합)를 전술의 힌트로 옮겼어요." +
    (sorries ? ` 자동으로 옮기지 못한 ${sorries}곳은 sorry 로 남겼어요.` : "");
  if (leanDlg.showModal) leanDlg.showModal();
  else leanDlg.setAttribute("open", "");
}
leanDlg.addEventListener("click", (e) => {
  if (e.target === leanDlg || e.target.closest("[data-close]")) leanDlg.close ? leanDlg.close() : leanDlg.removeAttribute("open");
});
$("#leanCopy").addEventListener("click", async (e) => {
  const btn = e.currentTarget;
  try {
    await navigator.clipboard.writeText(leanCode);
    btn.textContent = "복사했어요!";
  } catch {
    btn.textContent = "직접 선택해서 복사하세요";
  }
  setTimeout(() => (btn.textContent = "코드 복사"), 1800);
});
$("#leanSave").addEventListener("click", () => download(fileName(".lean"), leanCode, "text/plain"));

const exportSel = $("#exportSel");
exportSel.addEventListener("change", async () => {
  const v = exportSel.value;
  exportSel.value = "";
  if (v === "md") download(fileName(".md"), toMarkdown(), "text/markdown");
  if (v === "lean") showLean();
  if (v === "print") {
    if (view !== "doc") setView("doc");
    setTimeout(() => window.print(), 50);
  }
  if (v === "link") {
    flush();
    const url = `${location.origin}${location.pathname}#c=${b64enc(cur.code)}&t=${encodeURIComponent(cur.title)}`;
    try {
      await navigator.clipboard.writeText(url);
      toast("링크를 복사했어요. 받은 사람은 새 노트로 열어요.");
    } catch {
      history.replaceState(null, "", url);
      toast("주소창의 링크를 복사하세요.");
    }
  }
});

function toast(msg) {
  let t = $("#toast");
  if (!t) {
    t = document.createElement("div");
    t.id = "toast";
    t.className = "toast";
    t.setAttribute("role", "status");
    document.body.appendChild(t);
  }
  t.textContent = msg;
  t.classList.add("on");
  clearTimeout(t._h);
  t._h = setTimeout(() => t.classList.remove("on"), 2200);
}

// ---------- 시작 ----------
renderNoteList();
src.value = cur.code;
setView(view);
