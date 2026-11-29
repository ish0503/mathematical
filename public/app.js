import { run } from "./engine/interpreter.js";
import { EXAMPLES } from "./examples.js";
import { renderGraph } from "./graph.js";

const $ = (s) => document.querySelector(s);
const src = $("#src");
const out = $("#out");
const gutter = $("#gutter");
const STORE = "mathnote:v1";

const KEYS = ["²", "³", "√", "π", "·", "÷", "≤", "≥", "≠", "|x|", "n!"];
const KEY_INSERT = { "|x|": "|", "n!": "!" };

// ---------- 저장 / 공유 ----------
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

function initialCode() {
  const m = /[#&]c=([^&]+)/.exec(location.hash);
  if (m) {
    try {
      return b64dec(m[1]);
    } catch {
      /* 잘못된 링크 */
    }
  }
  return safeGet(STORE) ?? EXAMPLES[0].code;
}

// ---------- 예제 / 기호 ----------
const sel = $("#examples");
sel.innerHTML = `<option value="">예제 불러오기…</option>` + EXAMPLES.map((e, i) => `<option value="${i}">${e.title}</option>`).join("");
sel.addEventListener("change", () => {
  if (sel.value === "") return;
  src.value = EXAMPLES[Number(sel.value)].code;
  sel.value = "";
  update(true);
  src.focus();
});

const keys = $("#keys");
for (const k of KEYS) {
  const b = document.createElement("button");
  b.type = "button";
  b.textContent = k;
  b.title = `${k} 넣기`;
  b.addEventListener("click", () => insertAtCursor(KEY_INSERT[k] ?? k));
  keys.appendChild(b);
}

function insertAtCursor(text) {
  const { selectionStart: a, selectionEnd: b, value } = src;
  src.value = value.slice(0, a) + text + value.slice(b);
  src.selectionStart = src.selectionEnd = a + text.length;
  src.focus();
  update();
}

$("#helpBtn").addEventListener("click", (e) => {
  const h = $("#help");
  h.hidden = !h.hidden;
  e.currentTarget.setAttribute("aria-expanded", String(!h.hidden));
});

$("#share").addEventListener("click", async (e) => {
  const url = `${location.origin}${location.pathname}#c=${b64enc(src.value)}`;
  history.replaceState(null, "", url);
  const btn = e.currentTarget;
  try {
    await navigator.clipboard.writeText(url);
    btn.textContent = "복사했어요!";
  } catch {
    btn.textContent = "주소창의 링크를 복사하세요";
  }
  setTimeout(() => (btn.textContent = "링크 복사"), 1800);
});

// ---------- 편집기 ----------
src.addEventListener("keydown", (e) => {
  if (e.key === "Tab") {
    e.preventDefault();
    insertAtCursor("  ");
  }
  if (e.key === "Enter") {
    // 들여쓰기 유지
    const { selectionStart: a, value } = src;
    const lineStart = value.lastIndexOf("\n", a - 1) + 1;
    const indent = /^\s*/.exec(value.slice(lineStart, a))[0];
    if (indent) {
      e.preventDefault();
      insertAtCursor("\n" + indent);
    }
  }
});
src.addEventListener("scroll", () => (gutter.scrollTop = src.scrollTop));
src.addEventListener("keyup", markCurrentLine);
src.addEventListener("click", markCurrentLine);

let errLines = new Set();
function renderGutter() {
  const n = src.value.split("\n").length;
  const cur = src.value.slice(0, src.selectionStart).split("\n").length;
  let html = "";
  for (let i = 1; i <= n; i++) html += `<span class="${i === cur ? "on" : ""}">${errLines.has(i) ? "●" : ""}${i}</span>\n`;
  gutter.innerHTML = html;
  gutter.scrollTop = src.scrollTop;
}
function markCurrentLine() {
  renderGutter();
}

function goToLine(line) {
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
  src.value = lines.join("\n");
  update(true);
}

// ---------- 결과 그리기 ----------
const STATUS_LABEL = { ok: "맞아요", warn: "확인 필요", err: "문제 있음", info: "정보" };
const KIND_LABEL = {
  define: "정의",
  compute: "계산",
  expand: "전개",
  factor: "인수분해",
  primefactor: "소인수분해",
  solve: "풀기",
  diff: "미분",
  check: "확인",
  proof: "증명",
  theorem: "정리",
  plot: "그래프",
  error: "오류",
  info: "안내",
};

function esc(s) {
  return String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
}

function renderResults(results) {
  out.textContent = "";
  errLines = new Set(results.filter((r) => r.status === "err").map((r) => r.errLine || r.line));
  if (!results.length) {
    out.innerHTML = `<div class="empty">왼쪽에 식을 써 보세요. 예: <code>계산 1/2 + 1/3</code><br>막히면 위의 <b>예제</b>나 <b>도움말</b>을 눌러 보세요.</div>`;
  }
  for (const r of results) {
    const card = document.createElement("article");
    card.className = `card ${r.status}`;
    const lines = r.endLine > r.line ? `${r.line}–${r.endLine}줄` : `${r.line}줄`;
    let html = `<div class="meta"><span class="badge">${KIND_LABEL[r.kind] || r.kind}</span><span>${lines}</span><span class="badge st">${STATUS_LABEL[r.status]}</span></div>`;
    html += `<div class="title">${r.title}</div>`;
    if (r.kind === "error" && r.code && typeof r.pos === "number") {
      // 오류 위치 표시: 원래 줄에서 식이 시작하는 위치를 찾아 화살표
      const raw = src.value.split("\n")[r.line - 1] || r.code;
      html += `<div class="caret">${esc(raw)}</div>`;
    }
    if (r.steps && r.steps.length) {
      html += `<ol class="steps">${r.steps
        .map(
          (s) =>
            `<li class="step ${s.status}"><span class="ex">${s.html}</span>${s.reason ? `<span class="why">${esc(s.reason)}</span>` : ""}${s.how ? `<span class="why">(${esc(s.how)})</span>` : ""}${s.hint ? `<span class="bad">${s.hint}</span>` : ""}${s.state ? `<span class="state">${s.state}</span>` : ""}</li>`,
        )
        .join("")}</ol>`;
    }
    if (r.body.length) html += `<div class="body">${r.body.map((b) => `<p>${b}</p>`).join("")}</div>`;
    if (r.hint) html += `<div class="hint">💡 ${esc(r.hint)}</div>`;
    if (r.code) {
      html += `<div class="code-box"><pre>${esc(r.code)}</pre><button type="button" class="primary" data-insert>이 증명을 노트에 넣기</button></div>`;
    }
    card.innerHTML = html;
    card.addEventListener("click", (e) => {
      if (e.target.closest("[data-insert]")) {
        e.stopPropagation();
        if (r.autoLine) replaceLines(r.autoLine, r.autoLine, r.code);
        else if (r.autoCmd) replaceLines(r.line, r.line, `정리 자동${r.line}: ${r.autoCmd}\n${r.code}`);
        return;
      }
      goToLine(r.errLine || r.line);
    });
    if (r.graph) renderGraph(card, r.graph);
    out.appendChild(card);
  }
  const n = { ok: 0, warn: 0, err: 0 };
  for (const r of results) n[r.status] = (n[r.status] || 0) + 1;
  $("#summary").textContent = results.length ? `✓ ${n.ok}  ·  ⚠ ${n.warn}  ·  ✗ ${n.err}` : "";
  renderGutter();
}

let timer = null;
function update(now = false) {
  clearTimeout(timer);
  const go = () => {
    safeSet(STORE, src.value);
    let results;
    try {
      results = run(src.value);
    } catch (e) {
      results = [{ line: 1, endLine: 1, kind: "error", status: "err", title: "예상하지 못한 오류가 났어요.", body: [esc(e.message)] }];
    }
    renderResults(results);
  };
  if (now) go();
  else timer = setTimeout(go, 250);
}
src.addEventListener("input", () => update());

src.value = initialCode();
update(true);
