// 사용자가 쓴 글(여러 줄)을 한 줄씩 읽고 실행합니다.
import { Q, MathError, primeFactors, setDeadline, checkTime } from "./rational.js";
import { parse, splitTopLevel, BUILTIN_FUNCS, CONSTANTS } from "./parser.js";
import { toAlg, evalNum, makeScope, derivRF, hasImag } from "./algebra.js";
import { toHtml, toText, rfHtml, rfText, rfToAst, fmtNum } from "./printer.js";
import { factorPoly, factorAst, solveEquations, rootHtml, solveUni } from "./solve.js";
import { toCoeffArray, fromCoeffArray, isAtom, RF, atoms } from "./poly.js";
import { antiderivative, definite, simpson, limit, substRF } from "./integrate.js";
import { solveAny, solveIneqOneVar, generalHtml, generalText, generalInRange, hasVAtoms } from "./solve-ext.js";
const atomInfo = (v) => atoms.get(v);
import {
  checkEqual,
  buildHyps,
  autoProveEq,
  autoProveIneq,
  arithmeticSteps,
  unfoldAst,
  usesDefs,
  substAst,
  findCounterexample,
  valsHtml,
  proveNonneg,
  proveNonnegCases,
  NO_HYPS,
} from "./prove.js";

const KEYWORDS = [
  ["define", ["정의", "def", "define"]],
  ["compute", ["계산", "eval", "calc", "compute", "값"]],
  ["expand", ["전개", "expand", "간단히", "simplify"]],
  ["primefactor", ["소인수분해", "primefactor", "primes"]],
  ["factor", ["인수분해", "factor"]],
  ["solve", ["풀기", "풀어", "solve"]],
  ["diff", ["미분", "diff", "derivative"]],
  ["integral", ["적분", "integral", "integrate", "∫"]],
  ["limit", ["극한", "lim", "limit"]],
  ["check", ["확인", "check", "참거짓"]],
  ["autoprove", ["자동증명", "증명해", "prove"]],
  ["theorem", ["정리", "theorem", "lemma", "명제", "보조정리"]],
  ["plot", ["그래프", "plot", "graph", "그려"]],
  ["search", ["찾기", "search", "반례찾기"]],
  ["color", ["색칠", "color", "coloring"]],
  ["assume", ["가정", "assume", "given"]],
  ["case", ["경우", "case"]],
  ["induction", ["귀납법", "induction"]],
  ["let", ["놓기", "let", "take"]],
  ["proof", ["증명", "proof"]],
  ["end", ["끝", "qed", "end", "∎", "증명끝"]],
];

function splitKeyword(line) {
  const m = /^([^\s:(]+)\s*:?\s*(.*)$/s.exec(line);
  if (!m) return [null, line];
  const word = m[1];
  for (const [kind, words] of KEYWORDS) if (words.includes(word) || words.includes(word.toLowerCase())) return [kind, m[2].trim()];
  return [null, line];
}

function stripComment(raw) {
  // '#' 또는 '//' 뒤는 설명(주석)
  let s = raw;
  let note = null;
  const i = s.search(/#|\/\//);
  if (i >= 0) {
    note = s.slice(i).replace(/^(#|\/\/)\s*/, "").trim() || null;
    s = s.slice(0, i);
  }
  if (/^\s*--/.test(s)) return { code: "", note: s.replace(/^\s*--\s*/, "") };
  return { code: s.trim(), note };
}

const Vh = (v) => toHtml({ type: "var", name: v });

/** 결과 하나 */
function result(line, kind, status, title, extra = {}) {
  return { line, endLine: line, kind, status, title, body: [], ...extra };
}

export function run(source, options = {}) {
  // 호출 단위 계산 예산. 기본값은 기존 UI 동작과 동일합니다.
  const statementTimeLimitMs = Number.isFinite(options.statementTimeLimitMs)
    ? Math.max(50, Math.min(10000, Math.floor(options.statementTimeLimitMs)))
    : 3000;
  const totalTimeLimitMs = Number.isFinite(options.totalTimeLimitMs)
    ? Math.max(100, Math.min(60000, Math.floor(options.totalTimeLimitMs)))
    : 12000;
  const lines = source.split(/\r?\n/);
  const defs = new Map();
  const theorems = new Map();
  const scope = makeScope(defs);
  const out = [];
  const pctx = {
    isFunction: (n) => defs.has(n) && defs.get(n).params.length > 0,
    isKnown: (n) => defs.has(n),
  };
  const P = (src, extraKnown) =>
    parse(src, extraKnown ? { isFunction: pctx.isFunction, isKnown: (n) => pctx.isKnown(n) || extraKnown.has(n) } : pctx);

  const startedAt = Date.now();
  let i = 0;
  while (i < lines.length) {
    const lineNo = i + 1;
    if (/^\s*>/.test(lines[i])) {
      // '> ' 로 시작하는 줄은 글(설명) 블록
      i++;
      continue;
    }
    const { code, note } = stripComment(lines[i]);
    i++;
    if (!code) continue;
    let [kind, rest] = splitKeyword(code);
    scope.conds = new Map();
    // 한 문장은 최대 3초, 노트 전체는 최대 12초 (브라우저가 굳지 않게)
    if (Date.now() - startedAt > totalTimeLimitMs) {
      out.push(result(lineNo, "info", "warn", "앞의 계산이 오래 걸려서 이 줄은 건너뛰었어요."));
      continue;
    }
    setDeadline(statementTimeLimitMs);
    const before = out.length;
    try {
      if (!kind) {
        // 키워드 없이: f(x) := ..., 등식/부등식은 확인, 나머지는 계산
        if (/^[^=]*:=/.test(code)) {
          kind = "define";
          rest = code.replace(":=", "=");
        } else {
          const ast = P(code);
          kind = ast.type === "rel" || ast.type === "and" ? "check" : "compute";
        }
      }
      switch (kind) {
        case "define":
          out.push(doDefine(lineNo, rest, defs, scope, P));
          break;
        case "compute":
          out.push(doCompute(lineNo, rest, scope, P));
          break;
        case "expand":
          out.push(doExpand(lineNo, rest, scope, P));
          break;
        case "factor":
          out.push(doFactor(lineNo, rest, scope, P));
          break;
        case "primefactor":
          out.push(doPrimeFactor(lineNo, rest, scope, P));
          break;
        case "solve":
          out.push(doSolve(lineNo, rest, scope, P));
          break;
        case "diff":
          out.push(doDiff(lineNo, rest, scope, P));
          break;
        case "integral":
          out.push(doIntegral(lineNo, rest, scope, P));
          break;
        case "limit":
          out.push(doLimit(lineNo, rest, scope, P));
          break;
        case "check":
          out.push(doCheck(lineNo, rest, scope, P));
          break;
        case "autoprove": {
          // 자동증명 x > 0 ⇒ x + 1/x ≥ 2 (또는 '이면')
          let goalSrc = rest;
          let inlineHyps = [];
          const im = /^(.+?)\s*(?:⇒|=>|⟹|→\s*증명|이면)\s*(.+)$/s.exec(rest);
          if (im && !EXISTS_RE.test(rest.trim())) {
            goalSrc = im[2];
            for (const hs of splitTopLevel(im[1])) {
              const h = P(hs);
              for (const x of h.type === "and" ? h.parts : [h]) {
                if (x.type !== "rel") throw new MathError("⇒ 앞에는 가정(등식이나 부등식)을 써 주세요.", "예: 자동증명 x > 0 ⇒ x + 1/x ≥ 2");
                inlineHyps.push(x);
              }
            }
          }
          const r = doAutoProve(lineNo, parseStatement(goalSrc, P), scope, P, inlineHyps, null, theorems);
          r.autoCmd = rest;
          out.push(r);
          break;
        }
        case "plot":
          out.push(doPlot(lineNo, rest, scope, P, defs));
          break;
        case "search":
          out.push(doSearch(lineNo, rest, scope, P));
          break;
        case "color":
          out.push(doColor(lineNo, rest));
          break;
        case "theorem": {
          const r = doTheorem(lineNo, rest, lines, i, scope, P, theorems);
          i = r.next;
          out.push(r.result);
          break;
        }
        case "assume":
          out.push(result(lineNo, "info", "warn", "가정은 정리 바로 아래에 써야 해요.", { hint: "예:\n정리 예: x + 1 = 3\n가정 x = 2\n증명 자동" }));
          break;
        case "proof":
          out.push(result(lineNo, "info", "warn", "무엇을 증명할지 먼저 '정리 이름: 식' 으로 써 주세요."));
          break;
        case "case":
        case "induction":
        case "let":
          out.push(result(lineNo, "info", "warn", "'경우', '귀납법', '놓기' 는 증명 안에서 써요."));
          break;
        case "end":
          out.push(result(lineNo, "info", "warn", "'끝' 앞에 시작한 증명이 없어요."));
          break;
      }
    } catch (e) {
      out.push(errorResult(lineNo, e, code));
    }
    // 정의역 조건 붙이기
    for (const r of out.slice(before)) {
      if (r.status === "err" || ["solve", "plot", "primefactor", "info"].includes(r.kind)) continue;
      const conds = [...scope.conds.values()].filter((c) => !discharged(c, r.H || NO_HYPS));
      if (!conds.length) continue;
      r.conds = conds.map(condText);
      r.body.push(`<span class="cond">단, ${r.conds.join(", ")} 일 때</span>`);
      if (r.kind === "proof" || r.kind === "check") r.body.push("(식에 분모·근호·로그가 있어서, 이 조건에서만 성립해요.)");
    }
    for (const r of out.slice(before)) delete r.H;
  }
  setDeadline(null);
  return out;
}

function discharged(c, H) {
  try {
    if (c.op === "≥") return proveNonneg(c.rf, false, H).ok;
    if (c.op === ">") return proveNonneg(c.rf, true, H).ok;
    // ≠ 0: 가정에 있거나, 항상 양수/음수
    const P = c.rf.num;
    for (const n of H.neqs) {
      const q = new RF(n).div(new RF(P));
      if (q.isConst()) return true;
    }
    return proveNonneg(c.rf, true, H).ok || proveNonneg(c.rf.neg(), true, H).ok;
  } catch {
    return false;
  }
}

function condText(c) {
  const rf = c.rf;
  const vars = [...rf.vars()];
  if (rf.isPoly() && vars.length === 1 && rf.num.degreeIn(vars[0]) === 1 && [...rf.num.vars(true)].length === 1) {
    const [c0, c1] = rf.num.coeffsIn(vars[0]).map((p) => p.constValue());
    const val = c0.neg().div(c1);
    let op = c.op;
    if (c1.sign() < 0 && op !== "≠") op = op === "≥" ? "≤" : "&lt;";
    return `${Vh(vars[0])} ${op === ">" ? "&gt;" : op} ${rfHtml(RF.const(val))}`;
  }
  return `${rfHtml(rf)} ${c.op === ">" ? "&gt;" : c.op} 0`;
}

function errorResult(line, e, code) {
  if (!(e instanceof MathError)) {
    console.error(e);
    return result(line, "error", "err", "알 수 없는 문제가 생겼어요.", { hint: String(e && e.message) });
  }
  return result(line, "error", "err", e.message, { hint: e.hint, pos: e.pos, code });
}

// ---------- 정의 ----------
function doDefine(line, rest, defs, scope, P) {
  const m = /^([A-Za-z_Ͱ-Ͽ가-힣][A-Za-z0-9_'Ͱ-Ͽ가-힣]*)\s*(?:\(([^)]*)\))?\s*=\s*(.+)$/s.exec(rest);
  if (!m) throw new MathError("정의는 '정의 이름 = 식' 또는 '정의 f(x) = 식' 모양으로 써 주세요.", "예: 정의 f(x) = x^2 + 1");
  const [, name, paramStr, bodySrc] = m;
  if (name in BUILTIN_FUNCS || name in CONSTANTS) throw new MathError(`'${name}' 는 이미 있는 이름이라 다시 정의할 수 없어요.`);
  const params = paramStr === undefined ? [] : splitTopLevel(paramStr).map((s) => s.trim());
  for (const p of params) if (!/^[A-Za-zͰ-Ͽ가-힣][A-Za-z0-9_']*$/.test(p)) throw new MathError(`'${p}' 는 변수 이름으로 쓸 수 없어요.`);
  const body = P(bodySrc, new Set(params));
  const prev = defs.get(name);
  // 본문이 잘 계산되는지 미리 확인 (자기 자신을 부르면 순환)
  const tmp = new Map(defs);
  tmp.delete(name);
  const alg = toAlg(body, { ...scope, defs: tmp, subst: new Map() });
  defs.set(name, { params, body, src: bodySrc });
  const head = params.length ? `${toHtml({ type: "call", name, args: params.map((p) => ({ type: "var", name: p })) })}` : Vh(name);
  const r = result(line, "define", "ok", `${head} = ${toHtml(body)}`);
  r.body.push(prev ? "이전 정의를 새 정의로 바꿨어요." : params.length ? `함수 ${Vh(name)} 를 정의했어요.` : `${Vh(name)} 를 정의했어요.`);
  r.lean = { def: { name, params, body } };
  if (toText(rfToAst(alg)) !== toText(body)) r.body.push(`정리하면 ${head} = ${rfHtml(alg)}`);
  if (!params.length && alg.isConst() && !alg.constValue().isInt()) r.body.push(`≈ ${fmtNum(alg.constValue().toNumber())}`);
  return r;
}

// ---------- 계산 ----------
function parseAssignments(parts, P) {
  const map = new Map();
  for (const a of parts) {
    const m = /^([A-Za-zͰ-Ͽ가-힣][A-Za-z0-9_']*)\s*=\s*(.+)$/.exec(a);
    if (!m) throw new MathError(`'${a}' 를 이해하지 못했어요.`, "값을 넣으려면 '계산 식, x = 3' 처럼 써 주세요.");
    map.set(m[1], P(m[2]));
  }
  return map;
}

function doCompute(line, rest, scope, P) {
  const parts = splitTopLevel(rest);
  if (!parts.length) throw new MathError("계산할 식을 써 주세요.");
  let ast = P(parts[0]);
  if (ast.type === "rel" || ast.type === "and") return doCheck(line, parts[0], scope, P);
  const assigns = parseAssignments(parts.slice(1), P);
  const r = result(line, "compute", "ok", "");
  let shown = ast;
  const chain = [ast];
  if (usesDefs(ast, scope.defs)) {
    shown = unfoldAst(ast, scope.defs);
    while (shown.type === "paren") shown = shown.arg;
    chain.push(shown);
  }
  if (assigns.size) {
    shown = substAst(shown, assigns);
    chain.push(shown);
  }
  let value;
  try {
    const sub = new Map();
    for (const [k, v] of assigns) sub.set(k, toAlg(v, scope));
    value = toAlg(shown, { ...scope, subst: sub });
  } catch (e) {
    // 기호로 안 되면 숫자로
    if (/0으로|정의되지 않|순환/.test(e.message)) throw e;
    const vals = {};
    for (const [k, v] of assigns) vals[k] = evalNum(v, scope);
    let x;
    try {
      x = evalNum(ast, scope, vals);
    } catch {
      throw e;
    }
    if (!isFinite(x)) throw e;
    r.title = `${toHtml(ast)} ≈ ${fmtNum(x)}`;
    r.body.push("정확한 값 대신 근삿값으로 계산했어요.");
    r.text = fmtNum(x);
    return r;
  }
  // 숫자 계산이면 과정 보여주기
  const steps = value.vars().size === 0 ? arithmeticSteps(shown, scope) : [shown];
  for (const s of steps.slice(1)) chain.push(s);
  const finalAst = rfToAst(value);
  if (toText(chain[chain.length - 1]) !== toText(finalAst)) chain.push(finalAst);
  const uniq = [];
  for (const c of chain) if (!uniq.length || toText(uniq[uniq.length - 1]) !== toText(c)) uniq.push(c);
  r.title = uniq.map(toHtml).join(" = ");
  if (uniq.length > 3) {
    r.title = `${toHtml(uniq[0])} = ${toHtml(uniq[uniq.length - 1])}`;
    r.steps = uniq.slice(1).map((a) => ({ html: "= " + toHtml(a), status: "ok" }));
  }
  r.text = rfText(value);
  r.lean = { compute: { ast: shown, value, assigns: assigns.size } };
  const vars = [...value.vars()].filter((v) => v !== "π" && v !== "e" && v !== "ⅈ");
  if (!vars.length) {
    const x = value.evalNum({});
    if (!(value.isConst() && value.constValue().isInt()) && isFinite(x)) r.title += ` <span class="approx">≈ ${fmtNum(x)}</span>`;
  } else {
    r.body.push(`아직 ${vars.map(Vh).join(", ")} 의 값을 모르니 식으로 정리했어요. 값을 넣으려면: <code>계산 ${escapeHtml(parts[0])}, ${vars[0]} = 2</code>`);
  }
  return r;
}

const escapeHtml = (s) => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");

function doExpand(line, rest, scope, P) {
  const ast = P(rest);
  const v = toAlg(ast, scope);
  const r = result(line, "expand", "ok", `${toHtml(ast)} = ${rfHtml(v)}`);
  r.text = rfText(v);
  return r;
}

function doFactor(line, rest, scope, P) {
  const ast = P(rest);
  const v = toAlg(ast, scope);
  if (!v.isPoly()) {
    const fn = factorPoly(v.num);
    const fd = factorPoly(v.den);
    const r = result(line, "factor", "ok", `${toHtml(ast)} = ${toHtml({ type: "bin", op: "/", left: factorAst(fn), right: factorAst(fd) })}`);
    r.text = toText(factorAst(fn)) + " / " + toText(factorAst(fd));
    return r;
  }
  const fz = factorPoly(v.num);
  const fa = factorAst(fz);
  const r = result(line, "factor", "ok", `${toHtml(ast)} = ${toHtml(fa)}`);
  r.text = toText(fa);
  if (fz.factors.length <= 1 && fz.content.isOne()) r.body.push("유리수 범위에서는 더 이상 인수분해되지 않아요.");
  // 검산
  const back = toAlg(fa, scope);
  if (checkEqual(back, v).ok) r.body.push("✓ 다시 전개하면 원래 식이 돼요.");
  return r;
}

function doPrimeFactor(line, rest, scope, P) {
  const v = toAlg(P(rest), scope);
  if (!v.isConst() || !v.constValue().isInt()) throw new MathError("소인수분해는 정수에만 할 수 있어요.");
  const n = v.constValue().n;
  if (n === 0n || n === 1n || n === -1n) return result(line, "primefactor", "ok", `${n} 는 소인수분해할 수 없어요.`);
  const pf = primeFactors(n);
  const html = (n < 0n ? "−" : "") + pf.map(([p, k]) => (k > 1 ? `${p}<sup>${k}</sup>` : `${p}`)).join(" × ");
  const r = result(line, "primefactor", "ok", `${n} = ${html}`);
  if (pf.length === 1 && pf[0][1] === 1) r.body.push(`${n < 0n ? -n : n} 는 소수예요.`);
  r.text = pf.map(([p, k]) => (k > 1 ? `${p}^${k}` : `${p}`)).join("*");
  return r;
}

// ---------- 풀기 ----------
const stripTags = (h) => String(h).replace(/<[^>]+>/g, "").replace(/&lt;/g, "<").replace(/&gt;/g, ">").replace(/&amp;/g, "&");

function doSolve(line, rest, scope, P) {
  let hint = null;
  const hm = /^([A-Za-zͰ-Ͽ])\s*(?:에\s*대해|:)\s*(.+)$/s.exec(rest);
  if (hm) {
    hint = hm[1];
    rest = hm[2];
  }
  let parts = splitTopLevel(rest);
  if (!parts.length) throw new MathError("풀 방정식을 써 주세요.", "예: 풀기 x^2 - 5x + 6 = 0");
  // 끝에 범위: , x = 0..10
  let range = null;
  const rm = /^\s*([A-Za-zͰ-Ͽ])\s*=\s*(.+?)\s*\.\.\s*(.+?)\s*$/.exec(parts[parts.length - 1]);
  if (rm && parts.length > 1) {
    const loRF = toAlg(P(rm[2]), scope);
    const hiRF = toAlg(P(rm[3]), scope);
    const lo = loRF.evalNum({});
    const hi = hiRF.evalNum({});
    if (!(lo < hi)) throw new MathError("범위는 작은 수..큰 수 로 써 주세요.", "예: 풀기 x - cos(x) = 0, x = 0..5");
    range = { v: rm[1], lo, hi, loRF, hiRF };
    if (!hint) hint = rm[1];
    parts = parts.slice(0, -1);
  }
  const sc = { ...scope, conds: new Map() };
  const items = [];
  for (const s of parts) {
    const ast = P(s);
    const rels = ast.type === "and" ? ast.parts : [ast];
    for (const a of rels) {
      if (a.type !== "rel") items.push({ ast: { type: "rel", op: "=", left: a, right: { type: "num", value: Q.ZERO } } });
      else items.push({ ast: a });
    }
  }
  for (const e of items) {
    e.left = toAlg(e.ast.left, sc);
    e.right = toAlg(e.ast.right, sc);
    if (hasImag(e.left.sub(e.right)) && e.ast.op !== "=") throw new MathError("허수 i 가 남아 있는 식은 크기를 비교할 수 없어요.");
  }
  const conds = [...sc.conds.values()];
  const title = parts.map((s) => toHtml(P(s))).join(", ");
  const varsOf = (rf) => [...rf.vars()].filter((w) => w !== "π" && w !== "e" && w !== "ⅈ");
  // ----- 부등식 -----
  if (items.some((e) => e.ast.op !== "=")) {
    const vs = [...new Set(items.flatMap((e) => varsOf(e.left.sub(e.right))))];
    if (vs.length > 1 && !hint) throw new MathError("부등식은 한 문자에 대해서만 풀 수 있어요.", "여러 문자의 부등식이 항상 성립하는지는 '자동증명' 으로 확인해 보세요.");
    const v = hint || vs[0];
    if (!v) throw new MathError("변수가 없는 부등식이에요. '확인' 을 써 보세요.");
    if (vs.some((w) => w !== v)) throw new MathError(`${v} 말고 다른 문자가 섞여 있어서 풀지 못해요.`);
    const cons = items.map((e) => ({ d: e.left.sub(e.right), op: e.ast.op }));
    const condCons = conds.filter((c) => c.op !== "≠" || true).map((c) => ({ d: c.rf, op: c.op }));
    let res = solveIneqOneVar([...cons, ...condCons], v, conds, range);
    const r = result(line, "solve", "ok", title);
    r.steps = res.steps.map((h) => ({ html: h, status: "info" }));
    r.body.push("<b>답:</b> " + res.html);
    if (res.runs.length && !(res.runs.length === 1 && !res.runs[0].lo && !res.runs[0].hi)) r.body.push("구간으로 쓰면: " + res.interval);
    if (conds.length) r.body.push(`(정의역: ${conds.map((c) => `${rfHtml(c.rf)} ${c.op === ">" ? "&gt;" : c.op} 0`).join(", ")} 을 함께 따졌어요.)`);
    r.trust = res.exact ? "kernel" : "numeric";
    r.text = res.text;
    return r;
  }
  // ----- 방정식 -----
  const sol = solveAny(items, hint, conds, range);
  const r = result(line, "solve", "ok", title);
  r.steps = sol.steps.map((s) => ({ html: s, status: "info" }));
  const answers = [];
  if (sol.identity) answers.push("모든 수 (항등식)");
  if (sol.rangeIdentity) answers.push("경우의 조건을 만족하는 구간 전체 (위 풀이 참고)");
  const mark = (kind) =>
    kind === "exact" ? ' <span class="okmark">✓ 검산(커널)</span>' : kind === "numeric" ? ' <span class="okmark">✓ 수치 검산</span>' : ' <span class="warnmark">검산 실패</span>';
  let anyNumeric = !!sol.numeric;
  for (const s of sol.solutions) {
    const vs = [...s.keys()].sort();
    const txt = vs.map((v) => `${Vh(v)}${s.get(v).value && !s.get(v).numericOnly ? " = " : " "}${rootHtml(s.get(v))}${s.get(v).mult > 1 ? " (중근)" : ""}`).join(", ");
    let kind;
    if (vs.length === 1 && s.get(vs[0]).check) kind = s.get(vs[0]).check;
    else {
      let exact = true;
      let verified = true;
      let numericOk = true;
      for (const e of items) {
        let d = e.left.sub(e.right);
        const vals = {};
        for (const v of vs) {
          const x = s.get(v);
          vals[v] = x.value ? x.value.evalNum({}) : x.approx;
          if (!x.value || x.numericOnly) exact = false;
        }
        if (exact) {
          try {
            for (const v of vs) d = substRF(d, v, s.get(v).value);
            if (!d.isZero()) verified = false;
          } catch {
            verified = false;
          }
        }
        let num;
        try {
          num = e.left.sub(e.right).evalNum(vals);
        } catch {
          num = NaN;
        }
        if (!(Math.abs(num) < 1e-7)) numericOk = false;
      }
      kind = exact && verified ? "exact" : numericOk ? "numeric" : "fail";
    }
    if (kind !== "exact") anyNumeric = true;
    answers.push(txt + mark(kind));
  }
  for (const g of sol.general || []) answers.push(generalHtml(g) + mark(g.check));
  if (answers.length) r.body.push("<b>답:</b> " + answers.join("<br>") + (sol.general && sol.general.length ? " (n 은 정수)" : ""));
  else if (!sol.complex.length) r.body.push("<b>답:</b> 해가 없어요." + (sol.numeric ? " (수치로 찾은 범위 안에서)" : ""));
  if (sol.general && sol.general.length) {
    const inR = generalInRange(sol.general);
    if (inR.length && inR.length <= 24) r.body.push(`0 ≤ ${Vh(sol.vars[0])} &lt; 2π 에서는: ${inR.map((x) => (x.value ? rfHtml(x.value) : "≈ " + fmtNum(x.num))).join(", ")}`);
  }
  if (sol.complex.length) r.body.push("<b>복소수 해:</b> " + sol.complex.join(", "));
  if (anyNumeric) r.trust = "numeric";
  const atomic = items.some((e) => sol.vars.some((v) => hasVAtoms(e.left.sub(e.right), v)));
  if (!atomic && !sol.general?.length) r.lean = { solve: { eqs: items.map((e) => e.ast), solutions: sol.solutions.filter((m) => [...m.values()].every((x) => x.value && !x.numericOnly)) } };
  r.text =
    sol.solutions.map((s) => [...s.keys()].sort().map((v) => `${v}=${s.get(v).value && !s.get(v).numericOnly ? rfText(s.get(v).value) : "≈" + fmtNum(s.get(v).approx ?? s.get(v).value.evalNum({}))}`).join(",")).join("; ") +
    (sol.general || []).map((g) => generalText(g)).join("; ");
  return r;
}

// ---------- 미분 ----------
function doDiff(line, rest, scope, P) {
  let v = null;
  const hm = /^([A-Za-zͰ-Ͽ])\s*(?:에\s*대해|:)\s*(.+)$/s.exec(rest);
  if (hm) {
    v = hm[1];
    rest = hm[2];
  }
  const ast = P(rest);
  const f = toAlg(ast, scope);
  if (!v) {
    const vars = [...f.vars()].filter((w) => w !== "π" && w !== "e" && w !== "ⅈ");
    v = vars.includes("x") ? "x" : vars.sort()[0] || "x";
  }
  const d = derivRF(f, v);
  const r = result(line, "diff", "ok", `d/d${Vh(v)} [${toHtml(ast)}] = ${rfHtml(d)}`);
  r.text = rfText(d);
  if (f.isPoly() && [...f.num.vars(true)].every((w) => !isAtom(w))) r.body.push("다항식 미분: (x<sup>n</sup>)′ = n·x<sup>n−1</sup> 을 각 항에 적용했어요.");
  else r.body.push("곱·몫·합성함수의 미분법을 적용하고 정리했어요.");
  return r;
}

// ---------- 적분 ----------
function pickVarOf(f, v) {
  if (v) return v;
  const vars = [...f.vars()].filter((w) => w !== "π" && w !== "e" && w !== "ⅈ");
  return vars.includes("x") ? "x" : vars.sort()[0] || "x";
}

function doIntegral(line, rest, scope, P) {
  let v = null;
  const hm = /^([A-Za-zͰ-Ͽ])\s*(?:에\s*대해|:)\s*(.+)$/s.exec(rest);
  if (hm) {
    v = hm[1];
    rest = hm[2];
  }
  let bounds = null;
  const fm = /^(.+?)\s*부터\s*(.+?)\s*까지\s*(.+)$/s.exec(rest);
  if (fm) {
    bounds = [fm[1], fm[2]];
    rest = fm[3];
  } else {
    const parts = splitTopLevel(rest);
    if (parts.length === 3) {
      bounds = [parts[1], parts[2]];
      rest = parts[0];
    } else if (parts.length !== 1) throw new MathError("적분은 '적분 식' 또는 '적분 식, 아래끝, 위끝' 으로 써 주세요.", "예: 적분 x^2, 0, 1");
  }
  const dm = /\s*d([A-Za-zͰ-Ͽ])\s*$/.exec(rest);
  if (dm && rest.length > dm[0].length) {
    v = v || dm[1];
    rest = rest.slice(0, dm.index);
  }
  const ast = P(rest);
  const f = toAlg(ast, scope);
  v = pickVarOf(f, v);
  const dv = `d${Vh(v)}`;
  if (!bounds) {
    const { F, how, steps } = antiderivative(f, v);
    const r = result(line, "integral", "ok", `∫ ${toHtml(ast)} ${dv} = ${rfHtml(F)} + C`);
    r.text = rfText(F);
    r.body.push(...steps);
    r.body.push(how === "numeric" ? "✓ 다시 미분하면 원래 식이 돼요 (수치로 확인)" : "✓ 다시 미분하면 원래 식이 돼요 (커널 확인)");
    r.trust = how === "numeric" ? "numeric" : "kernel";
    return r;
  }
  const aAst = P(bounds[0]);
  const bAst = P(bounds[1]);
  const a = toAlg(aAst, scope);
  const b = toAlg(bAst, scope);
  if (dep_(a, v) || dep_(b, v) || a.vars().size - (a.vars().has("π") ? 1 : 0) - (a.vars().has("e") ? 1 : 0) > 0)
    if ([...a.vars(), ...b.vars()].some((w) => w !== "π" && w !== "e" && w !== "ⅈ")) throw new MathError("적분 구간은 숫자로 써 주세요.");
  const { F, how, steps, value, Fa, Fb } = definite(f, v, a, b, scope);
  const num = simpson(f, v, a.evalNum({}), b.evalNum({}));
  const val = value.evalNum({});
  const r = result(line, "integral", "ok", `∫<sub>${toHtml(aAst)}</sub><sup>${toHtml(bAst)}</sup> ${toHtml(ast)} ${dv} = ${rfHtml(value)}`);
  if (!value.isConst()) r.title += ` <span class="approx">≈ ${fmtNum(val)}</span>`;
  r.text = rfText(value);
  r.body.push(`원시함수 F(${Vh(v)}) = ${rfHtml(F)}`);
  r.body.push(...steps);
  r.body.push(`F(${toHtml(bAst)}) − F(${toHtml(aAst)}) = ${rfHtml(Fb)} − (${rfHtml(Fa)}) = ${rfHtml(value)}`);
  const close = Math.abs(num - val) <= 1e-6 * Math.max(1, Math.abs(val));
  r.body.push(close ? `✓ 수치 적분(심프슨)으로도 ≈ ${fmtNum(num)}` : `⚠ 수치 적분 값 ≈ ${fmtNum(num)} 과 달라요.`);
  if (!close) r.status = "warn";
  r.trust = how === "numeric" ? "numeric" : "kernel";
  return r;
}
const dep_ = (rf, v) => rf.vars().has(v);

// ---------- 극한 ----------
function doLimit(line, rest, scope, P) {
  const m = /^([A-Za-zͰ-Ͽ])\s*(?:→|->)\s*(-?∞|[+-]?(?:무한|inf(?:inity)?|oo)|[^\s:,]+?)\s*(\+|-|⁺|⁻)?\s*[:,]?\s+(.+)$/s.exec(rest);
  if (!m) throw new MathError("극한은 '극한 x→0: 식' 처럼 써 주세요.", "예: 극한 x→0: sin(x)/x, 극한 x→∞: (2x+1)/(x-3), 극한 x→0+: 1/x");
  const v = m[1];
  let aStr = m[2];
  const side = m[3] === "+" || m[3] === "⁺" ? 1 : m[3] === "-" || m[3] === "⁻" ? -1 : 0;
  const ast = P(m[4]);
  let core = ast;
  while (core.type === "paren") core = core.arg;
  let f;
  let viaExp = false;
  const hasV = (x) => !!x && typeof x === "object" && ((x.type === "var" && x.name === m[1]) || ["left", "right", "arg"].some((k) => hasV(x[k])) || (x.args || []).some(hasV));
  if (core.type === "bin" && core.op === "^" && hasV(core.left) && hasV(core.right)) {
    // f^g (밑과 지수 모두 변수) -> e^(g·ln f) 로 바꿔서
    f = toAlg({ type: "bin", op: "*", left: core.right, right: { type: "call", name: "ln", args: [core.left] } }, { ...scope, conds: new Map() });
    viaExp = true;
  } else f = toAlg(ast, { ...scope, conds: new Map() });
  let a;
  let aHtml;
  if (/^[+]?(∞|무한|inf(inity)?|oo)$/.test(aStr)) {
    a = "+∞";
    aHtml = "∞";
  } else if (/^-(∞|무한|inf(inity)?|oo)$/.test(aStr)) {
    a = "-∞";
    aHtml = "−∞";
  } else {
    const aAst = P(aStr);
    a = toAlg(aAst, scope);
    aHtml = toHtml(aAst);
  }
  const sideTxt = side > 0 ? "<sup>+</sup>" : side < 0 ? "<sup>−</sup>" : "";
  const res = limit(f, v, a, side, scope);
  if (viaExp) {
    res.steps.unshift(`${toHtml(core)} = e<sup>${toHtml(core.right)}·ln(${toHtml(core.left)})</sup> 로 바꿔서, 지수의 극한부터 구해요.`);
    if (res.value) {
      res.steps.push(`지수의 극한이 ${rfHtml(res.value)} 이므로`);
      res.value = toAlg({ type: "call", name: "exp", args: [rfToAst(res.value)] }, makeScope());
    } else if (res.inf) {
      if (res.inf < 0) res.value = RF.const(0);
    } else if (res.approx !== undefined) res.approx = Math.exp(res.approx);
  }
  const head = `lim<sub>${Vh(v)}→${aHtml}${sideTxt}</sub> ${toHtml(ast)}`;
  let title;
  if (res.value) {
    title = `${head} = ${rfHtml(res.value)}`;
    const nv = res.value.evalNum({});
    if (!res.value.isConst() && isFinite(nv)) title += ` <span class="approx">≈ ${fmtNum(nv)}</span>`;
  } else if (res.inf) title = `${head} = ${res.inf > 0 ? "∞" : "−∞"}`;
  else if (res.diverge) title = `${head} — 극한이 없어요 (왼쪽·오른쪽 극한이 달라요)`;
  else title = `${head} ≈ ${fmtNum(res.approx)}`;
  const r = result(line, "limit", res.how === "numeric" || res.approx !== undefined ? "warn" : "ok", title);
  r.body.push(...res.steps);
  if (res.diverge && res.left !== undefined) r.body.push(`왼쪽에서는 ${res.left > 0 ? "∞" : "−∞"}, 오른쪽에서는 ${res.right > 0 ? "∞" : "−∞"} 로 가요.`);
  r.trust = res.how === "numeric" ? "numeric" : "kernel";
  if (res.value) r.text = rfText(res.value);
  return r;
}

// ---------- 찾기: 범위 안의 정수 해 / 반례 ----------
/** AST -> 빠른 JS 함수 (정수 범위 탐색용). 못 하면 null */
function compileNum(ast, scope, vars) {
  const go = (n) => {
    switch (n.type) {
      case "num":
        return `(${n.value.toNumber()})`;
      case "var":
        if (vars.includes(n.name)) return `v[${JSON.stringify(n.name)}]`;
        if (n.name === "π") return "Math.PI";
        if (n.name === "e") return "Math.E";
        return `(${evalNum(n, scope)})`;
      case "paren":
        return go(n.arg);
      case "neg":
        return `(-${go(n.arg)})`;
      case "bin": {
        const a = go(n.left);
        const b = go(n.right);
        if (n.op === "^") return `Math.pow(${a},${b})`;
        if (["+", "-", "*", "/"].includes(n.op)) return `(${a}${n.op}${b})`;
        if (n.op === "·") return `(${a}*${b})`;
        throw 0;
      }
      case "call": {
        const fn = BUILTIN_FUNCS[n.name];
        const m = { abs: "Math.abs", sqrt: "Math.sqrt", sin: "Math.sin", cos: "Math.cos", exp: "Math.exp", ln: "Math.log" }[fn];
        if (m && n.args.length === 1) return `${m}(${go(n.args[0])})`;
        throw 0;
      }
    }
    throw 0;
  };
  try {
    return new Function("v", `return ${go(ast)};`);
  } catch {
    return null;
  }
}

function doSearch(line, rest, scope, P) {
  const parts = splitTopLevel(rest);
  const ranges = [];
  const rels = [];
  for (const part of parts) {
    const m = /^([A-Za-zͰ-Ͽ])\s*=\s*(.+?)\s*\.\.\s*(.+)$/.exec(part.trim());
    if (m) {
      const lo = Math.ceil(evalNum(P(m[2]), scope));
      const hi = Math.floor(evalNum(P(m[3]), scope));
      if (!(hi >= lo)) throw new MathError(`${m[1]} 의 범위가 비어 있어요.`);
      ranges.push({ v: m[1], lo, hi });
    } else {
      const ast = P(part);
      if (ast.type !== "rel") throw new MathError("찾을 조건은 등식이나 부등식으로 써 주세요.", "예: 찾기 a^2 + b^2 = c^2, a = 1..20, b = 1..20, c = 1..30");
      rels.push(ast);
    }
  }
  if (!rels.length || !ranges.length) throw new MathError("조건과 범위를 함께 써 주세요.", "예: 찾기 a^3 + b^3 = c^3, a = 1..50, b = 1..50, c = 1..70");
  const total = ranges.reduce((t, r) => t * (r.hi - r.lo + 1), 1);
  if (total > 5e6) throw new MathError(`살펴볼 경우가 너무 많아요 (${total.toLocaleString()}가지). 500만 가지 이하로 범위를 줄여 주세요.`);
  const vars = ranges.map((r) => r.v);
  const fs = rels.map((r) => ({ op: r.op, L: compileNum(r.left, scope, vars), R: compileNum(r.right, scope, vars), ast: r }));
  if (fs.some((f) => !f.L || !f.R)) throw new MathError("이 식은 빠르게 계산할 수 없어서 찾기를 할 수 없어요.", "사칙연산과 거듭제곱으로 된 식을 써 주세요.");
  // 정확한 확인: 정수 값을 넣어 표준형으로
  const exact = (vals) =>
    rels.every((r) => {
      const sub = new Map(Object.entries(vals).map(([k, x]) => [k, RF.const(new Q(BigInt(x)))]));
      const sc = { ...scope, subst: sub, conds: new Map() };
      const d = toAlg(r.left, sc).sub(toAlg(r.right, sc));
      if (!d.isConst()) return false;
      const sg = d.constValue().sign();
      return { "=": sg === 0, "≠": sg !== 0, "<": sg < 0, ">": sg > 0, "≤": sg <= 0, "≥": sg >= 0 }[r.op];
    });
  const found = [];
  let count = 0;
  const v = {};
  let steps0 = 0;
  const rec = (i) => {
    if ((++steps0 & 4095) === 0) checkTime();
    if (i === ranges.length) {
      for (const f of fs) {
        const a = f.L(v);
        const b = f.R(v);
        const tol = 1e-9 * Math.max(1, Math.abs(a), Math.abs(b));
        const ok = { "=": Math.abs(a - b) <= tol, "≠": Math.abs(a - b) > tol, "<": a < b + tol, ">": a > b - tol, "≤": a <= b + tol, "≥": a >= b - tol }[f.op];
        if (!ok) return;
      }
      if (!exact({ ...v })) return;
      count++;
      if (found.length < 20) found.push({ ...v });
      return;
    }
    const r = ranges[i];
    for (let x = r.lo; x <= r.hi; x++) {
      v[r.v] = x;
      rec(i + 1);
    }
  };
  rec(0);
  const cond = rels.map(toHtml).join(", ");
  const rng = ranges.map((r) => `${Vh(r.v)} = ${r.lo}..${r.hi}`).join(", ");
  const r = result(line, "search", count ? "ok" : "info", count ? `${cond} — ${count}개 찾았어요` : `${cond} — 범위 안에서는 없어요`);
  r.body.push(`범위: ${rng} (모두 ${total.toLocaleString()}가지를 정확하게 확인)`);
  if (found.length) r.body.push(found.map((s) => "(" + vars.map((x) => `${Vh(x)} = ${s[x]}`).join(", ") + ")").join("<br>") + (count > found.length ? `<br>… 외 ${count - found.length}개` : ""));
  else r.body.push("이 범위에는 해(반례)가 없어요. 범위 밖은 알 수 없으니 증명은 아니에요.");
  r.text = String(count);
  return r;
}

// ---------- 색칠: 그래프 칠하기 ----------
function doColor(line, rest) {
  let maxK = null;
  const km = /,\s*(?:색|colors?)\s*=?\s*(\d+)\s*$/.exec(rest);
  if (km) {
    maxK = Number(km[1]);
    rest = rest.slice(0, km.index);
  }
  const edges = [];
  const names = [];
  const idx = new Map();
  const node = (n) => {
    n = n.trim();
    if (!n) throw new MathError("이름이 빈 꼭짓점이 있어요.");
    if (!idx.has(n)) {
      idx.set(n, names.length);
      names.push(n);
    }
    return idx.get(n);
  };
  for (const part of rest.split(/[,;]/)) {
    const p = part.trim();
    if (!p) continue;
    const chain = p.split(/\s*[-–—]\s*/);
    if (chain.length < 2) {
      node(chain[0]);
      continue;
    }
    for (let i = 0; i + 1 < chain.length; i++) {
      const a = node(chain[i]);
      const b = node(chain[i + 1]);
      if (a === b) throw new MathError(`${chain[i]} 를 자기 자신과 이었어요.`);
      edges.push([a, b]);
    }
  }
  if (!names.length) throw new MathError("이웃한 것들을 'A-B, B-C' 처럼 써 주세요.", "예: 색칠 서울-경기, 경기-강원, 강원-충북");
  if (names.length > 60) throw new MathError("꼭짓점이 너무 많아요 (60개까지).");
  const adj = names.map(() => new Set());
  for (const [a, b] of edges) {
    adj[a].add(b);
    adj[b].add(a);
  }
  const n = names.length;
  let steps = 0;
  const tryK = (k) => {
    const col = new Array(n).fill(-1);
    const rec = () => {
      if (++steps > 2e6) throw new MathError("너무 복잡해서 칠하기를 멈췄어요.");
      if ((steps & 1023) === 0) checkTime();
      // DSATUR: 이웃 색이 가장 다양한 꼭짓점부터
      let best = -1;
      let bs = -1;
      for (let i = 0; i < n; i++) {
        if (col[i] >= 0) continue;
        const sat = new Set([...adj[i]].map((j) => col[j]).filter((c) => c >= 0)).size;
        const sc = sat * 100 + adj[i].size;
        if (sc > bs) {
          bs = sc;
          best = i;
        }
      }
      if (best < 0) return true;
      const used = new Set([...adj[best]].map((j) => col[j]));
      for (let c = 0; c < k; c++) {
        if (used.has(c)) continue;
        col[best] = c;
        if (rec()) return true;
      }
      col[best] = -1;
      return false;
    };
    return rec() ? col : null;
  };
  let k = edges.length ? 2 : 1;
  let col = null;
  const limit = maxK || n;
  for (; k <= limit; k++) {
    col = tryK(k);
    if (col) break;
  }
  const NAMES = ["빨강", "파랑", "초록", "노랑", "보라", "주황", "청록", "분홍"];
  if (!col) {
    const r = result(line, "color", "warn", `${maxK}가지 색으로는 이웃끼리 다르게 칠할 수 없어요`);
    r.body.push(`꼭짓점 ${n}개, 이웃 ${edges.length}쌍. 색을 늘려 보세요.`);
    r.coloring = { names, edges, col: null };
    return r;
  }
  const r = result(line, "color", "ok", `${k}가지 색이면 충분해요${k <= 4 ? " (4색 정리와 맞아요)" : ""}`);
  r.body.push(`가장 적은 색의 수(채색수) = ${k}. ${k > 1 ? `${k - 1}가지로는 칠할 수 없다는 것도 모든 경우를 따져 확인했어요.` : ""}`);
  r.body.push(names.map((x, i) => `${escapeHtml(x)}: <span class="chip c${col[i]}">${NAMES[col[i]] || "색" + (col[i] + 1)}</span>`).join(" · "));
  if (k > 4) r.body.push("4색 정리에 따르면 선이 겹치지 않게 평면에 그릴 수 있는 그래프(지도)는 4색이면 되니, 이 그래프는 평면 그래프가 아니에요.");
  r.coloring = { names, edges, col };
  r.text = String(k);
  return r;
}

// ---------- 확인 ----------
function doCheck(line, rest, scope, P) {
  const ast = P(rest);
  if (ast.type === "and") {
    const rs = ast.parts.map((p) => checkRel(line, p, scope));
    const ok = rs.every((x) => x.status === "ok");
    const r = result(line, "check", ok ? "ok" : "err", toHtml(ast) + (ok ? " — 참" : " — 거짓"));
    r.body = rs.flatMap((x) => [x.title, ...x.body]);
    return r;
  }
  if (ast.type !== "rel") throw new MathError("확인할 등식이나 부등식을 써 주세요.", "예: 확인 (a+b)^2 = a^2 + 2ab + b^2");
  return checkRel(line, ast, scope);
}

function checkRel(line, ast, scope) {
  const L = toAlg(ast.left, scope);
  const R = toAlg(ast.right, scope);
  const vars = [...L.sub(R).vars()].filter((v) => v !== "π" && v !== "e" && v !== "ⅈ");
  if (ast.op === "=" || ast.op === "≠") {
    const c = checkEqual(L, R);
    const eq = c.ok;
    const truth = ast.op === "=" ? eq : !eq;
    const r = result(line, "check", truth ? "ok" : "err", `${toHtml(ast)} — ${truth ? "참" : "거짓"}${vars.length && ast.op === "=" && eq ? " (항상 성립하는 항등식)" : ""}`);
    r.truth = truth;
    if (truth && ast.op === "=") r.lean = { ast, hyps: [] };
    if (eq && c.how !== "numeric") r.trust = "kernel";
    if (eq && c.how === "numeric") {
      r.status = "warn";
      r.body.push("여러 값을 넣어 보면 같지만, 기호 계산으로는 끝까지 확인하지 못했어요. (예: sin²x + cos²x = 1)");
    }
    if (ast.op === "=" && !eq) {
      r.body.push(`두 쪽의 차이: (왼쪽) − (오른쪽) = ${rfHtml(c.diff)}`);
      if (vars.length) {
        const ce = findCounterexample(vars, (vals) => Math.abs(L.evalNum(vals) - R.evalNum(vals)) < 1e-9);
        if (ce) r.body.push(`반례: ${valsHtml(ce)} 이면 왼쪽 = ${fmtNum(L.evalNum(ce))}, 오른쪽 = ${fmtNum(R.evalNum(ce))}`);
        r.body.push(`항상 성립하지는 않아요. 성립하는 값을 찾으려면 <code>풀기 ${escapeHtml(toText(ast))}</code>`);
        r.status = "warn";
      }
    }
    return r;
  }
  // 부등식
  if (hasImag(L.sub(R))) throw new MathError("허수 i 가 남아 있는 식은 크기를 비교할 수 없어요.", "복소수는 대소 관계가 없어요. |z| 나 Re(z) 로 비교해 보세요.");
  if (!vars.length) {
    const d = L.sub(R);
    let s;
    if (d.isConst()) s = d.constValue().sign();
    else {
      const x = d.evalNum({});
      s = Math.abs(x) < 1e-12 ? 0 : Math.sign(x);
    }
    const truth = { "<": s < 0, ">": s > 0, "≤": s <= 0, "≥": s >= 0 }[ast.op];
    const r = result(line, "check", truth ? "ok" : "err", `${toHtml(ast)} — ${truth ? "참" : "거짓"}`);
    r.body.push(`왼쪽 = ${rfHtml(L)}${L.isConst() && L.constValue().isInt() ? "" : " ≈ " + fmtNum(L.evalNum({}))}, 오른쪽 = ${rfHtml(R)}${R.isConst() && R.constValue().isInt() ? "" : " ≈ " + fmtNum(R.evalNum({}))}`);
    r.truth = truth;
    return r;
  }
  const pr = autoProveIneq(ast.left, ast.op, ast.right, scope);
  return ineqResult(line, ast, pr, "check");
}

function ineqResult(line, ast, pr, kind) {
  const r = result(line, kind, pr.ok ? "ok" : pr.unknown ? "warn" : "err", `${toHtml(ast)} — ${pr.ok ? "항상 참 (증명 완료)" : pr.unknown ? "자동으로 증명하지 못했어요" : "거짓"}`);
  r.steps = pr.steps.map((s) => ({ html: s, status: "info" }));
  if (pr.counterexample) r.body.push(`반례: ${valsHtml(pr.counterexample)} 이면 왼쪽 = ${fmtNum(pr.ceLeft)}, 오른쪽 = ${fmtNum(pr.ceRight)}`);
  if (pr.unknown) r.body.push("여러 값을 넣어 봤을 때 반례는 없었지만, 증명 방법(인수분해·완전제곱)을 찾지 못했어요.");
  r.truth = pr.ok;
  if (pr.ok) r.trust = "kernel";
  if (pr.ok) r.lean = { ast, hyps: [] };
  return r;
}

// ---------- 자동 증명 ----------
const REL_SYM = { "<": "&lt;", ">": "&gt;", "≤": "≤", "≥": "≥", "=": "=", "≠": "≠" };

function hypsOf(hypAsts, scope) {
  return hypAsts.map((h) => ({ left: toAlg(h.left, scope), right: toAlg(h.right, scope), op: h.op }));
}

function doAutoProve(line, rest, scope, P, hypAsts, name, theorems) {
  const ast = typeof rest === "string" ? P(rest) : rest;
  if (ast.type === "exists") return proveExists(line, ast, scope, P, hypAsts, name, null);
  if (ast.type !== "rel") throw new MathError("증명할 등식이나 부등식을 써 주세요.", "예: 자동증명 (a+b)^2 = a^2 + 2ab + b^2");
  const hyps = hypsOf(hypAsts, scope);
  const H = buildHyps(hyps);
  const title = (name ? `<b>${escapeHtml(name)}</b>: ` : "") + toHtml(ast);
  if (ast.op === "=") {
    const pr = autoProveEq(ast.left, ast.right, scope, { list: hyps, H });
    if (pr.ok) {
      const r = result(line, "proof", pr.how === "numeric" ? "warn" : "ok", `${title} — ${pr.how === "numeric" ? "수치로만 확인" : "증명 완료 ∎"}`);
      r.steps = pr.chain.map((s, i) => ({ html: (i ? "= " : "") + toHtml(s.ast), reason: s.reason, status: "ok" }));
      r.code = pr.code;
      r.body.push(pr.how === "numeric" ? "기호 계산으로는 끝까지 못 갔지만, 여러 값을 넣었을 때 항상 같았어요." : "자동으로 만든 증명이에요. 아래 코드를 복사해서 직접 고쳐 볼 수도 있어요.");
      r.proven = pr.how !== "numeric";
      r.trust = pr.how === "numeric" ? "numeric" : "kernel";
      r.H = H;
      r.lean = { ast, hyps: hypAsts, name };
      return r;
    }
    // 합(Σ)이 있으면 귀납법으로 다시 시도
    const n = inductionVar(ast, scope);
    if (n) {
      const ind = proveInduction(line, ast, scope, P, hypAsts, name, n.n, n.start, null);
      if (ind.proven) return ind;
    }
    const r = result(line, "proof", "err", `${title} — 증명할 수 없어요`);
    r.body.push(`정리해 보면 (왼쪽) − (오른쪽) = ${rfHtml(pr.diff)} 이라서 0이 아니에요.`);
    if (pr.counterexample) r.body.push(`반례: ${valsHtml(pr.counterexample)} 이면 왼쪽 = ${fmtNum(pr.ceLeft)}, 오른쪽 = ${fmtNum(pr.ceRight)} 이에요. 그래서 이 명제는 거짓이에요.`);
    if (hyps.length) r.body.push("주어진 가정만으로는 같다는 것을 보이지 못했어요.");
    return r;
  }
  if (ast.op === "≠") throw new MathError("≠ 는 증명 대신 '확인' 을 써 주세요.");
  if (hasImag(toAlg(ast.left, scope).sub(toAlg(ast.right, scope)))) throw new MathError("허수 i 가 남아 있는 식은 크기를 비교할 수 없어요.", "복소수는 대소 관계가 없어요. |z| 나 Re(z) 로 비교해 보세요.");
  const pr = autoProveIneq(ast.left, ast.op, ast.right, scope, H);
  if (!pr.ok) {
    const n = inductionVar(ast, scope);
    if (n) {
      const ind = proveInduction(line, ast, scope, P, hypAsts, name, n.n, n.start, null);
      if (ind.proven) return ind;
    }
  }
  const r = ineqResult(line, ast, pr, "proof");
  r.title = title + r.title.slice(toHtml(ast).length);
  r.proven = pr.ok;
  r.H = H;
  if (pr.ok) r.lean = { ast, hyps: hypAsts, name };
  return r;
}

/** 합(…, n) 이나 2^n 처럼 귀납법이 필요한 변수 */
function inductionVar(ast, scope) {
  let found = null;
  const walk = (x) => {
    if (!x || found) return;
    if (x.type === "call" && BUILTIN_FUNCS[x.name] === "sum" && x.args.length === 4) {
      const b = x.args[3];
      const a = x.args[2];
      if (b.type === "var") found = { n: b.name, start: a.type === "num" && a.value.isInt() ? Number(a.value.n) : 0 };
    }
    if (x.type === "bin" && x.op === "^" && x.right.type === "var" && !["π", "e", "ⅈ"].includes(x.right.name)) found = { n: x.right.name, start: 0 };
    for (const k of ["left", "right", "arg"]) walk(x[k]);
    (x.args || []).forEach(walk);
  };
  walk(ast);
  void scope;
  return found;
}

// ---------- 존재 ----------
function stmtHtml(ast) {
  if (ast.type === "exists") return `존재 ${ast.vars.map(Vh).join(", ")}: ${toHtml(ast.body)}`;
  return toHtml(ast);
}

function proveExists(line, ast, scope, P, hypAsts, name, witnessMap) {
  const title = (name ? `<b>${escapeHtml(name)}</b>: ` : "") + stmtHtml(ast);
  const inner = ast.body;
  let wit = witnessMap;
  const steps = [];
  if (!wit) {
    // 자동: 방정식이면 풀어서, 부등식이면 작은 값들을 넣어 보며 찾기
    if (inner.type === "rel" && inner.op === "=") {
      try {
        const sol = solveEquations([{ left: toAlg(inner.left, scope), right: toAlg(inner.right, scope) }], ast.vars.length === 1 ? ast.vars[0] : null);
        const first = sol.solutions.find((m) => ast.vars.every((v) => m.get(v)?.value));
        if (first) {
          wit = new Map(ast.vars.map((v) => [v, rfToAst(first.get(v).value)]));
          steps.push({ html: `방정식을 풀어서 찾은 값을 넣어 봐요.`, status: "info" });
        }
      } catch {
        /* 아래에서 시도 */
      }
    }
    if (!wit && inner.type === "rel") {
      const cands = [0, 1, -1, 2, -2, 3, -3, new Q(1n, 2n), 10];
      for (let t = 0; t < Math.pow(cands.length, ast.vars.length) && !wit; t++) {
        let x = t;
        const map = new Map();
        for (const v of ast.vars) {
          const c = cands[x % cands.length];
          x = Math.floor(x / cands.length);
          map.set(v, { type: "num", value: c instanceof Q ? c : new Q(BigInt(c)) });
        }
        try {
          const L = toAlg(substAst(inner.left, map), scope);
          const R = toAlg(substAst(inner.right, map), scope);
          const d = L.sub(R);
          if (!d.isConst()) continue;
          const sg = d.constValue().sign();
          if ({ "=": sg === 0, "<": sg < 0, ">": sg > 0, "≤": sg <= 0, "≥": sg >= 0, "≠": sg !== 0 }[inner.op]) wit = map;
        } catch {
          /* 다음 후보 */
        }
      }
    }
  }
  if (!wit) {
    const r = result(line, "proof", "warn", `${title} — 예가 되는 값을 찾지 못했어요`);
    r.body.push("<code>증명</code> 아래에 <code>놓기 x = 값</code> 으로 직접 값을 정해 보세요.");
    return r;
  }
  const sub = substAst(inner, wit);
  const L = toAlg(sub.left, scope);
  const R = toAlg(sub.right, scope);
  steps.push({ html: [...wit.entries()].map(([v, a]) => `${Vh(v)} = ${toHtml(a)}`).join(", ") + " 로 놓으면", status: "start" });
  let ok;
  if (sub.op === "=") ok = checkEqual(L, R).ok && checkEqual(L, R).how !== "numeric";
  else {
    const pr = autoProveIneq(sub.left, sub.op, sub.right, scope);
    ok = pr.ok;
  }
  steps.push({ html: `${toHtml(sub)} ${ok ? "✓" : "✗"}`, status: ok ? "ok" : "err" });
  const r = result(line, "proof", ok ? "ok" : "err", `${title} — ${ok ? "증명 완료 ∎" : "이 값으로는 성립하지 않아요"}`);
  r.steps = steps;
  r.proven = ok;
  r.trust = ok ? "kernel" : null;
  void P;
  void hypAsts;
  return r;
}

// ---------- 귀납법 ----------
function foldConsts(x) {
  if (!x || typeof x !== "object") return x;
  if (x.type === "bin") {
    const l = foldConsts(x.left);
    const r = foldConsts(x.right);
    if (x.op === "+" && r.type === "num" && l.type === "bin" && l.op === "+" && l.right.type === "num")
      return { ...l, right: { type: "num", value: l.right.value.add(r.value) } };
    return { ...x, left: l, right: r };
  }
  if (x.type === "neg" || x.type === "paren") return { ...x, arg: foldConsts(x.arg) };
  if (x.type === "call") return { ...x, args: x.args.map(foldConsts) };
  if (x.type === "rel") return { ...x, left: foldConsts(x.left), right: foldConsts(x.right) };
  return x;
}

function shiftAst(ast, n, by) {
  return foldConsts(substAst(ast, new Map([[n, by === 0 ? { type: "var", name: n } : { type: "bin", op: "+", left: { type: "var", name: n }, right: { type: "num", value: new Q(BigInt(by)) } }]])));
}

function proveInduction(line, goal, scope, P, hypAsts, name, n, start, title0) {
  const title = title0 || (name ? `<b>${escapeHtml(name)}</b>: ` : "") + toHtml(goal);
  const steps = [];
  const baseMap = new Map([[n, { type: "num", value: new Q(BigInt(start)) }]]);
  const base = substAst(goal, baseMap);
  // 기초 단계
  let baseOk;
  const bl = toAlg(base.left, scope);
  const br = toAlg(base.right, scope);
  if (goal.op === "=") baseOk = checkEqual(bl, br).ok;
  else baseOk = autoProveIneq(base.left, goal.op, base.right, scope).ok;
  steps.push({ html: `기초: ${Vh(n)} = ${start} 일 때 ${toHtml(base)} → 왼쪽 = ${rfHtml(bl)}, 오른쪽 = ${rfHtml(br)}`, status: baseOk ? "ok" : "err" });
  // 귀납 단계
  const ih = { left: goal.left, right: goal.right, op: goal.op };
  const nGe = { left: { type: "var", name: n }, right: { type: "num", value: new Q(BigInt(start)) }, op: "≥" };
  const next = shiftAst(goal, n, 1);
  steps.push({ html: `귀납 가정: ${toHtml(goal)} 이 성립한다고 하면 (${Vh(n)} ≥ ${start})`, status: "info" });
  const hyps = hypsOf([...hypAsts, ih, nGe], scope);
  const H = buildHyps(hyps);
  let stepOk = false;
  const sumL = goal.left.type === "call" && BUILTIN_FUNCS[goal.left.name] === "sum" && goal.left.args[3].type === "var" && goal.left.args[3].name === n;
  if (goal.op === "=" && sumL) {
    // 합(…, n+1) = 합(…, n) + f(n+1) = (귀납 가정) + f(n+1) = 오른쪽
    steps.push({ html: `보일 것: ${toHtml(next)}`, status: "info" });
    const [fAst, kNode] = goal.left.args;
    const fNext = substAst(fAst, new Map([[kNode.name, { type: "bin", op: "+", left: { type: "var", name: n }, right: { type: "num", value: Q.ONE } }]]));
    const s1 = { type: "bin", op: "+", left: goal.left, right: foldConsts(fNext) };
    const s2 = { type: "bin", op: "+", left: goal.right, right: foldConsts(fNext) };
    const chain = [
      [next.left, null],
      [s1, "마지막 항을 떼어 냄"],
      [s2, "귀납 가정 대입"],
      [next.right, "정리"],
    ];
    stepOk = true;
    for (let t = 0; t < chain.length; t++) {
      const [a, why] = chain[t];
      let good = true;
      if (t) good = checkEqual(toAlg(chain[t - 1][0], scope), toAlg(a, scope), H).ok;
      if (!good) stepOk = false;
      steps.push({ html: (t ? "= " : "") + toHtml(a), reason: why, status: good ? "ok" : "err" });
    }
  } else if (goal.op === "=") {
    const pr = autoProveEq(next.left, next.right, scope, { list: hyps, H });
    stepOk = pr.ok && pr.how !== "numeric";
    steps.push({ html: `보일 것: ${toHtml(next)}`, status: "info" });
    if (stepOk) for (const [i, s] of pr.chain.entries()) steps.push({ html: (i ? "= " : "") + toHtml(s.ast), reason: s.reason ? s.reason.replace("가정 대입", "귀납 가정 대입") : null, status: "ok" });
    else steps.push({ html: "귀납 가정만으로 다음 단계를 보이지 못했어요.", status: "err" });
  } else {
    const pr = autoProveIneq(next.left, goal.op, next.right, scope, H);
    stepOk = pr.ok;
    steps.push({ html: `보일 것: ${toHtml(next)}`, status: "info" });
    for (const s of pr.steps) steps.push({ html: s, status: pr.ok ? "info" : "err" });
  }
  const ok = baseOk && stepOk;
  const r = result(line, "proof", ok ? "ok" : "err", `${title} — ${ok ? "수학적 귀납법으로 증명 완료 ∎" : "귀납법 증명이 완성되지 않았어요"}`);
  r.steps = steps;
  r.proven = ok;
  r.trust = ok ? "kernel" : null;
  if (ok) r.lean = { ast: goal, hyps: hypAsts, name, induction: { n, start } };
  r.body.push(`${Vh(n)} 는 ${start} 이상의 정수로 봐요.`);
  r.H = buildHyps(hypsOf([...hypAsts, nGe], scope));
  void P;
  return r;
}

// ---------- 정리와 증명 ----------
function splitRelChain(s) {
  // 최상위 관계 기호로 나눔: [{rel, src}]
  const out = [];
  let depth = 0;
  let cur = "";
  let rel = null;
  const flush = () => {
    out.push({ rel, src: cur.trim() });
    cur = "";
  };
  for (let k = 0; k < s.length; k++) {
    const ch = s[k];
    if ("([{".includes(ch)) depth++;
    if (")]}".includes(ch)) depth--;
    if (depth === 0) {
      const two = s.slice(k, k + 2);
      const r2 = { "<=": "≤", ">=": "≥", "!=": "≠" }[two];
      if (r2) {
        flush();
        rel = r2;
        k++;
        continue;
      }
      if ("=<>≤≥".includes(ch) && s[k + 1] !== "=") {
        flush();
        rel = ch;
        continue;
      }
    }
    cur += ch;
  }
  flush();
  return out;
}

const EXISTS_RE = /^(?:존재|exists|∃|어떤)\s+([A-Za-zͰ-Ͽ](?:\s*,\s*[A-Za-zͰ-Ͽ])*)\s*(?:에\s*대해)?\s*[,:]\s*(.+)$/s;

function parseStatement(src, P) {
  const m = EXISTS_RE.exec(src.trim());
  if (m) return { type: "exists", vars: m[1].split(",").map((x) => x.trim()), body: P(m[2]) };
  return P(src);
}

function doTheorem(line, rest, lines, i, scope, P, theorems) {
  const m = /^([^:]+?)\s*:\s*(.+)$/s.exec(rest);
  let name, stmtSrc, params = null;
  if (m && !/[=<>≤≥]/.test(m[1]) && !EXISTS_RE.test(rest)) {
    name = m[1].trim();
    const pm = /^(.+?)\((.*)\)$/.exec(name);
    if (pm) {
      name = pm[1].trim();
      params = pm[2].split(",").map((x) => x.trim()).filter(Boolean);
    }
    stmtSrc = m[2];
  } else {
    name = `정리${theorems.size + 1}`;
    stmtSrc = rest;
  }
  const goal = parseStatement(stmtSrc, P);
  if (goal.type !== "rel" && goal.type !== "exists") throw new MathError("정리에는 등식이나 부등식을 써야 해요.", "예: 정리 제곱공식: (a+b)^2 = a^2 + 2ab + b^2");
  // 가정
  const hyps = [];
  let j = i;
  const hypHtml = [];
  for (; j < lines.length; j++) {
    const { code } = stripComment(lines[j]);
    if (!code) continue;
    const [k, r] = splitKeyword(code);
    if (k !== "assume") break;
    const hs = r.replace(/^[^:=<>]+:\s*/, (x) => (/[=<>]/.test(x) ? x : ""));
    const hast = P(hs);
    const parts = hast.type === "and" ? hast.parts : [hast];
    for (const h of parts) {
      if (h.type !== "rel") throw new MathError("가정은 등식이나 부등식으로 써 주세요.", "예: 가정 x = 2, 가정 a > 0");
      hyps.push(h);
    }
    hypHtml.push(toHtml(hast));
  }
  // 증명 시작?
  let k2 = null;
  let proofRest = "";
  let proofLine = j;
  for (; proofLine < lines.length; proofLine++) {
    const { code } = stripComment(lines[proofLine]);
    if (!code) continue;
    [k2, proofRest] = splitKeyword(code);
    break;
  }
  const res = (r, next) => {
    r.endLine = next;
    if (hypHtml.length) r.body.unshift("가정: " + hypHtml.join(", "));
    const freeVars = params || [...new Set(collectVars(goal))].sort();
    theorems.set(name, { goal, hyps, params: freeVars, proven: !!r.proven });
    r.theorem = { name, goal, hyps, params: freeVars };
    return { result: r, next };
  };
  if (k2 !== "proof") {
    const r = doAutoProve(line, goal, scope, P, hyps, name, theorems);
    const r2 = result(line, "theorem", "warn", `<b>${escapeHtml(name)}</b>: ${stmtHtml(goal)} — 증명이 아직 없어요`);
    if (r.proven) r2.body.push("자동 증명이 가능해요. 아래에 <code>증명 자동</code> 을 써 보세요.");
    else if (r.status === "err") {
      r2.status = "err";
      r2.body.push(...r.body);
    }
    return res(r2, j);
  }
  const startIdx = proofLine + 1;
  if (/^(자동|auto|automatic)(\s|$)/.test(proofRest)) {
    const r = doAutoProve(line, goal, scope, P, hyps, name, theorems);
    r.autoLine = startIdx;
    return res(r, startIdx);
  }
  // 증명 본문을 '끝' 까지 모음
  const stepsSrc = [];
  let endFound = false;
  let k = startIdx;
  if (proofRest) stepsSrc.push({ src: proofRest, line: proofLine + 1, note: null });
  for (; k < lines.length; k++) {
    const { code, note: nt } = stripComment(lines[k]);
    if (!code) continue;
    const [kk] = splitKeyword(code);
    if (kk === "end") {
      endFound = true;
      k++;
      break;
    }
    if (kk && !["assume", "case", "induction", "let"].includes(kk) && !/^(자동|나머지는\s*자동|auto)$/.test(code)) break;
    stepsSrc.push({ src: code, line: k + 1, note: nt });
  }
  const r = checkProof(line, name, goal, hyps, stepsSrc, scope, P, theorems);
  if (!endFound) r.body.push("증명 마지막에 <code>끝</code> 을 써 주세요.");
  return res(r, k);
}

function collectVars(goal) {
  const out = [];
  const walk = (x) => {
    if (!x) return;
    if (x.type === "var" && x.name !== "π" && x.name !== "e" && x.name !== "ⅈ") out.push(x.name);
    for (const k of ["left", "right", "arg", "body"]) walk(x[k]);
    (x.args || []).forEach(walk);
  };
  walk(goal);
  return out;
}

/** "# 정리이름(a, b)" 처럼 이유에 쓴 정리를 가정으로 꺼내 씀 */
function theoremHyps(note, theorems, P, scope) {
  if (!note) return { hyps: [], used: null };
  for (const [tname, th] of theorems) {
    const re = new RegExp("(^|\\s)" + tname.replace(/[.*+?^${}()|[\]\\]/g, "\\$&") + "\\s*(\\(([^)]*)\\))?");
    const m = re.exec(note);
    if (!m) continue;
    if (!th.proven) return { hyps: [], used: tname, unproven: true };
    let goal = th.goal;
    if (m[3] !== undefined) {
      const args = splitTopLevel(m[3]).map((a) => P(a));
      const map = new Map(th.params.map((p, i) => [p, args[i] || { type: "var", name: p }]));
      goal = substAst(goal, map);
    }
    if (goal.type !== "rel") return { hyps: [], used: tname };
    void scope;
    return { hyps: [goal], used: tname, inst: goal };
  }
  return { hyps: [], used: null };
}

/** 가정으로 부호가 정해진 |u| 를 ±u 로 바꿈 */
function resolveAbs(rf, H) {
  let out = rf;
  for (const v of [...rf.num.vars(true), ...rf.den.vars(true)]) {
    const at = isAtom(v) ? atomInfo(v) : null;
    if (!at || at.fn !== "abs") continue;
    if (proveNonneg(at.arg, false, H).ok) out = out.subst(v, at.arg);
    else if (proveNonneg(at.arg.neg(), false, H).ok) out = out.subst(v, at.arg.neg());
  }
  return out;
}

function relHolds(a, b, rel, H) {
  // a (rel) b 를 확인. 반환 { ok, how, hint }
  if (!H.empty) {
    a = resolveAbs(a, H);
    b = resolveAbs(b, H);
  }
  if (rel === "=") {
    const c = checkEqual(a, b, H);
    return { ok: c.ok, how: c.how, hint: c.ok ? null : `차이: (앞 식) − (이 식) = ${rfHtml(c.diff)}` };
  }
  const [lo, hi] = rel === "≤" || rel === "<" ? [a, b] : [b, a];
  const r = proveNonnegCases(hi.sub(lo), rel === "<" || rel === ">", H);
  return { ok: r.ok, how: "ineq", hint: r.ok ? null : `${REL_SYM[rel]} 를 보이지 못했어요 (차이: ${rfHtml(hi.sub(lo))})` };
}

const CASE_RE = /^(?:경우|case)\s*:?\s*(.+)$/;
const LET_RE = /^(?:놓기|let|take)\s+(.+)$/;
const IND_RE = /^(?:귀납법|induction)\s+([A-Za-z])\s*(?:(?:,|≥|>=)\s*(-?\d+)\s*(?:부터)?)?$/;

function checkProof(line, name, goal, hypAsts, stepsSrc, scope, P, theorems) {
  // 존재: 놓기 x = 값
  if (goal.type === "exists") {
    const wit = new Map();
    for (const s of stepsSrc) {
      const m = LET_RE.exec(s.src) || /^([A-Za-zͰ-Ͽ])\s*=\s*(.+)$/.exec(s.src);
      if (!m) continue;
      for (const part of splitTopLevel(m[2] !== undefined && m.length === 3 ? `${m[1]} = ${m[2]}` : m[1])) {
        const mm = /^([A-Za-zͰ-Ͽ])\s*=\s*(.+)$/.exec(part);
        if (mm) wit.set(mm[1], P(mm[2]));
      }
    }
    if (!wit.size) throw new MathError("존재 증명에는 '놓기 x = 값' 으로 예를 들어 주세요.", "또는 '증명 자동'");
    return proveExists(line, goal, scope, P, hypAsts, name, wit);
  }
  // 귀납법
  const ind = stepsSrc.length && IND_RE.exec(stepsSrc[0].src.trim());
  if (ind) return proveInduction(line, goal, scope, P, hypAsts, name, ind[1], ind[2] ? Number(ind[2]) : 0, null);

  const title = `<b>${escapeHtml(name)}</b>: ${toHtml(goal)}`;
  const baseHyps = hypsOf(hypAsts, scope);
  // 경우 나누기로 묶기
  const groups = [];
  let cur = { cond: null, items: [], line };
  for (const s of stepsSrc) {
    const cm = CASE_RE.exec(s.src.trim());
    if (cm) {
      if (cur.items.length || cur.cond) groups.push(cur);
      cur = { cond: P(cm[1]), items: [], line: s.line };
      continue;
    }
    cur.items.push(s);
  }
  groups.push(cur);
  const caseGroups = groups.filter((g) => g.cond);
  const allSteps = [];
  let allOk = true;
  let firstErr = null;
  let anyAlmost = false;
  let trust = "kernel";
  const runChain = (items, extraHyps, prefix) => {
    const H = buildHyps([...baseHyps, ...extraHyps]);
    const res = chainCheck(items, goal, H, scope, P, theorems);
    for (const st of res.steps) allSteps.push({ ...st, html: (prefix ? prefix : "") + st.html });
    if (!res.ok) {
      allOk = false;
      firstErr = firstErr || res.firstErr;
    }
    if (res.almost) anyAlmost = true;
    if (res.numeric) trust = "numeric";
    return res;
  };
  if (caseGroups.length) {
    // 경우들이 모든 가능성을 덮는지
    const cover = casesCover(caseGroups.map((g) => g.cond), scope);
    allSteps.push({ html: `경우 나누기: ${caseGroups.map((g) => toHtml(g.cond)).join(" / ")}`, status: cover ? "ok" : "err", hint: cover ? null : "경우들이 모든 가능성을 덮는지 확인하지 못했어요. (예: x ≥ 0 / x < 0)" });
    if (!cover) allOk = false;
    for (const g of caseGroups) {
      const conds = g.cond.type === "and" ? g.cond.parts : [g.cond];
      const extra = conds.map((c) => ({ left: toAlg(c.left, scope), right: toAlg(c.right, scope), op: c.op }));
      // |u| 는 경우 조건으로 부호가 정해지면 바로 바꿈
      allSteps.push({ html: `경우 ${toHtml(g.cond)}`, status: "start" });
      runChain(g.items, extra, "　");
    }
  } else runChain(groups[0].items, [], "");
  const ok = allOk && !anyAlmost;
  const r = result(line, "proof", ok ? "ok" : allOk && anyAlmost ? "warn" : "err", `${title} — ${ok ? "증명 완료 ∎" : allOk && anyAlmost ? "거의 다 왔어요" : "증명이 아직 완성되지 않았어요"}`);
  r.steps = allSteps;
  r.proven = ok;
  r.trust = ok ? trust : null;
  if (ok && goal.type === "rel") r.lean = { ast: goal, hyps: hypAsts, name, manual: true };
  if (ok && trust === "numeric") {
    r.status = "warn";
    r.body.push("일부 단계는 수치로만 확인했어요.");
  }
  if (!stepsSrc.length) r.body.push("증명 단계가 없어요. 목표의 왼쪽 식부터 한 줄씩 '= 다음 식' 으로 써 보세요. 또는 <code>증명 자동</code>.");
  if (anyAlmost && allOk) r.body.push(`지금까지의 단계는 모두 맞아요. 마지막에 목표 식(<code>${escapeHtml(toText(goal.right))}</code>)까지 한 줄을 더 쓰면 증명이 끝나요.`);
  if (firstErr) r.errLine = firstErr;
  r.H = buildHyps(baseHyps);
  return r;
}

/** 경우 조건들이 모든 실수를 덮는지 (같은 식의 부호 조건들) */
function casesCover(conds, scope) {
  if (conds.some((c) => c.type !== "rel")) return false;
  let base = null;
  const signs = new Set();
  for (const c of conds) {
    let d = toAlg(c.left, scope).sub(toAlg(c.right, scope));
    let op = c.op;
    if (!base) base = d;
    const q = d.div(base);
    if (!q.isConst()) return false;
    if (q.constValue().sign() < 0) op = { "<": ">", ">": "<", "≤": "≥", "≥": "≤", "=": "=", "≠": "≠" }[op];
    const set = { "<": ["-"], ">": ["+"], "≤": ["-", "0"], "≥": ["+", "0"], "=": ["0"], "≠": ["-", "+"] }[op];
    set.forEach((x) => signs.add(x));
  }
  return signs.has("-") && signs.has("0") && signs.has("+");
}

function chainCheck(itemsSrc, goal, H, scope, P, theorems) {
  const items = [];
  for (const s of itemsSrc) {
    let src = s.src.trim();
    if (/^(자동|나머지는\s*자동|auto)$/.test(src)) {
      items.push({ auto: true, line: s.line });
      continue;
    }
    let lead = null;
    const lm = /^(<=|>=|=|<|>|≤|≥)\s*/.exec(src);
    if (lm) {
      lead = { "<=": "≤", ">=": "≥" }[lm[1]] || lm[1];
      src = src.slice(lm[0].length);
    }
    const parts = splitRelChain(src);
    parts.forEach((p, idx) => {
      if (!p.src) return;
      items.push({ src: p.src, rel: idx === 0 ? lead : p.rel, line: s.line, note: idx === parts.length - 1 ? s.note : null });
    });
  }
  const steps = [];
  const L = toAlg(goal.left, scope);
  const R = toAlg(goal.right, scope);
  let cur = null;
  let curAst = null;
  let target = null;
  let targetAst = null;
  let dir = 0; // +1: 커지는 쪽(≤,<), -1: 작아지는 쪽
  let strictSeen = false;
  let ok = true;
  let firstErr = null;
  let numeric = false;
  const flip = { "<": ">", ">": "<", "≤": "≥", "≥": "≤", "=": "=" };
  let reversed = false;
  for (const it of items) {
    if (it.auto) {
      if (!cur) {
        cur = L;
        curAst = goal.left;
        target = R;
        targetAst = goal.right;
      }
      const rel = goal.op === "=" ? "=" : reversed ? flip[goal.op] : goal.op;
      const c = relHolds(cur, target, rel, H);
      steps.push({ html: `${REL_SYM[rel]} ${toHtml(targetAst)}`, reason: "자동", status: c.ok ? "ok" : "err", hint: c.hint, line: it.line });
      if (!c.ok) ok = false;
      if (rel === "<" || rel === ">") strictSeen = true;
      if (rel !== "=") dir = rel === "<" || rel === "≤" ? 1 : -1;
      cur = target;
      curAst = targetAst;
      continue;
    }
    let ast;
    try {
      ast = P(it.src);
    } catch (e) {
      steps.push({ html: escapeHtml(it.src), status: "err", hint: e.message, line: it.line });
      ok = false;
      firstErr = firstErr || it.line;
      continue;
    }
    const val = toAlg(ast, scope);
    if (!cur) {
      if (checkEqual(val, L, H).ok) {
        target = R;
        targetAst = goal.right;
      } else if (checkEqual(val, R, H).ok) {
        target = L;
        targetAst = goal.left;
        reversed = true;
      } else {
        steps.push({ html: toHtml(ast), status: "err", hint: "증명은 목표의 왼쪽(또는 오른쪽) 식에서 시작해야 해요.", line: it.line });
        ok = false;
        firstErr = firstErr || it.line;
        cur = val;
        curAst = ast;
        target = R;
        targetAst = goal.right;
        continue;
      }
      steps.push({ html: toHtml(ast), status: "start", reason: "시작", line: it.line, state: `남은 목표: ${toHtml(ast)} ${REL_SYM[reversed ? flip[goal.op] || goal.op : goal.op]} ${toHtml(targetAst)}` });
      cur = val;
      curAst = ast;
      continue;
    }
    const rel = it.rel || "=";
    // 이유에 정리 이름이 있으면 가정으로 씀
    const th = theoremHyps(it.note, theorems, P, scope);
    let Hs = H;
    if (th.hyps.length) Hs = buildHyps([...(H.src || []), ...hypsOf(th.hyps, scope)]);
    const c = relHolds(cur, val, rel, Hs);
    const st = { html: `${REL_SYM[rel]} ${toHtml(ast)}`, reason: it.note, line: it.line };
    if (th.unproven) st.hint = `정리 '${th.used}' 는 아직 증명되지 않았어요.`;
    if (c.ok) {
      st.status = c.how === "numeric" ? "warn" : "ok";
      if (c.how === "numeric") numeric = true;
      if (c.how === "hyp") st.how = th.hyps.length ? `정리 ${th.used} 사용` : "가정 사용";
      if (c.how === "numeric") st.hint = "수치로는 같지만 기호로 확인하지 못했어요.";
    } else {
      st.status = "err";
      st.hint = `바로 앞 식(${toHtml(curAst)})에서 ${c.hint}`;
      ok = false;
      firstErr = firstErr || it.line;
    }
    if (rel !== "=") {
      const d = rel === "<" || rel === "≤" ? 1 : -1;
      if (dir && d !== dir) {
        st.status = "err";
        st.hint = "부등식 사슬의 방향(≤ 와 ≥)이 섞였어요.";
        ok = false;
      }
      dir = d;
      if (rel === "<" || rel === ">") strictSeen = true;
    }
    cur = val;
    curAst = ast;
    const done = toText(ast) === toText(targetAst);
    st.state = done ? "목표에 도달했어요 🎉" : `남은 목표: ${toHtml(ast)} ${goal.op === "=" ? "=" : REL_SYM[reversed ? flip[goal.op] : goal.op]} ${toHtml(targetAst)}`;
    steps.push(st);
  }
  // 사슬 전체의 관계가 목표와 맞는지
  const want = goal.op === "=" ? "=" : reversed ? flip[goal.op] : goal.op;
  if (ok && cur) {
    const wantDir = want === "=" ? 0 : want === "<" || want === "≤" ? 1 : -1;
    if (want === "=" && dir !== 0) {
      steps.push({ html: "등식을 증명하는데 부등호 단계가 있어요.", status: "err" });
      ok = false;
    } else if (want !== "=" && dir !== 0 && dir !== wantDir) {
      steps.push({ html: "부등식의 방향이 목표와 반대예요.", status: "err" });
      ok = false;
    } else if ((want === "<" || want === ">") && !strictSeen) {
      steps.push({ html: `목표는 ${REL_SYM[want]} 인데 모든 단계가 등호를 포함해요. 적어도 한 단계는 ${REL_SYM[want]} 여야 해요.`, status: "err" });
      ok = false;
    }
  }
  const exact = curAst && targetAst && toText(curAst) === toText(targetAst) && steps.length > 1;
  const reached = cur && target && relHolds(cur, target, "=", H).ok && steps.length > 1;
  if (ok && !exact && !reached && cur) {
    steps.push({ html: `아직 남은 목표: ${toHtml(curAst)} ${REL_SYM[want]} ${toHtml(targetAst)}. 한 단계 더 써 보거나 마지막 줄에 <code>자동</code> 을 써 보세요.`, status: "warn" });
    ok = false;
  }
  return { ok, steps, firstErr, almost: ok && !exact && reached, numeric };
}

// ---------- 그래프 ----------
function doPlot(line, rest, scope, P, defs) {
  let parts = splitTopLevel(rest);
  let range = null;
  let plotVar = null;
  const last = parts[parts.length - 1] || "";
  const rm = /^([A-Za-z])\s*(?:=|:|in|∈)\s*\[?\s*(.+?)\s*(?:\.\.|~|부터|to|,)\s*(.+?)\s*(?:까지)?\]?$/.exec(last);
  if (rm && parts.length > 1) {
    plotVar = rm[1];
    range = [evalNum(P(rm[2]), scope), evalNum(P(rm[3]), scope)];
    parts = parts.slice(0, -1);
    if (!(range[0] < range[1])) throw new MathError("그래프 범위는 '작은 수..큰 수' 로 써 주세요.", "예: 그래프 x^2, x = -3..3");
  }
  if (!parts.length) throw new MathError("그릴 식을 써 주세요.", "예: 그래프 x^2 - 2x");
  const fns = [];
  const points = [];
  for (let src of parts) {
    src = src.replace(/^\s*y\s*=\s*/, "");
    // 함수 이름만 쓰면 f(x)
    if (defs.has(src.trim()) && defs.get(src.trim()).params.length === 1) src = `${src.trim()}(x)`;
    const ast = P(src);
    if (ast.type === "rel") throw new MathError("그래프에는 'y = 식' 이나 식만 써 주세요.");
    let alg = null;
    try {
      alg = toAlg(ast, scope);
    } catch {
      /* 숫자로만 */
    }
    let v = plotVar;
    if (!v) {
      const vars = alg ? [...alg.vars()].filter((w) => w !== "π" && w !== "e" && w !== "ⅈ") : [];
      if (vars.length > 1) throw new MathError(`그래프는 변수가 하나인 식만 그릴 수 있어요. (지금: ${vars.join(", ")})`);
      v = vars[0] || "x";
    }
    plotVar = plotVar || v;
    const f = (x) => {
      try {
        return evalNum(ast, scope, { [v]: x });
      } catch {
        return NaN;
      }
    };
    fns.push({ html: toHtml(ast), text: toText(ast), f });
    // 다항식이면 x절편·y절편·꼭짓점(극값)을 정확한 값으로 표시
    const exactLabel = (rf) => {
      let t = rfText(rf).replace(/\*/g, "·").replace(/-/g, "−");
      const m = /^−(\S+) \+ (\S+)$/.exec(t);
      if (m) t = `${m[2]} − ${m[1]}`;
      return t.length > 18 ? fmtNum(rf.evalNum({})) : t;
    };
    const seen = new Set();
    const addPt = (x, y, label, kind) => {
      const key = `${x.toFixed(6)},${y.toFixed(6)}`;
      if (seen.has(key) || !isFinite(x) || !isFinite(y)) return;
      seen.add(key);
      points.push({ x, y, label, kind });
    };
    if (alg && alg.isPoly() && alg.num.vars(true).size <= 1) {
      const arr = toCoeffArray(alg.num, v);
      if (arr.every((c) => c !== null) && arr.length > 1) {
        const scale = alg.den.constValue();
        try {
          const s = solveUni(arr, v);
          for (const root of s.roots) {
            const x = root.value ? root.value.evalNum({}) : root.approx;
            addPt(x, 0, `(${root.value && !root.numericOnly ? exactLabel(root.value) : "≈" + fmtNum(x)}, 0)`, "root");
          }
        } catch {
          /* 무시 */
        }
        // 극값: 도함수의 근 (4차 이하)
        if (arr.length - 1 >= 2 && arr.length - 1 <= 4) {
          try {
            const darr = arr.slice(1).map((c, i) => c.mul(new Q(i + 1)));
            const s = solveUni(darr, v);
            for (const root of s.roots) {
              if (!root.value || root.numericOnly || root.mult % 2 === 0) continue;
              const yv = alg.subst(v, root.value);
              addPt(root.value.evalNum({}), yv.evalNum({}), `(${exactLabel(root.value)}, ${exactLabel(yv)})`, "ext");
            }
          } catch {
            /* 무시 */
          }
        }
        const y0 = new RF(fromCoeffArray([arr[0]], v)).div(RF.const(scale));
        addPt(0, y0.evalNum({}), `(0, ${exactLabel(y0)})`, "yint");
      }
    }
  }
  const r = result(line, "plot", "ok", `그래프: ${fns.map((f) => "y = " + f.html).join(", ")}`);
  // 범위에 π 가 있거나 삼각함수를 그리면 x축 눈금을 π 단위로
  const piTicks = /π|pi/.test(last) || parts.some((p) => /sin|cos|tan|사인|코사인|탄젠트/.test(p));
  r.graph = { fns, xmin: range ? range[0] : null, xmax: range ? range[1] : null, points, v: plotVar || "x", piTicks };
  return r;
}

export { Q };
