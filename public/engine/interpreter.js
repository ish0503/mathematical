// 사용자가 쓴 글(여러 줄)을 한 줄씩 읽고 실행합니다.
import { Q, MathError, primeFactors } from "./rational.js";
import { parse, splitTopLevel, BUILTIN_FUNCS, CONSTANTS } from "./parser.js";
import { toAlg, evalNum, makeScope, derivRF } from "./algebra.js";
import { toHtml, toText, rfHtml, rfText, rfToAst, fmtNum } from "./printer.js";
import { factorPoly, factorAst, solveEquations, rootHtml, solveUni } from "./solve.js";
import { toCoeffArray, isAtom } from "./poly.js";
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
} from "./prove.js";

const KEYWORDS = [
  ["define", ["정의", "def", "define", "let"]],
  ["compute", ["계산", "eval", "calc", "compute", "값"]],
  ["expand", ["전개", "expand", "간단히", "simplify"]],
  ["primefactor", ["소인수분해", "primefactor", "primes"]],
  ["factor", ["인수분해", "factor"]],
  ["solve", ["풀기", "풀어", "solve"]],
  ["diff", ["미분", "diff", "derivative"]],
  ["check", ["확인", "check", "참거짓"]],
  ["autoprove", ["자동증명", "증명해", "prove"]],
  ["theorem", ["정리", "theorem", "lemma", "명제", "보조정리"]],
  ["plot", ["그래프", "plot", "graph", "그려"]],
  ["assume", ["가정", "assume", "given"]],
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

export function run(source) {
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

  let i = 0;
  while (i < lines.length) {
    const lineNo = i + 1;
    const { code, note } = stripComment(lines[i]);
    i++;
    if (!code) continue;
    let [kind, rest] = splitKeyword(code);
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
        case "check":
          out.push(doCheck(lineNo, rest, scope, P));
          break;
        case "autoprove": {
          const r = doAutoProve(lineNo, rest, scope, P, [], null);
          r.autoCmd = rest;
          out.push(r);
          break;
        }
        case "plot":
          out.push(doPlot(lineNo, rest, scope, P, defs));
          break;
        case "theorem": {
          const r = doTheorem(lineNo, rest, lines, i, scope, P, theorems, note);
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
        case "end":
          out.push(result(lineNo, "info", "warn", "'끝' 앞에 시작한 증명이 없어요."));
          break;
      }
    } catch (e) {
      out.push(errorResult(lineNo, e, code));
    }
  }
  return out;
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
  const vars = [...value.vars()].filter((v) => v !== "π" && v !== "e");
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
function doSolve(line, rest, scope, P) {
  let hint = null;
  const hm = /^([A-Za-zͰ-Ͽ])\s*(?:에\s*대해|:)\s*(.+)$/s.exec(rest);
  if (hm) {
    hint = hm[1];
    rest = hm[2];
  }
  const parts = splitTopLevel(rest);
  if (!parts.length) throw new MathError("풀 방정식을 써 주세요.", "예: 풀기 x^2 - 5x + 6 = 0");
  const eqs = parts.map((s) => {
    const ast = P(s);
    if (ast.type !== "rel") return { ast: { type: "rel", op: "=", left: ast, right: { type: "num", value: Q.ZERO } } };
    if (ast.op !== "=") throw new MathError("부등식 풀기는 아직 지원하지 않아요. '확인' 이나 '자동증명' 을 써 보세요.");
    return { ast };
  });
  for (const e of eqs) {
    e.left = toAlg(e.ast.left, scope);
    e.right = toAlg(e.ast.right, scope);
  }
  const sol = solveEquations(eqs, hint);
  const r = result(line, "solve", "ok", eqs.map((e) => toHtml(e.ast)).join(", "));
  r.steps = sol.steps.map((s) => ({ html: s, status: "info" }));
  const answers = [];
  if (sol.identity) answers.push("모든 수");
  for (const s of sol.solutions) {
    const vs = [...s.keys()].sort();
    const txt = vs.map((v) => `${Vh(v)}${s.get(v).value ? " = " : " "}${rootHtml(s.get(v))}${s.get(v).mult > 1 ? " (중근)" : ""}`).join(", ");
    // 검산
    let verified = true;
    let exact = true;
    for (const e of eqs) {
      let d = e.left.sub(e.right);
      for (const v of vs) {
        const x = s.get(v);
        if (!x.value) exact = false;
        else d = d.subst(v, x.value);
      }
      if (exact && !d.isZero()) verified = false;
    }
    answers.push(txt + (exact ? (verified ? ' <span class="okmark">✓ 검산</span>' : ' <span class="warnmark">검산 실패</span>') : ""));
  }
  if (answers.length) r.body.push("<b>답:</b> " + answers.join("<br>"));
  else if (!sol.complex.length) r.body.push("<b>답:</b> 해가 없어요.");
  if (sol.complex.length) r.body.push("<b>복소수 해:</b> " + sol.complex.join(", "));
  r.text = sol.solutions.map((s) => [...s.keys()].sort().map((v) => `${v}=${s.get(v).value ? rfText(s.get(v).value) : "≈" + fmtNum(s.get(v).approx)}`).join(",")).join("; ");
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
    const vars = [...f.vars()].filter((w) => w !== "π" && w !== "e");
    v = vars.includes("x") ? "x" : vars.sort()[0] || "x";
  }
  const d = derivRF(f, v);
  const r = result(line, "diff", "ok", `d/d${Vh(v)} [${toHtml(ast)}] = ${rfHtml(d)}`);
  r.text = rfText(d);
  if (f.isPoly() && [...f.num.vars(true)].every((w) => !isAtom(w))) r.body.push("다항식 미분: (x<sup>n</sup>)′ = n·x<sup>n−1</sup> 을 각 항에 적용했어요.");
  else r.body.push("곱·몫·합성함수의 미분법을 적용하고 정리했어요.");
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
  const vars = [...L.sub(R).vars()].filter((v) => v !== "π" && v !== "e");
  if (ast.op === "=" || ast.op === "≠") {
    const c = checkEqual(L, R);
    const eq = c.ok;
    const truth = ast.op === "=" ? eq : !eq;
    const r = result(line, "check", truth ? "ok" : "err", `${toHtml(ast)} — ${truth ? "참" : "거짓"}${vars.length && ast.op === "=" && eq ? " (항상 성립하는 항등식)" : ""}`);
    r.truth = truth;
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
  return r;
}

// ---------- 자동 증명 ----------
function doAutoProve(line, rest, scope, P, hypAsts, name) {
  const ast = typeof rest === "string" ? P(rest) : rest;
  if (ast.type !== "rel") throw new MathError("증명할 등식이나 부등식을 써 주세요.", "예: 자동증명 (a+b)^2 = a^2 + 2ab + b^2");
  const hyps = hypAsts.map((h) => ({ left: toAlg(h.left, scope), right: toAlg(h.right, scope) }));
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
      return r;
    }
    const r = result(line, "proof", "err", `${title} — 증명할 수 없어요`);
    r.body.push(`정리해 보면 (왼쪽) − (오른쪽) = ${rfHtml(pr.diff)} 이라서 0이 아니에요.`);
    if (pr.counterexample) r.body.push(`반례: ${valsHtml(pr.counterexample)} 이면 왼쪽 = ${fmtNum(pr.ceLeft)}, 오른쪽 = ${fmtNum(pr.ceRight)} 이에요. 그래서 이 명제는 거짓이에요.`);
    if (hyps.length) r.body.push("주어진 가정만으로는 같다는 것을 보이지 못했어요.");
    return r;
  }
  if (ast.op === "≠") throw new MathError("≠ 는 증명 대신 '확인' 을 써 주세요.");
  if (hyps.length) throw new MathError("가정이 있는 부등식은 아직 자동으로 증명하지 못해요.");
  const pr = autoProveIneq(ast.left, ast.op, ast.right, scope);
  const r = ineqResult(line, ast, pr, "proof");
  r.title = title + r.title.slice(toHtml(ast).length);
  r.proven = pr.ok;
  return r;
}

// ---------- 정리와 증명 ----------
function splitChain(s) {
  // 최상위 '=' 로 나눔 (<=, >=, != 제외)
  const parts = [];
  let depth = 0;
  let cur = "";
  for (let k = 0; k < s.length; k++) {
    const ch = s[k];
    if ("([{".includes(ch)) depth++;
    if (")]}".includes(ch)) depth--;
    if (ch === "=" && depth === 0 && !"<>!:".includes(s[k - 1] || "") && s[k + 1] !== "=") {
      parts.push(cur);
      cur = "";
    } else cur += ch;
  }
  parts.push(cur);
  return parts.map((x) => x.trim());
}

function doTheorem(line, rest, lines, i, scope, P, theorems, note) {
  const m = /^([^:]+?)\s*:\s*(.+)$/s.exec(rest);
  let name, stmtSrc;
  if (m && !/[=<>≤≥]/.test(m[1])) {
    name = m[1].trim();
    stmtSrc = m[2];
  } else {
    name = `정리${theorems.size + 1}`;
    stmtSrc = rest;
  }
  const goal = P(stmtSrc);
  if (goal.type !== "rel") throw new MathError("정리에는 등식이나 부등식을 써야 해요.", "예: 정리 제곱공식: (a+b)^2 = a^2 + 2ab + b^2");
  // 가정
  const hyps = [];
  let j = i;
  const hypHtml = [];
  for (; j < lines.length; j++) {
    const { code } = stripComment(lines[j]);
    if (!code) continue;
    const [k, r] = splitKeyword(code);
    if (k !== "assume") break;
    const hs = r.replace(/^[^:=]+:\s*/, (x) => (/[=<>]/.test(x) ? x : ""));
    const hast = P(hs);
    if (hast.type !== "rel" || hast.op !== "=") throw new MathError("가정은 지금은 등식(=)만 쓸 수 있어요.", null);
    hyps.push(hast);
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
    theorems.set(name, { goal, proven: !!r.proven });
    return { result: r, next };
  };
  if (k2 !== "proof") {
    // 증명 없이 선언만
    const r = doAutoProve(line, goal, scope, P, hyps, name);
    const r2 = result(line, "theorem", "warn", `<b>${escapeHtml(name)}</b>: ${toHtml(goal)} — 증명이 아직 없어요`);
    if (r.proven) r2.body.push("자동 증명이 가능해요. 아래에 <code>증명 자동</code> 을 써 보세요.");
    else if (r.status === "err") {
      r2.status = "err";
      r2.body.push(...r.body);
    }
    return res(r2, j);
  }
  const startIdx = proofLine + 1;
  if (/^(자동|auto|automatic)(\s|$)/.test(proofRest)) {
    const r = doAutoProve(line, goal, scope, P, hyps, name);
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
    if (kk && kk !== "assume") break; // 다음 명령이 시작되면 증명이 끝난 것으로
    stepsSrc.push({ src: code, line: k + 1, note: nt });
  }
  const r = checkProof(line, name, goal, hyps, stepsSrc, scope, P);
  if (!endFound) r.body.push("증명 마지막에 <code>끝</code> 을 써 주세요.");
  return res(r, k);
}

function checkProof(line, name, goal, hypAsts, stepsSrc, scope, P) {
  const hyps = hypAsts.map((h) => ({ left: toAlg(h.left, scope), right: toAlg(h.right, scope) }));
  const H = buildHyps(hyps);
  const title = `<b>${escapeHtml(name)}</b>: ${toHtml(goal)}`;
  if (goal.op !== "=") {
    const r = doAutoProve(line, goal, scope, P, hypAsts, name);
    r.body.push("부등식은 지금은 단계별 검사 대신 자동 증명으로 확인했어요.");
    return r;
  }
  // 단계 펼치기
  const items = [];
  for (const s of stepsSrc) {
    let src = s.src.trim();
    if (/^(자동|나머지는\s*자동|auto)$/.test(src)) {
      items.push({ auto: true, line: s.line });
      continue;
    }
    const startsEq = src.startsWith("=");
    if (startsEq) src = src.slice(1);
    const parts = splitChain(src);
    parts.forEach((p, idx) => {
      if (!p) return;
      items.push({ src: p, line: s.line, note: idx === parts.length - 1 ? s.note : null, cont: startsEq || idx > 0 });
    });
  }
  const steps = [];
  const L = toAlg(goal.left, scope);
  const R = toAlg(goal.right, scope);
  let cur = null;
  let curAst = null;
  let target = null;
  let targetAst = null;
  let allOk = true;
  let firstErr = null;
  for (const it of items) {
    if (it.auto) {
      if (!cur) {
        cur = L;
        curAst = goal.left;
        target = R;
        targetAst = goal.right;
      }
      const c = checkEqual(cur, target, H);
      steps.push({ html: `= ${toHtml(targetAst)}`, reason: "자동", status: c.ok ? "ok" : "err", hint: c.ok ? null : `차이: ${rfHtml(c.diff)}`, line: it.line });
      if (!c.ok) allOk = false;
      cur = target;
      curAst = targetAst;
      continue;
    }
    let ast;
    try {
      ast = P(it.src);
    } catch (e) {
      steps.push({ html: escapeHtml(it.src), status: "err", hint: e.message, line: it.line });
      allOk = false;
      firstErr = firstErr || it.line;
      continue;
    }
    const val = toAlg(ast, scope);
    if (!cur) {
      // 첫 식: 목표의 왼쪽(또는 오른쪽)에서 시작
      if (checkEqual(val, L, H).ok) {
        target = R;
        targetAst = goal.right;
      } else if (checkEqual(val, R, H).ok) {
        target = L;
        targetAst = goal.left;
      } else {
        steps.push({ html: toHtml(ast), status: "err", hint: "증명은 목표의 왼쪽(또는 오른쪽) 식에서 시작해야 해요.", line: it.line });
        allOk = false;
        cur = val;
        curAst = ast;
        target = R;
        targetAst = goal.right;
        continue;
      }
      steps.push({ html: toHtml(ast), status: "start", reason: "시작", line: it.line, state: `남은 목표: ${toHtml(ast)} = ${toHtml(targetAst)}` });
      cur = val;
      curAst = ast;
      continue;
    }
    const c = checkEqual(cur, val, H);
    const st = { html: `= ${toHtml(ast)}`, reason: it.note, line: it.line };
    if (c.ok) {
      st.status = c.how === "numeric" ? "warn" : "ok";
      if (c.how === "hyp") st.how = "가정 사용";
      if (c.how === "numeric") st.hint = "수치로는 같지만 기호로 확인하지 못했어요.";
    } else {
      st.status = "err";
      st.hint = `바로 앞 식(${toHtml(curAst)})과 같지 않아요. 차이: (앞 식) − (이 식) = ${rfHtml(c.diff)}`;
      allOk = false;
      firstErr = firstErr || it.line;
    }
    cur = val;
    curAst = ast;
    const done = toText(ast) === toText(targetAst);
    st.state = done ? "목표에 도달했어요 🎉" : `남은 목표: ${toHtml(ast)} = ${toHtml(targetAst)}`;
    steps.push(st);
  }
  const exactReach = curAst && targetAst && toText(curAst) === toText(targetAst) && steps.length > 1;
  const reached = cur && target && checkEqual(cur, target, H).ok && steps.length > 1;
  const ok = allOk && exactReach;
  const almost = allOk && reached && !exactReach;
  const r = result(line, "proof", ok ? "ok" : almost ? "warn" : "err", `${title} — ${ok ? "증명 완료 ∎" : almost ? "거의 다 왔어요" : "증명이 아직 완성되지 않았어요"}`);
  if (almost) r.body.push(`지금까지의 단계는 모두 맞아요. 마지막에 <code>= ${escapeHtml(toText(targetAst))}</code> 한 줄을 더 쓰면 증명이 끝나요 (이 단계도 정리하면 맞는 식이에요).`);
  r.steps = steps;
  r.proven = ok;
  if (!steps.length) r.body.push("증명 단계가 없어요. 목표의 왼쪽 식부터 한 줄씩 '= 다음 식' 으로 써 보세요. 또는 <code>증명 자동</code>.");
  else if (allOk && !reached && cur) r.body.push(`아직 남은 목표: ${toHtml(curAst)} = ${toHtml(targetAst)}. 한 단계 더 써 보거나 마지막 줄에 <code>자동</code> 을 써 보세요.`);
  if (firstErr) r.errLine = firstErr;
  return r;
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
      const vars = alg ? [...alg.vars()].filter((w) => w !== "π" && w !== "e") : [];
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
    // 다항식이면 x절편·y절편 표시
    if (alg && alg.isPoly() && alg.num.vars(true).size <= 1) {
      const arr = toCoeffArray(alg.num, v);
      if (arr.every((c) => c !== null) && arr.length > 1) {
        try {
          const s = solveUni(arr, v);
          for (const root of s.roots) {
            const x = root.value ? root.value.evalNum({}) : root.approx;
            if (isFinite(x)) points.push({ x, y: 0, label: `(${fmtNum(x)}, 0)` });
          }
        } catch {
          /* 무시 */
        }
      }
      const y0 = f(0);
      if (isFinite(y0)) points.push({ x: 0, y: y0, label: `(0, ${fmtNum(y0)})` });
    }
  }
  const r = result(line, "plot", "ok", `그래프: ${fns.map((f) => "y = " + f.html).join(", ")}`);
  r.graph = { fns, xmin: range ? range[0] : null, xmax: range ? range[1] : null, points, v: plotVar || "x" };
  return r;
}

export { Q };
