// 수학노트 → Lean 4 (Mathlib) 코드 내보내기.
// 수학노트가 커널로 확인한 증명서(가정의 결합 계수, 제곱합)를 Lean 전술의 힌트로 옮깁니다.
//   등식          → ring / field_simp; ring
//   가정이 있는 등식 → linear_combination (계수) * h₁ + …
//   부등식        → nlinarith [sq_nonneg (…), mul_nonneg …]
// 자동으로 옮기기 어려운 것은 sorry 와 설명 주석으로 남깁니다.
import { Q } from "./rational.js";
import { RF, Poly, atoms, isAtom, divExact } from "./poly.js";
import { polyToAst } from "./printer.js";
import { toAlg, makeScope } from "./algebra.js";
import { buildHyps, checkEqual, proveNonneg } from "./prove.js";

const FN = {
  sqrt: "Real.sqrt",
  sin: "Real.sin",
  cos: "Real.cos",
  tan: "Real.tan",
  ln: "Real.log",
  exp: "Real.exp",
  atan: "Real.arctan",
  asin: "Real.arcsin",
  acos: "Real.arccos",
};
const KOR_FN = { 사인: "sin", 코사인: "cos", 탄젠트: "tan", 루트: "sqrt", 로그: "ln", 절댓값: "abs" };
const SUB = "₀₁₂₃₄₅₆₇₈₉";
const sub = (n) => String(n).split("").map((d) => SUB[+d]).join("");

function identName(name) {
  if (name === "λ") return "lam";
  if (name === "π") return "π";
  return name.replace(/'/g, "'");
}

/** AST → Lean 식. ctx: { nat: Set (자연수 변수), bound: Set } */
export function leanExpr(n, ctx = {}, prec = 0) {
  const nat = ctx.nat || new Set();
  const wrap = (s, p) => (p < prec ? `(${s})` : s);
  switch (n.type) {
    case "num": {
      const q = n.value;
      if (q.d === 1n) return q.n < 0n ? wrap(`-${-q.n}`, 2) : String(q.n);
      return wrap(`${q.n < 0n ? "-" : ""}${q.n < 0n ? -q.n : q.n} / ${q.d}`, 3);
    }
    case "var":
      if (n.name === "ⅈ") return "Complex.I";
      if (n.name === "e") return ctx.complex ? "Complex.exp 1" : "Real.exp 1";
      if (ctx.inExp) return identName(n.name);
      if (ctx.complex && !ctx.inNat) return `(${identName(n.name)} : ℂ)`;
      if (nat.has(n.name) && !ctx.inNat) return `(${identName(n.name)} : ℝ)`;
      return identName(n.name);
    case "paren":
      return leanExpr(n.arg, ctx, prec);
    case "neg":
      return wrap(`-${leanExpr(n.arg, ctx, 4)}`, 2);
    case "bin": {
      const { op, left, right } = n;
      if (op === "+") return wrap(`${leanExpr(left, ctx, 1)} + ${leanExpr(right, ctx, 2)}`, 1);
      if (op === "-") return wrap(`${leanExpr(left, ctx, 1)} - ${leanExpr(right, ctx, 2)}`, 1);
      if (op === "*" || op === "·") return wrap(`${leanExpr(left, ctx, 3)} * ${leanExpr(right, ctx, 4)}`, 3);
      if (op === "/") return wrap(`${leanExpr(left, ctx, 3)} / ${leanExpr(right, ctx, 4)}`, 3);
      if (op === "^") {
        if (left.type === "var" && left.name === "e") return wrap(`${ctx.complex ? "Complex" : "Real"}.exp ${leanExpr(right, ctx, 9)}`, 8);
        if (ctx.complex) {
          let r0 = right;
          while (r0.type === "paren") r0 = r0.arg;
          if (r0.type === "var" || (r0.type === "num" && r0.value.d === 1n && r0.value.n >= 0n))
            return wrap(`${leanExpr(left, ctx, 6)} ^ ${leanExpr(r0, { ...ctx, inExp: true }, 9)}`, 5);
        }
        let r = right;
        while (r.type === "paren") r = r.arg;
        const negInt = r.type === "neg" && r.arg.type === "num" && r.arg.value.d === 1n;
        if (r.type === "num" && r.value.d === 1n && r.value.n >= 0n) return wrap(`${leanExpr(left, ctx, 6)} ^ ${r.value.n}`, 5);
        if (negInt) return wrap(`${leanExpr(left, ctx, 6)} ^ (-${r.arg.value.n} : ℤ)`, 5);
        if (r.type === "var" && nat.has(r.name)) return wrap(`${leanExpr(left, ctx, 6)} ^ ${identName(r.name)}`, 5);
        return wrap(`${leanExpr(left, ctx, 6)} ^ (${leanExpr(right, ctx, 0)} : ℝ)`, 5);
      }
      return wrap(`${leanExpr(left, ctx, 3)} ${op} ${leanExpr(right, ctx, 4)}`, 3);
    }
    case "call": {
      const name = KOR_FN[n.name] || n.name;
      const a = n.args;
      const arg = (i, p = 9) => leanExpr(a[i], ctx, p);
      if (name === "abs") return `|${leanExpr(a[0], ctx, 0)}|`;
      if (ctx.complex && ["sin", "cos", "tan", "exp"].includes(name)) return wrap(`Complex.${name} ${arg(0)}`, 8);
      if (ctx.complex && name === "abs") return wrap(`Complex.abs ${arg(0)}`, 8);
      if (name === "conj") return wrap(`(starRingEnd ℂ) ${arg(0)}`, 8);
      if (name === "re" || name === "Re" || name === "실수부") return `(${leanExpr(a[0], ctx, 0)}).re`;
      if (name === "im" || name === "Im" || name === "허수부") return `(${leanExpr(a[0], ctx, 0)}).im`;
      if (FN[name]) return wrap(`${FN[name]} ${arg(0)}`, 8);
      if (name === "log") return wrap(`Real.logb 10 ${arg(0)}`, 8);
      if (name === "log2") return wrap(`Real.logb 2 ${arg(0)}`, 8);
      if (name === "cbrt") return wrap(`${arg(0, 6)} ^ ((1 : ℝ) / 3)`, 5);
      if (name === "root") return wrap(`${arg(0, 6)} ^ ((1 : ℝ) / ${leanExpr(a[1], ctx, 9)})`, 5);
      if (name === "sec") return wrap(`1 / Real.cos ${arg(0)}`, 3);
      if (name === "csc") return wrap(`1 / Real.sin ${arg(0)}`, 3);
      if (name === "cot") return wrap(`Real.cos ${arg(0)} / Real.sin ${arg(0)}`, 3);
      if (name === "factorial") return `(Nat.factorial ${leanExpr(a[0], { ...ctx, inNat: true }, 9)} : ℝ)`;
      if (name === "sum" || name === "합" || name === "Σ") {
        const k = a[1].name;
        const inner = { ...ctx, nat: new Set([...nat, k]) };
        const lo = leanExpr(a[2], { ...inner, inNat: true }, 9);
        const hi = leanExpr(a[3], { ...inner, inNat: true }, 9);
        return wrap(`∑ ${identName(k)} ∈ Finset.Icc ${lo} ${hi}, ${leanExpr(a[0], inner, 1)}`, 0);
      }
      return wrap(`${identName(name)} ${a.map((_, i) => arg(i)).join(" ")}`, 8);
    }
    case "rel": {
      const op = { "=": "=", "≠": "≠", "<": "<", ">": ">", "≤": "≤", "≥": "≥" }[n.op] || n.op;
      // 숫자만 있으면 자연수로 읽히지 않도록 ℝ 로 못박음
      const l = leanExpr(n.left, ctx, 1);
      const noVar = collectVars(n, new Map()).size === 0;
      return `${noVar ? `(${l} : ${ctx.complex ? "ℂ" : "ℝ"})` : l} ${op} ${leanExpr(n.right, ctx, 1)}`;
    }
    case "and":
      return n.parts.map((p) => leanExpr(p, ctx, 1)).join(" ∧ ");
  }
  return "sorry";
}

function collectVars(n, defs, out = new Set(), bound = new Set()) {
  if (!n || typeof n !== "object") return out;
  if (n.type === "var") {
    if (!defs.has(n.name) && n.name !== "π" && n.name !== "e" && n.name !== "ⅈ" && !bound.has(n.name)) out.add(n.name);
    return out;
  }
  if (n.type === "call" && ["sum", "합", "Σ"].includes(n.name) && n.args[1]?.type === "var") {
    const b2 = new Set([...bound, n.args[1].name]);
    collectVars(n.args[0], defs, out, b2);
    collectVars(n.args[2], defs, out, bound);
    collectVars(n.args[3], defs, out, bound);
    return out;
  }
  for (const k of ["left", "right", "arg"]) if (n[k]) collectVars(n[k], defs, out, bound);
  if (n.args) for (const a of n.args) collectVars(a, defs, out, bound);
  if (n.parts) for (const a of n.parts) collectVars(a, defs, out, bound);
  return out;
}

function usedDefs(n, defs, out = new Set()) {
  if (!n || typeof n !== "object") return out;
  if ((n.type === "var" || n.type === "call") && defs.has(n.name) && !out.has(n.name)) {
    out.add(n.name);
    usedDefs(defs.get(n.name).body, defs, out);
  }
  for (const k of ["left", "right", "arg"]) if (n[k]) usedDefs(n[k], defs, out);
  if (n.args) for (const a of n.args) usedDefs(a, defs, out);
  return out;
}

const atomFns = (rf) => {
  const s = new Set();
  const walk = (r) => {
    for (const P of [r.num, r.den])
      for (const w of P.vars(true))
        if (isAtom(w)) {
          s.add(atoms.get(w).fn);
          walk(atoms.get(w).arg);
        }
  };
  walk(rf);
  return s;
};

const polyLean = (p, ctx) => leanExpr(polyToAst(p), ctx, 0);

/** AST 에 쓰인 함수 이름들, 분모(숫자가 아닌 나눗셈) 여부 */
function astInfo(n, defs, out = { fns: new Set(), den: false, sums: [] }, seen = new Set()) {
  if (!n || typeof n !== "object") return out;
  if (n.type === "call") {
    if (defs.has(n.name)) {
      if (!seen.has(n.name)) {
        seen.add(n.name);
        astInfo(defs.get(n.name).body, defs, out, seen);
      }
    } else if (["sum", "합", "Σ"].includes(n.name)) {
      out.fns.add("sum");
      out.sums.push(n);
    } else out.fns.add(KOR_FN[n.name] || n.name);
  }
  if (n.type === "var" && defs.has(n.name) && !seen.has(n.name)) {
    seen.add(n.name);
    astInfo(defs.get(n.name).body, defs, out, seen);
  }
  if (n.type === "bin" && n.op === "/" && n.right.type !== "num") out.den = true;
  if (n.type === "bin" && n.op === "^") {
    let r = n.right;
    while (r.type === "paren") r = r.arg;
    if (!(r.type === "num" && r.value.d === 1n) && !(r.type === "neg" && r.arg.type === "num")) out.fns.add(n.left.type === "var" && n.left.name === "e" ? "exp" : "rpow");
    if (r.type === "neg") out.den = true;
  }
  for (const k of ["left", "right", "arg"]) if (n[k]) astInfo(n[k], defs, out, seen);
  if (n.args) for (const a of n.args) astInfo(a, defs, out, seen);
  return out;
}

function nonnegProof(h, name) {
  // h: { op } 가정 → 0 ≤ (큰 쪽 − 작은 쪽) 의 증명
  if (h.op === "≥" || h.op === "≤") return `sub_nonneg.2 ${name}`;
  return `sub_nonneg.2 ${name}.le`;
}

/** 관계식 하나에 대한 전술. { lines: string[], sure: boolean, note } */
const astJson = (x) => JSON.stringify(x, (k, v) => (typeof v === "bigint" ? String(v) : v));

function tacticFor(info, defs, ctx, hypNames) {
  const scope = makeScope(defs);
  const ast = info.ast;
  if (ctx.complex) {
    const txt = astJson(ast);
    if (/"name":"e"/.test(txt) && /"name":"π"/.test(txt) && ast.op === "=")
      return { lines: ["rw [mul_comm]", "simp [Complex.exp_pi_mul_I]"], sure: false, note: "오일러 등식: Mathlib 의 Complex.exp_pi_mul_I (exp (π * I) = -1) 을 써요.", conds: [] };
    return {
      lines: ["sorry"],
      sure: false,
      note: "복소수 명제예요. Complex.ext_iff, Complex.I_sq, Complex.exp_mul_I (오일러 공식), Complex.cos_add_sin_mul_I_pow (드무아브르) 같은 정리로 채워 보세요.",
      conds: [],
    };
  }
  const L = toAlg(ast.left, scope);
  const R = toAlg(ast.right, scope);
  const hyps = (info.hyps || []).map((h) => ({ left: toAlg(h.left, scope), right: toAlg(h.right, scope), op: h.op }));
  const H = buildHyps(hyps);
  const conds = [...scope.conds.values()];
  const ai = astInfo(ast, defs);
  const fns = new Set([...atomFns(L), ...atomFns(R), ...ai.fns]);
  const names = [...usedDefs(ast, defs)];
  const pre = names.length ? [`unfold ${names.map(identName).join(" ")}`] : [];
  if (fns.has("sum") && ast.op === "=" && ctx.nat.size === 1) {
    const [n] = ctx.nat;
    return {
      lines: [`induction ${identName(n)} with`, "| zero => simp", `| succ k ih =>`, "    rw [Finset.sum_Icc_succ_top (by omega), ih]", "    push_cast", "    ring"],
      sure: false,
      note: "Σ 의 닫힌 꼴은 귀납법으로 증명해요.",
      conds: [],
    };
  }
  if (info.induction) return { lines: ["sorry"], sure: false, note: `수학노트에서는 ${info.induction.n} 에 대한 귀납법으로 증명했어요. Lean 에서는 \`induction\` 과 \`Finset.sum_Icc_succ_top\` 등으로 채워 보세요.`, conds };
  if (ast.op === "=") {
    const c = checkEqual(L, R, H);
    if (!c.ok) return { lines: ["sorry"], sure: false, note: "수학노트가 단계별 증명으로 확인했지만, 한 번에 옮길 전술을 찾지 못했어요.", conds };
    if (c.how === "numeric") return { lines: ["sorry"], sure: false, note: "수학노트에서도 수치로만 확인한 등식이에요.", conds };
    const hypFns = new Set(hyps.flatMap((h) => [...atomFns(h.left), ...atomFns(h.right)]));
    const allFns = new Set([...fns, ...hypFns]);
    if (c.how === "hyp" && c.cert.type === "ideal" && !allFns.size) {
      const eqIdx = [];
      hyps.forEach((h, i) => h.op === "=" && eqIdx.push(i));
      const terms = [];
      c.cert.gens.forEach((g, k) => {
        const cof = c.cert.cofs[k];
        if (cof.isZero()) return;
        const j = H.eqs.indexOf(g);
        if (j < 0) return;
        const hyp = hyps[eqIdx[j]];
        const d = hyp.left.sub(hyp.right);
        // gens = (L−R)·분모 이므로 계수에 분모를 곱함
        const coef = cof.mul(d.den);
        terms.push(`(${polyLean(coef, ctx)}) * ${hypNames[eqIdx[j]]}`);
      });
      const goalDen = L.sub(R).den;
      if (goalDen.isConst() && terms.length) return { lines: [...pre, `linear_combination ${terms.join(" + ")}`], sure: true, conds };
    }
    if (c.how === "hyp" && c.cert.type === "ideal" && [...allFns].every((f) => f === "sin" || f === "cos")) {
      const lc = trigLinearCombination(c.cert, H, hyps, hypNames, ctx);
      if (lc) return { lines: [...pre, lc], sure: true, conds };
    }
    if (!fns.size) {
      const hasDen = ai.den || !L.den.isConst() || !R.den.isConst();
      if (c.how === "direct") return { lines: [...pre, ...(hasDen ? ["field_simp"] : []), "ring"], sure: !hasDen, conds };
      return { lines: [...pre, "nlinarith [" + hypNames.join(", ") + "]"], sure: false, conds };
    }
    if ([...fns].every((f) => f === "sin" || f === "cos"))
      return {
        lines: [...pre, "(try simp only [Real.sin_sq, Real.sin_two_mul, Real.cos_two_mul, Real.sin_add, Real.cos_add, Real.sin_sub, Real.cos_sub]) <;> ring_nf"],
        sure: false,
        conds,
      };
    if ([...fns].every((f) => f === "exp")) return { lines: [...pre, "(try simp only [Real.exp_add, Real.exp_sub, Real.exp_neg]) <;> ring_nf"], sure: false, conds };
    return { lines: ["sorry"], sure: false, note: "근호·로그가 들어간 등식이라 전술을 직접 채워야 해요 (수학노트에서는 커널로 확인됨).", conds };
  }
  // 부등식
  const strict = ast.op === ">" || ast.op === "<";
  const D = ast.op === "≥" || ast.op === ">" ? L.sub(R) : R.sub(L);
  if (fns.size) return { lines: ["sorry"], sure: false, note: "함수(√, sin, |x| 등)가 들어간 부등식이라 전술을 직접 채워야 해요.", conds };
  let pr = null;
  try {
    pr = proveNonneg(D, strict, H);
  } catch {
    pr = null;
  }
  if (!pr || !pr.ok || !pr.cert) return { lines: ["sorry"], sure: false, note: "경우 나누기·단계별 증명으로 확인한 부등식이에요. nlinarith 에 힌트를 더 줘 보세요.", conds };
  const ineqIdx = [];
  hyps.forEach((h, i) => h.op !== "=" && h.op !== "≠" && ineqIdx.push(i));
  const hints = [];
  for (const t of pr.cert.terms) {
    const parts = [...t.sq.map((q) => `sq_nonneg (${polyLean(q, ctx)})`), ...t.hyps.map((k) => nonnegProof(hyps[ineqIdx[k]], hypNames[ineqIdx[k]]))];
    if (!parts.length) continue;
    hints.push(parts.reduce((a, b) => `mul_nonneg (${a}) (${b})`));
  }
  for (const n of hypNames) if (!hints.includes(n)) hints.push(n);
  const uniq = [...new Set(hints)];
  return { lines: [...pre, uniq.length ? `nlinarith [${uniq.join(", ")}]` : strict ? "positivity" : "nlinarith"], sure: D.den.isConst() && !names.length, conds };
}

/** sin, cos 원자를 보통 문자로 바꿔 (sin² + cos² − 1) 의 배수까지 계수를 구함 */
function trigLinearCombination(cert, H, hyps, hypNames, ctx) {
  const ren = new Map();
  const back = new Map();
  const plain = (P) =>
    Poly.fromTerms(
      [...P.terms.values()].map(({ m, c }) => ({
        m: m
          .map(([w, e]) => {
            const at = atoms.get(w);
            if (at && (at.fn === "sin" || at.fn === "cos")) {
              if (!ren.has(w)) {
                const nm = "\u0002" + ren.size;
                ren.set(w, nm);
                back.set(nm, w);
              }
              return [ren.get(w), e];
            }
            return [w, e];
          })
          .sort((a, b) => (a[0] < b[0] ? -1 : 1)),
        c,
      })),
    );
  const unplain = (P) => Poly.fromTerms([...P.terms.values()].map(({ m, c }) => ({ m: m.map(([w, e]) => [back.get(w) || w, e]), c })));
  const eqIdx = [];
  hyps.forEach((h, i) => h.op === "=" && eqIdx.push(i));
  let resid = plain(cert.target);
  const terms = [];
  cert.gens.forEach((g, k) => {
    const cof = cert.cofs[k];
    if (cof.isZero()) return;
    const j = H.eqs.indexOf(g);
    if (j < 0) return;
    resid = resid.sub(plain(cof).mul(plain(g)));
    terms.push(`(${polyLean(cof, ctx)}) * ${hypNames[eqIdx[j]]}`);
  });
  if (!resid.isZero()) {
    const sins = [...ren.keys()].filter((w) => atoms.get(w).fn === "sin");
    if (sins.length !== 1) return null;
    const S = ren.get(sins[0]);
    const Cn = ren.get(atoms.get(sins[0]).partner) || "\u0002x";
    const g = Poly.var(S).pow(2).add(Poly.var(Cn).pow(2)).sub(Poly.const(1));
    const q = divExact(resid, g);
    if (!q) return null;
    const argAst = rfAst(atoms.get(sins[0]).arg);
    terms.push(`(${polyLean(unplain(q), ctx)}) * Real.sin_sq_add_cos_sq ${leanExpr(argAst, ctx, 9)}`);
  }
  return terms.length ? `linear_combination ${terms.join(" + ")}` : null;
}

function condLean(c, ctx) {
  const e = leanExpr(rfAst(c.rf), ctx, 1);
  return c.op === "≠" ? `${e} ≠ 0` : c.op === "≥" ? `0 ≤ ${e}` : `0 < ${e}`;
}
const rfAst = (rf) => (rf.den.isConst() ? polyToAst(rf.num.scale(Q.ONE.div(rf.den.constValue()))) : { type: "bin", op: "/", left: polyToAst(rf.num), right: polyToAst(rf.den) });

/** 결과 목록 → Lean 4 소스 */
export function toLean(results, { title = "수학노트" } = {}) {
  const defs = new Map();
  const out = [];
  let thm = 0;
  let sorries = 0;
  out.push("import Mathlib");
  out.push("");
  out.push("open Real");
  out.push("");
  out.push(`/-! ${title.replace(/-\//g, "")} — 수학노트에서 내보낸 Lean 4 코드`);
  out.push("  각 명제는 수학노트가 확인한 것이에요. `sorry` 로 남은 곳은 직접 전술을 채워 보세요. -/");
  out.push("");
  for (const r of results) {
    const L = r.lean;
    if (!L) continue;
    if (L.def) {
      const { name, params, body } = L.def;
      defs.set(name, { params, body });
      const bind = params.length ? " " + params.map((p) => `(${identName(p)} : ℝ)`).join(" ") : "";
      out.push(`-- ${r.line}번째 줄`);
      out.push(`noncomputable def ${identName(name)}${bind} : ℝ := ${leanExpr(body, {}, 0)}`);
      out.push("");
      continue;
    }
    if (L.compute) {
      const { ast, value, assigns } = L.compute;
      if (assigns || !value.isConst() || collectVars(ast, defs).size) continue;
      const names = [...usedDefs(ast, defs)];
      out.push(`-- ${r.line}번째 줄: 계산`);
      out.push(`example : (${leanExpr(ast, {}, 0)} : ℝ) = ${leanExpr(polyToAst(value.num.scale(Q.ONE.div(value.den.constValue()))), {}, 1)} := by`);
      out.push(`  norm_num${names.length ? ` [${names.map(identName).join(", ")}]` : ""}`);
      out.push("");
      continue;
    }
    if (L.solve) {
      out.push(`-- ${r.line}번째 줄: 풀기 — 찾은 해를 넣으면 성립하는지 확인`);
      let any = false;
      for (const sol of L.solve.solutions) {
        const vals = new Map([...sol.entries()].map(([v, x]) => [v, x.value]));
        if (![...vals.values()].every((x) => x.isConst())) {
          out.push(`--   ${[...vals.entries()].map(([v]) => v).join(", ")}: 근호가 있는 해는 생략했어요.`);
          continue;
        }
        for (const eq of L.solve.eqs) {
          const sAst = substNum(eq, vals);
          out.push(`example : ${leanExpr(sAst, {}, 0)} := by norm_num`);
          any = true;
        }
      }
      if (!any) out.push("--   (옮길 수 있는 유리수 해가 없어요)");
      out.push("");
      continue;
    }
    if (!L.ast || L.ast.type !== "rel") continue;
    const ctx = { nat: new Set(L.induction ? [L.induction.n] : []), complex: /"name":"ⅈ"/.test(astJson([L.ast, L.hyps || []])) };
    for (const sm of astInfo(L.ast, defs).sums) {
      let hi = sm.args[3];
      while (hi.type === "paren") hi = hi.arg;
      if (hi.type === "var") ctx.nat.add(hi.name);
    }
    const vars = [...collectVars(L.ast, defs)];
    for (const h of L.hyps || []) for (const v of collectVars(h, defs)) if (!vars.includes(v)) vars.push(v);
    vars.sort();
    const hypNames = (L.hyps || []).map((_, i) => `h${sub(i + 1)}`);
    let tac;
    try {
      tac = tacticFor(L, defs, ctx, hypNames);
    } catch {
      tac = { lines: ["sorry"], sure: false, note: "전술을 만들지 못했어요.", conds: [] };
    }
    const binders = [];
    const realVars = vars.filter((v) => !ctx.nat.has(v));
    const natVars = vars.filter((v) => ctx.nat.has(v));
    if (realVars.length) binders.push(`(${realVars.map(identName).join(" ")} : ℝ)`);
    if (natVars.length) binders.push(`(${natVars.map(identName).join(" ")} : ℕ)`);
    if (L.induction && L.induction.start > 0) binders.push(`(hn : ${L.induction.start} ≤ ${identName(L.induction.n)})`);
    (L.hyps || []).forEach((h, i) => binders.push(`(${hypNames[i]} : ${leanExpr({ ...h, type: "rel" }, ctx, 0)})`));
    (tac.conds || []).forEach((c, i) => binders.push(`(hc${sub(i + 1)} : ${condLean(c, ctx)})`));
    thm++;
    const nm = L.name ? identName(L.name.replace(/\s+/g, "_")) : `노트_${thm}`;
    out.push(`-- ${r.line}번째 줄${r.trust === "kernel" ? " (수학노트 커널 확인 ✓)" : ""}${tac.sure ? "" : " — 전술은 확인이 필요해요"}`);
    if (tac.note) out.push(`-- ${tac.note}`);
    out.push(`theorem ${nm}${binders.length ? " " + binders.join(" ") : ""} :`);
    out.push(`    ${leanExpr(L.ast, ctx, 0)} := by`);
    for (const l of tac.lines) out.push(`  ${l}`);
    if (tac.lines.includes("sorry")) sorries++;
    out.push("");
  }
  if (out.length <= 8) out.push("-- 내보낼 정의·증명이 없어요. 정의, 확인, 자동증명, 정리를 써 보세요.");
  return { code: out.join("\n"), sorries };
}

function substNum(ast, vals) {
  const rec = (n) => {
    if (n.type === "var" && vals.has(n.name)) return { type: "paren", arg: polyToAst(vals.get(n.name).num.scale(Q.ONE.div(vals.get(n.name).den.constValue()))) };
    if (n.type === "bin" || n.type === "rel") return { ...n, left: rec(n.left), right: rec(n.right) };
    if (n.type === "neg" || n.type === "paren") return { ...n, arg: rec(n.arg) };
    if (n.type === "call") return { ...n, args: n.args.map(rec) };
    return n;
  };
  return rec(ast);
}

export function leanWebUrl(code) {
  return "https://live.lean-lang.org/#code=" + encodeURIComponent(code);
}

void RF;
