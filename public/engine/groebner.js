// Gröbner 기저 (Buchberger 알고리즘). 가정들로부터 등식이 따라 나오는지 판정하고,
// "결론 = Σ cᵢ · 가정ᵢ" 의 계수 cᵢ (증명서)를 함께 돌려줍니다.
import { Q, MathError, checkTime } from "./rational.js";
import { Poly } from "./poly.js";

// 단항식: Map(var -> exp)
const monoOf = (m) => new Map(m);
const deg = (mm) => [...mm.values()].reduce((a, b) => a + b, 0);

function makeCmp(order, lex) {
  if (lex)
    return (a, b) => {
      for (const v of order) {
        const ea = a.get(v) || 0;
        const eb = b.get(v) || 0;
        if (ea !== eb) return ea - eb;
      }
      return 0;
    };
  // grevlex
  return (a, b) => {
    const da = deg(a);
    const db = deg(b);
    if (da !== db) return da - db;
    for (let i = order.length - 1; i >= 0; i--) {
      const ea = a.get(order[i]) || 0;
      const eb = b.get(order[i]) || 0;
      if (ea !== eb) return eb - ea;
    }
    return 0;
  };
}

function lt(p, cmp) {
  let best = null;
  for (const t of p.terms.values()) {
    const mm = monoOf(t.m);
    if (!best || cmp(mm, best.mm) > 0) best = { mm, c: t.c, m: t.m };
  }
  return best;
}

function divides(a, b) {
  for (const [v, e] of a) if ((b.get(v) || 0) < e) return false;
  return true;
}
function quotMono(b, a) {
  const out = [];
  for (const [v, e] of b) {
    const k = e - (a.get(v) || 0);
    if (k) out.push([v, k]);
  }
  return out.sort((x, y) => (x[0] < y[0] ? -1 : 1));
}
function lcmMono(a, b) {
  const out = new Map(a);
  for (const [v, e] of b) out.set(v, Math.max(out.get(v) || 0, e));
  return out;
}
const termPoly = (m, c) => Poly.fromTerms([{ m: Array.isArray(m) ? m : [...m.entries()].sort((x, y) => (x[0] < y[0] ? -1 : 1)), c }]);

/** f 를 기저로 나눔: { r, quots } */
function reduce(f, basis, cmp, maxReductionSteps = 4000) {
  let p = f;
  let r = new Poly();
  const quots = basis.map(() => new Poly());
  let guard = 0;
  while (!p.isZero()) {
    checkTime();
    if (++guard > maxReductionSteps) throw new MathError("가정이 너무 복잡해서 계산을 멈췄어요.");
    const t = lt(p, cmp);
    let done = false;
    for (let i = 0; i < basis.length; i++) {
      const b = basis[i];
      if (divides(b.lt.mm, t.mm)) {
        const q = termPoly(quotMono(t.mm, b.lt.mm), t.c.div(b.lt.c));
        quots[i] = quots[i].add(q);
        p = p.sub(q.mul(b.p));
        done = true;
        break;
      }
    }
    if (!done) {
      const tp = termPoly(t.m, t.c);
      r = r.add(tp);
      p = p.sub(tp);
    }
  }
  return { r, quots };
}

/**
 * gens: [Poly]. 반환: { member(f) -> cofactors[] | null }
 */
export function groebner(gens, opts = {}) {
  gens = gens.filter((g) => !g.isZero());
  const vars = new Set();
  for (const g of gens) for (const v of g.vars(true)) vars.add(v);
  let order = [...vars].sort();
  if (opts.lex) order = [...opts.lex.filter((v) => vars.has(v)), ...order.filter((v) => !opts.lex.includes(v))];
  const cmp = makeCmp(order, !!opts.lex);
  const m = gens.length;
  const unit = (i) => gens.map((_, j) => (i === j ? Poly.const(1) : new Poly()));
  const basis = [];
  const push = (p, rep) => {
    const t = lt(p, cmp);
    const inv = Q.ONE.div(t.c);
    p = p.scale(inv);
    rep = rep.map((x) => x.scale(inv));
    basis.push({ p, rep, lt: lt(p, cmp) });
  };
  gens.forEach((g, i) => push(g, unit(i)));
  const pairs = [];
  for (let i = 0; i < basis.length; i++) for (let j = 0; j < i; j++) pairs.push([j, i]);
  const maxPairs = Number.isFinite(opts.maxPairs) ? Math.max(0, Math.min(2000, Math.floor(opts.maxPairs))) : 300;
  const maxBasis = Number.isFinite(opts.maxBasis) ? Math.max(1, Math.min(128, Math.floor(opts.maxBasis))) : 40;
  const maxReductionSteps = Number.isFinite(opts.maxReductionSteps) ? Math.max(1, Math.min(20000, Math.floor(opts.maxReductionSteps))) : 4000;
  let steps = 0;
  while (pairs.length) {
    checkTime();
    if (++steps > maxPairs || basis.length > maxBasis) throw new MathError("가정이 너무 복잡해서 계산을 멈췄어요.");
    // 낮은 LCM 차수의 S-쌍부터 처리해 중간 다항식의 폭발을 줄입니다.
    // 선택 순서만 바꾸므로 Buchberger 완전성과 생성되는 아이디얼은 변하지 않습니다.
    let selected = 0;
    let selectedDegree = Infinity;
    for (let k = 0; k < pairs.length; k++) {
      const [pi, pj] = pairs[k];
      const lcm = lcmMono(basis[pi].lt.mm, basis[pj].lt.mm);
      const degree = deg(lcm);
      if (degree < selectedDegree) {
        selected = k;
        selectedDegree = degree;
      }
    }
    const [i, j] = pairs.splice(selected, 1)[0];
    const a = basis[i];
    const b = basis[j];
    const L = lcmMono(a.lt.mm, b.lt.mm);
    // 서로소면 건너뜀 (Buchberger 첫 기준)
    if (deg(L) === deg(a.lt.mm) + deg(b.lt.mm)) continue;
    const ma = termPoly(quotMono(L, a.lt.mm), Q.ONE);
    const mb = termPoly(quotMono(L, b.lt.mm), Q.ONE);
    const S = ma.mul(a.p).sub(mb.mul(b.p));
    let rep = a.rep.map((x, k) => x.mul(ma).sub(b.rep[k].mul(mb)));
    const { r, quots } = reduce(S, basis, cmp, maxReductionSteps);
    if (r.isZero()) continue;
    quots.forEach((q, k) => {
      if (!q.isZero()) rep = rep.map((x, t) => x.sub(q.mul(basis[k].rep[t])));
    });
    push(r, rep);
    const n = basis.length - 1;
    for (let k = 0; k < n; k++) pairs.push([k, n]);
  }
  return {
    gens,
    basis: basis.map((b) => b.p),
    /** f 가 가정들의 결합이면 계수 배열, 아니면 null */
    member(f) {
      if (!gens.length) return f.isZero() ? [] : null;
      const { r, quots } = reduce(f, basis, cmp, maxReductionSteps);
      if (!r.isZero()) return null;
      let cof = gens.map(() => new Poly());
      quots.forEach((q, k) => {
        if (!q.isZero()) cof = cof.map((x, t) => x.add(q.mul(basis[k].rep[t])));
      });
      return cof;
    },
    /** 기저로 나눈 나머지 (보여주기용) */
    remainder(f) {
      return gens.length ? reduce(f, basis, cmp, maxReductionSteps).r : f;
    },
  };
}

