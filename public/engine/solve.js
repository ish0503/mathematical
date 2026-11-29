// 인수분해와 방정식 풀이 (풀이 과정을 함께 만듭니다).
import { Q, MathError, divisors, bgcd } from "./rational.js";
import { Poly, RF, toCoeffArray, fromCoeffArray, trimArr, divArr, gcdArr, sqrtRF, rootRF, isAtom, atoms, IMAG } from "./poly.js";
import { polyToAst, rfHtml, rfText, toHtml, toText, fmtNum } from "./printer.js";
import { groebner } from "./groebner.js";

const labelOfPoly = (p) => toText(polyToAst(p));
const lcmB = (a, b) => (a / bgcd(a, b)) * b;

// ---------- 한 변수 다항식 도구 ----------
function horner(arr, x) {
  let r = Q.ZERO;
  for (let i = arr.length - 1; i >= 0; i--) r = r.mul(x).add(arr[i]);
  return r;
}

/** 유리수 계수 -> (부호 포함 내용, 정수 원시다항식) */
function primitive(arr) {
  arr = trimArr(arr);
  let L = 1n;
  for (const c of arr) L = lcmB(L, c.d);
  let g = 0n;
  for (const c of arr) g = bgcd(g, (c.n * L) / c.d);
  let content = new Q(g, L);
  if (arr[arr.length - 1].sign() < 0) content = content.neg();
  return [content, arr.map((c) => c.div(content))];
}

/** 유리수 근을 모두 찾아 [근, 중복도] 와 남은 다항식을 돌려줍니다. */
function rationalRoots(arr) {
  let [, p] = primitive(arr);
  const roots = [];
  let zeroMult = 0;
  while (p.length > 1 && p[0].isZero()) {
    p = p.slice(1);
    zeroMult++;
  }
  if (zeroMult) roots.push([Q.ZERO, zeroMult]);
  if (p.length > 1) {
    const a0 = p[0].n;
    const an = p[p.length - 1].n;
    let ps, qs;
    try {
      ps = divisors(a0);
      qs = divisors(an);
    } catch {
      return { roots, rest: p };
    }
    const cands = [];
    for (const pp of ps) for (const qq of qs) for (const s of [1n, -1n]) cands.push(new Q(s * pp, qq));
    const seen = new Set();
    for (const r of cands) {
      const k = r.toString();
      if (seen.has(k)) continue;
      seen.add(k);
      let mult = 0;
      while (p.length > 1 && horner(p, r).isZero()) {
        p = divArr(p, [r.neg(), Q.ONE])[0];
        mult++;
      }
      if (mult) roots.push([r, mult]);
      if (p.length <= 1) break;
    }
  }
  return { roots, rest: p };
}

// ---------- 인수분해 ----------
/** 결과: { content: Q, factors: [{ poly: Poly, mult }] } */
export function factorPoly(P) {
  if (P.isZero()) return { content: Q.ZERO, factors: [] };
  if (P.isConst()) return { content: P.constValue(), factors: [] };
  const factors = [];
  // 1) 공통 단항식
  const minE = new Map();
  let first = true;
  for (const { m } of P.terms.values()) {
    const em = new Map(m);
    if (first) {
      for (const [v, e] of em) minE.set(v, e);
      first = false;
    } else for (const v of [...minE.keys()]) minE.set(v, Math.min(minE.get(v), em.get(v) || 0));
  }
  const common = [...minE.entries()].filter(([, e]) => e > 0);
  let rest = P;
  for (const [v, e] of common) {
    factors.push({ poly: Poly.var(v), mult: e });
    rest = rest.coeffsIn(v).reduce((acc, c, i) => (i >= e ? acc.add(c.mul(Poly.var(v).pow(i - e))) : acc), new Poly());
  }
  // 2) 유리수 공통인수
  const terms = rest.sortedTerms();
  let L = 1n;
  for (const t of terms) L = lcmB(L, t.c.d);
  let g = 0n;
  for (const t of terms) g = bgcd(g, (t.c.n * L) / t.c.d);
  let content = new Q(g, L);
  if (terms[0].c.sign() < 0) content = content.neg();
  rest = rest.scale(Q.ONE.div(content));

  const vars = [...rest.vars(true)];
  if (rest.isConst()) {
    content = content.mul(rest.constValue());
  } else if (vars.length === 1 && !isAtom(vars[0])) {
    const v = vars[0];
    for (const f of factorUni(toCoeffArray(rest, v))) factors.push({ poly: fromCoeffArray(f.arr, v), mult: f.mult });
  } else if (vars.length === 2 && !vars.some(isAtom) && isHomogeneous(rest)) {
    // 동차식: y = 1 로 놓고 한 변수처럼 인수분해한 뒤 다시 y 를 붙입니다.
    const [x, y] = vars.sort();
    const N = rest.totalDegree();
    const uni = toCoeffArray(rest.subst(y, Poly.const(1)), x);
    let used = 0;
    for (const f of factorUni(uni)) {
      const d = trimArr(f.arr).length - 1;
      used += d * f.mult;
      let p = new Poly();
      f.arr.forEach((c, i) => {
        if (!c.isZero()) p = p.add(Poly.const(c).mul(Poly.var(x).pow(i)).mul(Poly.var(y).pow(d - i)));
      });
      factors.push({ poly: p, mult: f.mult });
    }
    if (N - used > 0) factors.push({ poly: Poly.var(y), mult: N - used });
  } else {
    factors.push({ poly: rest, mult: 1 });
  }
  // 인수가 음수로 시작하면 부호를 앞으로
  for (const f of factors) {
    const lc = f.poly.sortedTerms()[0].c;
    if (lc.sign() < 0) {
      f.poly = f.poly.neg();
      if (f.mult % 2) content = content.neg();
    }
  }
  // 같은 인수 합치기
  const merged = [];
  for (const f of factors) {
    const same = merged.find((g) => g.poly.equals(f.poly));
    if (same) same.mult += f.mult;
    else merged.push({ ...f });
  }
  return { content, factors: merged };
}

function isHomogeneous(p) {
  const d = new Set();
  for (const { m } of p.terms.values()) d.add(m.reduce((s, [, e]) => s + e, 0));
  return d.size === 1;
}

function factorUni(arr) {
  const [, prim] = primitive(arr);
  const { roots, rest } = rationalRoots(prim);
  const out = [];
  for (const [r, mult] of roots) out.push({ arr: [new Q(-r.n), new Q(r.d)], mult }); // d·x - n
  const rr = trimArr(rest);
  if (rr.length > 1) {
    const [, p] = primitive(rr);
    out.push({ arr: p, mult: 1 });
  }
  return out;
}

export function factorAst(fz) {
  let node = null;
  const parts = [];
  for (const f of fz.factors) {
    let a = polyToAst(f.poly);
    if (f.poly.terms.size > 1 || f.poly.sortedTerms()[0].c.sign() < 0) a = { type: "paren", arg: a };
    if (f.mult > 1) a = { type: "bin", op: "^", left: a, right: { type: "num", value: new Q(f.mult) } };
    parts.push(a);
  }
  const c = fz.content;
  if (!parts.length) return { type: "num", value: c };
  if (!c.isOne() && !c.eq(Q.ONE.neg())) node = { type: "num", value: c };
  for (const p of parts) node = node ? { type: "bin", op: "*", left: node, right: p } : p;
  if (c.eq(Q.ONE.neg())) return { type: "neg", arg: node };
  return node;
}

// ---------- 근삿값 실근 ----------
function realRootsApprox(c) {
  // c: 실수 계수 배열
  while (c.length && Math.abs(c[c.length - 1]) < 1e-300) c.pop();
  const n = c.length - 1;
  if (n < 1) return [];
  if (n === 1) return [-c[0] / c[1]];
  const f = (x) => c.reduceRight((acc, a) => acc * x + a, 0);
  const B = 1 + Math.max(...c.slice(0, -1).map((a) => Math.abs(a / c[n])));
  const crit = realRootsApprox(c.slice(1).map((a, i) => a * (i + 1)));
  const pts = [-B, ...crit.filter((x) => x > -B && x < B).sort((a, b) => a - b), B];
  const roots = [];
  for (let i = 0; i + 1 < pts.length; i++) {
    let a = pts[i];
    let b = pts[i + 1];
    let fa = f(a);
    const fb = f(b);
    if (Math.abs(fa) < 1e-12) {
      roots.push(a);
      continue;
    }
    if (fa * fb > 0) continue;
    for (let k = 0; k < 200; k++) {
      const m = (a + b) / 2;
      const fm = f(m);
      if (fa * fm <= 0) b = m;
      else {
        a = m;
        fa = fm;
      }
    }
    roots.push((a + b) / 2);
  }
  if (Math.abs(f(B)) < 1e-12) roots.push(B);
  const uniq = [];
  for (const r of roots) if (!uniq.some((u) => Math.abs(u - r) < 1e-9)) uniq.push(r);
  return uniq;
}

// ---------- 방정식 풀이 ----------
/** 계수를 정수로, 맨 앞 계수를 양수로 (방정식이므로 상수배는 상관없음) */
function clearDenoms(P) {
  if (P.isZero()) return P;
  const terms = P.sortedTerms();
  let L = 1n;
  for (const t of terms) L = lcmB(L, t.c.d);
  if (L === 1n) return terms[0].c.sign() < 0 ? P.neg() : P;
  let g = 0n;
  for (const t of terms) g = bgcd(g, (t.c.n * L) / t.c.d);
  let k = new Q(L, g || 1n);
  if (terms[0].c.sign() < 0) k = k.neg();
  return P.scale(k);
}

const H = (rf) => rfHtml(rf);
const vH = (v) => toHtml({ type: "var", name: v });

/**
 * 한 변수 방정식 arr(v) = 0 (유리수 계수)
 * 반환: { steps: [html], roots: [{ value: RF, approx?: number, mult }], complex: [html], identity, none }
 */
export function solveUni(arr, v) {
  arr = trimArr(arr);
  const steps = [];
  const res = { steps, roots: [], complex: [], identity: false };
  const deg = arr.length - 1;
  const P = fromCoeffArray(arr, v);
  if (deg < 0) {
    res.identity = true;
    steps.push("양변이 항상 같아요. 모든 수가 해예요 (항등식).");
    return res;
  }
  if (deg === 0) {
    steps.push(`정리하면 ${H(RF.const(arr[0]))} = 0 이 되는데, 이건 거짓이에요. 해가 없어요.`);
    return res;
  }
  if (deg === 1) {
    const [a0, a1] = arr;
    steps.push(`${vH(v)} 가 있는 항만 남기면: ${H(RF.of(Poly.const(a1).mul(Poly.var(v))))} = ${H(RF.const(a0.neg()))}`);
    const r = a0.neg().div(a1);
    if (!a1.isOne()) steps.push(`양변을 ${H(RF.const(a1))} 로 나누면: ${vH(v)} = ${H(RF.const(r))}`);
    res.roots.push({ value: RF.const(r), mult: 1 });
    return res;
  }
  if (deg === 2) return solveQuadratic(arr, v, res);

  // 3차 이상: 유리수 근 찾기
  const { roots, rest } = rationalRoots(arr);
  if (roots.length) {
    const fz = factorPoly(P);
    steps.push(`유리근 정리로 근 후보(±상수항의 약수/최고차항 계수의 약수)를 넣어 보면 ${roots.map(([r]) => `${vH(v)} = ${H(RF.const(r))}`).join(", ")} 이 근이에요.`);
    steps.push(`그래서 인수분해하면: ${toHtml(factorAst(fz))} = 0`);
    for (const [r, mult] of roots) res.roots.push({ value: RF.const(r), mult });
  }
  const rr = trimArr(rest);
  if (rr.length - 1 === 1 || rr.length - 1 === 2) {
    if (roots.length) steps.push(`남은 식 ${H(RF.of(fromCoeffArray(rr, v)))} = 0 을 풀어요.`);
    const sub = rr.length - 1 === 1 ? solveUni(rr, v) : solveQuadratic(rr, v, { steps: [], roots: [], complex: [] });
    steps.push(...sub.steps);
    res.roots.push(...sub.roots);
    res.complex.push(...sub.complex);
  } else if (rr.length - 1 >= 3) {
    if (roots.length) steps.push(`남은 식 ${H(RF.of(fromCoeffArray(rr, v)))} = 0 을 풀어요.`);
    solveHigher(rr, v, steps, res);
  }
  return res;
}

const rootLab = (p) => toText(polyToAst(p));

/** 3차 이상, 유리근이 없는 경우: 거듭제곱근, 치환, 카르다노, 그 외에는 RootOf(근삿값 + 정의 다항식) */
function solveHigher(rr, v, steps, res) {
  const n = rr.length - 1;
  const nz = rr.map((c, i) => (c.isZero() ? -1 : i)).filter((i) => i >= 0);
  // 1) a·xⁿ + b = 0
  if (nz.length === 2 && nz[0] === 0) {
    const c = rr[0].neg().div(rr[n]);
    steps.push(`${vH(v)}<sup>${n}</sup> = ${H(RF.const(c))} 꼴이에요.`);
    if (n % 2 === 1) {
      const r = rootRF(n, RF.const(c), rootLab);
      steps.push(`홀수 제곱근은 하나뿐이에요: ${vH(v)} = ${H(r)}`);
      res.roots.push({ value: r, mult: 1 });
    } else if (c.sign() > 0) {
      const r = rootRF(n, RF.const(c), rootLab);
      steps.push(`짝수 제곱근이라 ± 두 개예요: ${vH(v)} = ±${H(r)}`);
      res.roots.push({ value: r, mult: 1 }, { value: r.neg(), mult: 1 });
    } else steps.push("짝수 거듭제곱은 음수가 될 수 없어서 실수 해가 없어요.");
    return;
  }
  // 2) 지수가 모두 g 의 배수: u = x^g 로 치환
  let g = 0;
  for (const i of nz) g = gcdInt(g, i);
  if (g > 1) {
    const u = "u";
    const small = [];
    for (let i = 0; i <= n / g; i++) small.push(rr[i * g]);
    steps.push(`${vH("u")} = ${vH(v)}<sup>${g}</sup> 로 치환하면 ${H(RF.of(fromCoeffArray(small, u)))} = 0`);
    const sub = solveUni(small, u);
    steps.push(...sub.steps.map((x) => "　" + x));
    for (const r0 of sub.roots) {
      if (!r0.value) {
        const x = r0.approx;
        if (g % 2 === 0 && x < 0) continue;
        const y = g % 2 === 0 ? Math.pow(x, 1 / g) : Math.sign(x) * Math.pow(Math.abs(x), 1 / g);
        res.roots.push({ approx: y, mult: 1 });
        if (g % 2 === 0) res.roots.push({ approx: -y, mult: 1 });
        continue;
      }
      const val = r0.value.evalNum({});
      if (g % 2 === 0 && val < 0) {
        steps.push(`${vH(v)}<sup>${g}</sup> = ${H(r0.value)} 는 음수라 실수 해가 없어요.`);
        continue;
      }
      const r = rootRF(g, r0.value, rootLab);
      steps.push(`${vH(v)}<sup>${g}</sup> = ${H(r0.value)} 에서 ${vH(v)} = ${g % 2 === 0 ? "±" : ""}${H(r)}`);
      const no = r0.numericOnly ? { numericOnly: true } : {};
      res.roots.push({ value: r, mult: 1, ...no });
      if (g % 2 === 0 && val !== 0) res.roots.push({ value: r.neg(), mult: 1, ...no });
    }
    return;
  }
  // 3) 3차: 카르다노 공식 (실근이 하나일 때)
  if (n === 3) {
    const [c0, c1, c2] = rr.slice(0, 3).map((c) => c.div(rr[3]));
    const a = c2;
    const p = c1.sub(a.mul(a).div(new Q(3n)));
    const q = new Q(2n).mul(a.pow(3)).div(new Q(27n)).sub(a.mul(c1).div(new Q(3n))).add(c0);
    const D = q.div(new Q(2n)).pow(2).add(p.div(new Q(3n)).pow(3));
    if (D.sign() > 0) {
      steps.push(`${vH(v)} = t − ${H(RF.const(a.div(new Q(3n))))} 로 바꾸면 t<sup>3</sup> + pt + q = 0, p = ${H(RF.const(p))}, q = ${H(RF.const(q))}`);
      steps.push(`카르다노 공식: Δ = (q/2)<sup>2</sup> + (p/3)<sup>3</sup> = ${H(RF.const(D))} &gt; 0 이라 실근이 하나예요.`);
      const sq = rootRF(2, RF.const(D), rootLab);
      const mq = RF.const(q.div(new Q(2n)).neg());
      const t = rootRF(3, mq.add(sq), rootLab).add(rootRF(3, mq.sub(sq), rootLab));
      const x = t.sub(RF.const(a.div(new Q(3n))));
      res.roots.push({ value: x, mult: 1, numericOnly: true });
      return;
    }
    steps.push("세 실근이 모두 무리수라(카르다노 공식의 복소수 경우) 근을 '정의 다항식 + 근삿값'으로 나타내요.");
  }
  const approx = realRootsApprox(rr.map((c) => c.toNumber()));
  const polyH = H(RF.of(fromCoeffArray(rr, v)));
  steps.push(`${polyH} = 0 의 근은 근호로 깔끔하게 쓸 수 없어서, 정의 다항식과 근삿값(정확한 구간)으로 나타내요.` + (approx.length ? "" : " 실수 해가 없어요."));
  for (const x of approx) res.roots.push({ approx: x, mult: 1, rootOf: polyH });
}

function gcdInt(a, b) {
  while (b) [a, b] = [b, a % b];
  return a;
}

function solveQuadratic(arr, v, res) {
  const [c, b, a] = arr;
  const steps = res.steps;
  const D = b.mul(b).sub(new Q(4n).mul(a).mul(c));
  steps.push(
    `이차방정식 a${vH(v)}<sup>2</sup> + b${vH(v)} + c = 0 에서 a = ${H(RF.const(a))}, b = ${H(RF.const(b))}, c = ${H(RF.const(c))}`,
  );
  steps.push(`판별식 D = b<sup>2</sup> − 4ac = ${H(RF.const(D))}`);
  const twoA = a.mul(new Q(2n));
  const p = b.neg().div(twoA);
  if (D.sign() === 0) {
    steps.push(`D = 0 이므로 중근이에요: ${vH(v)} = −b/(2a) = ${H(RF.const(p))}`);
    res.roots.push({ value: RF.const(p), mult: 2 });
    return res;
  }
  const sq = sqrtRF(RF.const(D.abs()), labelOfPoly);
  const q = sq.div(RF.const(twoA.abs()));
  if (D.sign() < 0) {
    steps.push(`D < 0 이므로 실수 해가 없어요. (복소수까지 허용하면 아래처럼 돼요)`);
    const qs = H(q);
    res.complex.push(`${vH(v)} = ${H(RF.const(p))} ± ${qs === "1" ? "" : qs}<i>i</i>`);
    return res;
  }
  const r1 = RF.const(p).add(q);
  const r2 = RF.const(p).sub(q);
  if (sq.isConst()) {
    const fz = factorPoly(fromCoeffArray(arr, v));
    steps.push(`D 가 완전제곱수라 인수분해가 돼요: ${toHtml(factorAst(fz))} = 0`);
  } else {
    steps.push(`근의 공식 ${vH(v)} = (−b ± √D)/(2a) 에 넣으면: ${vH(v)} = ${H(RF.const(p))} ± ${H(q)}`);
  }
  res.roots.push({ value: r1, mult: 1 }, { value: r2, mult: 1 });
  return res;
}

function pickVar(vars, hint) {
  if (hint) return hint;
  for (const v of ["x", "y", "z", "t", "n"]) if (vars.includes(v)) return v;
  return [...vars].sort()[0];
}

/**
 * eqs: [{ left: RF, right: RF, src }]
 * 반환: { steps: [html], solutions: [Map var->{value: RF}|{approx}], vars, complex, identity, conditions }
 */
export function solveEquations(eqs, hintVar) {
  const steps = [];
  const conds = [];
  const polys = [];
  for (const e of eqs) {
    const d = e.left.sub(e.right);
    if (!d.den.isConst()) {
      const dv = [...d.den.vars()];
      if (dv.length) conds.push({ den: d.den, text: `${H(new RF(d.den))} ≠ 0` });
    }
    polys.push(clearDenoms(d.num));
  }
  const allVars = [...new Set(polys.flatMap((p) => [...p.vars()]))].filter((v) => v !== "π" && v !== "e" && v !== "ⅈ");
  if (eqs.length === 1) {
    const P = polys[0];
    const vars = allVars;
    if (!vars.length) {
      const z = P.isZero();
      steps.push(z ? "변수가 없는 등식인데 참이에요." : "변수가 없는 등식인데 거짓이에요.");
      return { steps, solutions: [], vars: [], complex: [], identity: z, conds };
    }
    const v = pickVar(vars, hintVar);
    if (hintVar && !vars.includes(hintVar)) throw new MathError(`식에 ${hintVar} 가 없어요.`);
    steps.push(`${conds.length ? "분모를 없애고 " : ""}모든 항을 왼쪽으로 옮겨 정리하면: ${H(new RF(P))} = 0`);
    if (conds.length) steps.push(`단, 분모가 0이 되면 안 되므로 ${conds.map((c) => c.text).join(", ")}`);
    if (vars.length === 1 && P.vars(true).size === 1) {
      const r = solveUni(toCoeffArray(P, v), v);
      steps.push(...r.steps);
      const sols = r.roots
        .filter((x) => !x.value || !conds.some((c) => c.den.isZero() || new RF(c.den).subst(v, x.value).isZero()))
        .map((x) => new Map([[v, x]]));
      if (sols.length < r.roots.length) steps.push("분모를 0으로 만드는 값은 해에서 뺐어요.");
      return { steps, solutions: sols, vars: [v], complex: r.complex, identity: r.identity, conds };
    }
    // 다른 문자가 섞인 경우 (계수가 문자)
    const cs = P.coeffsIn(v);
    const deg = cs.length - 1;
    if (deg === 1) {
      const sol = RF.of(cs[0].neg(), cs[1]);
      steps.push(`${vH(v)} 에 대해 정리하면: ${H(new RF(cs[1]))}·${vH(v)} = ${H(new RF(cs[0].neg()))}`);
      if (!cs[1].isConst()) steps.push(`(${H(new RF(cs[1]))} ≠ 0 일 때) 양변을 나누면 ${vH(v)} = ${H(sol)}`);
      return { steps, solutions: [new Map([[v, { value: sol, mult: 1 }]])], vars: [v], complex: [], conds };
    }
    if (deg === 2) {
      const [c, b, a] = cs.map((x) => new RF(x));
      const D = b.mul(b).sub(RF.const(4).mul(a).mul(c));
      steps.push(`${vH(v)} 에 대한 이차방정식: a = ${H(a)}, b = ${H(b)}, c = ${H(c)}`);
      steps.push(`판별식 D = ${H(D)}`);
      if (D.isConst() && D.constValue().sign() < 0) {
        steps.push("D < 0 이라 실수 해가 없어요.");
        return { steps, solutions: [], vars: [v], complex: [], conds };
      }
      const sq = sqrtRF(D, labelOfPoly);
      const twoA = a.mul(RF.const(2));
      const s1 = b.neg().add(sq).div(twoA);
      const s2 = b.neg().sub(sq).div(twoA);
      steps.push(`근의 공식으로 ${vH(v)} = (−b ± √D)/(2a)`);
      return { steps, solutions: [new Map([[v, { value: s1, mult: 1 }]]), new Map([[v, { value: s2, mult: 1 }]])], vars: [v], complex: [], conds };
    }
    throw new MathError(`${v} 에 대해 ${deg}차이고 다른 문자가 섞여 있어서 아직 풀지 못해요.`);
  }
  // 연립방정식
  const ctx = {};
  const res = solveSystem(polys, allVars, steps, 0, ctx);
  const vars = allVars.sort();
  return { steps, solutions: res, vars, complex: [], conds, lostApprox: !!ctx.lostApprox };
}

const realVarsOf = (p) => [...p.vars()].filter((w) => w !== "π" && w !== "e" && w !== "ⅈ");
/** 원자 w 의 인자가 문자 v 에 의존하는가 */
const atomDep = (P, v) => [...P.vars(true)].some((w) => isAtom(w) && [...atomArgVars(w)].includes(v));
function atomArgVars(w) {
  const at = atoms.get(w);
  const s = at.arg.vars();
  if (at.expo) for (const u of at.expo.vars()) s.add(u);
  return s;
}
/** 수(π, e, √2 같은 원자 포함)처럼 보이는가 (모르는 문자가 없음) */
const constLike = (p) => realVarsOf(p).length === 0;

/**
 * 미지수가 v 하나뿐인 다항식 P = 0 (계수에 π, e, √2, ln2 같은 상수 원자가 있어도 됨)
 * 반환: solveUni 와 같은 꼴 { roots, complex, identity }
 */
export function solvePolyIn(P, v, steps) {
  if ([...P.vars(true)].every((w) => w === v)) {
    const r = solveUni(toCoeffArray(P, v), v);
    steps.push(...r.steps);
    return r;
  }
  const cs = P.coeffsIn(v);
  if (cs.some((c) => !constLike(c))) throw new MathError(`${v} 말고 다른 문자가 섞여 있어서 풀지 못해요.`);
  const res = { roots: [], complex: [], identity: false };
  const deg = cs.length - 1;
  if (deg <= 0) {
    if (P.isZero()) res.identity = true;
    return res;
  }
  const C = cs.map((c) => new RF(c));
  if (deg === 1) {
    const val = C[0].neg().div(C[1]);
    steps.push(`${H(C[1])}·${vH(v)} = ${H(C[0].neg())} 에서 ${vH(v)} = ${H(val)}`);
    res.roots.push({ value: val, mult: 1 });
    return res;
  }
  if (deg === 2) {
    const [c, b, a] = C;
    const D = b.mul(b).sub(RF.const(4).mul(a).mul(c));
    steps.push(`이차방정식: a = ${H(a)}, b = ${H(b)}, c = ${H(c)}, 판별식 D = ${H(D)}`);
    const dn = D.evalNum({});
    if (D.isZero()) {
      res.roots.push({ value: b.neg().div(a.mul(RF.const(2))), mult: 2 });
      return res;
    }
    if (dn < 0) {
      steps.push("D < 0 이라 실수 해가 없어요.");
      return res;
    }
    const sq = sqrtRF(D, labelOfPoly);
    const twoA = a.mul(RF.const(2));
    res.roots.push({ value: b.neg().add(sq).div(twoA), mult: 1 }, { value: b.neg().sub(sq).div(twoA), mult: 1 });
    return res;
  }
  const approx = realRootsApprox(cs.map((c) => c.evalNum({})));
  const polyH = H(new RF(P));
  steps.push(`${polyH} = 0 은 ${deg}차라서 근을 근삿값으로 구해요.`);
  for (const x of approx) res.roots.push({ approx: x, mult: 1, rootOf: polyH });
  return res;
}

function solveSystem(polys, vars, steps, depth, ctx = {}) {
  if (depth > 10) throw new MathError("연립방정식이 너무 복잡해요.");
  polys = polys.filter((p) => !p.isZero());
  if (polys.some((p) => constLike(p) && !p.isZero() && (p.isConst() || Math.abs(p.evalNum({})) > 1e-12))) {
    steps.push("정리하다 보면 0 = (0이 아닌 수) 가 나와요. 해가 없어요.");
    return [];
  }
  if (!polys.length) return [new Map()];
  // 1차이고 계수가 숫자인 문자를 찾아서 다른 식에 대입
  let best = null;
  polys.forEach((p, i) => {
    for (const v of [...p.vars(true)].sort()) {
      if (isAtom(v) || v === "π" || v === "e" || v === IMAG) continue;
      const cs = p.coeffsIn(v);
      if (cs.length !== 2 || !constLike(cs[1]) || atomDep(p, v)) continue;
      if (!cs[1].isConst() && !(Math.abs(cs[1].evalNum({})) > 1e-12)) continue;
      // 원자 안에 v 가 있는 다른 식에는 다항식처럼 대입할 수 없음
      if (polys.some((q, j) => j !== i && atomDep(q, v))) continue;
      const score = p.terms.size + (cs[1].isConst() ? 0 : 0.5);
      if (!best || score < best.score) best = { i, v, cs, score };
    }
  });
  if (best) {
    const { i, v, cs } = best;
    const expr = cs[1].isConst() ? new RF(cs[0].neg().scale(Q.ONE.div(cs[1].constValue()))) : RF.of(cs[0].neg(), cs[1]);
    steps.push(`${toHtml(polyToAst(polys[i]))} = 0 에서 ${vH(v)} = ${H(expr)}`);
    const others = polys.filter((_, j) => j !== i).map((p) => RF.of(p).subst(v, expr).num);
    if (others.length) steps.push(`이것을 나머지 식에 대입하면: ${others.map((p) => `${H(new RF(p))} = 0`).join(", ")}`);
    const subs = solveSystem(others, vars, steps, depth + 1, ctx);
    return subs.map((sol) => {
      let val = expr;
      for (const [w, x] of sol) if (x.value) val = val.subst(w, x.value);
      const out = new Map(sol);
      out.set(v, { value: val, mult: 1 });
      return out;
    });
  }
  // 한 문자만 있는 식을 먼저 풉니다
  const uniOK = (p) => realVarsOf(p).length === 1 && !atomDep(p, realVarsOf(p)[0]) && !polys.some((q) => atomDep(q, realVarsOf(p)[0]));
  let ui = -1;
  polys.forEach((p, i) => {
    if (uniOK(p) && (ui < 0 || p.degreeIn(realVarsOf(p)[0]) < polys[ui].degreeIn(realVarsOf(polys[ui])[0]))) ui = i;
  });
  if (ui >= 0) {
    // 같은 문자 하나뿐인 식이 여럿이면 최대공약수만 풀면 됨
    const v0 = realVarsOf(polys[ui])[0];
    const same = polys.map((p, i) => i).filter((i) => uniOK(polys[i]) && realVarsOf(polys[i])[0] === v0 && [...polys[i].vars(true)].every((w) => w === v0));
    if (same.length > 1 && same.includes(ui)) {
      let g = toCoeffArray(polys[same[0]], v0);
      for (const i of same.slice(1)) g = gcdArr(g, toCoeffArray(polys[i], v0));
      if (trimArr(g).length <= 1) {
        steps.push(`${same.map((i) => `${toHtml(polyToAst(polys[i]))} = 0`).join(", ")} 을 함께 만족하는 ${vH(v0)} 가 없어요 (공통근이 없음). 해가 없어요.`);
        return [];
      }
      const gp = fromCoeffArray(g, v0);
      steps.push(`${vH(v0)} 만 있는 식들의 공통인수(최대공약수): ${toHtml(polyToAst(gp))} = 0`);
      polys = [gp, ...polys.filter((_, i) => !same.includes(i))];
      ui = 0;
    }
  }
  if (ui >= 0) {
    const p = polys[ui];
    const [v] = realVarsOf(p);
    steps.push(`${toHtml(polyToAst(p))} = 0 을 ${vH(v)} 에 대해 풀어요.`);
    const r = solvePolyIn(p, v, steps);
    const out = [];
    for (const root of r.roots) {
      if (!root.value) {
        ctx.lostApprox = true;
        continue;
      }
      const others = polys.filter((_, j) => j !== ui).map((q) => RF.of(q).subst(v, root.value).num);
      let subSols;
      try {
        subSols = solveSystem(others, vars, steps, depth + 1, ctx);
      } catch (e) {
        if (!(e instanceof MathError)) throw e;
        ctx.lostApprox = true;
        continue;
      }
      for (const sol of subSols) {
        const m = new Map(sol);
        m.set(v, root);
        out.push(m);
      }
    }
    return out;
  }
  // Gröbner 기저(사전식 순서)로 한 문자만 남은 식을 찾습니다
  const vs = [...new Set(polys.flatMap((p) => [...p.vars(true)]))].filter((v) => !isAtom(v)).sort();
  if (vs.length >= 2 && vs.length <= 4 && !polys.some((p) => [...p.vars(true)].some(isAtom))) {
    let gb = null;
    try {
      gb = groebner(polys, { lex: vs });
    } catch (e) {
      gb = null;
    }
    const uni = gb && gb.basis.filter((p) => p.vars(true).size === 1).sort((a, b) => a.terms.size - b.terms.size)[0];
    if (uni) {
      steps.push(`Gröbner 기저(사전식 순서)를 계산하면 ${toHtml(polyToAst(uni))} = 0 이 따라 나와요.`);
      return solveSystem([uni, ...polys], vars, steps, depth + 1, ctx);
    }
  }
  throw new MathError("이 연립방정식은 아직 풀지 못해요.", "한 식이 어떤 문자에 대해 1차이면 풀 수 있어요.");
}

export function rootHtml(x) {
  if (x.rootOf) return `≈ ${fmtNum(x.approx)} <span class="approx">(${x.rootOf} = 0 의 근)</span>`;
  if (x.value) {
    const h = H(x.value);
    const c = x.value.isConst() ? null : x.value.vars().size ? null : x.value.evalNum({});
    return c !== null && isFinite(c) ? `${h} <span class="approx">≈ ${fmtNum(c)}</span>` : h;
  }
  return `≈ ${fmtNum(x.approx)}`;
}

export { rfText, realRootsApprox, clearDenoms };
