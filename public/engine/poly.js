// 다항식(Poly)과 분수식(RF = 다항식/다항식).
// 모든 식을 하나의 "표준형"으로 바꾸기 때문에, 두 식이 같은지 기계적으로 확인할 수 있습니다.
import { Q, MathError, tick } from "./rational.js";

const SEP = "\u0000";

// ---------- 원자(atom): √(...) 나 sin(x) 처럼 더 줄일 수 없는 덩어리 ----------
// 원자 이름 -> { fn: "sqrt" | "sin" | ..., arg: RF, label: 보기용 이름 }
export const atoms = new Map();
/** 허수 단위 i (i² = −1) 의 내부 이름 */
export const IMAG = "ⅈ";
export const ATOM_PREFIX = "\u0001";

export function isAtom(name) {
  return name.startsWith(ATOM_PREFIX);
}

/**
 * extra: { n (거듭제곱근 차수), partner (sin↔cos 짝), eval (숫자 계산 함수), base, ... }
 */
export function makeAtom(fn, arg, label, extra = {}) {
  const name = ATOM_PREFIX + fn + (extra.n ? extra.n : "") + "(" + label + ")";
  if (!atoms.has(name)) atoms.set(name, { fn, arg, label, ...extra });
  return name;
}

// ---------- 단항식 ----------
// mono: [[변수이름, 지수], ...] (이름순 정렬)
function monoKey(m) {
  return m.map(([v, e]) => v + "^" + e).join(SEP);
}

function monoMul(a, b) {
  const out = new Map(a);
  for (const [v, e] of b) out.set(v, (out.get(v) || 0) + e);
  return [...out.entries()].filter(([, e]) => e !== 0).sort((x, y) => (x[0] < y[0] ? -1 : x[0] > y[0] ? 1 : 0));
}

function monoDeg(m) {
  let d = 0;
  for (const [v, e] of m) if (!isAtom(v)) d += e;
  return d;
}

/** 보여주기 좋은 순서: 차수가 높은 항 먼저, 같으면 알파벳 순으로 앞 글자의 지수가 큰 것 먼저. */
export function monoCmpDisplay(a, b) {
  const da = monoDeg(a);
  const db = monoDeg(b);
  if (da !== db) return db - da;
  return monoCmpLex(a, b, true);
}

/** 사전식 순서(나눗셈용). 반환값 < 0 이면 a 가 더 "큼"(앞에 옴). */
function monoCmpLex(a, b, atomsLast = false) {
  const ea = new Map(a);
  const eb = new Map(b);
  const names = [...new Set([...ea.keys(), ...eb.keys()])].sort((x, y) => {
    if (atomsLast && isAtom(x) !== isAtom(y)) return isAtom(x) ? 1 : -1;
    return x < y ? -1 : x > y ? 1 : 0;
  });
  for (const v of names) {
    const d = (eb.get(v) || 0) - (ea.get(v) || 0);
    if (d !== 0) return d;
  }
  return 0;
}

// ---------- 다항식 ----------
export class Poly {
  constructor(terms = new Map()) {
    this.terms = terms; // key -> { m, c }
  }
  static const(q) {
    q = Q.of(q);
    const t = new Map();
    if (!q.isZero()) t.set("", { m: [], c: q });
    return new Poly(t);
  }
  static var(name) {
    const m = [[name, 1]];
    return new Poly(new Map([[monoKey(m), { m, c: Q.ONE }]]));
  }
  static fromTerms(list) {
    const p = new Poly();
    for (const { m, c } of list) p._addTerm(m, c);
    return p;
  }
  _addTerm(m, c) {
    tick();
    if (c.isZero()) return;
    const k = monoKey(m);
    const cur = this.terms.get(k);
    if (cur) {
      const s = cur.c.add(c);
      if (s.isZero()) this.terms.delete(k);
      else this.terms.set(k, { m, c: s });
    } else this.terms.set(k, { m, c });
  }
  clone() {
    return new Poly(new Map(this.terms));
  }
  isZero() {
    return this.terms.size === 0;
  }
  isConst() {
    return this.terms.size === 0 || (this.terms.size === 1 && this.terms.has(""));
  }
  constValue() {
    return this.terms.get("")?.c ?? Q.ZERO;
  }
  add(o) {
    const p = this.clone();
    for (const { m, c } of o.terms.values()) p._addTerm(m, c);
    return p;
  }
  neg() {
    return this.scale(Q.ONE.neg());
  }
  sub(o) {
    return this.add(o.neg());
  }
  scale(q) {
    if (q.isZero()) return new Poly();
    const t = new Map();
    for (const [k, { m, c }] of this.terms) t.set(k, { m, c: c.mul(q) });
    return new Poly(t);
  }
  mul(o) {
    if (this.terms.size * o.terms.size > 200000) throw new MathError("식이 너무 커져서 계산을 멈췄어요.");
    const p = new Poly();
    for (const a of this.terms.values())
      for (const b of o.terms.values()) p._addTerm(monoMul(a.m, b.m), a.c.mul(b.c));
    return p._reduceAtoms();
  }
  pow(k) {
    if (k < 0) throw new MathError("다항식의 음수 거듭제곱은 분수식으로 계산해야 해요.");
    if (k > 1000) throw new MathError("지수가 너무 커요.");
    let r = Poly.const(1);
    let b = this;
    while (k > 0) {
      if (k & 1) r = r.mul(b);
      k >>= 1;
      if (k) b = b.mul(b);
    }
    return r;
  }
  /** √a·√a = a, sin²u = 1 − cos²u 처럼 원자의 지수를 줄입니다. */
  _reduceAtoms() {
    const needs = (v, e) => {
      const at = atoms.get(v);
      if (v === IMAG) return e >= 2;
      if (!at) return false;
      if (at.fn === "root") return e >= at.n;
      if (at.fn === "sin") return e >= 2;
      if (at.fn === "abs") return e >= 2 && at.arg.isPoly(); // 실수 u 에 대해 |u|² = u²
      return false;
    };
    let changed = false;
    for (const { m } of this.terms.values()) {
      if (m.some(([v, e]) => needs(v, e))) {
        changed = true;
        break;
      }
    }
    if (!changed) return this;
    let out = new Poly();
    for (const { m, c } of this.terms.values()) {
      let factor = Poly.const(c);
      const rest = [];
      for (const [v, e] of m) {
        if (!needs(v, e)) {
          rest.push([v, e]);
          continue;
        }
        if (v === IMAG) {
          // i² = −1
          if (Math.floor(e / 2) % 2) factor = factor.neg();
          if (e % 2) rest.push([v, 1]);
          continue;
        }
        const at = atoms.get(v);
        if (at.fn === "abs") {
          factor = factor.mul(at.arg.num.scale(Q.ONE.div(at.arg.den.constValue())).pow(2 * Math.floor(e / 2)));
          if (e % 2) rest.push([v, 1]);
          continue;
        }
        if (at.fn === "root") {
          factor = factor.mul(at.arg.num.pow(Math.floor(e / at.n)));
          if (e % at.n) rest.push([v, e % at.n]);
        } else {
          const one = Poly.const(1).sub(Poly.var(at.partner).pow(2));
          factor = factor.mul(one.pow(Math.floor(e / 2)));
          if (e % 2) rest.push([v, 1]);
        }
      }
      out = out.add(factor.mul(Poly.fromTerms([{ m: rest, c: Q.ONE }])));
    }
    return out;
  }
  vars(includeAtoms = false) {
    const s = new Set();
    for (const { m } of this.terms.values())
      for (const [v] of m) {
        if (isAtom(v)) {
          if (includeAtoms) s.add(v);
          else for (const w of atoms.get(v).arg.vars()) s.add(w);
        } else s.add(v);
      }
    return s;
  }
  degreeIn(v) {
    let d = 0;
    for (const { m } of this.terms.values()) for (const [w, e] of m) if (w === v) d = Math.max(d, e);
    return d;
  }
  totalDegree() {
    let d = 0;
    for (const { m } of this.terms.values()) d = Math.max(d, monoDeg(m));
    return d;
  }
  /** v 에 대한 계수들: [상수항, 1차 계수, 2차 계수, ...] (각각 Poly) */
  coeffsIn(v) {
    const n = this.degreeIn(v);
    const cs = Array.from({ length: n + 1 }, () => new Poly());
    for (const { m, c } of this.terms.values()) {
      const e = m.find(([w]) => w === v)?.[1] ?? 0;
      cs[e]._addTerm(
        m.filter(([w]) => w !== v),
        c,
      );
    }
    return cs;
  }
  /** v 자리에 다항식 s 를 넣습니다. */
  subst(v, s) {
    let out = new Poly();
    const cache = new Map();
    const powS = (e) => {
      if (!cache.has(e)) cache.set(e, s.pow(e));
      return cache.get(e);
    };
    for (const { m, c } of this.terms.values()) {
      const e = m.find(([w]) => w === v)?.[1] ?? 0;
      const rest = Poly.fromTerms([{ m: m.filter(([w]) => w !== v), c }]);
      out = out.add(e ? rest.mul(powS(e)) : rest);
    }
    return out;
  }
  /** 화면 표시 순서로 정렬된 항 목록 */
  sortedTerms() {
    return [...this.terms.values()].sort((a, b) => monoCmpDisplay(a.m, b.m));
  }
  leadingTerm() {
    let best = null;
    for (const t of this.terms.values()) if (!best || monoCmpLex(t.m, best.m) < 0) best = t;
    return best;
  }
  /** 모든 계수가 유리수이고 변수 하나뿐이면 그 변수 이름 */
  univariateVar() {
    const vs = this.vars(true);
    if (vs.size !== 1) return null;
    const [v] = vs;
    return isAtom(v) ? null : v;
  }
  /** 숫자 대입 계산 */
  evalNum(values) {
    let s = 0;
    for (const { m, c } of this.terms.values()) {
      let t = c.toNumber();
      for (const [v, e] of m) t *= Math.pow(numValue(v, values), e);
      s += t;
    }
    return s;
  }
  equals(o) {
    return this.sub(o).isZero();
  }
}

function numValue(v, values) {
  if (isAtom(v)) {
    const at = atoms.get(v);
    if (at.eval) return at.eval(values);
    const x = at.arg.evalNum(values);
    if (at.fn === "root") return x < 0 && at.n % 2 ? -Math.pow(-x, 1 / at.n) : Math.pow(x, 1 / at.n);
    const f = NUMERIC_FNS[at.fn];
    if (!f) return NaN;
    return f(x);
  }
  if (values && v in values) return values[v];
  if (v === "π") return Math.PI;
  if (v === "e") return Math.E;
  return NaN;
}

export const NUMERIC_FNS = {
  sqrt: Math.sqrt,
  sin: Math.sin,
  cos: Math.cos,
  tan: Math.tan,
  asin: Math.asin,
  acos: Math.acos,
  atan: Math.atan,
  ln: Math.log,
  log: Math.log10,
  log2: Math.log2,
  exp: Math.exp,
  abs: Math.abs,
};

function monoDivides(a, b) {
  // a 가 b 를 나누는지 (b / a)
  const eb = new Map(b);
  for (const [v, e] of a) if ((eb.get(v) || 0) < e) return null;
  const out = new Map(eb);
  for (const [v, e] of a) out.set(v, out.get(v) - e);
  return [...out.entries()].filter(([, e]) => e !== 0).sort((x, y) => (x[0] < y[0] ? -1 : 1));
}

/** a 를 b 로 나누어 떨어지면 몫, 아니면 null */
export function divExact(a, b) {
  if (b.isZero()) return null;
  let r = a;
  let q = new Poly();
  const lb = b.leadingTerm();
  for (let guard = 0; !r.isZero(); guard++) {
    if (guard > 5000) return null;
    const lr = r.leadingTerm();
    const m = monoDivides(lb.m, lr.m);
    if (!m) return null;
    const t = Poly.fromTerms([{ m, c: lr.c.div(lb.c) }]);
    q = q.add(t);
    r = r.sub(t.mul(b));
  }
  return q;
}

// ---------- 한 변수 다항식 (계수 배열) ----------
/** Poly -> 유리수 계수 배열 [a0, a1, ...] (변수 v 하나만 있을 때) */
export function toCoeffArray(p, v) {
  return p.coeffsIn(v).map((c) => {
    if (!c.isConst()) return null;
    return c.constValue();
  });
}

export function fromCoeffArray(cs, v) {
  let p = new Poly();
  cs.forEach((c, i) => {
    if (!c.isZero()) p._addTerm(i ? [[v, i]] : [], c);
  });
  return p;
}

export function trimArr(a) {
  a = a.slice();
  while (a.length && a[a.length - 1].isZero()) a.pop();
  return a;
}

/** 한 변수 다항식 나눗셈: [몫, 나머지] */
export function divArr(a, b) {
  a = trimArr(a);
  b = trimArr(b);
  if (!b.length) throw new MathError("0으로 나눌 수 없어요.");
  if (a.length < b.length) return [[], a];
  const q = Array.from({ length: a.length - b.length + 1 }, () => Q.ZERO);
  const r = a.slice();
  const lead = b[b.length - 1];
  for (let k = a.length - b.length; k >= 0; k--) {
    const c = r[k + b.length - 1].div(lead);
    q[k] = c;
    for (let i = 0; i < b.length; i++) r[k + i] = r[k + i].sub(c.mul(b[i]));
  }
  return [trimArr(q), trimArr(r.slice(0, b.length - 1))];
}

export function gcdArr(a, b) {
  a = trimArr(a);
  b = trimArr(b);
  while (b.length) {
    const [, r] = divArr(a, b);
    a = b;
    b = r;
  }
  if (!a.length) return a;
  const lc = a[a.length - 1];
  return a.map((c) => c.div(lc));
}

// ---------- 분수식 ----------
export class RF {
  constructor(num, den = Poly.const(1)) {
    this.num = num;
    this.den = den;
  }
  static const(q) {
    return new RF(Poly.const(q));
  }
  static var(name) {
    return new RF(Poly.var(name));
  }
  static of(num, den) {
    return new RF(num, den).normalize();
  }
  normalize() {
    let { num, den } = this;
    if (den.isZero()) throw new MathError("0으로 나눌 수 없어요.", "분모가 0이 되는 식이에요.");
    if (num.isZero()) return new RF(new Poly());
    if (den.isConst()) return new RF(num.scale(Q.ONE.div(den.constValue())));
    // 분모에 i 가 있으면 켤레(i → −i)를 곱해서 분모를 실수로
    if ([...den.vars(true)].includes(IMAG)) {
      const conj = den.subst(IMAG, Poly.var(IMAG).neg());
      return RF.of(num.mul(conj), den.mul(conj));
    }
    const q = divExact(num, den);
    if (q) return new RF(q);
    // 한 변수끼리면 최대공약수로 약분
    const v = den.univariateVar();
    if (v && num.vars(true).size <= 1 && (num.isConst() || num.univariateVar() === v)) {
      const g = gcdArr(toCoeffArray(num, v), toCoeffArray(den, v));
      if (g.length > 1) {
        num = fromCoeffArray(divArr(toCoeffArray(num, v), g)[0], v);
        den = fromCoeffArray(divArr(toCoeffArray(den, v), g)[0], v);
      }
    }
    // 공통 단항식 약분 (x^2/(x·y) -> x/y)
    const minE = new Map();
    let first = true;
    for (const p of [num, den])
      for (const { m } of p.terms.values()) {
        const em = new Map(m.filter(([w]) => !isAtom(w)));
        if (first) {
          for (const [w, e] of em) minE.set(w, e);
          first = false;
        } else for (const w of [...minE.keys()]) minE.set(w, Math.min(minE.get(w), em.get(w) || 0));
      }
    const common = [...minE.entries()].filter(([, e]) => e > 0);
    if (common.length) {
      num = divExact(num, Poly.fromTerms([{ m: common, c: Q.ONE }]));
      den = divExact(den, Poly.fromTerms([{ m: common, c: Q.ONE }]));
      if (den.isConst()) return new RF(num.scale(Q.ONE.div(den.constValue())));
    }
    // 분모의 맨 앞 계수를 1로
    const lc = den.sortedTerms()[0].c;
    if (!lc.isOne()) {
      num = num.scale(Q.ONE.div(lc));
      den = den.scale(Q.ONE.div(lc));
    }
    return new RF(num, den);
  }
  isPoly() {
    return this.den.isConst();
  }
  isZero() {
    return this.num.isZero();
  }
  isConst() {
    return this.num.isConst() && this.den.isConst();
  }
  constValue() {
    return this.num.constValue().div(this.den.constValue());
  }
  add(o) {
    if (this.den.equals(o.den)) return RF.of(this.num.add(o.num), this.den);
    return RF.of(this.num.mul(o.den).add(o.num.mul(this.den)), this.den.mul(o.den));
  }
  sub(o) {
    return this.add(o.neg());
  }
  neg() {
    return new RF(this.num.neg(), this.den);
  }
  mul(o) {
    return RF.of(this.num.mul(o.num), this.den.mul(o.den));
  }
  div(o) {
    if (o.isZero()) throw new MathError("0으로 나눌 수 없어요.");
    return RF.of(this.num.mul(o.den), this.den.mul(o.num));
  }
  pow(k) {
    if (k >= 0) return RF.of(this.num.pow(k), this.den.pow(k));
    if (this.isZero()) throw new MathError("0의 음수 거듭제곱은 정의되지 않아요.");
    return RF.of(this.den.pow(-k), this.num.pow(-k));
  }
  equals(o) {
    return this.num.mul(o.den).sub(o.num.mul(this.den)).isZero();
  }
  vars() {
    const s = this.num.vars();
    for (const v of this.den.vars()) s.add(v);
    return s;
  }
  subst(v, s) {
    // s 는 RF
    const n = this.num.degreeIn(v);
    const d = this.den.degreeIn(v);
    if (n === 0 && d === 0) return this;
    const k = Math.max(n, d);
    // P(s.num/s.den) = P~(s.num, s.den)/s.den^deg
    const homog = (p) => {
      let out = new Poly();
      p.coeffsIn(v).forEach((c, i) => {
        if (!c.isZero()) out = out.add(c.mul(s.num.pow(i)).mul(s.den.pow(k - i)));
      });
      return out;
    };
    return RF.of(homog(this.num), homog(this.den));
  }
  evalNum(values) {
    return this.num.evalNum(values) / this.den.evalNum(values);
  }
}

// ---------- 거듭제곱근 ----------
function smallPrimeFactors(N) {
  // N 을 [[소수, 지수]...] 와 못 나눈 나머지로 (10^6 까지 시도)
  const out = [];
  let r = N;
  for (let p = 2n; p * p <= r && p < 1000000n; p += p === 2n ? 1n : 2n) {
    let e = 0;
    while (r % p === 0n) {
      r /= p;
      e++;
    }
    if (e) out.push([p, e]);
  }
  return [out, r];
}

function rootAtom(n, radicandPoly, labelOfPoly) {
  return makeAtom("root", new RF(radicandPoly), labelOfPoly(radicandPoly), { n });
}

/** 유리수 q 의 n 제곱근 (RF). √12 = 2√3, √6 = √2·√3 처럼 소수마다 원자를 만들어 표준형이 하나가 되게. */
export function rootConst(n, q, labelOfPoly) {
  if (q.isZero()) return RF.const(0);
  let sign = 1n;
  if (q.sign() < 0) {
    if (n % 2 === 0) throw new MathError("실수 범위에서 음수의 짝수 제곱근은 없어요.", "예: √(-4) 는 실수가 아니에요.");
    sign = -1n;
    q = q.neg();
  }
  // q = a/b -> ⁿ√(a·b^(n-1)) / b
  const N = q.n * q.d ** BigInt(n - 1);
  const [pf, rest] = smallPrimeFactors(N);
  let outer = new Q(sign, q.d);
  let out = RF.const(1);
  for (const [p, e] of pf) {
    outer = outer.mul(new Q(p ** BigInt(Math.floor(e / n))));
    if (e % n) out = out.mul(new RF(Poly.var(rootAtom(n, Poly.const(new Q(p)), labelOfPoly))).pow(e % n));
  }
  if (rest > 1n) {
    // 큰 소수 인수는 통째로
    out = out.mul(new RF(Poly.var(rootAtom(n, Poly.const(new Q(rest)), labelOfPoly))));
  }
  return out.mul(RF.const(outer));
}

/** ⁿ√x (x 는 RF). 조건(짝수 차수면 x ≥ 0)은 부르는 쪽에서 기록합니다. */
export function rootRF(n, x, labelOfPoly) {
  if (x.isConst()) return rootConst(n, x.constValue(), labelOfPoly);
  // ⁿ√(p/q) = ⁿ√(p·q^(n-1))/q
  const P = x.num.mul(x.den.pow(n - 1));
  const terms = P.sortedTerms();
  let k = terms[0].c.abs();
  for (const t of terms) k = gcdQ(k, t.c);
  if (terms[0].c.sign() < 0 && n % 2 === 1) k = k.neg();
  const inner = P.scale(Q.ONE.div(k));
  const atom = rootAtom(n, inner, labelOfPoly);
  return new RF(Poly.var(atom)).mul(rootConst(n, k, labelOfPoly)).div(new RF(x.den));
}

export function sqrtRF(x, labelOfPoly) {
  return rootRF(2, x, labelOfPoly);
}

function gcdQ(a, b) {
  // 두 유리수의 "최대공약수" (분자 gcd / 분모 lcm)
  const g = (x, y) => {
    x = x < 0n ? -x : x;
    y = y < 0n ? -y : y;
    while (y) [x, y] = [y, x % y];
    return x;
  };
  const n = g(a.n, b.n);
  const d = (a.d * b.d) / g(a.d, b.d);
  return new Q(n || 1n, d);
}

/** 어떤 변수/원자가 들어있지 않은 순수한 유리수인가 */
export function rfConst(x) {
  return x.isConst() ? x.constValue() : null;
}
