// 식 나무(AST) -> 표준형(RF) 변환, 숫자 계산, 미분.
// 계산하다가 생기는 정의역 조건(분모 ≠ 0, √ 안 ≥ 0, 로그 안 > 0)을 scope.conds 에 모읍니다.
import { Q, MathError, bgcd } from "./rational.js";
import { Poly, RF, atoms, isAtom, makeAtom, rootRF, rootConst, NUMERIC_FNS, IMAG } from "./poly.js";
import { BUILTIN_FUNCS } from "./parser.js";
import { toText, polyToAst, rfText } from "./printer.js";
import { sinCos, expRF, lnRF, lnAbsRF, setLabeler } from "./transc.js";
import { factorPoly } from "./solve.js";

setLabeler((rf) => rfText(rf));
const labelOfPoly = (p) => toText(polyToAst(p));

/**
 * scope = { defs: Map<name, {params, body}>, subst: Map<name, RF>, depth, conds: Map }
 */
export function makeScope(defs = new Map()) {
  return { defs, subst: new Map(), depth: 0, conds: new Map() };
}

/** 정의역 조건 기록: rf (op) 0, op ∈ "≠", "≥", ">" */
export function addCond(scope, rf, op) {
  if (!scope.conds || rf.isConst()) return;
  if (hasImag(rf)) {
    // 복소수 a + bi ≠ 0 ⇔ a² + b² ≠ 0. 부등식 조건은 복소수에 의미가 없으니 생략
    if (op !== "≠") return;
    const [A, B] = reIm(rf);
    rf = A.mul(A).add(B.mul(B));
    if (rf.isConst()) return;
  }
  // 부호가 정해진 꼴(제곱 등)은 생략하지 않고 그대로 기록. 중복은 키로 제거
  let r = rf;
  if (op === "≠") r = new RF(rf.num); // 분모의 분자 부분만 0이 아니면 됨
  const key = op + rfText(r);
  if (!scope.conds.has(key)) scope.conds.set(key, { rf: r, op });
}

function constInt(rf, what) {
  if (!rf.isConst()) throw new MathError(`${what}에는 숫자만 넣을 수 있어요.`);
  const q = rf.constValue();
  if (!q.isInt()) throw new MathError(`${what}에는 정수만 넣을 수 있어요.`);
  return q.n;
}

export function toAlg(n, scope) {
  switch (n.type) {
    case "num":
      return RF.const(n.value);
    case "paren":
      return toAlg(n.arg, scope);
    case "var": {
      if (scope.subst.has(n.name)) return scope.subst.get(n.name);
      const d = scope.defs.get(n.name);
      if (d) {
        if (d.params.length) throw new MathError(`${n.name} 는 함수예요. ${n.name}(값) 처럼 괄호와 함께 써 주세요.`);
        return withDepth(scope, () => toAlg(d.body, { ...scope, subst: new Map() }));
      }
      return RF.var(n.name);
    }
    case "neg":
      return toAlg(n.arg, scope).neg();
    case "bin": {
      const a = toAlg(n.left, scope);
      if (n.op === "^") return powRF(a, toAlg(n.right, scope), scope);
      const b = toAlg(n.right, scope);
      if (n.op === "+") return a.add(b);
      if (n.op === "-") return a.sub(b);
      if (n.op === "*") return a.mul(b);
      if (n.op === "/") {
        if (b.isZero()) throw new MathError("0으로 나눌 수 없어요.");
        addCond(scope, b, "≠");
        return a.div(b);
      }
      break;
    }
    case "call":
      return callAlg(n, scope);
    case "rel":
    case "and":
      throw new MathError("여기에는 등식이 아니라 식이 와야 해요.");
  }
  throw new MathError("이 식을 이해하지 못했어요.");
}

function withDepth(scope, f) {
  if (scope.depth > 60) throw new MathError("정의가 자기 자신을 계속 불러요(순환 정의).", "정의 안에서 자기 이름을 쓰지 않았는지 확인해 보세요.");
  scope.depth++;
  try {
    return f();
  } finally {
    scope.depth--;
  }
}

const isE = (a) => a.isPoly() && a.num.terms.size === 1 && a.den.constValue().isOne() && a.num.sortedTerms()[0].c.isOne() && a.num.sortedTerms()[0].m.length === 1 && a.num.sortedTerms()[0].m[0][0] === "e" && a.num.sortedTerms()[0].m[0][1] === 1;

export function powRF(a, e, scope) {
  if (!e.isConst()) {
    if (isE(a)) return expRF("e", e);
    if (a.isConst() && a.constValue().sign() > 0) {
      if (a.constValue().isOne()) return RF.const(1);
      return expRF(a.constValue(), e);
    }
    // 밑에도 지수에도 문자: (밑)^(지수의 문자 부분) 을 하나의 원자로, 정수 상수 부분은 따로 곱함
    // 그래서 z^(n+1) = z^n · z 가 되어 귀납법에 쓸 수 있어요.
    if (e.isPoly()) {
      const E = e.num.scale(Q.ONE.div(e.den.constValue()));
      const c0 = E.terms.get("")?.c || Q.ZERO;
      if (c0.isInt()) {
        const R = new RF(E.sub(Poly.const(c0)));
        const name = makeAtom("vpow", a, `(${rfText(a)})^(${rfText(R)})`, { expo: R, eval: (vals) => Math.pow(a.evalNum(vals), R.evalNum(vals)) });
        const rest = c0.isZero() ? RF.const(1) : powRF(a, RF.const(c0), scope);
        return RF.var(name).mul(rest);
      }
    }
    throw new MathError("밑에 문자가 있고 지수에도 문자가 있는 거듭제곱(예: x^n)은 아직 기호로 계산하지 못해요.", "값을 넣어 계산해 보세요.");
  }
  const q = e.constValue();
  if (q.isInt() && a.num.terms.size === 1 && a.den.isConst() && a.num.vars(true).size === 1 && a.num.vars(true).has(IMAG)) {
    // (c·i)^n : i 의 거듭제곱은 4 주기
    const [t] = a.num.sortedTerms();
    const k = Number(((q.n % 4n) + 4n) % 4n);
    const ik = [RF.const(1), RF.var(IMAG), RF.const(-1), RF.var(IMAG).neg()][k];
    const c = t.c.div(a.den.constValue());
    return (c.isOne() ? RF.const(1) : powRF(RF.const(c), e, scope)).mul(ik);
  }
  if (q.isInt()) {
    if (q.n > 2000n || q.n < -2000n) throw new MathError("지수가 너무 커요.");
    if (a.isZero() && q.n < 0n) throw new MathError("0의 음수 거듭제곱은 정의되지 않아요.");
    if (q.n < 0n && scope) addCond(scope, a, "≠");
    return a.pow(Number(q.n));
  }
  if (isE(a)) return expRF("e", e);
  if (q.d > 12n) throw new MathError("지수의 분모가 너무 커요.");
  const k = Number(q.d);
  if (!a.isConst() && scope) addCond(scope, a, k % 2 === 0 ? "≥" : "≠");
  const r = rootRF(k, a, labelOfPoly);
  if (q.n < 0n && r.isZero()) throw new MathError("0의 음수 거듭제곱은 정의되지 않아요.");
  return r.pow(Number(q.n));
}

function factorialBig(n) {
  if (n < 0n) throw new MathError("음수의 계승(!)은 정의되지 않아요.");
  if (n > 3000n) throw new MathError("계승(!)을 하기엔 수가 너무 커요.");
  let r = 1n;
  for (let i = 2n; i <= n; i++) r *= i;
  return r;
}

function trig(fn, u, scope) {
  const sc = sinCos(u);
  if (!sc) return atomOf(fn, u);
  const [S, C] = sc;
  switch (fn) {
    case "sin":
      return S;
    case "cos":
      return C;
    case "tan":
      if (C.isZero()) throw new MathError("tan 이 정의되지 않는 각이에요 (cos = 0).");
      addCond(scope, C, "≠");
      return S.div(C);
    case "cot":
      if (S.isZero()) throw new MathError("cot 이 정의되지 않는 각이에요 (sin = 0).");
      addCond(scope, S, "≠");
      return C.div(S);
    case "sec":
      if (C.isZero()) throw new MathError("sec 이 정의되지 않는 각이에요.");
      addCond(scope, C, "≠");
      return RF.const(1).div(C);
    case "csc":
      if (S.isZero()) throw new MathError("csc 이 정의되지 않는 각이에요.");
      addCond(scope, S, "≠");
      return RF.const(1).div(S);
  }
  return atomOf(fn, u);
}

function callAlg(n, scope) {
  const user = scope.defs.get(n.name);
  if (user) {
    if (user.params.length !== n.args.length)
      throw new MathError(`${n.name} 에는 값이 ${user.params.length}개 필요한데 ${n.args.length}개를 넣었어요.`);
    const sub = new Map();
    user.params.forEach((p, i) => sub.set(p, toAlg(n.args[i], scope)));
    return withDepth(scope, () => toAlg(user.body, { ...scope, subst: sub }));
  }
  const fn = n.name === "factorial" ? "factorial" : BUILTIN_FUNCS[n.name];
  if (fn === "sum") return sumAlg(n, scope);
  const args = n.args.map((a) => toAlg(a, scope));
  const need = (k) => {
    if (args.length !== k) throw new MathError(`${n.name} 에는 값이 ${k}개 필요해요.`);
  };
  switch (fn) {
    case "sqrt":
      need(1);
      // √(음수) = i·√(양수)
      if (args[0].isConst() && args[0].constValue().sign() < 0) return RF.var(IMAG).mul(rootRF(2, args[0].neg(), labelOfPoly));
      addCond(scope, args[0], "≥");
      return rootRF(2, args[0], labelOfPoly);
    case "cbrt":
      need(1);
      return rootRF(3, args[0], labelOfPoly);
    case "root": {
      need(2);
      const k = Number(constInt(args[1], "거듭제곱근의 차수"));
      if (k < 2 || k > 12) throw new MathError("거듭제곱근의 차수는 2~12 만 쓸 수 있어요.");
      if (k % 2 === 0) addCond(scope, args[0], "≥");
      return rootRF(k, args[0], labelOfPoly);
    }
    case "factorial":
      return RF.const(new Q(factorialBig(constInt(args[0], "계승(!)"))));
    case "re":
    case "im":
    case "conj": {
      need(1);
      const [A, B] = reIm(args[0]);
      return fn === "re" ? A : fn === "im" ? B : A.sub(B.mul(RF.var(IMAG)));
    }
    case "abs":
      need(1);
      if (hasImag(args[0])) {
        // |a + bi| = √(a² + b²)  (a, b 는 실수로 봄)
        const [A, B] = reIm(args[0]);
        return rootRF(2, A.mul(A).add(B.mul(B)), labelOfPoly);
      }
      if (args[0].isConst()) return RF.const(args[0].constValue().abs());
      return atomOf("abs", args[0]);
    case "gcd":
    case "lcm": {
      if (args.length < 2) throw new MathError(`${n.name} 에는 값이 2개 이상 필요해요.`);
      const ints = args.map((a) => constInt(a, n.name));
      let r = ints[0] < 0n ? -ints[0] : ints[0];
      for (const x of ints.slice(1)) {
        if (fn === "gcd") r = bgcd(r, x);
        else {
          const g = bgcd(r, x);
          r = g === 0n ? 0n : (r / g) * (x < 0n ? -x : x);
        }
      }
      return RF.const(new Q(r));
    }
    case "mod": {
      need(2);
      const a = constInt(args[0], "mod");
      const b = constInt(args[1], "mod");
      if (b === 0n) throw new MathError("0으로 나눈 나머지는 정의되지 않아요.");
      const bb = b < 0n ? -b : b;
      return RF.const(new Q(((a % bb) + bb) % bb));
    }
    case "comb":
    case "perm": {
      need(2);
      const a = constInt(args[0], n.name);
      const b = constInt(args[1], n.name);
      if (b < 0n || a < 0n || b > a) return RF.const(0);
      let r = 1n;
      for (let i = 0n; i < b; i++) r *= a - i;
      if (fn === "comb") r /= factorialBig(b);
      return RF.const(new Q(r));
    }
    case "min":
    case "max": {
      if (!args.length) throw new MathError(`${n.name} 에 값을 넣어 주세요.`);
      if (!args.every((a) => a.isConst())) throw new MathError(`${n.name} 에는 숫자만 넣을 수 있어요.`);
      let best = args[0].constValue();
      for (const a of args) {
        const c = a.constValue();
        if (fn === "min" ? c.cmp(best) < 0 : c.cmp(best) > 0) best = c;
      }
      return RF.const(best);
    }
    case "floor":
    case "ceil": {
      need(1);
      if (!args[0].isConst()) throw new MathError(`${n.name} 에는 숫자만 넣을 수 있어요.`);
      const c = args[0].constValue();
      let f = c.n / c.d;
      if (c.n < 0n && f * c.d !== c.n) f -= 1n;
      if (fn === "ceil" && f * c.d !== c.n) f += 1n;
      return RF.const(new Q(f));
    }
    case "sin":
    case "cos":
    case "tan":
    case "cot":
    case "sec":
    case "csc":
      need(1);
      return trig(fn, args[0], scope);
    case "exp":
      need(1);
      return expRF("e", args[0]);
    case "ln":
      need(1);
      {
        const a0 = args[0];
        const t = a0.isPoly() && a0.num.terms.size === 1 ? a0.num.sortedTerms()[0] : null;
        if (t && t.c.isOne() && t.m.length === 1 && t.m[0][1] === 1 && atoms.get(t.m[0][0])?.fn === "abs") {
          const inner = atoms.get(t.m[0][0]).arg;
          addCond(scope, inner, "≠");
          return lnAbsRF(inner, factorPoly);
        }
      }
      return lnRF(args[0], factorPoly, (rf, op) => addCond(scope, rf, op));
    case "log":
    case "log2": {
      need(1);
      const b = fn === "log" ? 10 : 2;
      const num = lnRF(args[0], factorPoly, (rf, op) => addCond(scope, rf, op));
      return num.div(lnRF(RF.const(b), factorPoly, () => {}));
    }
    case "asin":
    case "atan":
      need(1);
      if (args[0].isZero()) return RF.const(0);
      return atomOf(fn, args[0]);
    case "acos":
      need(1);
      if (args[0].isConst() && args[0].constValue().isOne()) return RF.const(0);
      return atomOf(fn, args[0]);
  }
  throw new MathError(`'${n.name}' 라는 함수는 아직 정의되지 않았어요.`, `먼저 '정의 ${n.name}(x) = ...' 처럼 정의해 보세요.`);
}

/** 복소수 a + bi 를 [a, b] 로 (문자와 원자는 실수로 봄) */
export function hasImag(rf) {
  return [...rf.num.vars(true), ...rf.den.vars(true)].includes(IMAG);
}
export function reIm(rf) {
  const cs = rf.num.coeffsIn(IMAG);
  const den = new RF(rf.den);
  return [new RF(cs[0] || new Poly()).div(den), new RF(cs[1] || new Poly()).div(den)];
}

function atomOf(fn, arg) {
  return RF.var(makeAtom(fn, arg, rfText(arg)));
}

// ---------- 합 Σ ----------
/** 합(식, k, 시작, 끝) */
function sumAlg(n, scope) {
  if (n.args.length !== 4 || n.args[1].type !== "var")
    throw new MathError("합은 '합(식, k, 시작, 끝)' 모양으로 써 주세요.", "예: 합(k^2, k, 1, n) 은 1² + 2² + … + n²");
  const [fAst, kNode, aAst, bAst] = n.args;
  const k = kNode.name;
  const a = toAlg(aAst, scope);
  const b = toAlg(bAst, scope);
  const inner = (kv) => {
    const sub = new Map(scope.subst);
    sub.set(k, kv);
    // 합 안의 조건(k 에 대한 것)은 바깥 조건으로 올리지 않음
    return toAlg(fAst, { ...scope, subst: sub, conds: new Map() });
  };
  if (a.isConst() && b.isConst()) {
    const lo = constInt(a, "합의 시작");
    const hi = constInt(b, "합의 끝");
    if (hi - lo > 20000n) throw new MathError("더할 항이 너무 많아요.");
    let s = RF.const(0);
    for (let i = lo; i <= hi; i++) s = s.add(inner(RF.const(new Q(i))));
    return s;
  }
  // 다항식 항이면 닫힌 꼴 (보간): F(m) = Σ_{k=1}^{m} f(k)
  const kVar = "\u0002" + k;
  const f = inner(RF.var(kVar));
  if (f.isPoly() && ![...f.num.vars(true)].some((v) => isAtom(v) && (atoms.get(v).arg.vars().has(kVar) || (atoms.get(v).expo && atoms.get(v).expo.vars().has(kVar))))) {
    const d = f.num.degreeIn(kVar);
    if (d <= 12) {
      const vals = [RF.const(0)];
      for (let m = 1; m <= d + 1; m++) vals.push(vals[m - 1].add(f.subst(kVar, RF.const(m))));
      const M = "\u0003m";
      let F = RF.const(0);
      for (let j = 0; j <= d + 1; j++) {
        let term = vals[j];
        for (let i = 0; i <= d + 1; i++) if (i !== j) term = term.mul(RF.var(M).sub(RF.const(i))).div(RF.const(j - i));
        F = F.add(term);
      }
      return F.subst(M, b).sub(F.subst(M, a.sub(RF.const(1))));
    }
  }
  // 끝이 (식 + 정수) 꼴이면 정수만큼 항을 떼어 냄: 합(…, n+1) = 합(…, n) + f(n+1)
  if (b.isPoly()) {
    const j = b.num.scale(Q.ONE.div(b.den.constValue())).constValue();
    if (!j.isZero() && j.isInt() && Math.abs(Number(j.n)) <= 50) {
      const core = b.sub(RF.const(j));
      let s = sumAtom(fAst, k, a, core, scope);
      const J = Number(j.n);
      if (J > 0) for (let i = 1; i <= J; i++) s = s.add(inner(core.add(RF.const(i))));
      else for (let i = 0; i < -J; i++) s = s.sub(inner(core.sub(RF.const(i))));
      return s;
    }
  }
  return sumAtom(fAst, k, a, b, scope);
}

function sumAtom(fAst, k, a, b, scope) {
  const label = `합(${toText(fAst)}, ${k}, ${rfText(a)}, ${rfText(b)})`;
  const name = makeAtom("sum", b, label, {
    fAst,
    k,
    a,
    b,
    eval: (values) => {
      const lo = Math.round(a.evalNum(values));
      const hi = Math.round(b.evalNum(values));
      let s = 0;
      for (let i = lo; i <= hi && i - lo < 100000; i++) s += evalNum(fAst, scope, { ...values, [k]: i });
      return s;
    },
  });
  return RF.var(name);
}

// ---------- 숫자 계산 (근삿값) ----------
export function evalNum(n, scope, values = {}) {
  const ev = (x, vals = values) => evalNum(x, scope, vals);
  switch (n.type) {
    case "num":
      return n.value.toNumber();
    case "paren":
      return ev(n.arg);
    case "var": {
      if (n.name in values) return values[n.name];
      const d = scope.defs.get(n.name);
      if (d && !d.params.length) return withDepth(scope, () => evalNum(d.body, scope, {}));
      if (n.name === "π") return Math.PI;
      if (n.name === "e") return Math.E;
      if (n.name === "ⅈ") throw new MathError("허수 i 가 들어간 식은 숫자 근삿값을 구하지 못해요.");
      throw new MathError(`${n.name} 의 값을 몰라서 숫자로 계산할 수 없어요.`);
    }
    case "neg":
      return -ev(n.arg);
    case "bin": {
      const a = ev(n.left);
      const b = ev(n.right);
      if (n.op === "^" && a < 0 && !Number.isInteger(b)) {
        // 음수의 홀수 제곱근 (−8)^(1/3) = −2
        const inv = 1 / b;
        if (Math.abs(inv - Math.round(inv)) < 1e-9 && Math.round(inv) % 2) return -Math.pow(-a, b);
      }
      return { "+": a + b, "-": a - b, "*": a * b, "/": a / b, "^": Math.pow(a, b) }[n.op];
    }
    case "call": {
      const user = scope.defs.get(n.name);
      const fn = n.name === "factorial" ? "factorial" : BUILTIN_FUNCS[n.name];
      if (fn === "sum" && !user) {
        const [fAst, kNode, aAst, bAst] = n.args;
        const lo = Math.round(ev(aAst));
        const hi = Math.round(ev(bAst));
        let s = 0;
        for (let i = lo; i <= hi && i - lo < 100000; i++) s += evalNum(fAst, scope, { ...values, [kNode.name]: i });
        return s;
      }
      const args = n.args.map((a) => ev(a));
      if (user) {
        const vals = {};
        user.params.forEach((p, i) => (vals[p] = args[i]));
        return withDepth(scope, () => evalNum(user.body, scope, vals));
      }
      if (NUMERIC_FNS[fn]) return NUMERIC_FNS[fn](args[0]);
      switch (fn) {
        case "factorial": {
          let r = 1;
          for (let i = 2; i <= args[0]; i++) r *= i;
          return r;
        }
        case "min":
          return Math.min(...args);
        case "max":
          return Math.max(...args);
        case "floor":
          return Math.floor(args[0]);
        case "ceil":
          return Math.ceil(args[0]);
        case "mod":
          return ((args[0] % args[1]) + args[1]) % args[1];
        case "cbrt":
          return Math.cbrt(args[0]);
        case "root":
          return args[0] < 0 && args[1] % 2 ? -Math.pow(-args[0], 1 / args[1]) : Math.pow(args[0], 1 / args[1]);
        case "sec":
          return 1 / Math.cos(args[0]);
        case "csc":
          return 1 / Math.sin(args[0]);
        case "cot":
          return 1 / Math.tan(args[0]);
        case "gcd":
        case "lcm":
        case "comb":
        case "perm":
          return toAlg(n, scope).evalNum({});
      }
      throw new MathError(`'${n.name}' 함수는 숫자로 계산할 수 없어요.`);
    }
  }
  throw new MathError("숫자로 계산할 수 없는 식이에요.");
}

// ---------- 미분 ----------
function lnConst(p) {
  return p === "e" ? RF.const(1) : lnRF(RF.const(new Q(BigInt(p))), factorPoly, () => {});
}

function derivAtom(name, v) {
  const at = atoms.get(name);
  const u = at.arg;
  const self = RF.var(name);
  if (at.fn === "sum") throw new MathError("합(Σ)의 미분은 지원하지 않아요.");
  if (at.fn === "pow" || at.fn === "vpow") throw new MathError("이런 꼴의 거듭제곱은 미분하지 못해요.");
  const du = derivRF(u, v);
  if (du.isZero()) return RF.const(0);
  switch (at.fn) {
    case "root":
      // (u^(1/n))' = u'·u^(1/n) / (n·u)
      return du.mul(self).div(u.mul(RF.const(at.n)));
    case "sin":
      return du.mul(RF.var(at.partner));
    case "cos":
      return du.mul(RF.var(at.partner)).neg();
    case "exp":
      return du.mul(self).mul(lnConst(at.base));
    case "ln":
    case "lnabs":
      return du.div(u);
    case "tan":
      return du.div(trig("cos", u, { conds: null }).pow(2));
    case "atan":
      return du.div(RF.const(1).add(u.pow(2)));
    case "asin":
      return du.div(rootRF(2, RF.const(1).sub(u.pow(2)), labelOfPoly));
    case "acos":
      return du.div(rootRF(2, RF.const(1).sub(u.pow(2)), labelOfPoly)).neg();
  }
  throw new MathError(`${at.fn} 의 미분은 아직 지원하지 않아요.`);
}

function derivPoly(p, v) {
  let out = RF.const(0);
  for (const { m, c } of p.terms.values()) {
    for (let i = 0; i < m.length; i++) {
      const [w, e] = m[i];
      let dw;
      if (w === v) dw = RF.const(1);
      else if (isAtom(w)) dw = derivAtom(w, v);
      else continue;
      if (dw.isZero()) continue;
      const rest = m.map(([x, k], j) => (j === i ? [x, k - 1] : [x, k])).filter(([, k]) => k > 0);
      const term = new RF(Poly.fromTerms([{ m: rest, c: c.mul(new Q(e)) }]));
      out = out.add(term.mul(dw));
    }
  }
  return out;
}

export function derivRF(f, v) {
  const dn = derivPoly(f.num, v);
  if (f.den.isConst()) return dn.mul(RF.const(Q.ONE.div(f.den.constValue())));
  const dd = derivPoly(f.den, v);
  const n = new RF(f.num);
  const d = new RF(f.den);
  return dn.mul(d).sub(n.mul(dd)).div(d.mul(d));
}

export { rootConst };
