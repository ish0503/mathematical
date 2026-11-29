// 식을 읽어서 나무 구조(AST)로 바꿉니다.
// 수학 교과서처럼 써도 됩니다: 2x, 3(a+b), x², √2, a·b, 6÷3, x ≤ 3 ...
import { Q, MathError } from "./rational.js";

export const BUILTIN_FUNCS = {
  sqrt: "sqrt",
  루트: "sqrt",
  abs: "abs",
  절댓값: "abs",
  Re: "re",
  re: "re",
  실수부: "re",
  Im: "im",
  im: "im",
  허수부: "im",
  conj: "conj",
  켤레: "conj",
  sin: "sin",
  cos: "cos",
  tan: "tan",
  asin: "asin",
  acos: "acos",
  atan: "atan",
  ln: "ln",
  log: "log",
  log2: "log2",
  exp: "exp",
  gcd: "gcd",
  최대공약수: "gcd",
  lcm: "lcm",
  최소공배수: "lcm",
  min: "min",
  max: "max",
  floor: "floor",
  ceil: "ceil",
  mod: "mod",
  나머지: "mod",
  comb: "comb",
  조합: "comb",
  perm: "perm",
  순열: "perm",
  root: "root",
  cbrt: "cbrt",
  sec: "sec",
  csc: "csc",
  cot: "cot",
  sum: "sum",
  합: "sum",
  Σ: "sum",
};

export const CONSTANTS = { pi: "π", π: "π", e: "e", 파이: "π", i: "ⅈ", ⅈ: "ⅈ" };

const SUPERSCRIPTS = { "⁰": "0", "¹": "1", "²": "2", "³": "3", "⁴": "4", "⁵": "5", "⁶": "6", "⁷": "7", "⁸": "8", "⁹": "9", "⁻": "-" };

const isIdStart = (ch) => /[A-Za-z_Ͱ-Ͽ가-힣]/.test(ch);
const isIdChar = (ch) => ch !== "π" && /[A-Za-z0-9_Ͱ-Ͽ가-힣']/.test(ch);

export function tokenize(src) {
  const out = [];
  let i = 0;
  while (i < src.length) {
    const ch = src[i];
    if (/\s/.test(ch)) {
      i++;
      continue;
    }
    const start = i;
    if (/[0-9.]/.test(ch)) {
      const m = /^(\d+\.?\d*|\.\d+)([eE][+-]?\d+(?![A-Za-z]))?/.exec(src.slice(i));
      if (!m) throw new MathError(`'${ch}' 를 읽을 수 없어요.`, null, i);
      // "2e" 처럼 뒤에 지수가 아닌 e 가 오면 숫자 부분만
      out.push({ t: "num", v: m[0], pos: start });
      i += m[0].length;
      continue;
    }
    if (isIdStart(ch)) {
      let j = i + 1;
      while (ch !== "π" && j < src.length && isIdChar(src[j])) j++;
      out.push({ t: "id", v: src.slice(i, j), pos: start });
      i = j;
      continue;
    }
    if (ch in SUPERSCRIPTS) {
      let j = i;
      let s = "";
      while (j < src.length && src[j] in SUPERSCRIPTS) s += SUPERSCRIPTS[src[j++]];
      out.push({ t: "op", v: "^", pos: start, implicitExp: s });
      i = j;
      continue;
    }
    const two = src.slice(i, i + 2);
    const map2 = { "<=": "≤", ">=": "≥", "!=": "≠", "**": "^", ":=": "=", "==": "=" };
    if (map2[two]) {
      out.push({ t: "op", v: map2[two], pos: start });
      i += 2;
      continue;
    }
    const map1 = {
      "+": "+",
      "-": "-",
      "−": "-",
      "–": "-",
      "*": "*",
      "×": "*",
      "·": "*",
      "⋅": "*",
      "/": "/",
      "÷": "/",
      "^": "^",
      "(": "(",
      ")": ")",
      "[": "(",
      "]": ")",
      "{": "(",
      "}": ")",
      ",": ",",
      "=": "=",
      "<": "<",
      ">": ">",
      "≤": "≤",
      "≥": "≥",
      "≠": "≠",
      "!": "!",
      "√": "√",
      "∛": "∛",
      "∜": "∜",
      "|": "|",
    };
    if (map1[ch]) {
      out.push({ t: "op", v: map1[ch], pos: start });
      i++;
      continue;
    }
    throw new MathError(`'${ch}' 기호는 아직 모르는 기호예요.`, "사용할 수 있는 기호: + - * / ^ ( ) √ ! = < > ≤ ≥", start);
  }
  out.push({ t: "eof", pos: src.length });
  return out;
}

export const REL_OPS = new Set(["=", "<", ">", "≤", "≥", "≠"]);

/**
 * @param {string} src
 * @param {{ isFunction?: (name)=>boolean, isKnown?: (name)=>boolean }} ctx
 */
export function parse(src, ctx = {}) {
  const toks = tokenize(src);
  let k = 0;
  const peek = () => toks[k];
  const next = () => toks[k++];
  const isOp = (v) => peek().t === "op" && peek().v === v;
  const expect = (v, msg) => {
    if (!isOp(v)) throw new MathError(msg || `'${v}' 가 필요해요.`, null, peek().pos);
    return next();
  };
  const isFn = (name) => name in BUILTIN_FUNCS || (ctx.isFunction && ctx.isFunction(name));
  const isKnown = (name) =>
    isFn(name) || name in CONSTANTS || (ctx.isKnown && ctx.isKnown(name)) || /[0-9_'가-힣Ͱ-Ͽ]/.test(name) || name.length === 1;

  // 알 수 없는 여러 글자 영문 이름(ab)은 곱(a·b)으로 풀어 씁니다.
  for (let i = 0; i < toks.length; i++) {
    const t = toks[i];
    if (t.t === "id" && !isKnown(t.v)) {
      // 앞부분이 함수 이름이면 (sinx -> sin x) 나누기
      const fnPrefix = Object.keys(BUILTIN_FUNCS)
        .filter((f) => /^[a-z]/.test(f) && t.v.startsWith(f))
        .sort((a, b) => b.length - a.length)[0];
      const parts = [];
      let rest = t.v;
      if (fnPrefix && rest.length > fnPrefix.length) {
        parts.push(fnPrefix);
        rest = rest.slice(fnPrefix.length);
      }
      if (rest.length > 1 && !isKnown(rest)) parts.push(...rest.split(""));
      else parts.push(rest);
      toks.splice(i, 1, ...parts.map((v, j) => ({ t: "id", v, pos: t.pos, split: true })));
      i += parts.length - 1;
    }
  }

  function relation() {
    const left = sum();
    if (peek().t === "op" && REL_OPS.has(peek().v)) {
      const op = next().v;
      const right = sum();
      if (peek().t === "op" && REL_OPS.has(peek().v)) {
        // 1 < x < 3 같은 연쇄 비교
        const op2 = next().v;
        const right2 = sum();
        return { type: "and", parts: [{ type: "rel", op, left, right }, { type: "rel", op: op2, left: right, right: right2 }] };
      }
      return { type: "rel", op, left, right };
    }
    return left;
  }

  function sum() {
    let left = term();
    while (isOp("+") || isOp("-")) {
      const op = next().v;
      left = { type: "bin", op, left, right: term() };
    }
    return left;
  }

  const startsPrimary = () => {
    const t = peek();
    return t.t === "num" || t.t === "id" || (t.t === "op" && (t.v === "(" || t.v === "√" || t.v === "∛" || t.v === "∜"));
  };

  function term() {
    let left = unary();
    for (;;) {
      if (isOp("*") || isOp("/")) {
        const op = next().v;
        left = { type: "bin", op, left, right: unary() };
      } else if (startsPrimary()) {
        left = { type: "bin", op: "*", left, right: power(), implicit: true };
      } else break;
    }
    return left;
  }

  function unary() {
    if (isOp("-")) {
      next();
      return { type: "neg", arg: unary() };
    }
    if (isOp("+")) {
      next();
      return unary();
    }
    return power();
  }

  function power() {
    const base = postfix();
    if (isOp("^")) {
      const t = next();
      if (t.implicitExp !== undefined) {
        const s = t.implicitExp;
        const neg = s.startsWith("-");
        const n = { type: "num", value: Q.parse(neg ? s.slice(1) : s) };
        let node = { type: "bin", op: "^", left: base, right: neg ? { type: "neg", arg: n } : n };
        return postfixOps(node);
      }
      return { type: "bin", op: "^", left: base, right: unary() };
    }
    return base;
  }

  function postfixOps(node) {
    for (;;) {
      if (isOp("!")) {
        next();
        node = { type: "call", name: "factorial", args: [node] };
      } else if (isOp("^") && peek().implicitExp !== undefined) {
        const s = next().implicitExp;
        node = { type: "bin", op: "^", left: node, right: { type: "num", value: Q.parse(s.replace("-", "")) } };
      } else return node;
    }
  }

  function postfix() {
    return postfixOps(primary());
  }

  function primary() {
    const t = peek();
    if (t.t === "num") {
      next();
      return { type: "num", value: Q.parse(t.v) };
    }
    if (t.t === "id") {
      next();
      if (isFn(t.v)) {
        if (isOp("(")) {
          next();
          const args = [];
          if (!isOp(")")) {
            args.push(relation());
            while (isOp(",")) {
              next();
              args.push(relation());
            }
          }
          expect(")", `${t.v}( 의 괄호가 닫히지 않았어요.`);
          return { type: "call", name: t.v, args };
        }
        // sin x, √ 처럼 괄호 없이 쓴 경우: 바로 뒤 한 덩어리를 인자로
        if (t.v in BUILTIN_FUNCS && startsPrimary()) return { type: "call", name: t.v, args: [power()] };
        if (t.v in BUILTIN_FUNCS) throw new MathError(`${t.v} 뒤에 괄호로 값을 넣어 주세요. 예: ${t.v}(x)`, null, t.pos);
        return { type: "var", name: t.v };
      }
      if (t.v in CONSTANTS) return { type: "var", name: CONSTANTS[t.v] };
      return { type: "var", name: t.v };
    }
    if (isOp("(")) {
      const open = next();
      const e = relation();
      if (!isOp(")")) throw new MathError("괄호가 닫히지 않았어요.", "여는 괄호 ( 와 닫는 괄호 ) 의 개수를 맞춰 주세요.", open.pos);
      next();
      return { type: "paren", arg: e };
    }
    if (isOp("√")) {
      next();
      return { type: "call", name: "sqrt", args: [postfix()] };
    }
    if (isOp("∛") || isOp("∜")) {
      const k = next().v === "∛" ? 3 : 4;
      return { type: "call", name: "root", args: [postfix(), { type: "num", value: new Q(BigInt(k)) }] };
    }
    if (isOp("|")) {
      next();
      const e = sum();
      expect("|", "절댓값 기호 | 가 닫히지 않았어요.");
      return { type: "call", name: "abs", args: [e] };
    }
    if (t.t === "eof") throw new MathError("식이 중간에 끝났어요.", "마지막에 숫자나 변수가 빠졌는지 확인해 보세요.", t.pos);
    if (t.v === ")") throw new MathError("닫는 괄호 ) 가 너무 많아요.", null, t.pos);
    throw new MathError(`'${t.v}' 앞에 값이 필요해요.`, null, t.pos);
  }

  const tree = relation();
  if (peek().t !== "eof") {
    const t = peek();
    if (t.v === ")") throw new MathError("닫는 괄호 ) 가 너무 많아요.", null, t.pos);
    throw new MathError(`'${t.v}' 를 여기서 어떻게 읽어야 할지 모르겠어요.`, null, t.pos);
  }
  return tree;
}

/** 쉼표로 최상위 수준만 나눕니다 (괄호 안의 쉼표는 그대로). */
export function splitTopLevel(src, sep = ",") {
  const parts = [];
  let depth = 0;
  let cur = "";
  for (const ch of src) {
    if ("([{".includes(ch)) depth++;
    if (")]}".includes(ch)) depth--;
    if (ch === sep && depth === 0) {
      parts.push(cur);
      cur = "";
    } else cur += ch;
  }
  parts.push(cur);
  return parts.map((s) => s.trim()).filter((s) => s.length);
}
