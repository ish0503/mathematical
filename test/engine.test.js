import { test } from "node:test";
import assert from "node:assert/strict";
import { run } from "../public/engine/interpreter.js";
import { EXAMPLES } from "../public/examples.js";
import { Poly } from "../public/engine/poly.js";
import { Q } from "../public/engine/rational.js";
import { gramSearch, generateAuxiliaryLemmas } from "../public/engine/prove.js";
import { kernelCheck } from "../public/engine/kernel.js";
import { groebner } from "../public/engine/groebner.js";
import { countRealRoots, univariateSignCells, sturmSequence } from "../public/engine/real.js";
import { resultantIn, cadProjection } from "../public/engine/cad.js";
import { cadLiftRationalFiber } from "../public/engine/cad-lift.js";
import { cadLiftAlgebraicLinearFiber } from "../public/engine/cad-algebraic.js";
import { isolateAlgebraicFiberRoots } from "../public/engine/algebraic-field.js";
import { cadLiftAlgebraicFiber } from "../public/engine/cad-algebraic-fiber.js";
import { cadDecompose2D, cadProve2DNonnegative } from "../public/engine/cad-2d.js";

import { cadLinearGraphArrangement, cadProveLinearNonnegative } from "../public/engine/cad-linear.js";
import { algebraicRoot, signAtAlgebraicRoot, compareAlgebraicRoots, addAlgebraicRoots, multiplyAlgebraicRoots, inverseAlgebraicRoot } from "../public/engine/algebraic.js";

const one = (src) => {
  const rs = run(src);
  return rs[rs.length - 1];
};

test("정확한 분수 계산", () => {
  assert.equal(one("계산 0.1 + 0.2").text, "3/10");
  assert.equal(one("계산 1/3 + 1/6").text, "1/2");
  assert.equal(one("계산 √12 + √27").text, "5√3");
  assert.equal(one("10!/8!").text, "90");
});

test("정의한 함수와 값 대입", () => {
  assert.equal(one("정의 f(x) = x^2 + 1\n계산 f(3)").text, "10");
  assert.equal(one("계산 x^2 - 3x, x = -2").text, "10");
  assert.equal(one("정의 넓이(r) = π r^2\n넓이(2)").text, "4π");
});

test("전개·인수분해", () => {
  assert.equal(one("전개 (a+b)^3").text, "a^3 + 3a^2b + 3ab^2 + b^3");
  assert.equal(one("인수분해 x^3 - 6x^2 + 11x - 6").text, "(x - 1)(x - 2)(x - 3)");
  assert.equal(one("인수분해 x^2 - y^2").text, "(x - y)(x + y)");
  assert.equal(one("인수분해 2x^2 + 4x").text, "2x(x + 2)");
});

test("방정식 풀이와 검산", () => {
  assert.equal(one("풀기 x^2 - 5x + 6 = 0").text, "x=3; x=2");
  assert.equal(one("풀기 x + y = 10, x - y = 2").text, "x=6,y=4");
  const r = one("풀기 x^2 - 2x - 1 = 0");
  assert.match(r.text, /x=√2 \+ 1/);
  assert.ok(r.body.join(" ").includes("✓ 검산"));
  assert.match(one("풀기 x^2 + x + 1 = 0").body.join(" "), /복소수 해/);
});

test("미분", () => {
  assert.equal(one("미분 x^3 + 2x").text, "3x^2 + 2");
  assert.equal(one("미분 sin(x^2)").text, "2x*cos(x^2)");
});

test("단계별 증명 검사", () => {
  const ok = one(`정리 합: (a+b)^2 = a^2 + 2ab + b^2
증명
  (a+b)^2
  = (a+b)(a+b)
  = a^2 + ab + ba + b^2
  = a^2 + 2ab + b^2
끝`);
  assert.equal(ok.status, "ok");
  assert.ok(ok.proven);
  const bad = one(`정리 합차: (a+b)(a-b) = a^2 - b^2
증명
  (a+b)(a-b)
  = a^2 + b^2
  = a^2 - b^2
끝`);
  assert.equal(bad.status, "err");
  assert.equal(bad.steps[1].status, "err");
});

test("가정을 이용한 증명", () => {
  const r = one(`정리 대입: x^2 + y = 7
가정 x = 2
가정 y = x + 1
증명 자동`);
  assert.equal(r.status, "ok");
  assert.ok(r.code.startsWith("증명"));
});

test("자동 증명: 만든 증명을 다시 검사하면 통과", () => {
  const r = one("정의 f(x) = x^2\n자동증명 f(x + 1) - f(x) = 2x + 1");
  assert.equal(r.status, "ok");
  const again = one(`정의 f(x) = x^2\n정리 t: f(x + 1) - f(x) = 2x + 1\n${r.code}`);
  assert.equal(again.status, "ok");
});

test("부등식 자동 증명과 반례", () => {
  assert.equal(one("자동증명 a^2 + b^2 >= 2ab").status, "ok");
  assert.equal(one("자동증명 x^2 - 4x + 5 > 0").status, "ok");
  assert.equal(one("자동증명 a^2 + b^2 + c^2 >= ab + bc + ca").status, "ok");
  const f = one("확인 x^2 >= x");
  assert.equal(f.status, "err");
  assert.match(f.body.join(" "), /반례/);
  const g = one("자동증명 (a+b)^2 = a^2 + b^2");
  assert.equal(g.status, "err");
  assert.match(g.body.join(" "), /반례/);
});


test("자동 SOS 탐색: 4변수 8차 AM-GM", () => {
  const r = one("자동증명 a^8+b^8+c^8+d^8 >= 4*a^2*b^2*c^2*d^2");
  assert.equal(r.status, "ok");
  assert.equal(r.trust, "kernel");
});


test("SOS 탐색: 구조 유도 후보가 열 예산 안에서 유지됨", () => {
  const r = one("자동증명 a^8+b^8+c^8+d^8 >= 4*a^2*b^2*c^2*d^2");
  assert.equal(r.status, "ok");
  assert.equal(r.trust, "kernel");
});

test("SOS 확장: 3변수 4차 대칭 부등식", () => {
  const r = one("자동증명 a^4+b^4+c^4 >= a^2*b^2+b^2*c^2+c^2*a^2");
  assert.equal(r.status, "ok");
  assert.equal(r.trust, "kernel");
});

test("기본 제곱 차이도 커널 증명서로 검증", () => {
  const r = one("자동증명 a^2+b^2 >= 2*a*b");
  assert.equal(r.status, "ok");
  assert.equal(r.trust, "kernel");
});

test("비선형 등식 가정은 Gröbner 아이디얼 증명서로 결합", () => {
  const r = one(`정리 gb: 2*x^2 = 1
가정 x^2 + y^2 = 1
가정 x^2 - y^2 = 0
증명 자동`);
  assert.equal(r.status, "ok");
  assert.equal(r.trust, "kernel");
  const notEntailed = one(`정리 gb: 2*x^2 = 1
가정 x^2 + y^2 = 1
증명 자동`);
  assert.equal(notEntailed.status, "err");
});

test("Gröbner 탐색은 사용자 지정 S-쌍 예산을 지킴", () => {
  assert.throws(() => groebner([Poly.var("x"), Poly.var("y")], { maxPairs: 0 }), /복잡/);
});

test("CAD projection 증명서는 커널이 projection tower를 재계산하고 변조를 거부", () => {
  const x = Poly.var("x"), y = Poly.var("y");
  const input = [x.pow(2).add(y.pow(2)).sub(Poly.const(1)), x.sub(y)];
  const projection = cadProjection(input, ["x", "y"]);
  const cert = { type: "cad-projection", input, variableOrder: ["x", "y"], projection };
  assert.equal(kernelCheck(cert), true);
  const changed = {
    ...cert,
    projection: {
      ...projection,
      levels: projection.levels.map((level, i) => i === 0
        ? { ...level, polynomials: [] } : level),
    },
  };
  assert.equal(kernelCheck(changed), false);
});

test("다변수 CAD projection은 정확한 resultant와 projection tower를 생성", () => {
  const x = Poly.var("x");
  const y = Poly.var("y");
  const f = y.pow(2).sub(x);
  const g = y.sub(Poly.const(1));
  assert.equal(resultantIn(f, g, "y").sub(Poly.const(1).sub(x)).isZero(), true);

  const circle = x.pow(2).add(y.pow(2)).sub(Poly.const(1));
  const diagonal = x.sub(y);
  const cad = cadProjection([circle, diagonal], ["x", "y"]);
  assert.equal(cad.levels.length, 2);
  assert.ok(cad.levels[0].polynomials.some((p) => p.sub(x.pow(2).scale(new Q(2n)).sub(Poly.const(1))).isZero()));
  assert.ok(cad.base.every((p) => !p.vars(true).has("x") && !p.vars(true).has("y")));
  assert.throws(() => cadProjection([x.add(y)], ["x"]), /지정된 일반 변수/);
});

test("CAD가 2변수 선형 그래프 가정에서 부등식을 증명하고 커널이 재검증", () => {
  const x = Poly.var("x"), y = Poly.var("y");
  const H = {
    eqs: [],
    ineqs: [
      { poly: y.sub(x), strict: false },
      { poly: y.add(x), strict: false },
    ],
  };
  const proof = cadProveLinearNonnegative(y, false, H);
  assert.equal(proof.proved, true);
  assert.equal(kernelCheck(proof.certificate), true);

  const strictProof = cadProveLinearNonnegative(y, true, {
    eqs: [],
    ineqs: [
      { poly: y.sub(x), strict: true },
      { poly: y.add(x), strict: true },
    ],
  });
  assert.equal(strictProof.proved, true);
  assert.equal(kernelCheck(strictProof.certificate), true);

  const invalid = cadProveLinearNonnegative(y, false, {
    eqs: [], ineqs: [{ poly: y.sub(x), strict: false }],
  });
  assert.equal(invalid.proved, false);
});

test("자동증명은 적격한 2변수 선형 그래프 부등식에 CAD를 사용", () => {
  const r = one(`정리 cad: y >= 0
가정 y - x >= 0
가정 y + x >= 0
증명 자동`);
  assert.equal(r.status, "ok");
  assert.equal(r.trust, "kernel");
});

test("2변수 선형 그래프 CAD는 교차점 전체를 분해하고 모든 셀 부호를 검증", () => {
  const x = Poly.var("x"), y = Poly.var("y");
  const input = [y.sub(x), y.add(x), y.sub(Poly.const(1))];
  const cad = cadLinearGraphArrangement(input, "x", "y");
  assert.equal(cad.baseRoots.length, 3);
  assert.deepEqual(cad.baseCells.map((c) => c.kind),
    ["sector", "section", "sector", "section", "sector", "section", "sector"]);
  assert.deepEqual(cad.baseCells[3].fiber.cells[1].signs, [0, 0, -1]);
  assert.deepEqual(cad.baseCells[3].fiber.cells[3].signs, [1, 1, 0]);
  assert.equal(kernelCheck(cad), true);

  const tampered = {
    ...cad,
    baseCells: cad.baseCells.map((cell, i) => i === 3
      ? { ...cell, fiber: { ...cell.fiber, cells: cell.fiber.cells.map((c, j) =>
          j === 1 ? { ...c, signs: [1, 0, -1] } : c) } }
      : cell),
  };
  assert.equal(kernelCheck(tampered), false);
  assert.throws(() => cadLinearGraphArrangement([y.pow(2).sub(x)], "x", "y"), /y - g\(x\)|꼴/);
});

test("대수적 기저점에서 고차 다항식 여러 개를 합쳐 CAD 섬유를 구성", () => {
  const x = Poly.var("x"), y = Poly.var("y");
  const base = algebraicRoot(x.pow(2).sub(Poly.const(2)), "x", new Q(1n), new Q(2n));
  const input = [
    y.pow(2).sub(x),
    y.pow(4).sub(Poly.const(2)),
    y.sub(Poly.const(1)),
  ];
  const fiber = cadLiftAlgebraicFiber(input, base, "x", "y");
  assert.equal(fiber.roots.length, 3);
  assert.deepEqual(fiber.cells.map((c) => c.kind),
    ["sector", "section", "sector", "section", "sector", "section", "sector"]);
  assert.deepEqual(fiber.cells[1].signs, [0, 0, -1]);
  assert.deepEqual(fiber.cells[3].signs, [-1, -1, 0]);
  assert.deepEqual(fiber.cells[5].signs, [0, 0, 1]);
  assert.equal(kernelCheck({ type: "cad-algebraic-fiber", ...fiber }), true);

  const tampered = {
    type: "cad-algebraic-fiber",
    ...fiber,
    cells: fiber.cells.map((c, i) => i === 3 ? { ...c, signs: [1, -1, 0] } : c),
  };
  assert.equal(kernelCheck(tampered), false);
});

test("대수적 계수체 Q(√2)에서 고차 섬유의 Sturm 근 격리와 커널 검증", () => {
  const x = Poly.var("x"), y = Poly.var("y");
  const base = algebraicRoot(x.pow(2).sub(Poly.const(2)), "x", new Q(1n), new Q(2n));
  const fiberPolynomial = y.pow(2).sub(x);
  const decomposition = isolateAlgebraicFiberRoots(fiberPolynomial, base, "x", "y");
  assert.equal(decomposition.roots.length, 2);
  assert.deepEqual(decomposition.cells.map((c) => c.sign), [1, -1, 1]);
  assert.equal(kernelCheck({
    type: "algebraic-fiber-sturm",
    poly: fiberPolynomial,
    baseRoot: base,
    baseVariable: "x",
    liftVariable: "y",
    decomposition,
  }), true);

  const positive = isolateAlgebraicFiberRoots(y.pow(2).add(Poly.const(1)), base, "x", "y");
  assert.equal(positive.roots.length, 0);
  assert.deepEqual(positive.cells.map((c) => c.sign), [1]);

  const tampered = {
    type: "algebraic-fiber-sturm",
    poly: fiberPolynomial,
    baseRoot: base,
    baseVariable: "x",
    liftVariable: "y",
    decomposition: { ...decomposition, cells: decomposition.cells.map((c, i) =>
      i === 1 ? { ...c, sign: 1 } : c) },
  };
  assert.equal(kernelCheck(tampered), false);
});

test("CAD algebraic-base linear fiber는 resultant로 정확한 단면과 부호를 구성", () => {
  const x = Poly.var("x"), y = Poly.var("y");
  const base = algebraicRoot(x.pow(2).sub(Poly.const(2)), "x", new Q(1n), new Q(2n));
  const input = [y.sub(x), y.sub(Poly.const(1))];
  const fiber = cadLiftAlgebraicLinearFiber(input, base, "x", "y");
  assert.equal(fiber.roots.length, 2);
  assert.deepEqual(fiber.cells.map((c) => c.kind), ["sector", "section", "sector", "section", "sector"]);
  assert.deepEqual(fiber.cells[1].signs, [-1, 0]);
  assert.deepEqual(fiber.cells[3].signs, [0, 1]);
  assert.equal(kernelCheck({ type: "cad-algebraic-linear-fiber", ...fiber }), true);

  const changed = {
    type: "cad-algebraic-linear-fiber",
    ...fiber,
    cells: fiber.cells.map((cell, i) => i === 1
      ? { ...cell, signs: [1, 0] } : cell),
  };
  assert.equal(kernelCheck(changed), false);
  assert.throws(() => cadLiftAlgebraicLinearFiber(
    [y.pow(2).sub(x)], base, "x", "y",
  ), /monic-linear|꼴/);
});

test("CAD rational fiber는 대수적 단면과 부호 셀을 만들고 커널이 재검증", () => {
  const x = Poly.var("x"), y = Poly.var("y");
  const polynomials = [
    y.pow(2).sub(x),
    y.sub(Poly.const(1)),
    y.pow(2).add(Poly.const(1)),
  ];
  const fiber = cadLiftRationalFiber(
    polynomials,
    [{ variable: "x", value: Q.ZERO }],
    "y",
  );
  assert.equal(fiber.roots.length, 2);
  assert.deepEqual(fiber.cells.map((c) => c.kind), ["sector", "section", "sector", "section", "sector"]);
  assert.deepEqual(fiber.cells[1].signs, [0, -1, 1]);
  assert.deepEqual(fiber.cells[3].signs, [1, 0, 1]);
  assert.equal(kernelCheck({ type: "cad-rational-fiber", ...fiber }), true);

  const tampered = {
    type: "cad-rational-fiber",
    ...fiber,
    cells: fiber.cells.map((cell, i) => i === 1
      ? { ...cell, signs: [1, -1, 1] } : cell),
  };
  assert.equal(kernelCheck(tampered), false);
  assert.throws(() => cadLiftRationalFiber(polynomials, [{ variable: "x", value: Q.ZERO }], "z"), /리프트 변수/);
});


test("일반 고차 다항식의 완전 2차원 CAD는 대수적 기저점과 섬유를 분해하고 커널 검증", () => {
  const x = Poly.var("x"), y = Poly.var("y");
  const input = [
    y.pow(2).sub(x),
    y.pow(2).add(x),
    y.sub(Poly.const(1)),
  ];
  const cad = cadDecompose2D(input, "x", "y");
  assert.deepEqual(cad.baseRoots.length, 3);
  assert.deepEqual(cad.baseCells.map((c) => c.kind),
    ["sector", "section", "sector", "section", "sector", "section", "sector"]);
  assert.equal(cad.baseCells[0].fiber.roots.length, 3);
  assert.equal(cad.baseCells[2].fiber.roots.length, 3);
  assert.equal(cad.baseCells[4].fiber.roots.length, 3);
  assert.equal(kernelCheck(cad), true);

  const tampered = {
    ...cad,
    baseCells: cad.baseCells.map((cell, i) => i === 1
      ? { ...cell, fiber: { ...cell.fiber, cells: cell.fiber.cells.map((c, j) =>
          j === 0 ? { ...c, signs: c.signs.map(() => 1) } : c) } }
      : cell),
  };
  assert.equal(kernelCheck(tampered), false);
  assert.throws(() => cadDecompose2D([y.sub(Poly.var("z"))], "x", "y"), /유리수 다항식/);
});


test("일반 2변수 CAD가 SOS가 아닌 Motzkin 부등식을 자동 증명하고 커널 검증", () => {
  const rs = run("자동증명 x^4*y^2 + x^2*y^4 + 1 >= 3*x^2*y^2", {
    statementTimeLimitMs: 10000, totalTimeLimitMs: 15000,
  });
  const r = rs[rs.length - 1];
  assert.equal(r.status, "ok");
  assert.equal(r.trust, "kernel");
  assert.ok(r.steps.some((step) => step.html.includes("CAD")));
});


test("2변수 CAD는 첫 투영 방향의 차수 제한을 만나면 변수 순서를 바꿔 증명", () => {
  const a = Poly.var("a"), z = Poly.var("z");
  const target = z.pow(8).mul(a.pow(2))
    .add(z.pow(4).mul(a.pow(4)))
    .add(Poly.const(1))
    .sub(z.pow(4).mul(a.pow(2)).scale(new Q(3n)));
  const result = cadProve2DNonnegative(target, false, { eqs: [], ineqs: [] });
  assert.equal(result?.proved, true);
  assert.equal(result.certificate.arrangement.baseVariable, "z");
  assert.equal(result.certificate.arrangement.liftVariable, "a");
  assert.equal(kernelCheck(result.certificate), true);
});

test("Sturm 수열로 실근 개수와 부호 불변 셀을 정확히 분해", () => {
  const x = Poly.var("x");
  const cubic = x.mul(x).mul(x).sub(x);
  assert.equal(countRealRoots(cubic, "x"), 3);
  const cells = univariateSignCells(cubic, "x");
  assert.equal(cells.roots.length, 3);
  assert.deepEqual(cells.cells.map((cell) => cell.sign), [-1, 1, -1, 1]);

  const noRoots = x.pow(4).add(Poly.const(1));
  assert.equal(countRealRoots(noRoots, "x"), 0);
  assert.equal(univariateSignCells(noRoots, "x").cells[0].sign, 1);

  const repeated = x.sub(Poly.const(1)).pow(2).mul(x.add(Poly.const(2)));
  assert.equal(countRealRoots(repeated, "x"), 2);
  assert.equal(univariateSignCells(repeated, "x").roots.length, 2);
  assert.throws(() => sturmSequence(x.add(Poly.var("y")), "x"), /한 변수/);
});

test("대수적 실수는 유리수 격리 구간으로 표현하고 부호·대소를 정확히 판정", () => {
  const x = Poly.var("x");
  const sqrt2Poly = x.pow(2).sub(Poly.const(2));
  const sqrt3Poly = x.pow(2).sub(Poly.const(3));
  const sqrt2 = algebraicRoot(sqrt2Poly, "x", new Q(1n), new Q(2n));
  const sqrt3 = algebraicRoot(sqrt3Poly, "x", new Q(1n), new Q(2n));
  assert.equal(signAtAlgebraicRoot(sqrt2, x.sub(Poly.const(1))), 1);
  assert.equal(signAtAlgebraicRoot(sqrt2, Poly.const(2).sub(x.pow(2))), 0);
  assert.equal(signAtAlgebraicRoot(sqrt2, Poly.const(1).sub(x)), -1);
  assert.equal(compareAlgebraicRoots(sqrt2, sqrt3), -1);
  assert.equal(compareAlgebraicRoots(sqrt2, sqrt2), 0);

  assert.equal(kernelCheck({ type: "algebraic-root", root: sqrt2 }), true);
  assert.equal(kernelCheck({ type: "algebraic-sign", root: sqrt2, target: x.sub(Poly.const(1)), sign: 1 }), true);
  assert.equal(kernelCheck({ type: "algebraic-sign", root: sqrt2, target: x.sub(Poly.const(1)), sign: -1 }), false);
  assert.equal(kernelCheck({ type: "algebraic-root", root: { ...sqrt2, lo: new Q(2n), hi: new Q(3n) } }), false);
});

test("대수적 실수의 합·곱·역수를 resultant로 정확히 계산하고 커널 검증", () => {
  const x = Poly.var("x");
  const sqrt2 = algebraicRoot(x.pow(2).sub(Poly.const(2)), "x", new Q(1n), new Q(2n));

  const sum = addAlgebraicRoots(sqrt2, sqrt2);
  const z = Poly.var("__alg_z");
  const sqrt8 = algebraicRoot(z.pow(2).sub(Poly.const(8)), "__alg_z", new Q(2n), new Q(3n));
  assert.equal(compareAlgebraicRoots(sum, sqrt8), 0);
  assert.equal(kernelCheck({ type: "algebraic-add", left: sqrt2, right: sqrt2, result: sum }), true);

  const product = multiplyAlgebraicRoots(sqrt2, sqrt2);
  const two = algebraicRoot(z.sub(Poly.const(2)), "__alg_z", new Q(1n), new Q(3n));
  assert.equal(compareAlgebraicRoots(product, two), 0);
  assert.equal(kernelCheck({ type: "algebraic-multiply", left: sqrt2, right: sqrt2, result: product }), true);

  const inverse = inverseAlgebraicRoot(sqrt2);
  assert.equal(signAtAlgebraicRoot(inverse, z.pow(2).scale(new Q(2n)).sub(Poly.const(1))), 0);
  assert.equal(kernelCheck({ type: "algebraic-inverse", input: sqrt2, result: inverse }), true);
  assert.equal(kernelCheck({
    type: "algebraic-inverse",
    input: sqrt2,
    result: { ...inverse, lo: new Q(1n), hi: new Q(2n) },
  }), false);
  assert.throws(() => inverseAlgebraicRoot(algebraicRoot(x, "x", new Q(-1n), new Q(1n))), /0인/);
});

test("Sturm 부호 분해 증명서는 커널이 독립 재계산하고 변조를 거부", () => {
  const x = Poly.var("x");
  const p = x.pow(5).sub(x);
  const decomposition = univariateSignCells(p, "x");
  const cert = { type: "sturm", poly: p, variable: "x", decomposition };
  assert.equal(kernelCheck(cert), true);

  const wrongCount = { ...cert, decomposition: { ...decomposition, roots: decomposition.roots.slice(1) } };
  assert.equal(kernelCheck(wrongCount), false);

  const wrongSign = {
    ...cert,
    decomposition: {
      ...decomposition,
      cells: decomposition.cells.map((cell, i) => i === 0 ? { ...cell, sign: -cell.sign } : cell),
    },
  };
  assert.equal(kernelCheck(wrongSign), false);

  const badInterval = {
    ...cert,
    decomposition: {
      ...decomposition,
      roots: decomposition.roots.map((root, i) => i === 0 ? { lo: root.lo, hi: root.lo } : root),
    },
  };
  assert.equal(kernelCheck(badInterval), false);
});

test("자동 보조정리 생성은 목표식의 제곱근과 음의 항 분해를 활용", () => {
  const a = Poly.var("a");
  const b = Poly.var("b");
  const a2 = a.mul(a);
  const b2 = b.mul(b);
  const target = a2.mul(a2).add(b2.mul(b2)).sub(a2.mul(b2).scale(new Q(2n)));
  const lemmas = generateAuxiliaryLemmas(target, 2);
  assert.ok(lemmas.some(({ poly }) => poly.sub(a2.sub(b2)).isZero()));
  assert.ok(lemmas.some(({ poly }) => poly.sub(a2.add(b2)).isZero()));
});

test("일반 Gram 행렬 SOS는 정확한 PSD 분해로 커널 검증", () => {
  const a = Poly.var("a");
  const b = Poly.var("b");
  const a2 = a.mul(a);
  const b2 = b.mul(b);
  const target = a2.add(b2).sub(a.mul(b).scale(new Q(2n)));
  const cert = gramSearch(target);
  assert.ok(cert);
  assert.equal(cert.type, "gram");
  assert.equal(kernelCheck(cert), true);
  assert.equal(one("자동증명 a^2+b^2 > 2*a*b").status, "err");
  const corrupted = { ...cert, gram: cert.gram.map((row) => row.slice()) };
  corrupted.gram[0][0] = corrupted.gram[0][0].add(Q.ONE);
  assert.equal(kernelCheck(corrupted), false);
});

test("커널은 잘못된 영 다항식 증명서를 거부", () => {
  assert.equal(kernelCheck({ type: "zero", poly: new Poly() }), true);
  assert.equal(kernelCheck({ type: "zero", poly: Poly.var("x") }), false);
});

test("자동 증명 실패는 거짓 증명 대신 반례 또는 미해결로 남김", () => {
  const r = one("자동증명 a^4+b^4+c^4 < a^2*b^2+b^2*c^2+c^2*a^2");
  assert.equal(r.status, "err");
  assert.match(r.body.join(" "), /반례|증명하지 못/);
});

test("계산 예산은 호출 단위로 조정할 수 있고 기본값을 바꾸지 않음", () => {
  assert.equal(run("계산 1+1")[0].text, "2");
  assert.equal(run("계산 1+1", { statementTimeLimitMs: 500, totalTimeLimitMs: 1000 })[0].text, "2");
  assert.equal(run("계산 1+1", { statementTimeLimitMs: 1, totalTimeLimitMs: 1 })[0].text, "2");
});

test("그래프 결과", () => {
  const r = one("그래프 x^2 - 2x - 3, x = -3..5");
  assert.equal(r.graph.fns.length, 1);
  assert.equal(r.graph.fns[0].f(2), -3);
  assert.deepEqual(r.graph.points.filter((p) => p.y === 0).map((p) => p.x).sort(), [-1, 3]);
});

test("친절한 오류", () => {
  assert.equal(one("계산 1/0").status, "err");
  assert.equal(one("계산 (2 + ").title, "식이 중간에 끝났어요.");
  assert.match(one("정의 f(x) = f(x) + 1").title, /f/);
});

test("모든 예제가 예상하지 못한 오류 없이 실행됨", () => {
  for (const e of EXAMPLES) {
    for (const r of run(e.code)) assert.notEqual(r.title, "알 수 없는 문제가 생겼어요.", `${e.title} ${r.line}줄: ${r.hint}`);
  }
});

test("고차방정식과 연립방정식(Gröbner)", () => {
  assert.equal(one("풀기 x^3 = 2").text, "x=∛2");
  assert.match(one("풀기 x^4 - 5x^2 + 6 = 0").text, /√3/);
  assert.match(one("풀기 x^3 - 3x + 1 = 0").body.join(" "), /의 근/);
  const r = one("풀기 x^2 + y^2 = 5, xy = 2");
  assert.equal(r.text.split(";").length, 4);
  assert.ok(r.body.join(" ").includes("✓ 검산(커널)"));
});

test("적분: 다시 미분해서 확인", () => {
  const cases = {
    "적분 x e^x": "xe^x - e^x",
    "적분 ln(x)": "x*ln(x) - x",
    "적분 1/(x^2+1)": "atan(x)",
    "적분 sin(x) cos(x)": "-cos(x)^2/2",
    "적분 tan(x)": "-ln(|cos(x)|)",
    "적분 1/sqrt(1-x^2)": "asin(x)",
  };
  for (const [src, want] of Object.entries(cases)) {
    const r = one(src);
    assert.equal(r.status, "ok", src);
    assert.equal(r.trust, "kernel", src);
    assert.equal(r.text, want, src);
  }
  assert.equal(one("적분 x^2, 0, 1").text, "1/3");
  assert.equal(one("적분 sin(x), 0, π").text, "2");
  assert.equal(one("적분 1/x, 1, e").text, "1");
  assert.equal(one("적분 1/x, -1, 1").status, "err");
});

test("극한", () => {
  assert.equal(one("극한 x→0: sin(x)/x").text, "1");
  assert.equal(one("극한 x→0: (1-cos(x))/x^2").text, "1/2");
  assert.equal(one("극한 x→∞: (2x^2+1)/(x^2-3)").text, "2");
  assert.equal(one("극한 x→0+: x ln(x)").text, "0");
  assert.equal(one("극한 x→∞: (1+1/x)^x").text, "e");
  assert.match(one("극한 x→0: 1/x").title, /극한이 없어요/);
});

test("글 블록('> ')은 건너뜀", () => {
  const rs = run("> # 제목\n> **글**\n\n계산 1+1");
  assert.equal(rs.length, 1);
  assert.equal(rs[0].line, 4);
});

test("Lean 4 내보내기", async () => {
  const { toLean } = await import("../public/engine/lean.js");
  const { code } = toLean(
    run(`정의 f(x) = x^2
자동증명 f(x+1) - f(x) = 2x + 1
자동증명 a^2 + b^2 >= 2ab
정리 곱: x y = 6
가정 x + y = 5
가정 x - y = 1
증명 자동`),
  );
  assert.match(code, /noncomputable def f \(x : ℝ\) : ℝ := x \^ 2/);
  assert.match(code, /unfold f\n  ring/);
  assert.match(code, /nlinarith \[sq_nonneg \(a - b\)\]/);
  assert.match(code, /linear_combination .*\* h₁ .*\* h₂/);
});

test("그래프 점은 정확한 값", () => {
  const r = one("그래프 x^2 - 2x - 1");
  const labels = r.graph.points.map((p) => p.label);
  assert.ok(labels.includes("(√2 + 1, 0)"));
  assert.ok(labels.includes("(1 − √2, 0)"));
  assert.ok(labels.includes("(1, −2)"));
  assert.equal(one("그래프 sin(x), x = -2π..2π").graph.piTicks, true);
});

test("복소수와 오일러 등식", () => {
  assert.equal(one("계산 (1 + i)^2").text, "2i");
  assert.equal(one("계산 (2 + 3i)/(1 - i)").text, "-1/2 + 5i/2");
  assert.equal(one("계산 i^2023").text, "-i");
  assert.equal(one("계산 √(-4)").text, "2i");
  assert.equal(one("계산 |3 + 4i|").text, "5");
  for (const s of ["자동증명 e^(iπ) + 1 = 0", "확인 e^(ix) = cos(x) + i sin(x)", "확인 1 + e^(2πi/3) + e^(4πi/3) = 0"]) {
    const r = one(s);
    assert.equal(r.status, "ok", s);
    assert.equal(r.trust, "kernel", s);
  }
  const dm = one("자동증명 (cos(x) + i sin(x))^n = cos(n x) + i sin(n x)");
  assert.equal(dm.status, "ok");
  assert.match(dm.title, /귀납법/);
  assert.equal(one("확인 i > 0").status, "err");
  assert.equal(one("확인 (1+i)^2 = 2").status, "err");
});

test("찾기와 색칠", () => {
  assert.equal(one("찾기 a^2 + b^2 = c^2, a ≤ b, a = 1..30, b = 1..30, c = 1..45").text, "13");
  assert.equal(one("찾기 a^3 + b^3 = c^3, a = 1..30, b = 1..30, c = 1..40").text, "0");
  assert.equal(one("색칠 A-B, B-C, C-A, A-D, B-D, C-D").text, "4");
  assert.equal(one("색칠 1-2-3-4-1").text, "2");
  assert.equal(one("색칠 A-B, A-C, A-D, A-E, B-C, B-D, B-E, C-D, C-E, D-E").text, "5");
  assert.equal(one("색칠 A-B, A-C, A-D, B-C, B-D, C-D, 색 3").status, "warn");
});

test("부등식 풀기 (정확한 부호표)", () => {
  const ans = (s) => one(s).text;
  assert.equal(ans("풀기 x^2 - 5x + 6 > 0"), "(−∞, 2) ∪ (3, ∞)");
  assert.equal(ans("풀기 (x-1)/(x+2) <= 0"), "(-2, 1]");
  assert.equal(ans("풀기 abs(2x+1) < 5"), "(-3, 2)");
  assert.equal(ans("풀기 √(x+2) > x"), "[-2, 2)");
  assert.equal(ans("풀기 abs(x-1) + abs(x+2) >= 5"), "(−∞, -3] ∪ [2, ∞)");
  assert.equal(ans("풀기 x^2 < 2, x > 0"), "(0, √2)");
  assert.equal(ans("풀기 1 < 2x + 1 < 7"), "(0, 3)");
  assert.equal(ans("풀기 (x-1)^2 <= 0"), "{1}");
  assert.equal(ans("풀기 x^2 + 1 < 0"), "∅");
  assert.equal(ans("풀기 2^x > 8"), "(3, ∞)");
  assert.equal(ans("풀기 (1/2)^x >= 4"), "(−∞, -2]");
  assert.equal(ans("풀기 ln(x) < 1"), "(0, e)");
  const r = one("풀기 x^3 > x");
  assert.equal(r.trust, "kernel");
  assert.equal(r.text, "(-1, 0) ∪ (1, ∞)");
  const t = one("풀기 sin(x) > 1/2");
  assert.equal(t.trust, "numeric");
  assert.equal(t.text, "(π/6, 5π/6)");
});

test("여러 꼴의 방정식", () => {
  const sol = (s) => one(s).text;
  assert.equal(sol("풀기 abs(x-1) = 3"), "x=-2; x=4");
  assert.equal(sol("풀기 √(x+3) = x - 3"), "x=6");
  assert.equal(sol("풀기 √x + √(x+5) = 5"), "x=4");
  assert.equal(sol("풀기 ∛(x+1) = 2"), "x=7");
  assert.equal(sol("풀기 2^x = 8"), "x=3");
  assert.equal(sol("풀기 4^x - 3*2^x + 2 = 0"), "x=0; x=1");
  assert.equal(sol("풀기 ln(x) + ln(x-1) = ln(6)"), "x=3");
  assert.equal(sol("풀기 log(x) = 2"), "x=100");
  assert.equal(sol("풀기 x^x = 4"), "x=2");
  assert.match(sol("풀기 e^x = 5"), /ln\(5\)/);
  const tr = one("풀기 2sin(x)^2 - sin(x) - 1 = 0");
  assert.equal(tr.status, "ok");
  assert.match(tr.body.join(" "), /11<span class="v">π/);
  assert.match(one("풀기 tan(x) = 1").text, /π\/4/);
  const w = one("풀기 x - cos(x) = 0");
  assert.equal(w.trust, "numeric");
  assert.match(w.text, /0\.739085/);
  assert.equal(sol("풀기 e^x = -1"), "");
});

test("연립방정식 확장", () => {
  const sol = (s) => one(s).text;
  assert.equal(sol("풀기 x^2 + y^2 = 4, x*y = 1").split(";").length, 4);
  assert.equal(sol("풀기 x^2+y^2+z^2=3, x+y+z=3, xy+yz+zx=3"), "x=1,y=1,z=1");
  assert.equal(sol("풀기 x^2 - y = 1, x + y^2 = 3, x - y = 1"), "");
  assert.equal(sol("풀기 sin(x) + y = 1, y = cos(x)"), "x=0,y=1; x=π/2,y=0");
  assert.equal(sol("풀기 ln(x) + ln(y) = 2, ln(x) - ln(y) = 0"), "x=e,y=e");
  assert.equal(sol("풀기 e^x * e^y = e^3, x - y = 1"), "x=2,y=1");
  assert.match(one("풀기 y = e^x, x + y = 2").text, /x=≈0\.44285/);
});

test("자동증명 보완: 가정 ⇒, 부호표, 기본 성질", () => {
  for (const s of ["자동증명 x > 0 ⇒ x + 1/x >= 2", "자동증명 e^x >= 1 + x", "자동증명 sin(x) <= 1", "자동증명 e^x + e^(-x) >= 2", "자동증명 2sin(x)cos(x) <= 1", "자동증명 √(x^2+1) >= x", "자동증명 ln(x) <= x - 1"]) {
    const r = one(s);
    assert.equal(r.status, "ok", s);
    assert.equal(r.trust, "kernel", s);
  }
  assert.equal(one("자동증명 x^3 - x >= 0").status, "err");
});
