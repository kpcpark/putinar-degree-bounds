"""Standalone pure-stdlib exact rational & Q(sqrt(2)) verification engine for PutinarDegree.

Primary Source: Lorenzo Baldi and Michal Kocvara,
"Conjectures in Real Algebra and Polynomial Optimization through High Precision
Semidefinite Programming", arXiv:2612.07255v1 (4 Dec 2026).

Zero external runtime dependencies (Python 3.10+ standard library only): exact
fractions.Fraction, Q(sqrt(2)), Sturm root counting, and exact LDL^T arithmetic
(max_abs_error == "0"), plus 12-module + barrel static Lean 4.36.0 integrity checks.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import re
import time
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
EXPECTED_MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
EXPECTED_MATHLIB_TAG = "v4.36.0"
EXPECTED_BARREL_LINES = 25
EXPECTED_BARREL_BYTES = 894
EXPECTED_BARREL_SHA256 = "7b0d101b41380eddd3d53397a6df76719cb4a2dc2db8e460e74692fc09049439"
EXPECTED_STATEMENT_SHA256 = "a19c355b4e97b5f7d4fc4dc71f058ef2f42cfddb84c80a2736d6cedfacfb1e94"
EXPECTED_MASTER_SHA256 = "5e4da1dcc29529adf00c5a0c625b68a0a56325dc65f0e90f2ee8436d5c92903d"
FORBIDDEN_LEAN_KEYWORDS = (
    "sorry", "axiom", "native_decide", "admit", "unsafe", "partial", "implemented_by", "maxHeartbeats",
)
MASTER_THEOREMS: tuple[str, ...] = (
    "PutinarDegree.mainTheorem1",
    "PutinarDegree.mainTheorem2",
    "PutinarDegree.mainTheorem3",
    "PutinarDegree.mainTheorem4",
    "PutinarDegree.nonVacuity",
    "PutinarDegree.putinarDegree_headline",
)
_Z, _ONE = Fraction(0), Fraction(1)


@dataclass(frozen=True)
class ModuleSpec:
    name: str
    lines: int
    bytes_len: int
    sha256: str
    src_thms: int
    kernel_thms: int
    non_internal_decls: int
    internal_thms: int
    total_decls: int

    @property
    def module(self) -> str:
        return f"PutinarDegree.{self.name}"

    @property
    def rel_path(self) -> str:
        return f"PutinarDegree/{self.name}.lean"

    @property
    def sha16(self) -> str:
        return self.sha256[:16]


MODULE_MANIFEST: tuple[ModuleSpec, ...] = (
    ModuleSpec("Statement", 515, 28733, "a19c355b4e97b5f7d4fc4dc71f058ef2f42cfddb84c80a2736d6cedfacfb1e94", 0, 0, 66, 20, 86),
    ModuleSpec("Base", 1013, 45572, "4c1e768ac39908bad224b68d331deb49e61debf2d7eea128c5c99c1c5b89d6d5", 76, 89, 93, 38, 139),
    ModuleSpec("Lukacs", 947, 48675, "5f646d0f609c8486122dd2e95f4413937f21b12dec32c956c2fa93a22be15d95", 23, 23, 27, 71, 98),
    ModuleSpec("Chebyshev", 658, 32832, "4122726c2ea934cb5fd28e0c4163f75ea0d292ade0bad9c35bfb3eec1e3a5bc9", 23, 23, 23, 2, 25),
    ModuleSpec("P1P2", 1506, 83224, "4d414c560e1a9793b4f8e0fa44af55a6bf80eae895082dcbe7e5afe2cd70f2a8", 30, 30, 35, 80, 115),
    ModuleSpec("P14", 983, 54542, "c7b994b284b255a6ff586c85465dd539e9bf72355c9ae9ad7d9fa019eadbfd32", 13, 13, 13, 51, 64),
    ModuleSpec("MotzkinRobinsonUpper", 816, 47806, "c43652664d9049f56f15d26c9059c600f140348fa654db2e57e864c5203d617a", 13, 13, 14, 76, 90),
    ModuleSpec("MotzkinRobinson", 1472, 90716, "2b6e29f074f374ff4e993292d065102be2c1cc6051332d45d81195901f284e02", 36, 36, 42, 79, 123),
    ModuleSpec("P13", 822, 43336, "dd2fada5dbb0ecabbd8d85742b6f34e704eb167b89cbcf60a07b7e10b86aaca2", 11, 11, 11, 52, 63),
    ModuleSpec("P12AndTransverse", 1259, 68634, "5dbb2a88c9ff0c84d0c6615459100aef509c37c380c106cbd306cbcbf292583f", 30, 30, 35, 105, 143),
    ModuleSpec("TransverseDual", 1062, 66229, "2efa83c5a45ba31b4e74cd6df5a43958616a97a482e5938200609a133f0c77e4", 26, 26, 32, 147, 180),
    ModuleSpec("Master", 89, 4459, "5e4da1dcc29529adf00c5a0c625b68a0a56325dc65f0e90f2ee8436d5c92903d", 6, 6, 6, 0, 6),
)

PRIMARY_SOURCE_SCOPE: dict[str, Any] = {
    "arxiv_id": "2612.07255v1",
    "title": "Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming",
    "authors": ("Lorenzo Baldi", "Michal Kočvara"),
    "date": "2026-12-04",
    "exploratory_solver_disclosure": (
        "Preliminary hypothesis discovery used heuristic Clarabel SDP, mpmath, numpy, scipy, and sympy "
        "exploratory diagnostics; no numerical solver is shipped as proof evidence. Every theorem is proved "
        "in Lean 4.36.0 + Mathlib4 and independently cross-checked here in 100% pure Python stdlib exact arithmetic."
    ),
    "open_boundaries": (
        "Conjecture 1 (conj:qualitative): general uniform degree bound Phi_g(d, M, N, rho^-1, gamma^-1, kappa) for arbitrary dimension n.",
        "Matching lower bounds Omega(eps^-1) for Motzkin/Robinson (P10/P11), Omega(eps^-1/2) for P13, and tightening P12 from Omega(eps^-1/2) to Theta(eps^-1) (a = 1/3).",
        "All-omega closed forms for P5 Eq. (9) (omega >= 3) and P6 Eq. (10) (including the even-omega transition omega = 6 -> 8), plus general Conjecture 2 lower bound Omega(eps^-1/4).",
        "Problem 9 (Eq. (11)): geometric convergence and exact asymptotic factor r_inf = (3 + 2*sqrt(2))/1600.",
    ),
}


@dataclass(frozen=True)
class QSqrt2:
    """Exact element a + b*sqrt(2) of Q(sqrt(2)) with exact order and division."""

    a: Fraction
    b: Fraction = _Z

    @classmethod
    def of(cls, a: int | Fraction, b: int | Fraction = 0) -> QSqrt2:
        return cls(Fraction(a), Fraction(b))

    def __bool__(self) -> bool:
        return self.a != 0 or self.b != 0

    def __neg__(self) -> QSqrt2:
        return QSqrt2(-self.a, -self.b)

    def __add__(self, o: QSqrt2) -> QSqrt2:
        return QSqrt2(self.a + o.a, self.b + o.b)

    def __sub__(self, o: QSqrt2) -> QSqrt2:
        return QSqrt2(self.a - o.a, self.b - o.b)

    def __mul__(self, o: QSqrt2) -> QSqrt2:
        return QSqrt2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)

    def __truediv__(self, o: QSqrt2) -> QSqrt2:
        norm = o.a * o.a - 2 * o.b * o.b
        if norm == 0:
            raise ZeroDivisionError("division by zero in Q(sqrt(2))")
        return QSqrt2((self.a * o.a - 2 * self.b * o.b) / norm, (self.b * o.a - self.a * o.b) / norm)

    def sign(self) -> int:
        if not self:
            return 0
        if self.a >= 0 and self.b >= 0:
            return 1
        if self.a <= 0 and self.b <= 0:
            return -1
        if self.a > 0:
            return 1 if self.a * self.a > 2 * self.b * self.b else -1
        return 1 if 2 * self.b * self.b > self.a * self.a else -1

    def __lt__(self, o: QSqrt2) -> bool:
        return (self - o).sign() < 0

    def __gt__(self, o: QSqrt2) -> bool:
        return (self - o).sign() > 0

    def __str__(self) -> str:
        return f"({self.a}) + ({self.b})*sqrt(2)"


_Q0, _Q1, _SQ2 = QSqrt2.of(0), QSqrt2.of(1), QSqrt2.of(0, 1)
Poly1 = dict[int, Fraction]
Poly2 = dict[tuple[int, int], Any]


def p_deg(p: Poly1) -> int:
    return max(p) if p else -1


def p_scale(p: dict[Any, Any], f: Any) -> dict[Any, Any]:
    return {} if not f else {k: v * f for k, v in p.items()}


def p1_eval(p: Poly1, x: Fraction) -> Fraction:
    return sum((c * (x**d) for d, c in p.items()), _Z)


def p1_deriv(p: Poly1) -> Poly1:
    return {d - 1: d * c for d, c in p.items() if d > 0}


def p_add(a: dict[Any, Any], b: dict[Any, Any], sign: int = 1, zero: Any = _Z) -> dict[Any, Any]:
    out = dict(a)
    for k, v in b.items():
        nv = out.get(k, zero) + (v if sign == 1 else -v)
        if nv:
            out[k] = nv
        else:
            out.pop(k, None)
    return out


def p1_mul(a: Poly1, b: Poly1) -> Poly1:
    out: Poly1 = {}
    for da, ca in a.items():
        for db, cb in b.items():
            out[da + db] = out.get(da + db, _Z) + ca * cb
    return {d: c for d, c in out.items() if c}


def p1_pow(base: Poly1, exp: int) -> Poly1:
    res, cur, e = {0: _ONE}, dict(base), exp
    while e > 0:
        if e & 1:
            res = p1_mul(res, cur)
        e >>= 1
        if e:
            cur = p1_mul(cur, cur)
    return res


def p1_divmod(num: Poly1, den: Poly1) -> tuple[Poly1, Poly1]:
    rem, quot, dd = {d: c for d, c in num.items() if c}, {}, p_deg(den)
    if dd < 0:
        raise ZeroDivisionError("zero polynomial divisor")
    lc = den[dd]
    while rem and p_deg(rem) >= dd:
        dr = p_deg(rem)
        sh, fac = dr - dd, rem[dr] / lc
        quot[sh] = quot.get(sh, _Z) + fac
        for k, c in den.items():
            nv = rem.get(k + sh, _Z) - fac * c
            if nv:
                rem[k + sh] = nv
            else:
                rem.pop(k + sh, None)
    return {d: c for d, c in quot.items() if c}, {d: c for d, c in rem.items() if c}


def sturm_root_count(p: Poly1, lo: Fraction | None = None, hi: Fraction | None = None) -> int:
    """Exact count of distinct real roots of p in (lo, hi) via Sturm's theorem."""
    x, y = {d: c for d, c in p.items() if c}, p1_deriv(p)
    while y:
        _, r = p1_divmod(x, y)
        x, y = y, r
    f0, rem = p1_divmod(p, p_scale(x, _ONE / x[p_deg(x)])) if x else ({d: c for d, c in p.items() if c}, {})
    assert not rem
    if p_deg(f0) <= 0:
        return 0
    if lo is not None:
        assert p1_eval(f0, lo) != 0
    if hi is not None:
        assert p1_eval(f0, hi) != 0
    chain = [p_scale(f0, _ONE / abs(f0[p_deg(f0)]))]
    f1 = p1_deriv(chain[0])
    if f1:
        chain.append(p_scale(f1, _ONE / abs(f1[p_deg(f1)])))
    while len(chain) >= 2 and p_deg(chain[-1]) > 0:
        _, r = p1_divmod(chain[-2], chain[-1])
        if not r:
            break
        chain.append(p_scale(r, -_ONE / abs(r[p_deg(r)])))

    def variations(pt: Fraction | None, is_hi: bool) -> int:
        signs: list[int] = []
        for poly in chain:
            if pt is None:
                d = p_deg(poly)
                s = (1 if poly[d] > 0 else -1) * (-1 if (not is_hi and (d & 1)) else 1)
            else:
                v = p1_eval(poly, pt)
                s = 0 if not v else (1 if v > 0 else -1)
            if s:
                signs.append(s)
        return sum(1 for a, b in zip(signs, signs[1:]) if a * b < 0)

    return variations(lo, False) - variations(hi, True)


def _cheb(n: int, c1: Fraction) -> Poly1:
    a, b = {0: _ONE}, {1: c1}
    if n == 0:
        return a
    for _ in range(1, n):
        a, b = b, p_add(p1_mul({1: Fraction(2)}, b), a, -1)
    return b


def p2_mul(a: Poly2, b: Poly2, zero: Any = _Z) -> Poly2:
    out: Poly2 = {}
    for (ax, ay), ca in a.items():
        for (bx, by), cb in b.items():
            key = (ax + bx, ay + by)
            out[key] = out.get(key, zero) + ca * cb
    return {k: v for k, v in out.items() if v}


def p2_pow(base: Poly2, exp: int, zero: Any = _Z, one: Any = _ONE) -> Poly2:
    res, cur, e = {(0, 0): one}, dict(base), exp
    while e > 0:
        if e & 1:
            res = p2_mul(res, cur, zero)
        e >>= 1
        if e:
            cur = p2_mul(cur, cur, zero)
    return res


def p2_compose_uni(p: Poly1, arg: Poly2) -> Poly2:
    out: Poly2 = {}
    for d, c in p.items():
        out = p_add(out, p_scale(p2_pow(arg, d), c))
    return out


def p2_subst(p: Poly2, px: Poly2, py: Poly2, zero: Any = _Z, one: Any = _ONE) -> Poly2:
    out: Poly2 = {}
    for (dx, dy), coeff in p.items():
        out = p_add(
            out,
            p_scale(p2_mul(p2_pow(px, dx, zero, one), p2_pow(py, dy, zero, one), zero), coeff),
            1,
            zero,
        )
    return out


def exact_ldlt(mat: list[list[Any]], zero: Any = _Z) -> tuple[bool, bool, int]:
    """Exact diagonal-pivoting LDL^T over Fraction or QSqrt2; returns (is_psd, is_pd, rank)."""
    n, a, used, rank = len(mat), [list(row) for row in mat], [False] * len(mat), 0
    for _ in range(n):
        piv = -1
        for i in range(n):
            if not used[i]:
                if a[i][i] < zero:
                    return False, False, rank
                if piv == -1 and a[i][i] > zero:
                    piv = i
        if piv == -1:
            return (
                all(not a[i][j] for i in range(n) if not used[i] for j in range(n) if not used[j]),
                False,
                rank,
            )
        used[piv], rank, pv = True, rank + 1, a[piv][piv]
        for i in range(n):
            if not used[i] and a[i][piv]:
                fac = a[i][piv] / pv
                for j in range(n):
                    if not used[j]:
                        a[i][j] = a[i][j] - fac * a[piv][j]
    return True, rank == n, rank


def p1_exact_val(w: int) -> Fraction:
    assert w >= 2
    return -Fraction(1, (2 * w - 3) * (2 * w - 1))


def p5_eq9_val(w: int) -> QSqrt2:
    assert w >= 2
    b = QSqrt2.of(-1, 1)
    b2, m2 = b * b, QSqrt2.of((w - 1) ** 2)
    return -((b2 * b2) / (m2 * (m2 - b2)))


def p6_eq10_odd_val(w: int) -> QSqrt2:
    assert w >= 3 and w % 2 == 1
    a = QSqrt2.of(-2, 2)
    a2, m2 = a * a, QSqrt2.of((w - 1) ** 2)
    return -((a2 * a2) / (QSqrt2.of(4) * m2 * (m2 - a2)))


def p6_eq10_even_val(w: int) -> QSqrt2:
    assert w >= 4 and w % 2 == 0
    a = QSqrt2.of(-2, 2)
    a2, sh = a * a, QSqrt2.of(w) - a
    s2 = sh * sh
    return -((a2 * a2) / (QSqrt2.of(4) * s2 * (s2 - a2)))


def verify_main_thm1() -> dict[str, Any]:
    rows: list[dict[str, Any]] = []
    x2, y2 = {(1, 0): _ONE}, {(0, 1): _ONE}
    g_cusp = {(3, 0): _ONE, (0, 2): -_ONE}
    g_p2 = {(0, 0): _ONE, (1, 0): -_ONE}
    g_p1 = {(0, 0): _ONE, (2, 0): -_ONE, (0, 2): -_ONE}
    for w in range(2, 7):
        re_z = p_add(
            p_scale(_cheb(2 * w - 1, _ONE), Fraction(2 * w - 3, 2)),
            p_scale(_cheb(2 * w - 3, _ONE), Fraction(2 * w - 1, 2)),
        )
        im_z = p_add(
            p_scale(_cheb(2 * w - 2, Fraction(2)), Fraction(2 * w - 3, 2)),
            p_scale(_cheb(2 * w - 4, Fraction(2)), Fraction(2 * w - 1, 2)),
        )
        q_c, rem_c = p1_divmod(re_z, {3: _ONE})
        assert not rem_c and all(d % 2 == 0 for d in q_c) and all(d % 2 == 0 for d in im_z)
        qx = {d // 2: c for d, c in q_c.items()}
        px = {d // 2: c for d, c in im_z.items()}
        assert p_deg(qx) == w - 2 and p_deg(px) == w - 1
        lhs_1d = p_add(p1_mul({3: _ONE}, p1_pow(qx, 2)), p1_mul({0: _ONE, 1: -_ONE}, p1_pow(px, 2)))
        assert not p_add(lhs_1d, {1: Fraction((2 * w - 3) * (2 * w - 1)), 0: _ONE}, -1)
        val = p1_exact_val(w)
        q2, p2, target = p2_compose_uni(qx, x2), p2_compose_uni(px, x2), p_add(x2, {(0, 0): -val})
        base = p_add(p2_pow(p2_mul(y2, q2), 2), p2_mul(p2_pow(q2, 2), g_cusp))
        assert not p_add(target, p_scale(p_add(base, p2_mul(p2_pow(p2, 2), g_p2)), -val), -1)
        omx_p = p2_mul({(0, 0): _ONE, (1, 0): -_ONE}, p2)
        p1_part = p_scale(
            p_add(p_add(p2_pow(omx_p, 2), p2_pow(p2_mul(y2, p2), 2)), p2_mul(p2_pow(p2, 2), g_p1)),
            Fraction(1, 2),
        )
        assert not p_add(target, p_scale(p_add(base, p1_part), -val), -1)
        r_neg, r_pos = sturm_root_count(px, -_ONE, _Z), sturm_root_count(px, _Z, _ONE)
        assert r_neg == 1 and r_pos == w - 2 and p1_eval(px, _ONE) != 0
        rows.append(
            {"omega": w, "exact_val": str(val), "deg_Q": p_deg(qx), "deg_P": p_deg(px), "roots_neg": r_neg, "roots_pos": r_pos}
        )

    assert p1_exact_val(2) == Fraction(-1, 3) and p1_exact_val(3) == Fraction(-1, 15)
    pts = ((Fraction(8, 9), Fraction(-1, 2)), (Fraction(1, 9), _ONE))
    mom = lambda a, b: _Z if b > 0 else sum((wt * (rx**a) for wt, rx in pts), _Z)
    assert mom(0, 0) == _ONE and mom(1, 0) == Fraction(-1, 3) and mom(3, 0) == _Z
    b2 = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
    b1 = [(0, 0), (1, 0), (0, 1)]
    for blk in (
        [[mom(a1 + a2, d1 + d2) for a2, d2 in b2] for a1, d1 in b2],
        [[mom(a1 + a2, d1 + d2) - mom(a1 + a2 + 1, d1 + d2) for a2, d2 in b1] for a1, d1 in b1],
        [[mom(a1 + a2, d1 + d2) - mom(a1 + a2 + 2, d1 + d2) - mom(a1 + a2, d1 + d2 + 2) for a2, d2 in b1] for a1, d1 in b1],
        [[mom(3, 0) - mom(0, 2)]],
    ):
        assert exact_ldlt(blk)[0]
    return {"passed": True, "omegas_verified": rows, "p1ExactVal_2": "-1/3", "p1ExactVal_3": "-1/15", "w2_exact_dual_psd": True}


def verify_main_thm2() -> dict[str, Any]:
    e4 = {4: _ONE}
    rad = p_add({0: Fraction(4)}, p_scale(p1_pow(e4, 2), Fraction(81)))
    lo_diff = p_add(rad, p1_pow(p_add({0: Fraction(2)}, p_scale(e4, Fraction(-9))), 2), -1)
    hi_diff = p_add(p1_pow(p_add({0: Fraction(6)}, p_scale(e4, Fraction(-9))), 2), rad, -1)
    assert lo_diff == {4: Fraction(36)} and hi_diff == {0: Fraction(32), 4: Fraction(-108)}

    eps_samples: list[dict[str, Any]] = []
    for eps in (Fraction(1, 2), Fraction(1, 4), Fraction(1, 8), Fraction(1, 16)):
        assert p1_eval(lo_diff, eps) > 0 and p1_eval(hi_diff, eps) > 0
        m = 1
        while Fraction(m * m) * eps < 4:
            m += 1
        assert Fraction((m - 1) ** 2) * eps < 4 <= Fraction(m * m) * eps
        assert Fraction((4 * m - 4) ** 2) * eps < 64
        eps_samples.append({"eps": str(eps), "m": m, "upper_deg": 4 * m, "hi_margin": str(p1_eval(hi_diff, eps))})

    s1_poly = p_scale(p1_pow(p_scale({0: Fraction(3), 1: Fraction(8), 2: Fraction(4)}, Fraction(1, 3)), 4), Fraction(4, 3))
    r_poly = p_add({1: -_ONE}, p1_mul(s1_poly, {1: Fraction(-3, 4), 3: -_ONE}), -1)
    q14, rem_x2 = p1_divmod(r_poly, {2: _ONE})
    assert not rem_x2 and p_deg(r_poly) == 11 and p_deg(q14) == 9
    assert p1_eval(q14, -_ONE) == Fraction(236, 243) and p1_eval(q14, _Z) == Fraction(32, 3) and p1_eval(q14, _ONE) > 0
    assert sturm_root_count(q14, -_ONE, _ONE) == 0

    g1_2d = {(3, 0): -_ONE, (0, 1): -_ONE, (1, 0): Fraction(-3, 4)}
    g2_2d = {(0, 1): _ONE}
    g3_2d = {(0, 0): _ONE, (2, 0): -_ONE, (0, 2): -_ONE}
    s1_2d, r_2d = p2_compose_uni(s1_poly, {(1, 0): _ONE}), p2_compose_uni(r_poly, {(1, 0): _ONE})
    assert not p_add({(1, 0): -_ONE}, p_add(r_2d, p_add(p2_mul(s1_2d, g1_2d), p2_mul(s1_2d, g2_2d))), -1)
    for sgn in (1, -1):
        lin = {(0, 0): _ONE, (1, 0): Fraction(sgn)}
        assert not p_add(lin, p_scale(p_add(p_add(p2_pow(lin, 2), {(0, 2): _ONE}), g3_2d), Fraction(1, 2)), -1)

    s0_at_neg1 = _ONE - Fraction(4, 3) * (_ONE + Fraction(3, 4))
    assert s0_at_neg1 == Fraction(-4, 3) < 0
    assert p1_eval(_cheb(0, _ONE), Fraction(3)) == _ONE < Fraction(5, 3)
    assert p1_eval(_cheb(1, _ONE), Fraction(3, 2)) == Fraction(3, 2) < Fraction(5, 3)
    assert 33 * 33 < 1105 < 34 * 34 and Fraction(32, 9) < Fraction(74, 18) and Fraction(75, 18) < Fraction(64, 9)
    return {
        "passed": True,
        "eps_samples": eps_samples,
        "eps_half_in_trunc_qm_12": True,
        "eps_half_not_in_trunc_qm_4_s0_neg1": str(s0_at_neg1),
        "eps_half_bhc_sq_interval": ["32/9", "64/9"],
    }


def verify_main_thm3a() -> dict[str, Any]:
    lhs_k1 = p_add(
        p1_mul({2: _ONE}, p1_pow({0: Fraction(3), 1: Fraction(-4)}, 4)),
        p1_mul(p1_pow({1: Fraction(4)}, 2), {0: Fraction(3), 1: Fraction(-8)}),
        -1,
    )
    sos_b = p1_mul({1: _ONE}, {0: -_ONE, 1: Fraction(4)})
    sos_a = p1_mul(sos_b, {0: Fraction(-5), 1: Fraction(4)})
    assert not p_add(lhs_k1, p_add(p1_pow(sos_a, 2), p_scale(p1_pow(sos_b, 2), Fraction(8))), -1)
    lhs_rob = p_add({0: Fraction(5), 1: Fraction(-4)}, p1_mul({0: Fraction(3), 1: Fraction(-2)}, p1_pow({0: Fraction(2), 1: -_ONE}, 2)), -1)
    assert not p_add(lhs_rob, p1_mul(p1_pow({0: -_ONE, 1: _ONE}, 2), {0: Fraction(-7), 1: Fraction(2)}), -1)

    g_sq_x, g_sq_y = {(0, 0): _ONE, (2, 0): -_ONE}, {(0, 0): _ONE, (0, 2): -_ONE}
    assert p_add(g_sq_x, g_sq_y) == {(0, 0): Fraction(2), (2, 0): -_ONE, (0, 2): -_ONE}
    box_x = p_scale(
        p_add(
            p2_mul({(0, 0): _ONE, (1, 0): -_ONE}, p2_pow({(0, 0): _ONE, (1, 0): _ONE}, 2)),
            p2_mul({(0, 0): _ONE, (1, 0): _ONE}, p2_pow({(0, 0): _ONE, (1, 0): -_ONE}, 2)),
        ),
        Fraction(1, 2),
    )
    assert not p_add(g_sq_x, box_x, -1)

    eh = Fraction(1, 2)
    km_half = (2 + 3 * eh**2 + eh**6) / (4 * eh**4)
    kr_half = (4 + 5 * eh**2 + 2 * eh**4 + eh**6) / (2 * eh**4)
    assert km_half == Fraction(177, 16) and kr_half == Fraction(345, 8)
    eval_rob = lambda x, y: x**6 + y**6 + 1 - (x**4 * y**2 + x**2 * y**4 + x**4 + y**4 + x**2 + y**2) + 3 * x**2 * y**2
    assert eval_rob(0, 0) == 1
    assert all(eval_rob(x, y) == 0 for x, y in ((1, 1), (1, -1), (-1, 1), (-1, -1), (1, 0), (-1, 0), (0, 1), (0, -1)))
    return {
        "passed": True,
        "k1_sos_residual": "0",
        "robinson_reduction_residual": "0",
        "kappa_M_half": str(km_half),
        "kappa_R_half": str(kr_half),
    }


def verify_main_thm3b() -> dict[str, Any]:
    u_2d, v_2d = {(1, 0): _ONE, (0, 1): _ONE}, {(1, 0): _ONE, (0, 1): -_ONE}
    x_2d, y_2d = {(1, 0): _ONE}, {(0, 1): _ONE}
    verified_cases: list[dict[str, Any]] = []
    for eps, m in ((Fraction(1, 2), 3), (Fraction(1, 4), 3)):
        a, u_m1, um1_u = 16 * eps, _cheb(m - 1, Fraction(2)), {}
        for d, c in u_m1.items():
            um1_u = p_add(um1_u, p_scale(p1_pow({0: _ONE, 1: Fraction(-1, 2)}, d), c))
        w_u = p_scale(p1_pow(um1_u, 4), _ONE / (a * (p1_eval(u_m1, _ONE + a / 2) ** 4)))
        s_m, rem_s = p1_divmod(p_add({0: _ONE}, p1_mul({1: _ONE}, w_u)), {0: a, 1: _ONE})
        assert not rem_s and p_deg(s_m) == 4 * m - 4 and p1_eval(s_m, _Z) > 0 and sturm_root_count(s_m) == 0
        h_num = p_add({0: eps, 1: 4 * eps, 2: Fraction(1, 4)}, p1_mul(p1_pow({0: 4 * eps, 1: Fraction(1, 2)}, 2), w_u), -1)
        h_quo, rem_h = p1_divmod(h_num, {0: a, 1: _ONE})
        assert not rem_h and p1_eval(h_quo, _Z) > 0 and p1_eval(h_quo, Fraction(2)) > 0 and sturm_root_count(h_quo, _Z, Fraction(2)) == 0
        h_u = p1_mul({2: _ONE}, h_quo)
        assert p_deg(h_u) == 4 * m - 1

        f_eps = {(1, 1): _ONE, (3, 0): _ONE, (0, 3): _ONE, (1, 0): eps, (0, 1): eps}
        brk = p_add(
            p2_mul(x_2d, p2_pow(p_add(y_2d, {(0, 0): 4 * eps}), 2)),
            p2_mul(y_2d, p2_pow(p_add(x_2d, {(0, 0): 4 * eps}), 2)),
        )
        t1 = p2_mul(p2_compose_uni(s_m, u_2d), brk)
        t2 = p_scale(
            p2_mul(p2_mul(p2_pow(v_2d, 2), u_2d), p_add({(0, 0): Fraction(3)}, p2_compose_uni(w_u, u_2d))),
            Fraction(1, 4),
        )
        assert not p_add(f_eps, p_add(p_add(t1, t2), p2_compose_uni(h_u, u_2d)), -1)
        verified_cases.append({"eps": str(eps), "m": m, "deg_Sm": p_deg(s_m), "deg_H": p_deg(h_u), "residual": "0"})

    for eps_u in (Fraction(1), Fraction(1, 2), Fraction(1, 4), Fraction(1, 16), Fraction(1, 256)):
        m_u = 3
        while Fraction(16 * m_u * m_u) * eps_u < 9:
            m_u += 1
        u0, u1, z = _ONE, 2 * (_ONE + 8 * eps_u), _ONE + 8 * eps_u
        for _ in range(2, m_u):
            u0, u1 = u1, 2 * z * u1 - u0
        assert u1 >= Fraction(7, 3) * m_u

    lhs_qd: Poly2 = {(0, 0): _SQ2, (1, 0): -_Q1, (0, 1): -_Q1}
    vm_q, g_dq = {(1, 0): _Q1, (0, 1): -_Q1}, {(0, 0): _Q1, (2, 0): -_Q1, (0, 2): -_Q1}
    rhs_qd = p_scale(
        p_add(p_add(p2_mul(vm_q, vm_q, _Q0), p2_mul(lhs_qd, lhs_qd, _Q0), 1, _Q0), p_scale(g_dq, QSqrt2.of(2)), 1, _Q0),
        QSqrt2.of(0, Fraction(1, 4)),
    )
    assert not p_add(lhs_qd, rhs_qd, -1, _Q0)
    kappa_bhc_half = (3 + 2 * Fraction(1, 2)) / Fraction(1, 2)
    assert kappa_bhc_half == Fraction(8)
    return {"passed": True, "cases": verified_cases, "kappa_BHC_half": str(kappa_bhc_half), "quarter_disk_lift_residual": "0"}


def verify_main_thm4a() -> dict[str, Any]:
    cosh2_ub = sum((Fraction(4**k, math.factorial(2 * k)) for k in range(7)), _Z) + Fraction(2 * (4**7), math.factorial(14))
    assert cosh2_ub < Fraction(43, 11)
    rows: list[dict[str, Any]] = []
    for eps in (Fraction(1, 6), Fraction(1, 8), Fraction(1, 16), Fraction(1, 32)):
        kappa, x_end, delta = _ONE / (eps**3), -3 * eps, (8 * eps) / (_ONE - 3 * eps)
        assert eps**3 < eps + 1 and eps**3 < 1 - eps**3
        assert (-3 * eps**2 * x_end + 2 * eps**3) / (-(x_end**3)) == Fraction(11, 27)
        assert (_ONE - Fraction(11, 54)) / Fraction(11, 54) == Fraction(43, 11) and delta <= 16 * eps
        d_min = 0
        while p1_eval(_cheb(d_min, _ONE), _ONE + delta) < Fraction(43, 11):
            d_min += 1
        assert 8 * eps * (d_min**2) >= 1
        rows.append({"eps": str(eps), "kappa_BHC": str(kappa), "delta": str(delta), "min_D": d_min, "min_deg_lb": d_min + 3})
    return {"passed": True, "cosh2_rational_ub_lt_43_11": True, "samples": rows}


def verify_main_thm4b() -> dict[str, Any]:
    v5_2 = p5_eq9_val(2)
    assert v5_2 == QSqrt2.of(Fraction(7, 2), Fraction(-5, 2))
    p1: Poly2 = {(0, 0): QSqrt2.of(3), (1, 0): _Q1, (0, 1): QSqrt2.of(-1, -1)}
    p2: Poly2 = {(0, 0): _Q1, (1, 0): -_Q1, (0, 1): QSqrt2.of(1, -1)}
    p1s, p2s = {(y, x): c for (x, y), c in p1.items()}, {(y, x): c for (x, y), c in p2.items()}
    g1mx, g1px = {(0, 0): _Q1, (1, 0): -_Q1}, {(0, 0): _Q1, (1, 0): _Q1}
    g1my, g1py = {(0, 0): _Q1, (0, 1): -_Q1}, {(0, 0): _Q1, (0, 1): _Q1}
    sos5 = p_scale(
        p_add(
            p_add(p2_mul(g1mx, p2_mul(p1, p1, _Q0), _Q0), p2_mul(g1px, p2_mul(p2, p2, _Q0), _Q0), 1, _Q0),
            p_add(p2_mul(g1my, p2_mul(p1s, p1s, _Q0), _Q0), p2_mul(g1py, p2_mul(p2s, p2s, _Q0), _Q0), 1, _Q0),
            1,
            _Q0,
        ),
        QSqrt2.of(Fraction(-1, 8), Fraction(1, 8)),
    )
    assert not p_add(p_add(p2_mul(g1mx, g1my, _Q0), {(0, 0): -v5_2}, 1, _Q0), sos5, -1, _Q0)

    m5 = {
        (0, 0): _Q1,
        (1, 0): QSqrt2.of(Fraction(-1, 2), Fraction(3, 4)),
        (2, 0): QSqrt2.of(Fraction(5, 2), Fraction(-5, 4)),
        (1, 1): QSqrt2.of(Fraction(3, 2), -1),
        (3, 0): QSqrt2.of(Fraction(-9, 2), Fraction(7, 2)),
        (2, 1): QSqrt2.of(-3, Fraction(9, 4)),
        (4, 0): QSqrt2.of(3),
        (3, 1): _Q0,
        (2, 2): _Q1,
    }
    g5 = lambda a, b: m5[(max(a, b), min(a, b))]
    assert g5(0, 0) == _Q1 and (_Q1 - g5(1, 0) - g5(0, 1) + g5(1, 1)) == v5_2
    bm2 = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
    bm1 = [(0, 0), (1, 0), (0, 1)]
    for blk in (
        [[g5(a1 + a2, b1 + b2) for a2, b2 in bm2] for a1, b1 in bm2],
        [[g5(a1 + a2, b1 + b2) - g5(a1 + a2 + 1, b1 + b2) for a2, b2 in bm1] for a1, b1 in bm1],
        [[g5(a1 + a2, b1 + b2) + g5(a1 + a2 + 1, b1 + b2) for a2, b2 in bm1] for a1, b1 in bm1],
        [[g5(a1 + a2, b1 + b2) - g5(a1 + a2, b1 + b2 + 1) for a2, b2 in bm1] for a1, b1 in bm1],
        [[g5(a1 + a2, b1 + b2) + g5(a1 + a2, b1 + b2 + 1) for a2, b2 in bm1] for a1, b1 in bm1],
    ):
        assert exact_ldlt(blk, _Q0)[0]

    v6_3 = p6_eq10_odd_val(3)
    assert v6_3 == QSqrt2.of(Fraction(7, 8), Fraction(-5, 8)) and v6_3 == v5_2 / QSqrt2.of(4)
    sub_x, sub_y = {(2, 0): QSqrt2.of(2), (0, 0): -_Q1}, {(0, 2): QSqrt2.of(2), (0, 0): -_Q1}
    g6x, g6y = {(0, 0): _Q1, (2, 0): -_Q1}, {(0, 0): _Q1, (0, 2): -_Q1}
    q1_l, q2_l = p2_subst(p1, sub_x, sub_y, _Q0, _Q1), p2_subst(p2, sub_x, sub_y, _Q0, _Q1)
    q1s_l, q2s_l = p2_subst(p1s, sub_x, sub_y, _Q0, _Q1), p2_subst(p2s, sub_x, sub_y, _Q0, _Q1)
    xp2, yp2s = p2_mul({(1, 0): _Q1}, q2_l, _Q0), p2_mul({(0, 1): _Q1}, q2s_l, _Q0)
    sos6_3 = p_scale(
        p_add(
            p_add(p2_mul(xp2, xp2, _Q0), p2_mul(yp2s, yp2s, _Q0), 1, _Q0),
            p_add(p2_mul(g6x, p2_mul(q1_l, q1_l, _Q0), _Q0), p2_mul(g6y, p2_mul(q1s_l, q1s_l, _Q0), _Q0), 1, _Q0),
            1,
            _Q0,
        ),
        QSqrt2.of(Fraction(-1, 16), Fraction(1, 16)),
    )
    assert not p_add(p_add(p2_mul(g6x, g6y, _Q0), {(0, 0): -v6_3}, 1, _Q0), sos6_3, -1, _Q0)

    m63 = {
        (2 * a, 2 * (d - a)): sum(
            (QSqrt2.of(Fraction(math.comb(a, i) * math.comb(d - a, j), 2**d)) * g5(i, j) for i in range(a + 1) for j in range(d - a + 1)),
            _Q0,
        )
        for d in range(4)
        for a in range(d + 1)
    }
    g6_q = lambda a, b: _Q0 if (a % 2 or b % 2) else m63[(max(a, b), min(a, b))]
    assert g6_q(0, 0) == _Q1 and (_Q1 - g6_q(2, 0) - g6_q(0, 2) + g6_q(2, 2)) == v6_3

    m64 = {
        (0, 0): _ONE,
        (2, 0): Fraction(14037, 16646),
        (2, 2): Fraction(11711, 17095),
        (4, 0): Fraction(404, 517),
        (4, 2): Fraction(8147, 13117),
        (4, 4): Fraction(9283, 16737),
        (6, 0): Fraction(11353, 15300),
        (6, 2): Fraction(9475, 16354),
        (8, 0): Fraction(10368, 14525),
    }
    g6_r = lambda a, b: _Z if (a % 2 or b % 2) else m64[(max(a, b), min(a, b))]
    l_f64 = _ONE - 2 * m64[(2, 0)] + m64[(2, 2)]
    assert m64[(0, 0)] == _ONE and l_f64 == Fraction(-210177, 142281685)

    counts = []
    for d0, d1, gfn, zval, req_pd in ((3, 2, g6_q, _Q0, False), (4, 3, g6_r, _Z, True)):
        cnt = 0
        for px in (0, 1):
            for py in (0, 1):
                for deg, sx, sy in ((d0, 0, 0), (d1, 2, 0), (d1, 0, 2)):
                    basis = [(a, d - a) for d in range(deg + 1) for a in range(d + 1) if a % 2 == px and (d - a) % 2 == py]
                    blk = [
                        [gfn(a1 + a2, b1 + b2) - (gfn(a1 + a2 + sx, b1 + b2 + sy) if (sx or sy) else zval) for a2, b2 in basis]
                        for a1, b1 in basis
                    ]
                    psd, pd, _ = exact_ldlt(blk, zval)
                    assert psd and (pd or not req_pd)
                    cnt += 1
        counts.append(cnt)
    assert counts == [12, 12]

    v6_4_conj = p6_eq10_even_val(4)
    assert v6_4_conj == QSqrt2.of(Fraction(-13, 784), Fraction(17, 1568))
    gap = v6_4_conj - QSqrt2.of(l_f64)
    assert gap.a < 0 and gap.b > 0 and 2 * gap.b * gap.b > gap.a * gap.a and QSqrt2.of(l_f64) < v6_4_conj
    return {
        "passed": True,
        "p5_w2_exact_val": str(v5_2),
        "p5_w2_dual_blocks_psd": 5,
        "p6_w3_exact_val": str(v6_3),
        "p6_w3_dual_blocks_psd": counts[0],
        "p6_w4_dual_val": str(l_f64),
        "p6_w4_conj_val": str(v6_4_conj),
        "p6_w4_strictly_pd_blocks": counts[1],
        "p6_w4_strict_separation_squared": True,
    }


def verify_nonvacuity(
    t1: dict[str, Any], t2: dict[str, Any], t3a: dict[str, Any], t3b: dict[str, Any], t4a: dict[str, Any], t4b: dict[str, Any]
) -> dict[str, Any]:
    assert 0**3 - 0**2 >= 0 and 1 - 0**2 - 0**2 >= 0 and 1 - 0 >= 0
    x12, y12 = Fraction(1, 6), Fraction(1, 216)
    assert y12 - x12**3 == 0 and x12 + 1 >= 0 and y12 >= 0 and 1 - y12 >= 0 and t4a["samples"][0]["kappa_BHC"] == "216"
    assert t1["p1ExactVal_2"] == "-1/3" and t1["p1ExactVal_3"] == "-1/15" and t1["w2_exact_dual_psd"] is True
    assert t2["eps_half_in_trunc_qm_12"] is True and t2["eps_half_not_in_trunc_qm_4_s0_neg1"] == "-4/3"
    assert t3a["kappa_M_half"] == "177/16" and t3a["kappa_R_half"] == "345/8" and t3b["kappa_BHC_half"] == "8"
    assert p5_eq9_val(2) < _Q0 and p6_eq10_odd_val(3) < _Q0 and t4b["p6_w4_strict_separation_squared"] is True
    return {"passed": True, "witness_count": 5}


def _strip_lean_comments(src: str) -> str:
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            j = src.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif src[i : i + 2] == "/-":
            depth, i = depth + 1, i + 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth, i = depth - 1, i + 2
        else:
            if depth == 0 or src[i] == "\n":
                out.append(src[i])
            i += 1
    return "".join(out)


def audit_lean_sources_static(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    violations: list[str] = []
    tot_lines = tot_bytes = tot_src = tot_kthm = tot_ni = tot_int = tot_decls = max_lines = 0
    stmt_info: dict[str, Any] = {}
    sha_map: dict[str, str] = {}
    for spec in MODULE_MANIFEST:
        fp = repo_root / spec.rel_path
        if not fp.is_file():
            violations.append(f"Missing module: {spec.rel_path}")
            continue
        raw = fp.read_bytes()
        text = raw.decode("utf-8")
        lines, sha, code = text.splitlines(), hashlib.sha256(raw).hexdigest(), _strip_lean_comments(text)
        sha_map[spec.module] = sha
        src_thms = len(re.findall(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\b", code, re.M))
        imps = [
            ln.strip().split()[-1]
            for ln in code.splitlines()
            if re.match(r"^(?:public\s+)?import\s+\S+", ln.strip())
        ]
        bad_kw = [kw for kw in FORBIDDEN_LEAN_KEYWORDS if re.search(rf"\b{kw}\b", code)]
        if len(lines) != spec.lines:
            violations.append(f"{spec.rel_path}: lines {len(lines)} != {spec.lines}")
        if len(raw) != spec.bytes_len:
            violations.append(f"{spec.rel_path}: bytes {len(raw)} != {spec.bytes_len}")
        if sha != spec.sha256:
            violations.append(f"{spec.rel_path}: sha256 mismatch")
        if src_thms != spec.src_thms:
            violations.append(f"{spec.rel_path}: src_thms {src_thms} != {spec.src_thms}")
        if bad_kw:
            violations.append(f"{spec.rel_path}: forbidden keywords {bad_kw}")
        if spec.name == "Statement":
            math_only = all(x.startswith("Mathlib.") for x in imps) and not any(x.startswith("PutinarDegree.") for x in imps)
            bad_stmt = [t for t in ("theorem", "lemma", "example", "by") if re.search(rf"\b{t}\b", code)]
            if len(imps) != 5 or not math_only or bad_stmt or src_thms != 0:
                violations.append(f"{spec.rel_path}: statement purity failure")
            stmt_info = {
                "import_count": len(imps),
                "mathlib_only_imports": math_only,
                "forbidden_statement_tokens": bad_stmt,
                "zero_proofs": src_thms == 0,
            }
        tot_lines += len(lines)
        tot_bytes += len(raw)
        tot_src += src_thms
        tot_kthm += spec.kernel_thms
        tot_ni += spec.non_internal_decls
        tot_int += spec.internal_thms
        tot_decls += spec.total_decls
        max_lines = max(max_lines, len(lines))

    barrel_raw = (repo_root / "PutinarDegree.lean").read_bytes()
    barrel_lines = len(barrel_raw.decode("utf-8").splitlines())
    barrel_sha = hashlib.sha256(barrel_raw).hexdigest()
    if barrel_lines != EXPECTED_BARREL_LINES or len(barrel_raw) != EXPECTED_BARREL_BYTES or barrel_sha != EXPECTED_BARREL_SHA256:
        violations.append("PutinarDegree.lean barrel metadata mismatch")

    manifest_data = json.loads((repo_root / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib_entry = next((p for p in manifest_data.get("packages", []) if p.get("name") == "mathlib"), {})
    if mathlib_entry.get("rev") != EXPECTED_MATHLIB_REV or mathlib_entry.get("inputRev") != EXPECTED_MATHLIB_TAG:
        violations.append("Mathlib pin mismatch in lake-manifest.json")

    return {
        "passed": not violations,
        "violations": violations,
        "module_count": len(MODULE_MANIFEST),
        "total_lines": tot_lines,
        "total_bytes": tot_bytes,
        "barrel_lines": barrel_lines,
        "barrel_bytes": len(barrel_raw),
        "barrel_sha256": barrel_sha,
        "max_module_lines": max_lines,
        "total_src_theorems": tot_src,
        "total_kernel_theorems": tot_kthm,
        "total_non_internal_declarations": tot_ni,
        "total_internal_theorems": tot_int,
        "total_kernel_declarations": tot_decls,
        "statement_sha256": sha_map.get("PutinarDegree.Statement", ""),
        "master_sha256": sha_map.get("PutinarDegree.Master", ""),
        "statement_module_purity": stmt_info,
        "mathlib_manifest": {"rev": mathlib_entry.get("rev"), "inputRev": mathlib_entry.get("inputRev")},
    }


def verify_all(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    t0 = time.perf_counter()
    t1 = verify_main_thm1()
    t2 = verify_main_thm2()
    t3a = verify_main_thm3a()
    t3b = verify_main_thm3b()
    t4a = verify_main_thm4a()
    t4b = verify_main_thm4b()
    nv = verify_nonvacuity(t1, t2, t3a, t3b, t4a, t4b)
    lean = audit_lean_sources_static(repo_root)
    checks = {
        "MainThm1_P1_P2_Eq7": {"status": "PASS", **t1},
        "MainThm2_P14_LICQ": {"status": "PASS", **t2},
        "MainThm3A_P10_P11_SOSC": {"status": "PASS", **t3a},
        "MainThm3B_P13_SC_ZeroLog": {"status": "PASS", **t3b},
        "MainThm4A_P12_Netzer": {"status": "PASS", **t4a},
        "MainThm4B_P5_P6_Transverse": {"status": "PASS", **t4b},
        "NonVacuity_NV1_to_NV5": {"status": "PASS", **nv},
    }
    passed = all(c["passed"] for c in checks.values()) and lean["passed"]
    return {
        "status": "PASS" if passed else "FAIL",
        "passed": passed,
        "max_abs_error": "0",
        "elapsed_sec": round(time.perf_counter() - t0, 4),
        "fast_checks_passed": sum(1 for c in checks.values() if c["passed"]),
        "fast_checks_total": len(checks),
        "checks": checks,
        "lean_static_audit": lean,
    }


if __name__ == "__main__":
    print(json.dumps(verify_all(), indent=2))
