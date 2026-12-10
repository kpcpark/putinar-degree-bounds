# Human Specification Review Guide (`REVIEW_GUIDE.md`)

This guide maps every mathematical definition, parameter, side condition, and headline theorem
of the accompanying manuscript (`paper/Main.tex`) and primary source

> Lorenzo Baldi and Michal Kočvara, *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*, [`arXiv:2612.07255v1`](https://arxiv.org/abs/2612.07255) (`[math.OC]`, cross `math.AG`, `math.NA`, 4 Dec 2026, 28 pp., DOI `10.48550/arXiv.2612.07255`)

one-to-one onto the **single proof-free Lean 4.36.0 specification file**
[`PutinarDegree/Statement.lean`](PutinarDegree/Statement.lean) (`509` lines, `28,659` bytes, `sha256: ddd160274a6cf952...`, `5` explicit `Mathlib.*` imports on lines `1–5`, `0` local imports, `0` user theorems/proofs).

A human referee does **not** need to read the `10,561` lines of downstream proofs across the other 11 modules to trust logical validity: once the definitions and `: Prop` statements in `PutinarDegree/Statement.lean` are accepted as faithful to `arXiv:2612.07255v1`, the Lean 4.36.0 kernel, `scripts/check_axioms.lean`, `scripts/specification_checks.lean`, and sequential `lake env leanchecker -v` replay establish every theorem from the standard axioms `{propext, Classical.choice, Quot.sound}` alone.

---

## 1. Quick-Reference Audit Commands

```bash
# 1. Fetch prebuilt Mathlib4 v4.36.0 cache (no Mathlib source compilation)
lake exe cache get

# 2. Build all 12 acyclic modules and thin root barrel PutinarDegree.lean
lake build

# 3. Fail-closed Tier 0 (Statement .olean isolation), Tier 1a/1b (computable defs),
#    Tier 2 (69 principal theorems across all 11 proof modules), Tier 3 (13-file source guard)
lake env lean scripts/check_axioms.lean

# 4. Machine-checked specification sanity & edge-case checks
lake env lean scripts/specification_checks.lean

# 5. Independent sequential kernel replay (all 12 declaration modules; thin barrel excluded)
for mod in Statement Base Lukacs Chebyshev P1P2 P14 MotzkinRobinsonUpper \
           MotzkinRobinson P13 P12AndTransverse TransverseDual Master; do
  lake env leanchecker -v "PutinarDegree.$mod"
done

# 6. Pure-stdlib exact Python verification suite (max_abs_error = 0)
PYTHONDONTWRITEBYTECODE=1 pytest verify/test_verify.py -v
```

---

## 2. Compact Notation Table (Aligned with `paper/Main.tex`)

| Symbol | Lean Identifier (`Statement.lean`) | Meaning & Domain |
| :--- | :--- | :--- |
| $`\mathbb{R}[x, y],\; x, y`$ | `Poly2`, `X₀`, `X₁`, `eval2` (`L94–L104`) | Bivariate real polynomials `MvPolynomial (Fin 2) ℝ` and evaluation |
| $`\mathcal{S}(\mathbf{g}),\; Z,\; \|f\|_1`$ | `semialgSet`, `zeroSet`, `polyL1Norm` (`L107–L116`) | Basic closed semialgebraic set, zero set $`\{f=0\} \cap \mathcal{S}(\mathbf{g})`$, monomial $`\ell_1`$-norm |
| $`\Sigma^2,\; \mathcal{Q}_d(\mathbf{g}),\; \operatorname{sosdeg}`$ | `IsSOS`, `InTruncQM`, `InTruncQMNoSig0`, `sosdeg` (`L119–L142`) | Sum-of-squares cone, degree-$`d`$ truncated quadratic module (and $`\sigma_0 = 0`$ variant), Putinar degree |
| $`\mathcal{Q}_d(\mathbf{g})^\vee,\; f_{\mathrm{sos},\omega},\; f_{\mathrm{mom},\omega}`$ | `DualCone`, `fSos`, `fMom`, `ExactRelaxationValue` (`L146–L167`) | Dual moment cone, order-$`\omega`$ SOS/moment bounds, bundled primal+dual attainment |
| $`\nabla p,\; \nabla^2 p,\; \mathcal{L}`$ | `grad2`, `hess2`, `hessQuad`, `lagrangian` (`L172–L194`) | Formal partial derivatives (`MvPolynomial.pderiv`), Hessian quadratic form, Lagrangian |
| $`\mathcal{J}_z,\; \beta_{\mathrm{LICQ}}, \beta_{\mathrm{SC}}, \beta_{\mathrm{SOSC}}, \beta_{\mathrm{slack}}`$ | `IsAdmissibleWith`, `betaLICQ`, `betaSC`, `betaSOSC`, `betaSlack` (`L198–L232`) | Admissible active sets with KKT multipliers $`\lambda_j > 0`$ and four BHC margins in `EReal` |
| $`\beta_{\mathrm{BHC}},\; \kappa_{\mathrm{BHC}}`$ | `betaPair`, `bhcPointMargin`, `bhcMargin`, `bhcCond` (`L235–L258`) | Global BHC margin $`\min\{1, \inf_{z \in Z} \max_{J \in \mathcal{J}_z} \beta(J)\}`$ and condition number $`\beta_{\mathrm{BHC}}^{-1}`$ |
| $`(P1), (P2), (P5), (P6)`$ | `fP1`/`gP1`, `fP2`/`gP2`, `fP5`/`gP5`, `fP6`/`gP6` (`L263–L295`) | Singular cusp problems and transverse intersection problems with Eq. (7), (9), (10) targets |
| $`(P10)\text{--}(P14)`$ | `motzkin*`, `robinson*`, `gDisk`/`gSquare`/`gSquareProd`, `fP12`–`fP14` (`L298–L347`) | Parametric BHC-degenerating families (Motzkin, Robinson, Netzer, SC quarter-disk, LICQ) |

---

## 3. Three-Column Boundary Sheet (`arXiv:2612.07255v1` ↔ Lean 4 ↔ Exact Side Conditions)

| Mathematical Concept / Source Ref | Lean Identifier (`Module:Line`) | Exact Inequality / Side Condition / Boundary |
| :--- | :--- | :--- |
| Truncated QM & `sosdeg` (p. 4) | `IsSOS`, `InTruncQM`, `InTruncQMNoSig0`, `sosdeg` (`Statement.lean:119–142`) | $`\sigma_0 + \sum_i \sigma_i g_i`$ with $`\deg(\sigma_0) \le d, \deg(\sigma_i g_i) \le d`$; every upper bound stated directly as `InTruncQM B` and lower bound as `∀ d, InTruncQM d → L ≤ d` (blocking `Nat.sInf ∅ = 0` vacuity) |
| Moment-SOS hierarchy (pp. 5–6, `eq:POP`, `eq:moment`, `lem:sosdeg_error`) | `DualCone`, `fSos`, `fMom`, `ExactRelaxationValue` (`Statement.lean:146–167`; `Base.lean:606–640`) | `ExactRelaxationValue` bundles primal `InTruncQM (2*ω)`, dual `L ∈ DualCone (2*ω)` with `L 1 = 1 ∧ L f = v`, `BddAbove`, `BddBelow`, `Nonempty`, and `fSos = fMom = v` |
| BHC Conditioning (`Def. 1`, pp. 4–5) | `IsAdmissibleWith`, `betaLICQ`, `betaSC`, `betaSOSC`, `betaSlack`, `bhcMargin`, `bhcCond` (`Statement.lean:198–258`) | Variational $`\sigma_{\min}(A_J)`$, KKT $`\min \lambda_j / \|f\|_1`$, Rayleigh-Ritz $`\lambda_{\min}(H_J) / \|f\|_1`$, slack $`\min_{i \notin I_z} g_i(z)`$ with empty infimum $`+\infty`$ in `EReal`, `max_∅ = 0` |
| **Main Thm 1** (`P1`/`P2`, Eq. (7), pp. 8–10) | `MainTheorem1Spec` (`Statement.lean:354`; `P1P2.lean:1480`; `Master.lean:42`) | `∀ ω ≥ 2`: `ExactRelaxationValue` holds simultaneously for `(P1)` and `(P2)` with value $`-\frac{1}{(2\omega-3)(2\omega-1)}`$; `(P3)` (Henrion 2026) explicitly excluded |
| **Main Thm 2** (`P14`, Conj. 3 LICQ, pp. 8, 18, 23–24) | `MainTheorem2Spec` (`Statement.lean:366`; `P14.lean:898`; `Master.lean:46`) | `∀ ε ∈ (0, 1/2]`, $`m = \lceil 2/\sqrt{\varepsilon} \rceil`$: `InTruncQM (4*m)` with $`4m \le 8/\sqrt{\varepsilon}+4`$; `∀ d, InTruncQM d → 1/(3√ε)+4 ≤ d` (all even & odd $`d`$); exact $`\beta_{\mathrm{BHC}}, \kappa_{\mathrm{BHC}} \in [\frac{\sqrt{2}}{3}\varepsilon^{-2}, \frac{2}{3}\varepsilon^{-2}]`$; $`\frac{1}{3}\kappa_{\mathrm{BHC}}^{1/4}+4 \le d \le 10\kappa_{\mathrm{BHC}}^{1/4}+4`$ |
| **Main Thm 3A** (`P10a-c`/`P11a-c`, pp. 17–20) | `MainTheorem3ASpec` (`Statement.lean:386`; `MotzkinRobinsonUpper.lean:672`; `MotzkinRobinson.lean:1418`; `Master.lean:51`) | `∀ ε ∈ (0, 1/2]`: `InTruncQM (8k+4)` / `(8k+8)` for all 6 families (both scaled `f^(ε)` and unnormalized `M^(ε)`, `R^(ε)`) with $`O(\varepsilon^{-1}) = O(\kappa_{\mathrm{BHC}}^{1/4})`$; exact $`\kappa_M = \frac{2+3\varepsilon^2+\varepsilon^6}{4\varepsilon^4}`$, $`\kappa_R = \frac{4+5\varepsilon^2+2\varepsilon^4+\varepsilon^6}{2\varepsilon^4}`$; rigorous unboundedness `∀ d, ∃ ε ∈ (0, 1/2], ¬ InTruncQM d` |
| **Main Thm 3B** (`P13` SC, pp. 18, 22–23) | `MainTheorem3BSpec` (`Statement.lean:427`; `P13.lean:779`; `Master.lean:51`) | `∀ ε ∈ (0, 1]`, $`m = \max(3, \lceil 3/(4\sqrt{\varepsilon})\rceil)`$: zero-logarithm `InTruncQM (4*m)` with $`4m \le 3/\sqrt{\varepsilon}+12 \le 2\sqrt{\kappa_{\mathrm{BHC}}}+12`$ and exact $`\kappa_{\mathrm{BHC}} = (3+2\varepsilon)/\varepsilon`$ |
| **Main Thm 4A** (`P12` Netzer, pp. 18, 21) | `MainTheorem4Spec` (`Statement.lean:450–454`; `P12AndTransverse.lean:436`; `Master.lean:56`) | `∀ ε ∈ (0, 1/2]`: exact $`\kappa_{\mathrm{BHC}} = \varepsilon^{-3}`$; `∀ ε ∈ (0, 1/6], ∀ d`, `InTruncQM d → 1/(2√2 √ε) + 3 ≤ d` and $`\kappa_{\mathrm{BHC}} \le 512(d-3)^6`$ ($`\Omega(\kappa_{\mathrm{BHC}}^{1/6})`$) |
| **Main Thm 4B** (`P5`/`P6`, Eq. (9)–(10), pp. 12–13) | `MainTheorem4Spec` (`Statement.lean:456–473`; `P12AndTransverse.lean:471,1245`; `TransverseDual.lean:430,936`; `Master.lean:56`) | `∀ k ≥ 2` $`\sigma_0=0`$ lift `(P5, k) → (P6, 2k-1)` with factor $`1/4`$; exact $`\mathbb{Q}(\sqrt{2})`$ `ExactRelaxationValue` for `(P5)` $`\omega=2`$ (`p5Eq9Val 2`) and `(P6)` $`\omega=3`$ (`p6Eq10OddVal 3`); exact 9-moment rational strictly-PD dual proving `fSos ≤ fMom ≤ -210177/142281685 < p6Eq10EvenVal 4` (**confirming Baldi–Kočvara's empirical $`\omega \ge 8`$ caveat on p. 13**, not a disproof of Eq. (10)) |
| **Non-Vacuity (`NV1`–`NV5`)** | `NonVacuitySpec` (`Statement.lean:478–499`; `Master.lean:61`) | Universal `-1 ∉ Q_d` across all 10 feasible benchmark families + concrete values for `P1`/`P2`, `P14`, `P10a`/`P11a`/`P13`, `P5`/`P6` |

---

## 4. Specification Sanity Checks (`SpecSanity`) & Implicit Conventions

Every claim below is machine-checked in `PutinarDegree/Master.lean` (`nonVacuity`) or in [`scripts/specification_checks.lean`](scripts/specification_checks.lean) (run in CI).

### 4.1 Positive Examples & Negative Trap Counterexamples
- **Invalid certificates & infeasible points rejected (`scripts/specification_checks.lean` §1):** `-1 ∉ Σ²` (`invalid_neg_one_not_sos`), `-1 ∉ Q_d(gP1)` for all `d` (`invalid_neg_one_not_in_qm_p1`), degree-truncation violation `x² ∉ Q_1([x])` (`invalid_degree_truncation_exceeded`), infeasible point `(-1, -1) ∉ S(gP1)` (`invalid_infeasible_point_p1`), `¬ InTruncQM 4 (gP14 (1/2)) fP14` (`invalid_p14_deg4_at_half`), and LICQ breakdown at `ε = 0` for `(P14)` (`invalid_p14_licq_fails_at_eps_zero`).
- **Worked examples & concrete evaluations (`scripts/specification_checks.lean` §2):** `p1ExactVal 2..5 = -1/3, -1/15, -1/35, -1/63`; `bhcCond` at `ε = 1/2` equals `177/16` (`P10a`), `345/8` (`P11a`), `8` (`P13`), and at `ε = 1/6` equals `216` (`P12`); `p5Eq9Val 2 = -(5√2 - 7)/2`, `p6Eq10OddVal 3 = -(5√2 - 7)/8`, and strict `ω = 4` separation `fMom gP6 fP6 4 ≤ -210177/142281685 < p6Eq10EvenVal 4`.

### 4.2 Dual-Definition & Derived Equivalences
- Every degree upper bound pairs direct `InTruncQM B gs f` membership with `sosdeg gs f ≤ B`, and every lower bound pairs `∀ d, InTruncQM d gs f → L ≤ d` with `L ≤ sosdeg gs f`, eliminating `Nat.sInf ∅ = 0` vacuity.
- Every exact relaxation value bundles `ExactRelaxationValue` (primal membership, dual functional attainment, `BddAbove`/`BddBelow`/`Nonempty`, and `fSos = fMom = v`).
- Scale invariance of `bhcCond` under positive constant scaling (`bhcCond_C_mul`, `Base.lean:978`) equates `motzkinEps` / `motzkinScaled` and `robinsonEps` / `robinsonScaled` from first principles.

### 4.3 Primary-Source Reproductions (`arXiv:2612.07255v1`)
- **Table 1 / Eq. (7) (pp. 8–10):** `fSos = fMom = -1/3` (`ω = 2`) and `-1/15` (`ω = 3`) for `(P1)` and `(P2)` (`NV2`), generalized to all `ω ≥ 2` in `MainTheorem1Spec`.
- **Tables 12–13 BHC Condition Numbers (pp. 19–24):** Exact first-principles derivations of `κ_BHC` for `(P10)`, `(P11)`, `(P12)`, `(P13)`, and `(P14)` directly from `pderiv` gradients/Hessians and `‖f‖₁`.
- **Page 13 Even-Order Caveat on `(P6)`:** Machine-checked strict separation at `ω = 4` confirming Baldi–Kočvara's empirical observation that Eq. (10)'s even branch matches only for `ω ≥ 8`.

### 4.4 Condition Mutation Audit Table

| Dropped / Weakened Hypothesis | What Breaks (Concrete Counterexample / Failure) |
| :--- | :--- |
| Drop `ω ≥ 2` in Main Thm 1 (`ω = 1`) | Formula `-1/((2ω-3)(2ω-1))` gives `+1 > 0`, contradicting `f_sos ≤ f(0,0) = 0` |
| Drop `ε > 0` in Main Thm 2 (`P14`, `ε = 0`) | Active constraints `-x³-y` and `y` have collinear gradients `(0, -1)` and `(0, 1)` at `(0, 0)`, violating LICQ (`invalid_p14_licq_fails_at_eps_zero`) and forcing `β_BHC = 0` |
| Drop `ε ≤ 1/2` in Main Thm 2 (`P14`) | The explicit `bhcCond` upper bound `2/(3ε²)` and normalized Chebyshev coordinate `t₀ ≤ 1 + 4ε` fail for large `ε` |
| Drop `ε ≤ 1/6` in Main Thm 4A (`P12`) | On `[-1, -3ε]`, the interval collapses when `ε ≥ 1/3`, and `δ = 8ε/(1 - 3ε) ≤ 16ε` requires `ε ≤ 1/6` |
| Drop `σ₀ = 0` (`InTruncQMNoSig0`) in `P5 → P6` lift | Substituting `(2x²-1, 2y²-1)` into a degree-`2k` free SOS term `σ₀` produces total degree `4k > 4k - 2 = 2(2k - 1)`, exceeding odd order `2k - 1` |
| Drop `semialgSet gs` nonemptiness in `NV1` | On an empty semialgebraic set (e.g., `[-1]`), `-1 ∈ Q_0([-1])` holds trivially |

### 4.5 Implicit Conventions & Edge-Case Notes
1. **Polynomial ring & degree:** `Poly2 := MvPolynomial (Fin 2) ℝ` uses Mathlib's `totalDegree` (with `totalDegree 0 = 0`), matching standard multivariate total degree in `arXiv:2612.07255v1` p. 4.
2. **Empty-set infima in `EReal`:** In `betaLICQ`, `betaSC`, `betaSOSC`, and `betaSlack`, empty constraint/tangent/slack sets yield `sInf ∅ = ⊤` (`+∞` in `EReal`), while `bhcPointMargin` assigns `0` when no admissible KKT subset exists (`max_∅ = 0`), matching `arXiv:2612.07255v1` pp. 4–5 verbatim.
3. **Unnormalized vs. scaled Motzkin/Robinson:** Both `motzkinScaled`/`robinsonScaled` ($`f^{(\varepsilon)} = \varepsilon^6 M(x/\varepsilon, y/\varepsilon)`$) and `motzkinEps`/`robinsonEps` ($`M(x/\varepsilon, y/\varepsilon)`$) are proved in `MainTheorem3ASpec`, since positive scaling leaves both `InTruncQM` and `bhcCond` invariant.
4. **Even vs. odd degree truncation in `MainTheorem2Spec` (`P14`):** The lower bound `d ≥ 1/(3√ε) + 4` holds for **all** `d : ℕ` (both even and odd), because for odd `d`, even-degree terms `s₀` and `s₃(1 - x²)` cannot cancel a degree-`d` odd term `s₁(-x³ - 3ε²x)`, forcing `deg(s₁) ≤ d - 4` in both parities.
5. **Real-algebraic computability:** Because `Poly2` is defined over `ℝ`, polynomial definitions are `noncomputable`; all 19 computable specification and vector definitions are audited in Tier 1a of `scripts/check_axioms.lean`.

---

## 5. Strict Lean-vs-Prose & Transparency Boundaries

| Topic | Checked in Lean 4.36.0 Kernel | Scope / Prose Boundary (`Main.tex`) |
| :--- | :--- | :--- |
| **Stengle `(P3)` Eq. (8)** | Explicitly **excluded** | Already proved in Henrion (2026), `arXiv:2512.19141` (`doi:10.5802/ojmo.53`); separated in Related Work |
| **`(P6)` even order `ω = 4` strict separation** | Proved: `fSos ≤ fMom ≤ -210177/142281685 < p6Eq10EvenVal 4` (`TransverseDual.lean:936`) | Framed strictly as **confirming Baldi–Kočvara's empirical `ω ≥ 8` caveat** (p. 13), not as a disproof of Eq. (10); all-`ω` Eq. (9)/(10) remains open |
| **Big-`O` / `Θ` / `Ω` asymptotic summaries** | Every explicit non-asymptotic inequality (`4m ≤ 8/√ε + 4`, `1/(3√ε) + 4 ≤ d`, `κ_BHC ∈ [√2/(3ε²), 2/(3ε²)]`, `4m ≤ 2√κ_BHC + 12`, `κ_BHC ≤ 512(d-3)^6`, etc.) is proved with explicit constants | Prose summarizes these explicit inequalities in standard `Θ`/`O`/`Ω` notation |
| **Preliminary exploratory diagnostics** | **Not used** as proof evidence | Preliminary hypothesis discovery used Clarabel SDP, `mpmath`, `numpy`, `scipy`, and `sympy`; all theorems are proved in Lean 4.36.0 and cross-checked in 100% pure-stdlib `verify/verify_putinar_degree.py` (`max_abs_error = 0`) |
| **Four preserved open boundaries** | Explicitly documented in `PutinarDegree/Statement.lean:76–84` | Conjecture 1 general `n`; matching lower bounds for `P10`/`P11`/`P13` and `P12` `Θ(ε⁻¹)`; all-`ω` Eq. (9)/(10) & general Conj. 2 lower bound; Problem 9 Eq. (11) `r_∞` |

---

## 6. Axiom, Isolation & Compiler-Override Guard (`scripts/check_axioms.lean`)

- **Tier 0 (`PutinarDegree.Statement` `.olean` isolation):** Loads `PutinarDegree.Statement` independently via `Lean.importModules` (`trustLevel := 0, loadExts := false`), confirming:
  - `7` direct header imports (`5` explicit `Mathlib.*` lines `L1–L5` plus Lean 4's `2` implicit `Init` entries), **every one** starting with `Init`, `Std`, or `Mathlib`;
  - `3,384` transitive external/toolchain module entries and **0** other `PutinarDegree.*` modules;
  - **`0` non-internal user theorems**, `20` Lean 4 compiler-auxiliary internal theorems (filtered by `isCompilerAuxName`), `0` custom axioms, `66` non-internal declarations, `86` total declarations.
- **Tier 1a (`19` computable `def`s, standard `{propext, Classical.choice, Quot.sound}`):** Asserts `!Lean.isNoncomputable && !info.isUnsafe` across `dot2`, `norm2Sq`, `semialgSet`, `zeroSet`, `IsSOS`, `InTruncQM`, `InTruncQMNoSig0`, `DualCone`, `ExactRelaxationValue`, `IsAdmissibleWith`, `MainTheorem1Spec`, `MainTheorem2Spec`, `MainTheorem3ASpec`, `MainTheorem3BSpec`, `MainTheorem3Spec`, `MainTheorem4Spec`, `NonVacuitySpec`, `PutinarDegreeHeadlineSpec`, and `IsSOS1`.
- **Tier 1b (`0` choice-free discrete `def`s):** Because this is a pure real-algebraic formalization over `ℝ[x, y]`, there are no discrete `Nat`/`Bool` algorithmic definitions; the fail-closed `[propext, Quot.sound]` checker loop is retained in `scripts/check_axioms.lean`.
- **Tier 2 (`69` principal theorems across all 11 proof modules):** Strictly inside `{propext, Classical.choice, Quot.sound}` and `!info.isUnsafe`, covering all `6` headline specification theorems in `PutinarDegree/Master.lean` plus `63` principal theorems across `Base` through `TransverseDual`.
- **Tier 3 (`13`-file compiler-override & `unsafe` source guard):** Strips comments, strings, raw strings, and char literals across all `12` modules + thin barrel `PutinarDegree.lean`, rejecting `unsafe`, `implemented_by`, `csimp`, and attribute `implemented_by`/`extern`/`csimp`.

---

## 7. 12-Module Acyclic Dependency DAG & Synchronized Checksums

All 12 declaration modules are strictly acyclic and stay at or below `1,500` lines each (`0` non-module-system warnings; `PutinarDegree.lean` is a `23`-line / `802`-byte zero-declaration root barrel excluded from `leanchecker`).

| # | Module (`PutinarDegree/`) | Direct Local Imports | Lines | Bytes | `src_thm` | `kernel_thm` | `sha256[:16]` |
| :---: | :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| 0 | `Statement.lean` | *(none — 5 `Mathlib.*` only)* | `509` | `28,659` | `0` | `0` | `ddd160274a6cf952` |
| 1 | `Base.lean` | `Statement` | `1,007` | `45,498` | `76` | `89` | `b33d4b57c1c54bed` |
| 2 | `Lukacs.lean` | `Base` | `941` | `48,622` | `23` | `23` | `b2797fd102cf9981` |
| 3 | `Chebyshev.lean` | `Lukacs` | `652` | `32,730` | `23` | `23` | `6eca792fc4351708` |
| 4 | `P1P2.lean` | `Chebyshev` | `1,500` | `83,164` | `30` | `30` | `d312964fb9fee549` |
| 5 | `P14.lean` | `Chebyshev` | `977` | `54,482` | `13` | `13` | `5dd5b893b540df71` |
| 6 | `MotzkinRobinsonUpper.lean` | `Chebyshev` | `810` | `47,753` | `13` | `13` | `232bf67c6a4fb9af` |
| 7 | `MotzkinRobinson.lean` | `MotzkinRobinsonUpper` | `1,466` | `90,663` | `36` | `36` | `4e9899b1f8e6bd4d` |
| 8 | `P13.lean` | `Chebyshev` | `816` | `43,290` | `11` | `11` | `0cbb30d889cd2336` |
| 9 | `P12AndTransverse.lean` | `Chebyshev` | `1,253` | `68,588` | `30` | `30` | `6c698b04513cf499` |
| 10 | `TransverseDual.lean` | `P12AndTransverse` | `1,056` | `66,191` | `26` | `26` | `1d6ec10bbe7fb349` |
| 11 | `Master.lean` | `Statement`, `Base`, `P1P2`, `P14`, `MotzkinRobinson`, `P13`, `TransverseDual` | `83` | `4,371` | `6` | `6` | `f4332e6f77268d3b` |
| — | **Total (12 declaration modules)** | — | **`11,070`** | **`614,011`** | **`287`** | **`300`** | — |
| — | `PutinarDegree.lean` (thin barrel) | all 12 modules | `23` | `802` | `0` | `0` | `522d7902f892be77` |
| — | **Total (13 exported `.lean` files)** | — | **`11,093`** | **`614,813`** | **`287`** | **`300`** | — |

*(Across all 12 declaration modules, total kernel declarations are `1,132` = `397` non-internal + `721` internal compiler-auxiliary theorems + `14` internal non-theorem auxiliaries.)*
