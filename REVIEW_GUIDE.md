# Human Specification Review Guide (`REVIEW_GUIDE.md`)

This guide maps every mathematical definition, parameter, side condition, and headline theorem
of the accompanying manuscript (`paper/Main.tex`) and primary source

> Lorenzo Baldi and Michal Kočvara, *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*, [`arXiv:2612.07255v1`](https://arxiv.org/abs/2612.07255) (`[math.OC]`, cross `math.AG`, `math.NA`, 4 Dec 2026, 28 pp., DOI `10.48550/arXiv.2612.07255`)

one-to-one onto the **single proof-free Lean 4.36.0 specification file**
[`PutinarDegree/Statement.lean`](PutinarDegree/Statement.lean) (`515` lines, `28,733` bytes, `sha256: a19c355b4e97b5f7...`, `5` explicit `Mathlib.*` imports on lines `3–7`, `0` local imports, `0` user theorems/proofs). On this `palomar` branch, the `4` selected universal headline theorems (`mainTheorem1`, `mainTheorem2`, `mainTheorem3A_proved`, `mainTheorem3B_proved`) are additionally isolated in the concise Mathlib-only [`Challenge.lean`](Challenge.lean) (`225` lines, `15,310` bytes, `sha256: 7c4a440104bd31de...`, `5` explicit `Mathlib.*` imports on lines `3–7`) paired with [`Solution.lean`](Solution.lean) and [`comparator.json`](comparator.json) for Palomar Registry verification (`main` / `v1.0.0` remains untouched; companion `P12`, `P5`/`P6`, and `NV1–NV5` remain in `PutinarDegree/` outside `comparator.json`).

A human referee does **not** need to read the `10,627` lines of downstream proofs across the other 11 modules to trust logical validity: once the definitions and `: Prop` statements in `PutinarDegree/Statement.lean` (or the `4` selected universal declarations in `Challenge.lean`) are accepted as faithful to `arXiv:2612.07255v1`, the Lean 4.36.0 kernel, `scripts/check_axioms.lean`, `scripts/specification_checks.lean`, and sequential `lake env leanchecker -v` replay establish every theorem across all 12 declaration modules from the standard axioms `{propext, Classical.choice, Quot.sound}` alone, while Palomar Comparator (`con-ron` and `NanoDa` replays via `.github/workflows/palomar-preflight.yml` and Palomar Registry) independently checks the `4` declarations selected in `comparator.json`.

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
| $`\mathbb{R}[x, y],\; x, y`$ | `Poly2`, `X₀`, `X₁`, `eval2` (`L98–L108`) | Bivariate real polynomials `MvPolynomial (Fin 2) ℝ` and evaluation |
| $`\mathcal{S}(\mathbf{g}),\; Z,\; \|f\|_1`$ | `semialgSet`, `zeroSet`, `polyL1Norm` (`L111–L120`) | Basic closed semialgebraic set, zero set $`\{f=0\} \cap \mathcal{S}(\mathbf{g})`$, monomial $`\ell_1`$-norm |
| $`\Sigma^2,\; \mathcal{Q}_d(\mathbf{g}),\; \operatorname{sosdeg}`$ | `IsSOS`, `InTruncQM`, `InTruncQMNoSig0`, `sosdeg` (`L123–L146`) | Sum-of-squares cone, degree-$`d`$ truncated quadratic module (and $`\sigma_0 = 0`$ variant), Putinar degree |
| $`\mathcal{Q}_d(\mathbf{g})^\vee,\; f_{\mathrm{sos},\omega},\; f_{\mathrm{mom},\omega}`$ | `DualCone`, `fSos`, `fMom`, `ExactRelaxationValue` (`L150–L171`) | Dual moment cone, order-$`\omega`$ SOS/moment bounds, bundled primal+dual attainment |
| $`\nabla p,\; \nabla^2 p,\; \mathcal{L}`$ | `grad2`, `hess2`, `hessQuad`, `lagrangian` (`L176–L198`) | Formal partial derivatives (`MvPolynomial.pderiv`), Hessian quadratic form, Lagrangian |
| $`\mathcal{J}_z,\; \beta_{\mathrm{LICQ}}, \beta_{\mathrm{SC}}, \beta_{\mathrm{SOSC}}, \beta_{\mathrm{slack}}`$ | `IsAdmissibleWith`, `betaLICQ`, `betaSC`, `betaSOSC`, `betaSlack` (`L202–L236`) | Admissible active sets with KKT multipliers $`\lambda_j > 0`$ and four BHC margins in `EReal` |
| $`\beta_{\mathrm{BHC}},\; \kappa_{\mathrm{BHC}}`$ | `betaPair`, `bhcPointMargin`, `bhcMargin`, `bhcCond` (`L239–L262`) | Global BHC margin $`\min\{1, \inf_{z \in Z} \max_{J \in \mathcal{J}_z} \beta(J)\}`$ and condition number $`\beta_{\mathrm{BHC}}^{-1}`$ |
| $`(P1), (P2), (P5), (P6)`$ | `fP1`/`gP1`, `fP2`/`gP2`, `fP5`/`gP5`, `fP6`/`gP6` (`L267–L299`) | Singular cusp problems and transverse intersection problems with Eq. (7), (9), (10) targets |
| $`(P10)\text{--}(P14)`$ | `motzkin*`, `robinson*`, `gDisk`/`gSquare`/`gSquareProd`, `fP12`–`fP14` (`L302–L351`) | Parametric BHC-degenerating families (Motzkin, Robinson, Netzer, SC quarter-disk, LICQ) |

---

## 3. Three-Column Boundary Sheet (`arXiv:2612.07255v1` ↔ Lean 4 ↔ Exact Side Conditions)

| Mathematical Concept / Source Ref | Lean Identifier (`Module:Line`) | Exact Inequality / Side Condition / Boundary |
| :--- | :--- | :--- |
| Truncated QM & `sosdeg` (p. 4) | `IsSOS`, `InTruncQM`, `InTruncQMNoSig0`, `sosdeg` (`Statement.lean:123–146`) | $`\sigma_0 + \sum_i \sigma_i g_i`$ with $`\deg(\sigma_0) \le d, \deg(\sigma_i g_i) \le d`$; every upper bound stated directly as `InTruncQM B` and lower bound as `∀ d, InTruncQM d → L ≤ d` (blocking `Nat.sInf ∅ = 0` vacuity) |
| Moment-SOS hierarchy (pp. 5–6, `eq:POP`, `eq:moment`, `lem:sosdeg_error`) | `DualCone`, `fSos`, `fMom`, `ExactRelaxationValue` (`Statement.lean:150–171`; `Base.lean:610–654`) | `ExactRelaxationValue` bundles primal `InTruncQM (2*ω)`, dual `L ∈ DualCone (2*ω)` with `L 1 = 1 ∧ L f = v`, `BddAbove`, `BddBelow`, `Nonempty`, and `fSos = fMom = v` |
| BHC Conditioning (`Def. 1`, pp. 4–5) | `IsAdmissibleWith`, `betaLICQ`, `betaSC`, `betaSOSC`, `betaSlack`, `bhcMargin`, `bhcCond` (`Statement.lean:202–262`) | Variational $`\sigma_{\min}(A_J)`$, KKT $`\min \lambda_j / \|f\|_1`$, Rayleigh-Ritz $`\lambda_{\min}(H_J) / \|f\|_1`$, slack $`\min_{i \notin I_z} g_i(z)`$ with empty infimum $`+\infty`$ in `EReal`, `max_∅ = 0` |
| **Main Thm 1** (`P1`/`P2`, Eq. (7), pp. 8–10) | `MainTheorem1Spec` (`Statement.lean:358`; `P1P2.lean:1484`; `Master.lean:46`) | `∀ ω ≥ 2`: `ExactRelaxationValue` holds simultaneously for `(P1)` and `(P2)` with value $`-\frac{1}{(2\omega-3)(2\omega-1)}`$; `(P3)` (Henrion 2026) explicitly excluded |
| **Main Thm 2** (`P14`, Conj. 3 LICQ, pp. 8, 18, 23–24) | `MainTheorem2Spec` (`Statement.lean:370`; `P14.lean:902`; `Master.lean:50`) | `∀ ε ∈ (0, 1/2]`, $`m = \lceil 2/\sqrt{\varepsilon} \rceil`$: `InTruncQM (4*m)` with $`4m \le 8/\sqrt{\varepsilon}+4`$ and $`4m \le 10\kappa_{\mathrm{BHC}}^{1/4}+4`$; separate universal lower bound `∀ d, InTruncQM d → 1/(3√ε)+4 ≤ d ∧ (1/3) κ_BHC^{1/4}+4 ≤ d` (all even & odd $`d`$), giving two-sided minimum-degree bounds $`\frac{1}{3\sqrt{\varepsilon}}+4 \le \operatorname{sosdeg} \le 4m \le \frac{8}{\sqrt{\varepsilon}}+4`$ and $`\frac{1}{3}\kappa_{\mathrm{BHC}}^{1/4}+4 \le \operatorname{sosdeg} \le 4m \le 10\kappa_{\mathrm{BHC}}^{1/4}+4`$; exact $`\beta_{\mathrm{BHC}} = \sqrt{(2 + 9\varepsilon^4 - \sqrt{4 + 81\varepsilon^8})/2} \le 1`$ and exact $`\kappa_{\mathrm{BHC}} = \sqrt{(2 + 9\varepsilon^4 + \sqrt{4 + 81\varepsilon^8})/(18\varepsilon^4)} \in [\frac{\sqrt{2}}{3}\varepsilon^{-2}, \frac{2}{3}\varepsilon^{-2}]`$ |
| **Main Thm 3A** (`P10a-c`/`P11a-c`, pp. 17–20) | `MainTheorem3ASpec` (`Statement.lean:390`; `MotzkinRobinsonUpper.lean:676`; `MotzkinRobinson.lean:1422`; `Master.lean:55`) | `∀ ε ∈ (0, 1/2]`: `InTruncQM (8k+4)` / `(8k+8)` for all 6 families (both scaled `f^(ε)` and unnormalized `M^(ε)`, `R^(ε)`) with $`O(\varepsilon^{-1}) = O(\kappa_{\mathrm{BHC}}^{1/4})`$; exact $`\kappa_M = \frac{2+3\varepsilon^2+\varepsilon^6}{4\varepsilon^4}`$, $`\kappa_R = \frac{4+5\varepsilon^2+2\varepsilon^4+\varepsilon^6}{2\varepsilon^4}`$; rigorous unboundedness `∀ d, ∃ ε ∈ (0, 1/2], ¬ InTruncQM d` |
| **Main Thm 3B** (`P13` SC, pp. 18, 22–23) | `MainTheorem3BSpec` (`Statement.lean:431`; `P13.lean:783`; `Master.lean:55`) | `∀ ε ∈ (0, 1]`, $`m = \max(3, \lceil 3/(4\sqrt{\varepsilon})\rceil)`$: zero-logarithm `InTruncQM (4*m)` with $`4m \le 3/\sqrt{\varepsilon}+12 \le 2\sqrt{\kappa_{\mathrm{BHC}}}+12`$ and exact $`\kappa_{\mathrm{BHC}} = (3+2\varepsilon)/\varepsilon`$ |
| **Main Thm 4A** (`P12` Netzer, pp. 18, 21) | `MainTheorem4Spec` (`Statement.lean:454–458`; `P12AndTransverse.lean:440`; `Master.lean:60`) | `∀ ε ∈ (0, 1/2]`: exact $`\kappa_{\mathrm{BHC}} = \varepsilon^{-3}`$; `∀ ε ∈ (0, 1/6], ∀ d`, `InTruncQM d → 1/(2√2 √ε) + 3 ≤ d` and $`\kappa_{\mathrm{BHC}} \le 512(d-3)^6`$ ($`\Omega(\kappa_{\mathrm{BHC}}^{1/6})`$) |
| **Main Thm 4B** (`P5`/`P6`, Eq. (9)–(10), pp. 12–13) | `MainTheorem4Spec` (`Statement.lean:460–477`; `P12AndTransverse.lean:475,1249`; `TransverseDual.lean:434,940`; `Master.lean:60`) | `∀ k ≥ 2` $`\sigma_0=0`$ lift `(P5, k) → (P6, 2k-1)` with factor $`1/4`$; exact $`\mathbb{Q}(\sqrt{2})`$ `ExactRelaxationValue` for `(P5)` $`\omega=2`$ (`p5Eq9Val 2`) and `(P6)` $`\omega=3`$ (`p6Eq10OddVal 3`); exact 9-moment rational strictly-PD dual proving `fSos ≤ fMom ≤ -210177/142281685 < p6Eq10EvenVal 4` (**confirming Baldi–Kočvara's empirical $`\omega \ge 8`$ caveat on p. 13**, not a disproof of Eq. (10)) |
| **Non-Vacuity (`NV1`–`NV5`)** | `NonVacuitySpec` (`Statement.lean:482–503`; `Master.lean:65`) | Universal `-1 ∉ Q_d` across all 10 feasible benchmark families + concrete values for `P1`/`P2`, `P14`, `P10a`/`P11a`/`P13`, `P5`/`P6` |

---

## 4. Specification Sanity Checks (`SpecSanity`) & Implicit Conventions

Every claim below is machine-checked in `PutinarDegree/Master.lean` (`nonVacuity`) or in [`scripts/specification_checks.lean`](scripts/specification_checks.lean) (run in `verify.yml` CI on `main`).

### 4.1 Positive Examples & Negative Trap Counterexamples
- **Invalid certificates & infeasible points rejected (`scripts/specification_checks.lean` §1):** `-1 ∉ Σ²` (`invalid_neg_one_not_sos`), `-1 ∉ Q_d(gP1)` for all `d` (`invalid_neg_one_not_in_qm_p1`), degree-truncation violation `x² ∉ Q_1([x])` (`invalid_degree_truncation_exceeded`), infeasible point `(-1, -1) ∉ S(gP1)` (`invalid_infeasible_point_p1`), `¬ InTruncQM 4 (gP14 (1/2)) fP14` (`invalid_p14_deg4_at_half`), and LICQ breakdown at `ε = 0` for `(P14)` (`invalid_p14_licq_fails_at_eps_zero`).
- **Worked examples & concrete evaluations (`scripts/specification_checks.lean` §2):** `p1ExactVal 2..5 = -1/3, -1/15, -1/35, -1/63`; `bhcCond` at `ε = 1/2` equals `177/16` (`P10a`), `345/8` (`P11a`), `8` (`P13`), and at `ε = 1/6` equals `216` (`P12`); `p5Eq9Val 2 = -(5√2 - 7)/2`, `p6Eq10OddVal 3 = -(5√2 - 7)/8`, and strict `ω = 4` separation `fMom gP6 fP6 4 ≤ -210177/142281685 < p6Eq10EvenVal 4`.

### 4.2 Dual-Definition & Derived Equivalences
- Every degree upper bound pairs direct `InTruncQM B gs f` membership with `sosdeg gs f ≤ B`, and every lower bound pairs `∀ d, InTruncQM d gs f → L ≤ d` with `L ≤ sosdeg gs f`, eliminating `Nat.sInf ∅ = 0` vacuity.
- Every exact relaxation value bundles `ExactRelaxationValue` (primal membership, dual functional attainment, `BddAbove`/`BddBelow`/`Nonempty`, and `fSos = fMom = v`).
- Scale invariance of `bhcCond` under positive constant scaling (`bhcCond_C_mul`, `Base.lean:982`) equates `motzkinEps` / `motzkinScaled` and `robinsonEps` / `robinsonScaled` from first principles.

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
| **`(P6)` even order `ω = 4` strict separation** | Proved: `fSos ≤ fMom ≤ -210177/142281685 < p6Eq10EvenVal 4` (`TransverseDual.lean:940`) | Framed strictly as **confirming Baldi–Kočvara's empirical `ω ≥ 8` caveat** (p. 13), not as a disproof of Eq. (10); all-`ω` Eq. (9)/(10) remains open |
| **Big-`O` / `Θ` / `Ω` asymptotic summaries** | Every explicit non-asymptotic inequality (`4m ≤ 8/√ε + 4`, `1/(3√ε) + 4 ≤ d`, `κ_BHC ∈ [√2/(3ε²), 2/(3ε²)]`, `4m ≤ 2√κ_BHC + 12`, `κ_BHC ≤ 512(d-3)^6`, etc.) is proved with explicit constants | Prose summarizes these explicit inequalities in standard `Θ`/`O`/`Ω` notation |
| **Preliminary exploratory diagnostics** | **Not used** as proof evidence | Preliminary hypothesis discovery used Clarabel SDP, `mpmath`, `numpy`, `scipy`, and `sympy`; all theorems are proved in Lean 4.36.0 and cross-checked in 100% pure-stdlib `verify/verify_putinar_degree.py` (`max_abs_error = 0`) |
| **Four preserved open boundaries** | Explicitly documented in `PutinarDegree/Statement.lean:80–86` | Conjecture 1 general `n`; matching lower bounds for `P10`/`P11`/`P13` and `P12` `Θ(ε⁻¹)`; all-`ω` Eq. (9)/(10) & general Conj. 2 lower bound; Problem 9 Eq. (11) `r_∞` |

---

## 6. Axiom, Isolation & Compiler-Override Guard (`scripts/check_axioms.lean`)

- **Tier 0 (`PutinarDegree.Statement` `.olean` isolation):** Loads `PutinarDegree.Statement` independently via `Lean.importModules` (`trustLevel := 0, loadExts := false`), confirming:
  - `7` direct header imports (`5` explicit `Mathlib.*` lines `L3–L7` plus Lean 4's `2` implicit `Init` entries), **every one** starting with `Init`, `Std`, or `Mathlib`;
  - `3,384` transitive external/toolchain module entries and **0** other `PutinarDegree.*` modules;
  - **`0` non-internal user theorems**, `20` Lean 4 compiler-auxiliary internal theorems (filtered by `isCompilerAuxName`), `0` custom axioms, `66` non-internal declarations, `86` total declarations.
- **Tier 1a (`19` computable `def`s, standard `{propext, Classical.choice, Quot.sound}`):** Asserts `!Lean.isNoncomputable && !info.isUnsafe` across `dot2`, `norm2Sq`, `semialgSet`, `zeroSet`, `IsSOS`, `InTruncQM`, `InTruncQMNoSig0`, `DualCone`, `ExactRelaxationValue`, `IsAdmissibleWith`, `MainTheorem1Spec`, `MainTheorem2Spec`, `MainTheorem3ASpec`, `MainTheorem3BSpec`, `MainTheorem3Spec`, `MainTheorem4Spec`, `NonVacuitySpec`, `PutinarDegreeHeadlineSpec`, and `IsSOS1`.
- **Tier 1b (`0` choice-free discrete `def`s):** Because this is a pure real-algebraic formalization over `ℝ[x, y]`, there are no discrete `Nat`/`Bool` algorithmic definitions; the fail-closed `[propext, Quot.sound]` checker loop is retained in `scripts/check_axioms.lean`.
- **Tier 2 (`69` principal theorems across all 11 proof modules):** Strictly inside `{propext, Classical.choice, Quot.sound}` and `!info.isUnsafe`, covering all `6` headline specification theorems in `PutinarDegree/Master.lean` plus `63` principal theorems across `Base` through `TransverseDual`.
- **Tier 3 (`13`-file compiler-override & `unsafe` source guard):** Strips comments, strings, raw strings, and char literals across all `12` modules + thin barrel `PutinarDegree.lean`, rejecting `unsafe`, `implemented_by`, `csimp`, and attribute `implemented_by`/`extern`/`csimp`.

---

## 7. 12-Module Acyclic Dependency DAG & Synchronized Checksums

All 12 declaration modules are strictly acyclic and stay at or below `1,506` lines each (`0` non-module-system warnings; `PutinarDegree.lean` is a `25`-line / `894`-byte zero-declaration root barrel excluded from `leanchecker`; `Challenge.lean` is `225` lines / `15,310` bytes / `sha256[:16] = 7c4a440104bd31de` and `Solution.lean` is `10` lines / `331` bytes / `sha256[:16] = 91f83f19ce936363`).

| # | Module (`PutinarDegree/`) | Direct Local Imports | Lines | Bytes | `src_thm` | `kernel_thm` | `sha256[:16]` |
| :---: | :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| 0 | `Statement.lean` | *(none — 5 `Mathlib.*` only)* | `515` | `28,733` | `0` | `0` | `a19c355b4e97b5f7` |
| 1 | `Base.lean` | `Statement` | `1,013` | `45,572` | `76` | `89` | `4c1e768ac39908ba` |
| 2 | `Lukacs.lean` | `Base` | `947` | `48,675` | `23` | `23` | `5f646d0f609c8486` |
| 3 | `Chebyshev.lean` | `Lukacs` | `658` | `32,832` | `23` | `23` | `4122726c2ea934cb` |
| 4 | `P1P2.lean` | `Chebyshev` | `1,506` | `83,224` | `30` | `30` | `4d414c560e1a9793` |
| 5 | `P14.lean` | `Chebyshev` | `983` | `54,542` | `13` | `13` | `c7b994b284b255a6` |
| 6 | `MotzkinRobinsonUpper.lean` | `Chebyshev` | `816` | `47,806` | `13` | `13` | `c43652664d9049f5` |
| 7 | `MotzkinRobinson.lean` | `MotzkinRobinsonUpper` | `1,472` | `90,716` | `36` | `36` | `2b6e29f074f374ff` |
| 8 | `P13.lean` | `Chebyshev` | `822` | `43,336` | `11` | `11` | `dd2fada5dbb0ecab` |
| 9 | `P12AndTransverse.lean` | `Chebyshev` | `1,259` | `68,634` | `30` | `30` | `5dbb2a88c9ff0c84` |
| 10 | `TransverseDual.lean` | `P12AndTransverse` | `1,062` | `66,229` | `26` | `26` | `2efa83c5a45ba31b` |
| 11 | `Master.lean` | `Statement`, `Base`, `P1P2`, `P14`, `MotzkinRobinson`, `P13`, `TransverseDual` | `89` | `4,459` | `6` | `6` | `5e4da1dcc29529ad` |
| — | **Total (12 declaration modules)** | — | **`11,142`** | **`614,758`** | **`287`** | **`300`** | — |
| — | `PutinarDegree.lean` (thin barrel) | all 12 modules | `25` | `894` | `0` | `0` | `7b0d101b41380edd` |
| — | **Total (13 exported `.lean` files)** | — | **`11,167`** | **`615,652`** | **`287`** | **`300`** | — |

*(Across all 12 declaration modules, total kernel declarations are `1,132` = `397` non-internal + `721` internal compiler-auxiliary theorems + `14` internal non-theorem auxiliaries.)*
