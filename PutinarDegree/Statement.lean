module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Basic

/-!
# Quantitative Degree Bounds and Exact Moment-SOS Relaxations in Putinar's Positivstellensatz
## Module 0: Proof-Free Formal Specification (`PutinarDegree/Statement.lean`)

This single proof-free specification module isolates every mathematical definition and
headline theorem statement for this formalization, resolving multiple open conjectures and
problems of:

- Lorenzo Baldi and Michal Kočvara,
  *"Conjectures in Real Algebra and Polynomial Optimization through High Precision
  Semidefinite Programming"*,
  `arXiv:2612.07255v1` (`[math.OC]`, cross `math.AG`, `math.NA`, 4 Dec 2026;
  rendered PDF 28 pp., `sha256[:16] = 66ad47c9f8567e23`).

It uses **Mathlib-only imports** and contains **zero** local imports and **zero** proofs
(`theorem` / `lemma` / `example` / `by` count = `0`), verified via
fail-closed Tier 0 `.olean` isolation in `scripts/check_axioms.lean`. Every top-level `: Prop` specification
is proved verbatim in `PutinarDegree/Master.lean`.

### Rendered Source Conventions (`arXiv:2612.07255v1` pp. 4–10, 12–13, 17–24)

- **Bivariate real polynomials:** `Poly2 := MvPolynomial (Fin 2) ℝ` with coordinates
  `X₀ = x`, `X₁ = y`, total degree `MvPolynomial.totalDegree`, formal partial derivatives
  `MvPolynomial.pderiv`, and monomial `ℓ₁`-norm `‖f‖₁ = ∑_α |coeff_α(f)|`.
- **Truncated quadratic module `Q_d(g)` (`p. 4`):**
  `Q_d(g) = { σ₀ + ∑_i σᵢ gᵢ | σ₀, σᵢ ∈ Σ², deg(σ₀) ≤ d, deg(σᵢ gᵢ) ≤ d }`.
  Every degree upper bound is stated directly as `InTruncQM B gs f` (no `Nat.sInf ∅ = 0`
  vacuity), every lower bound as `∀ d, InTruncQM d gs f → L ≤ d`, and unboundedness as
  `∀ d, ∃ ε ∈ (0, 1/2], ¬ InTruncQM d gs (f ε)`.
- **Moment-SOS hierarchy (`Sec. 2.2`, `pp. 5–6`):**
  `fSos gs f ω = sSup { ϑ | f - ϑ ∈ Q_{2ω}(g) }`,
  `fMom gs f ω = sInf { L(f) | L ∈ Q_{2ω}(g)^∨, L(1) = 1 }`.
  Every exact value theorem bundles primal attainment, dual attainment, `BddAbove`,
  `BddBelow`, `Nonempty`, and `fSos = fMom = v`.
- **First-principles BHC conditioning (`Def. 1`, `pp. 4–5`):**
  Defined directly from `Z = { z ∈ S(g) | f(z) = 0 }`, active constraints `I_z`,
  admissible linearly independent subsets `J ⊆ I_z` with positive KKT multipliers `λ_j > 0`,
  `β_LICQ(J) = σ_min(A_J)` (variational infimum over unit `u`),
  `β_SC(J) = min_{j ∈ J} λ_j / ‖f‖₁`,
  `β_SOSC(J) = λ_min(H_J) / ‖f‖₁` (Rayleigh-Ritz infimum over unit `w ∈ ker A_Jᵀ`),
  `β_slack(z) = min_{i ∉ I_z} g_i(z)` (with empty-set infimum `= +∞` in `EReal`),
  `β_BHC = min { 1, min_{z ∈ Z} max_{J ∈ J_z} min { β_LICQ, β_SC, β_SOSC, β_slack } }`
  (`max_∅ = 0`), and `κ_BHC = β_BHC⁻¹`.

### Headline Results Specified Here (Proved Verbatim in `PutinarDegree/Master.lean`)

1. **`MainTheorem1Spec` (Singular Minimizers `P1` & `P2`, Eq. (7)):**
   For every `ω ≥ 2`, zero duality gap and exact closed form
   `f_{sos,ω} = f_{mom,ω} = -1 / ((2ω - 3)(2ω - 1))` for both `(P1)` and `(P2)`.
2. **`MainTheorem2Spec` (LICQ Degeneration `P14`, Conjecture 3 Complete Resolution):**
   For every `ε ∈ (0, 1/2]`, exact two-sided Putinar degree
   `1 / (3 √ε) + 4 ≤ d` (for all valid `d`) and `InTruncQM (4 * ⌈2 / √ε⌉) (gP14 ε) (-x)`
   with `4 * ⌈2 / √ε⌉ ≤ 8 / √ε + 4`, plus exact first-principles `β_BHC` / `κ_BHC`,
   establishing `sosdeg = Θ(κ_BHC^{1/4})` (exact optimality of `a = 1/4` in Conjecture 3).
3. **`MainTheorem3Spec` (All 6 SOSC Families `P10a-c`, `P11a-c` + SC `P13` Zero-Log):**
   - **(3A)** Effective Putinar degree `O(ε⁻¹) = O(κ_BHC^{1/4})` for all six SOSC problems
     `(P10a)-(P10c)` (Motzkin) and `(P11a)-(P11c)` (Robinson), first-principles exact
     `κ_BHC` formulas, and rigorous unboundedness `∀ d, ∃ ε ∈ (0, 1/2], ¬ InTruncQM d`.
   - **(3B)** Zero-logarithm effective bound `4 * max 3 ⌈3 / (4 √ε)⌉ ≤ 3 / √ε + 12`
     (`≤ 2 √κ_BHC + 12`) for `(P13)` on all `ε ∈ (0, 1]`, plus exact `κ_BHC = (3 + 2ε) / ε`.
4. **`MainTheorem4Spec` (`P12` Quantitative Lower Bound + `P5 → P6` Transverse Lift & Separation):**
   - **(4A)** First-principles `κ_BHC = ε⁻³` on `(0, 1/2]` and quantitative lower bound
     `d ≥ 1 / (2 √2 √ε) + 3 = Ω(κ_BHC^{1/6})` on `(0, 1/6]` for Netzer's `(P12)`.
   - **(4B)** All-`k ≥ 2` `σ₀ = 0` structural lift `(P5, k) → (P6, 2k - 1)` with factor `1/4`;
     exact `Q(√2)` certification for `(P5)` at `ω = 2` (Eq. (9)) and `(P6)` at `ω = 3` (Eq. (10));
     and exact rational dual separating `(P6)` at even `ω = 4` strictly below Eq. (10).
5. **`NonVacuitySpec` (`NV1`–`NV5`):**
   Universal `-1 ∉ Q_d` non-triviality across all feasible sets plus concrete evaluations.

### Explicitly Preserved Open Boundaries (Never Overclaimed)

- General qualitative uniform bound `Φ_g` of Conjecture 1 (`conj:qualitative`) for arbitrary `n`.
- Matching `Ω(ε⁻¹)` lower bounds for `P10`/`P11`, `Ω(ε⁻¹/²)` for `P13`, and tightening `P12`
  from `Ω(ε⁻¹/²)` (`Ω(κ_BHC^{1/6})`) to `Θ(ε⁻¹)` (`Θ(κ_BHC^{1/3})`).
- All-`ω` closed forms for `(P5)` Eq. (9) (`ω ≥ 3`) and `(P6)` Eq. (10) (including the
  even-`ω` transition `ω = 6 → 8`), and general Conjecture 2 lower bound `Ω(ε⁻¹/⁴)`.
- Problem 9 (`Eq. (11)`) geometric convergence factor `r_∞ = (3 + 2 √2) / 1600`.
- Prior work separated: Stengle `(P3)` (proved in Henrion 2026, `arXiv:2512.19141`) is excluded.
-/

@[expose] public section

namespace PutinarDegree

open Finset

/-! ### 1. Bivariate Polynomials, Sums of Squares, and Truncated Quadratic Modules -/

/-- Bivariate real polynomials `ℝ[x, y]`. -/
abbrev Poly2 : Type := MvPolynomial (Fin 2) ℝ

/-- Coordinate indeterminate `x = X 0`. -/
noncomputable def X₀ : Poly2 := MvPolynomial.X 0

/-- Coordinate indeterminate `y = X 1`. -/
noncomputable def X₁ : Poly2 := MvPolynomial.X 1

/-- Evaluation of a bivariate polynomial at `z : Fin 2 → ℝ`. -/
noncomputable def eval2 (z : Fin 2 → ℝ) (p : Poly2) : ℝ :=
  MvPolynomial.eval z p

/-- Basic closed semialgebraic set `S(g) = { z ∈ ℝ² | ∀ gᵢ ∈ gs, gᵢ(z) ≥ 0 }`. -/
def semialgSet (gs : List Poly2) : Set (Fin 2 → ℝ) :=
  { z | ∀ g ∈ gs, 0 ≤ eval2 z g }

/-- Zero set `Z = { z ∈ S(g) | f(z) = 0 }`. -/
def zeroSet (f : Poly2) (gs : List Poly2) : Set (Fin 2 → ℝ) :=
  { z | z ∈ semialgSet gs ∧ eval2 z f = 0 }

/-- Monomial `ℓ₁`-norm `‖f‖₁ = ∑_α |coeff_α(f)|` (`arXiv:2612.07255v1`, p. 4 & Table 13). -/
noncomputable def polyL1Norm (f : Poly2) : ℝ :=
  f.support.sum fun α => |f.coeff α|

/-- Sum-of-squares cone `Σ² ⊂ ℝ[x, y]`. -/
def IsSOS (s : Poly2) : Prop :=
  ∃ ps : List Poly2, s = (ps.map fun p => p ^ 2).sum

/-- Truncated quadratic module `Q_d(g)` of total degree at most `d`
    (`arXiv:2612.07255v1`, p. 4, with `g₀ := 1`). -/
def InTruncQM (d : ℕ) (gs : List Poly2) (f : Poly2) : Prop :=
  ∃ (σ₀ : Poly2) (σs : Fin gs.length → Poly2),
    IsSOS σ₀ ∧
    σ₀.totalDegree ≤ d ∧
    (∀ i : Fin gs.length, IsSOS (σs i) ∧ (σs i * gs.get i).totalDegree ≤ d) ∧
    f = σ₀ + ∑ i : Fin gs.length, σs i * gs.get i

/-- Restricted truncated quadratic module with zero free SOS term (`σ₀ = 0`),
    used for the exact all-`k` structural lift `(P5, k) → (P6, 2k - 1)`. -/
def InTruncQMNoSig0 (d : ℕ) (gs : List Poly2) (f : Poly2) : Prop :=
  ∃ σs : Fin gs.length → Poly2,
    (∀ i : Fin gs.length, IsSOS (σs i) ∧ (σs i * gs.get i).totalDegree ≤ d) ∧
    f = ∑ i : Fin gs.length, σs i * gs.get i

/-- Putinar sum-of-squares degree `sosdeg_g(f) = min { d ∈ ℕ | f ∈ Q_d(g) }`
    (`arXiv:2612.07255v1`, p. 4). Headline bounds always pair this with direct
    `InTruncQM` membership / non-membership to prevent `Nat.sInf ∅ = 0` vacuity. -/
noncomputable def sosdeg (gs : List Poly2) (f : Poly2) : ℕ :=
  sInf { d : ℕ | InTruncQM d gs f }

/-- Dual convex cone `Q_d(g)^∨` of real linear functionals nonnegative on `Q_d(g)`
    (`arXiv:2612.07255v1`, Sec. 2.2, p. 5). -/
def DualCone (d : ℕ) (gs : List Poly2) (L : Poly2 →ₗ[ℝ] ℝ) : Prop :=
  ∀ q : Poly2, InTruncQM d gs q → 0 ≤ L q

/-- Order-`ω` SOS relaxation lower bound `f_{sos, ω}` (`arXiv:2612.07255v1`, p. 5). -/
noncomputable def fSos (gs : List Poly2) (f : Poly2) (ω : ℕ) : ℝ :=
  sSup { ϑ : ℝ | InTruncQM (2 * ω) gs (f - MvPolynomial.C ϑ) }

/-- Order-`ω` moment relaxation lower bound `f_{mom, ω}` (`arXiv:2612.07255v1`, p. 5). -/
noncomputable def fMom (gs : List Poly2) (f : Poly2) (ω : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ L : Poly2 →ₗ[ℝ] ℝ, DualCone (2 * ω) gs L ∧ L 1 = 1 ∧ L f = r }

/-- Non-vacuous exact relaxation value certificate: bundles explicit primal attainment,
    explicit dual attainment, boundedness, nonemptiness, and zero duality gap `fSos = fMom = v`. -/
def ExactRelaxationValue (gs : List Poly2) (f : Poly2) (ω : ℕ) (v : ℝ) : Prop :=
  InTruncQM (2 * ω) gs (f - MvPolynomial.C v) ∧
  (∃ L : Poly2 →ₗ[ℝ] ℝ, DualCone (2 * ω) gs L ∧ L 1 = 1 ∧ L f = v) ∧
  BddAbove { ϑ : ℝ | InTruncQM (2 * ω) gs (f - MvPolynomial.C ϑ) } ∧
  ({ ϑ : ℝ | InTruncQM (2 * ω) gs (f - MvPolynomial.C ϑ) }).Nonempty ∧
  BddBelow { r : ℝ | ∃ L : Poly2 →ₗ[ℝ] ℝ, DualCone (2 * ω) gs L ∧ L 1 = 1 ∧ L f = r } ∧
  ({ r : ℝ | ∃ L : Poly2 →ₗ[ℝ] ℝ, DualCone (2 * ω) gs L ∧ L 1 = 1 ∧ L f = r }).Nonempty ∧
  fSos gs f ω = v ∧
  fMom gs f ω = v

/-! ### 2. First-Principles Boundary Hessian Condition (BHC) Conditioning (`pp. 4–5`) -/

/-- Formal gradient `∇p(z) ∈ ℝ²` of a bivariate polynomial `p` at `z`. -/
noncomputable def grad2 (p : Poly2) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun k => eval2 z (MvPolynomial.pderiv k p)

/-- Formal Hessian matrix `∇²p(z) ∈ ℝ^{2×2}` of a bivariate polynomial `p` at `z`. -/
noncomputable def hess2 (p : Poly2) (z : Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun i j => eval2 z (MvPolynomial.pderiv i (MvPolynomial.pderiv j p))

/-- Euclidean inner product on `ℝ²`. -/
def dot2 (u v : Fin 2 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- Squared Euclidean norm `‖u‖₂²` on `ℝ²`. -/
def norm2Sq (u : Fin 2 → ℝ) : ℝ :=
  u 0 ^ 2 + u 1 ^ 2

/-- Hessian quadratic form `wᵀ ∇²p(z) w`. -/
noncomputable def hessQuad (p : Poly2) (z w : Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, w i * hess2 p z i j * w j

/-- Lagrangian polynomial `L(x, y) = f - ∑_{j ∈ J} λ_j g_j`. -/
noncomputable def lagrangian (f : Poly2) (gs : List Poly2)
    (J : Finset (Fin gs.length)) (lam : Fin gs.length → ℝ) : Poly2 :=
  f - ∑ j ∈ J, MvPolynomial.C (lam j) * gs.get j

/-- Admissible active constraint subset `J ⊆ I_z` together with its (necessarily unique)
    strictly positive KKT multiplier vector `λ` (`arXiv:2612.07255v1`, Def. 1 & p. 4). -/
def IsAdmissibleWith (f : Poly2) (gs : List Poly2) (z : Fin 2 → ℝ)
    (J : Finset (Fin gs.length)) (lam : Fin gs.length → ℝ) : Prop :=
  (∀ j ∈ J, eval2 z (gs.get j) = 0) ∧
  (∀ u : Fin gs.length → ℝ,
    (∀ k : Fin 2, ∑ j ∈ J, u j * grad2 (gs.get j) z k = 0) → ∀ j ∈ J, u j = 0) ∧
  (∀ j ∈ J, 0 < lam j) ∧
  (∀ j, j ∉ J → lam j = 0) ∧
  (∀ k : Fin 2, grad2 f z k = ∑ j ∈ J, lam j * grad2 (gs.get j) z k)

/-- `β_LICQ(J) = σ_min(A_J)` as variational infimum `inf_{‖u‖₂ = 1} ‖A_J u‖₂` in `EReal`
    (automatically `+∞` when `J = ∅`). -/
noncomputable def betaLICQ (gs : List Poly2) (z : Fin 2 → ℝ)
    (J : Finset (Fin gs.length)) : EReal :=
  sInf { r : EReal | ∃ u : Fin gs.length → ℝ,
    (∑ j ∈ J, u j ^ 2 = 1) ∧
    r = (Real.sqrt (norm2Sq fun k => ∑ j ∈ J, u j * grad2 (gs.get j) z k) : EReal) }

/-- `β_SC(J) = min_{j ∈ J} λ_j(J) / ‖f‖₁` in `EReal` (automatically `+∞` when `J = ∅`). -/
noncomputable def betaSC (f : Poly2) (gs : List Poly2)
    (J : Finset (Fin gs.length)) (lam : Fin gs.length → ℝ) : EReal :=
  sInf { r : EReal | ∃ j ∈ J, r = ((lam j / polyL1Norm f : ℝ) : EReal) }

/-- `β_SOSC(J) = λ_min(H_J) / ‖f‖₁` as Rayleigh-Ritz infimum over unit vectors
    `w ∈ ker(A_Jᵀ)` in `EReal` (automatically `+∞` when `ker(A_Jᵀ) = {0}`). -/
noncomputable def betaSOSC (f : Poly2) (gs : List Poly2) (z : Fin 2 → ℝ)
    (J : Finset (Fin gs.length)) (lam : Fin gs.length → ℝ) : EReal :=
  sInf { r : EReal | ∃ w : Fin 2 → ℝ,
    norm2Sq w = 1 ∧
    (∀ j ∈ J, dot2 (grad2 (gs.get j) z) w = 0) ∧
    r = ((hessQuad (lagrangian f gs J lam) z w / polyL1Norm f : ℝ) : EReal) }

/-- `β_slack(z) = min_{i ∉ I_z} g_i(z)` in `EReal` (automatically `+∞` when all `g_i` are active). -/
noncomputable def betaSlack (gs : List Poly2) (z : Fin 2 → ℝ) : EReal :=
  sInf { r : EReal | ∃ i : Fin gs.length,
    eval2 z (gs.get i) ≠ 0 ∧ r = ((eval2 z (gs.get i) : ℝ) : EReal) }

/-- Combined BHC margin for an admissible pair `(J, λ)` at `z`. -/
noncomputable def betaPair (f : Poly2) (gs : List Poly2) (z : Fin 2 → ℝ)
    (J : Finset (Fin gs.length)) (lam : Fin gs.length → ℝ) : EReal :=
  min (betaLICQ gs z J)
    (min (betaSC f gs J lam) (min (betaSOSC f gs z J lam) (betaSlack gs z)))

/-- Pointwise BHC margin `max_{J ∈ J_z} betaPair(J)` with convention `max_∅ = 0`. -/
noncomputable def bhcPointMargin (f : Poly2) (gs : List Poly2) (z : Fin 2 → ℝ) : EReal :=
  open Classical in
  if ∃ J lam, IsAdmissibleWith f gs z J lam then
    sSup { r : EReal | ∃ J lam, IsAdmissibleWith f gs z J lam ∧ r = betaPair f gs z J lam }
  else
    0

/-- Global BHC margin `β_BHC(f; g) = min { 1, min_{z ∈ Z} bhcPointMargin(z) }` in `EReal`. -/
noncomputable def bhcMarginEReal (f : Poly2) (gs : List Poly2) : EReal :=
  min (1 : EReal) (sInf { r : EReal | ∃ z ∈ zeroSet f gs, r = bhcPointMargin f gs z })

/-- Real-valued BHC margin `β_BHC(f; g)`. -/
noncomputable def bhcMargin (f : Poly2) (gs : List Poly2) : ℝ :=
  (bhcMarginEReal f gs).toReal

/-- BHC conditioning number `κ_BHC(f; g) = 1 / β_BHC(f; g)` (`arXiv:2612.07255v1`, p. 5). -/
noncomputable def bhcCond (f : Poly2) (gs : List Poly2) : ℝ :=
  (bhcMargin f gs)⁻¹

/-! ### 3. Benchmark Polynomial Optimization Problems (`arXiv:2612.07255v1`) -/

/-- Problem 1 (`p1`, p. 8): `min x` s.t. `x³ - y² ≥ 0`, `1 - x² - y² ≥ 0`. -/
noncomputable def fP1 : Poly2 := X₀
noncomputable def gP1 : List Poly2 := [X₀ ^ 3 - X₁ ^ 2, 1 - X₀ ^ 2 - X₁ ^ 2]

/-- Problem 2 (`p2`, p. 9): `min x` s.t. `x³ - y² ≥ 0`, `1 - x ≥ 0`. -/
noncomputable def fP2 : Poly2 := X₀
noncomputable def gP2 : List Poly2 := [X₀ ^ 3 - X₁ ^ 2, 1 - X₀]

/-- Conjectured exact relaxation value Eq. (7) (`eq:p1exact`, p. 10) for `(P1)` and `(P2)`. -/
noncomputable def p1ExactVal (ω : ℕ) : ℝ :=
  -(1 : ℝ) / ((2 * (ω : ℝ) - 3) * (2 * (ω : ℝ) - 1))

/-- Problem 5 (`p5`, p. 12): `min (1 - x)(1 - y)` on `[-1, 1]²`. -/
noncomputable def fP5 : Poly2 := (1 - X₀) * (1 - X₁)
noncomputable def gP5 : List Poly2 := [1 - X₀, 1 + X₀, 1 - X₁, 1 + X₁]

/-- Problem 6 (`p6`, p. 13): `min (1 - x²)(1 - y²)` on `1 - x² ≥ 0`, `1 - y² ≥ 0`. -/
noncomputable def fP6 : Poly2 := (1 - X₀ ^ 2) * (1 - X₁ ^ 2)
noncomputable def gP6 : List Poly2 := [1 - X₀ ^ 2, 1 - X₁ ^ 2]

/-- Conjectured Eq. (9) formula (`eq:ds4exact`, p. 12) for `(P5)`. -/
noncomputable def p5Eq9Val (ω : ℕ) : ℝ :=
  let β : ℝ := Real.sqrt 2 - 1;
  -(β ^ 4) / (((ω : ℝ) - 1) ^ 2 * (((ω : ℝ) - 1) ^ 2 - β ^ 2))

/-- Conjectured Eq. (10) formula (`eq:ds1exact`, p. 13) for `(P6)`, odd-`ω` branch (`c = 1`). -/
noncomputable def p6Eq10OddVal (ω : ℕ) : ℝ :=
  let α : ℝ := 2 * (Real.sqrt 2 - 1);
  -(α ^ 4 / 4) / (((ω : ℝ) - 1) ^ 2 * (((ω : ℝ) - 1) ^ 2 - α ^ 2))

/-- Conjectured Eq. (10) formula (`eq:ds1exact`, p. 13) for `(P6)`, even-`ω` branch (`c = α`). -/
noncomputable def p6Eq10EvenVal (ω : ℕ) : ℝ :=
  let α : ℝ := 2 * (Real.sqrt 2 - 1);
  -(α ^ 4 / 4) / (((ω : ℝ) - α) ^ 2 * (((ω : ℝ) - α) ^ 2 - α ^ 2))

/-- Classic Motzkin polynomial `M(x, y) = x⁴ y² + x² y⁴ + 1 - 3 x² y²` (`p10`, p. 17). -/
noncomputable def motzkinPoly : Poly2 :=
  X₀ ^ 4 * X₁ ^ 2 + X₀ ^ 2 * X₁ ^ 4 + 1 - 3 * X₀ ^ 2 * X₁ ^ 2

/-- Scaled Motzkin family `f^{(ε)}(x, y) = ε⁶ M(x/ε, y/ε)` (`Sec. 5.2`, p. 19). -/
noncomputable def motzkinScaled (ε : ℝ) : Poly2 :=
  X₀ ^ 4 * X₁ ^ 2 + X₀ ^ 2 * X₁ ^ 4 - MvPolynomial.C (3 * ε ^ 2) * X₀ ^ 2 * X₁ ^ 2 +
    MvPolynomial.C (ε ^ 6)

/-- Unnormalized Motzkin family `M^{(ε)}(x, y) = M(x/ε, y/ε)` (`p10`, p. 17). -/
noncomputable def motzkinEps (ε : ℝ) : Poly2 :=
  MvPolynomial.C ((ε ^ 6)⁻¹) * motzkinScaled ε

/-- Classic Robinson polynomial `R(x, y)` (`p11`, p. 17). -/
noncomputable def robinsonPoly : Poly2 :=
  X₀ ^ 6 + X₁ ^ 6 + 1 -
    (X₀ ^ 4 * X₁ ^ 2 + X₀ ^ 4 + X₀ ^ 2 * X₁ ^ 4 + X₁ ^ 4 + X₀ ^ 2 + X₁ ^ 2) +
    3 * X₀ ^ 2 * X₁ ^ 2

/-- Scaled Robinson family `f^{(ε)}(x, y) = ε⁶ R(x/ε, y/ε)` (`Sec. 5.2`, p. 20). -/
noncomputable def robinsonScaled (ε : ℝ) : Poly2 :=
  X₀ ^ 6 + X₁ ^ 6 + MvPolynomial.C (ε ^ 6) -
    (X₀ ^ 4 * X₁ ^ 2 + X₀ ^ 2 * X₁ ^ 4) -
    MvPolynomial.C (ε ^ 2) * (X₀ ^ 4 + X₁ ^ 4) -
    MvPolynomial.C (ε ^ 4) * (X₀ ^ 2 + X₁ ^ 2) +
    MvPolynomial.C (3 * ε ^ 2) * X₀ ^ 2 * X₁ ^ 2

/-- Unnormalized Robinson family `R^{(ε)}(x, y) = R(x/ε, y/ε)` (`p11`, p. 17). -/
noncomputable def robinsonEps (ε : ℝ) : Poly2 :=
  MvPolynomial.C ((ε ^ 6)⁻¹) * robinsonScaled ε

/-- Constraint families `(a)`, `(b)`, `(c)` for Problems 10 & 11 (`pp. 17–18`). -/
noncomputable def gDisk : List Poly2 := [1 - X₀ ^ 2 - X₁ ^ 2]
noncomputable def gSquare : List Poly2 := [1 - X₀ ^ 2, 1 - X₁ ^ 2]
noncomputable def gSquareProd : List Poly2 :=
  [1 - X₀ ^ 2, 1 - X₁ ^ 2, (1 - X₀ ^ 2) * (1 - X₁ ^ 2)]

/-- Problem 12 (`p12`, p. 18, Netzer): `min y - 3ε² x + 2ε³` on `y - x³, x + 1, y, 1 - y ≥ 0`. -/
noncomputable def fP12 (ε : ℝ) : Poly2 :=
  X₁ - MvPolynomial.C (3 * ε ^ 2) * X₀ + MvPolynomial.C (2 * ε ^ 3)
noncomputable def gP12 : List Poly2 := [X₁ - X₀ ^ 3, X₀ + 1, X₁, 1 - X₁]

/-- Problem 13 (`p13`, p. 18, SC): `min xy + x³ + y³ + ε(x + y)` on quarter disk. -/
noncomputable def fP13 (ε : ℝ) : Poly2 :=
  X₀ * X₁ + X₀ ^ 3 + X₁ ^ 3 + MvPolynomial.C ε * (X₀ + X₁)
noncomputable def gP13 : List Poly2 := [X₀, X₁, 1 - X₀ ^ 2 - X₁ ^ 2]

/-- Problem 14 (`p14`, p. 18, LICQ): `min -x` s.t. `-x³ - y - 3ε² x, y, 1 - x² - y² ≥ 0`. -/
noncomputable def fP14 : Poly2 := -X₀
noncomputable def gP14 (ε : ℝ) : List Poly2 :=
  [-X₀ ^ 3 - X₁ - MvPolynomial.C (3 * ε ^ 2) * X₀, X₁, 1 - X₀ ^ 2 - X₁ ^ 2]

/-! ### 4. Headline Theorem Specifications (Proved Verbatim in `PutinarDegree/Master.lean`) -/

/-- **Main Theorem 1 (`P1` & `P2`, Eq. (7)):**
    For every integer `ω ≥ 2`, both `(P1)` and `(P2)` have zero duality gap and exact
    moment-SOS relaxation value `-1 / ((2ω - 3)(2ω - 1))`. -/
def MainTheorem1Spec : Prop :=
  ∀ ω : ℕ, 2 ≤ ω →
    ExactRelaxationValue gP1 fP1 ω (p1ExactVal ω) ∧
    ExactRelaxationValue gP2 fP2 ω (p1ExactVal ω)

/-- **Main Theorem 2 (`P14`, Complete Two-Sided Resolution of Conjecture 3 for LICQ):**
    For every `ε ∈ (0, 1/2]`:
    (a) explicit upper bound `InTruncQM (4 * ⌈2 / √ε⌉) (gP14 ε) (-x)` with
        `4 * ⌈2 / √ε⌉ ≤ 8 / √ε + 4`;
    (b) quantitative lower bound `1 / (3 √ε) + 4 ≤ d` for every `d` with `InTruncQM d`;
    (c) first-principles exact `β_BHC`, `κ_BHC`, and two-sided `κ_BHC ∈ [√2/(3ε²), 2/(3ε²)]`;
    (d) matching two-sided Conjecture 3 bounds `Θ(κ_BHC^{1/4})` proving optimality of `a = 1/4`. -/
def MainTheorem2Spec : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    let m : ℕ := Nat.ceil (2 / Real.sqrt ε)
    InTruncQM (4 * m) (gP14 ε) fP14 ∧
    sosdeg (gP14 ε) fP14 ≤ 4 * m ∧
    (4 * m : ℝ) ≤ 8 / Real.sqrt ε + 4 ∧
    (∀ d : ℕ, InTruncQM d (gP14 ε) fP14 → 1 / (3 * Real.sqrt ε) + 4 ≤ (d : ℝ)) ∧
    1 / (3 * Real.sqrt ε) + 4 ≤ (sosdeg (gP14 ε) fP14 : ℝ) ∧
    bhcMargin fP14 (gP14 ε) = Real.sqrt ((2 + 9 * ε ^ 4 - Real.sqrt (4 + 81 * ε ^ 8)) / 2) ∧
    bhcCond fP14 (gP14 ε) = Real.sqrt ((2 + 9 * ε ^ 4 + Real.sqrt (4 + 81 * ε ^ 8)) / (18 * ε ^ 4)) ∧
    Real.sqrt 2 / (3 * ε ^ 2) ≤ bhcCond fP14 (gP14 ε) ∧
    bhcCond fP14 (gP14 ε) ≤ 2 / (3 * ε ^ 2) ∧
    (4 * m : ℝ) ≤ 10 * Real.sqrt (Real.sqrt (bhcCond fP14 (gP14 ε))) + 4 ∧
    (∀ d : ℕ, InTruncQM d (gP14 ε) fP14 →
      (1 / 3 : ℝ) * Real.sqrt (Real.sqrt (bhcCond fP14 (gP14 ε))) + 4 ≤ (d : ℝ))

/-- **Main Theorem 3A (All Six SOSC Families `P10a-c` & `P11a-c` + Unboundedness):**
    Effective `O(ε⁻¹) = O(κ_BHC^{1/4})` upper bounds and exact first-principles `κ_BHC`
    for all six Motzkin and Robinson problems on `ε ∈ (0, 1/2]`, plus rigorous
    unboundedness of `sosdeg` as `ε → 0⁺` for every one of the six families. -/
def MainTheorem3ASpec : Prop :=
  (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    let kMa : ℕ := Nat.ceil (1 / (Real.sqrt 2 * ε))
    let kMb : ℕ := Nat.ceil (1 / ε)
    let kRa : ℕ := Nat.ceil (1 / ε)
    let kRb : ℕ := Nat.ceil (Real.sqrt 2 / ε)
    let κM : ℝ := (2 + 3 * ε ^ 2 + ε ^ 6) / (4 * ε ^ 4)
    let κR : ℝ := (4 + 5 * ε ^ 2 + 2 * ε ^ 4 + ε ^ 6) / (2 * ε ^ 4)
    -- Motzkin (a), (b), (c)
    InTruncQM (8 * kMa + 4) gDisk (motzkinEps ε) ∧
    InTruncQM (8 * kMa + 4) gDisk (motzkinScaled ε) ∧
    (8 * kMa + 4 : ℝ) ≤ 6 / ε + 12 ∧
    (8 * kMa + 4 : ℝ) ≤ 10 * Real.sqrt (Real.sqrt κM) + 12 ∧
    (∀ gs ∈ ([gSquare, gSquareProd] : List (List Poly2)),
      InTruncQM (8 * kMb + 4) gs (motzkinEps ε) ∧
      InTruncQM (8 * kMb + 4) gs (motzkinScaled ε)) ∧
    (8 * kMb + 4 : ℝ) ≤ 8 / ε + 12 ∧
    (8 * kMb + 4 : ℝ) ≤ 10 * Real.sqrt (Real.sqrt κM) + 12 ∧
    (∀ gs ∈ ([gDisk, gSquare, gSquareProd] : List (List Poly2)),
      bhcCond (motzkinEps ε) gs = κM ∧ bhcCond (motzkinScaled ε) gs = κM) ∧
    -- Robinson (a), (b), (c)
    InTruncQM (8 * kRa + 8) gDisk (robinsonEps ε) ∧
    InTruncQM (8 * kRa + 8) gDisk (robinsonScaled ε) ∧
    (8 * kRa + 8 : ℝ) ≤ 8 / ε + 16 ∧
    (8 * kRa + 8 : ℝ) ≤ 10 * Real.sqrt (Real.sqrt κR) + 16 ∧
    (∀ gs ∈ ([gSquare, gSquareProd] : List (List Poly2)),
      InTruncQM (8 * kRb + 8) gs (robinsonEps ε) ∧
      InTruncQM (8 * kRb + 8) gs (robinsonScaled ε)) ∧
    (8 * kRb + 8 : ℝ) ≤ 12 / ε + 16 ∧
    (8 * kRb + 8 : ℝ) ≤ 10 * Real.sqrt (Real.sqrt κR) + 16 ∧
    (∀ gs ∈ ([gDisk, gSquare, gSquareProd] : List (List Poly2)),
      bhcCond (robinsonEps ε) gs = κR ∧ bhcCond (robinsonScaled ε) gs = κR)) ∧
  -- Rigorous unboundedness across all six SOSC families
  (∀ d : ℕ, ∀ gs ∈ ([gDisk, gSquare, gSquareProd] : List (List Poly2)),
    (∃ ε ∈ Set.Ioc (0 : ℝ) (1 / 2), ¬ InTruncQM d gs (motzkinEps ε)) ∧
    (∃ ε ∈ Set.Ioc (0 : ℝ) (1 / 2), ¬ InTruncQM d gs (robinsonEps ε)))

/-- **Main Theorem 3B (Problem 13, SC Degeneration — Zero-Logarithm `O(κ_BHC^{1/2})` Bound):**
    For every `ε ∈ (0, 1]`, `InTruncQM (4 * m) gP13 (fP13 ε)` holds with
    `m = max 3 ⌈3 / (4 √ε)⌉`, degree `≤ 3 / √ε + 12 ≤ 2 √κ_BHC + 12`, and exact
    first-principles `κ_BHC = (3 + 2ε) / ε`. -/
def MainTheorem3BSpec : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    let m : ℕ := max 3 (Nat.ceil (3 / (4 * Real.sqrt ε)))
    InTruncQM (4 * m) gP13 (fP13 ε) ∧
    sosdeg gP13 (fP13 ε) ≤ 4 * m ∧
    (4 * m : ℝ) ≤ 3 / Real.sqrt ε + 12 ∧
    bhcMargin (fP13 ε) gP13 = ε / (3 + 2 * ε) ∧
    bhcCond (fP13 ε) gP13 = (3 + 2 * ε) / ε ∧
    (4 * m : ℝ) ≤ 2 * Real.sqrt (bhcCond (fP13 ε) gP13) + 12

/-- Combined Main Theorem 3 specification (`3A` + `3B`). -/
def MainTheorem3Spec : Prop :=
  MainTheorem3ASpec ∧ MainTheorem3BSpec

/-- **Main Theorem 4 (`P12` Quantitative Lower Bound + `P5 → P6` Lift & Base-Order Exactness):**
    - **(4A)** Netzer `(P12)`: exact first-principles `κ_BHC = ε⁻³` on `(0, 1/2]` and lower bound
      `d ≥ 1 / (2 √2 √ε) + 3 = Ω(κ_BHC^{1/6})` on `(0, 1/6]`.
    - **(4B)** Transverse intersections `(P5)` & `(P6)`: all-`k ≥ 2` `σ₀ = 0` structural lift;
      exact `Q(√2)` relaxation values for `(P5)` at `ω = 2` (matching Eq. (9)) and `(P6)` at
      `ω = 3` (matching Eq. (10)); and exact rational dual separating `(P6)` at even `ω = 4`
      strictly below Eq. (10). -/
def MainTheorem4Spec : Prop :=
  -- Part 4A: Problem 12 (Netzer)
  (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    bhcMargin (fP12 ε) gP12 = ε ^ 3 ∧ bhcCond (fP12 ε) gP12 = (ε ^ 3)⁻¹) ∧
  (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 6 → ∀ d : ℕ, InTruncQM d gP12 (fP12 ε) →
    1 / (2 * Real.sqrt 2 * Real.sqrt ε) + 3 ≤ (d : ℝ) ∧
    bhcCond (fP12 ε) gP12 ≤ 512 * ((d : ℝ) - 3) ^ 6) ∧
  -- Part 4B(i): All-k σ₀ = 0 structural lift P5 → P6
  (∀ k : ℕ, 2 ≤ k → ∀ ϑ : ℝ,
    InTruncQMNoSig0 (2 * k) gP5 (fP5 - MvPolynomial.C ϑ) →
    InTruncQM (2 * (2 * k - 1)) gP6 (fP6 - MvPolynomial.C (ϑ / 4))) ∧
  -- Part 4B(ii): Exact Q(√2) base-order certifications for P5 (ω = 2) and P6 (ω = 3)
  InTruncQMNoSig0 4 gP5 (fP5 - MvPolynomial.C (-(5 * Real.sqrt 2 - 7) / 2)) ∧
  ExactRelaxationValue gP5 fP5 2 (-(5 * Real.sqrt 2 - 7) / 2) ∧
  -(5 * Real.sqrt 2 - 7) / 2 = p5Eq9Val 2 ∧
  ExactRelaxationValue gP6 fP6 3 (-(5 * Real.sqrt 2 - 7) / 8) ∧
  -(5 * Real.sqrt 2 - 7) / 8 = p6Eq10OddVal 3 ∧
  -- Part 4B(iii): Exact rational dual separating P6 even ω = 4 strictly below Eq. (10)
  (∃ L : Poly2 →ₗ[ℝ] ℝ, DualCone 8 gP6 L ∧ L 1 = 1 ∧ L fP6 = -(210177 : ℝ) / 142281685) ∧
  BddAbove { ϑ : ℝ | InTruncQM 8 gP6 (fP6 - MvPolynomial.C ϑ) } ∧
  ({ ϑ : ℝ | InTruncQM 8 gP6 (fP6 - MvPolynomial.C ϑ) }).Nonempty ∧
  BddBelow { r : ℝ | ∃ L : Poly2 →ₗ[ℝ] ℝ, DualCone 8 gP6 L ∧ L 1 = 1 ∧ L fP6 = r } ∧
  ({ r : ℝ | ∃ L : Poly2 →ₗ[ℝ] ℝ, DualCone 8 gP6 L ∧ L 1 = 1 ∧ L fP6 = r }).Nonempty ∧
  fSos gP6 fP6 4 ≤ fMom gP6 fP6 4 ∧
  fMom gP6 fP6 4 ≤ -(210177 : ℝ) / 142281685 ∧
  -(210177 : ℝ) / 142281685 < p6Eq10EvenVal 4

/-- **Non-Vacuity Witnesses (`NV1`–`NV5`):**
    Certifies universal `-1 ∉ Q_d` non-triviality across all feasible sets and concrete
    numeric evaluations of every major definition (`fSos`, `fMom`, `InTruncQM`, `bhcCond`). -/
def NonVacuitySpec : Prop :=
  -- NV1: Universal -1 ∉ Q_d non-triviality + feasible points for every problem
  (∀ (gs : List Poly2) (d : ℕ), (semialgSet gs).Nonempty → ¬ InTruncQM d gs (-1)) ∧
  (semialgSet gP1).Nonempty ∧ (semialgSet gP2).Nonempty ∧
  (semialgSet gP5).Nonempty ∧ (semialgSet gP6).Nonempty ∧
  (semialgSet gDisk).Nonempty ∧ (semialgSet gSquare).Nonempty ∧
  (semialgSet gSquareProd).Nonempty ∧ (semialgSet gP12).Nonempty ∧
  (semialgSet gP13).Nonempty ∧
  (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → (semialgSet (gP14 ε)).Nonempty) ∧
  -- NV2: Concrete P1 & P2 values at ω = 2, 3 (Table 1)
  fSos gP1 fP1 2 = -(1 / 3 : ℝ) ∧ fMom gP1 fP1 2 = -(1 / 3 : ℝ) ∧
  fSos gP2 fP2 3 = -(1 / 15 : ℝ) ∧ fMom gP2 fP2 3 = -(1 / 15 : ℝ) ∧
  -- NV3: Concrete P14 membership, non-membership, and positive BHC conditioning at ε = 1/2
  InTruncQM 12 (gP14 (1 / 2)) fP14 ∧
  ¬ InTruncQM 4 (gP14 (1 / 2)) fP14 ∧
  0 < bhcCond fP14 (gP14 (1 / 2)) ∧
  -- NV4: Concrete P10a, P11a, P13 membership and exact BHC conditioning at ε = 1/2
  InTruncQM 20 gDisk (motzkinEps (1 / 2)) ∧ bhcCond (motzkinEps (1 / 2)) gDisk = 177 / 16 ∧
  InTruncQM 24 gDisk (robinsonEps (1 / 2)) ∧ bhcCond (robinsonEps (1 / 2)) gDisk = 345 / 8 ∧
  InTruncQM 12 gP13 (fP13 (1 / 2)) ∧ bhcCond (fP13 (1 / 2)) gP13 = 8 ∧
  -- NV5: Concrete P5/P6 negativity and strict even-order ω = 4 separation
  fSos gP5 fP5 2 < 0 ∧ fSos gP6 fP6 3 < 0 ∧ fMom gP6 fP6 4 < p6Eq10EvenVal 4

/-- Bundled top-level headline specification proved verbatim in `PutinarDegree/Master.lean`. -/
def PutinarDegreeHeadlineSpec : Prop :=
  MainTheorem1Spec ∧
  MainTheorem2Spec ∧
  MainTheorem3Spec ∧
  MainTheorem4Spec ∧
  NonVacuitySpec

end PutinarDegree

end
