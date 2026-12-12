module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Basic

/-!
# Palomar Challenge: Quantitative Degree Bounds & Exact Moment-SOS Relaxations in Putinar's Positivstellensatz

Self-contained, Mathlib-only specification of the 4 selected universal headline theorems developed in
*Quantitative Degree Bounds and Exact Moment-SOS Relaxations in Putinar's Positivstellensatz*
(Yoon-Jong Lee, 2026; archival release `doi:10.5281/zenodo.25052677`), proving core conjectures
and moment-SOS benchmarks posed by Lorenzo Baldi and Michal Kočvara
(*Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite
Programming*, `arXiv:2612.07255v1`):

1. **Exact All-Order Moment-SOS Closed Form for Singular Minimizers `(P1)` & `(P2)` (`mainTheorem1`):**
   For every integer `ω ≥ 2`, zero duality gap and exact closed form
   `f_{sos,ω} = f_{mom,ω} = -1 / ((2ω - 3)(2ω - 1))` (proving `arXiv:2612.07255v1` Eq. (7);
   Stengle `(P3)` solved by Henrion 2026 is explicitly excluded).
2. **Quantitative First-Principles BHC Degree Bounds & Conjecture 3 Resolution (`mainTheorem2`,
   `mainTheorem3A_proved`, `mainTheorem3B_proved`):**
   - `(P14)` LICQ degeneration: exact matching two-sided bounds `Θ(ε^{-1/2}) = Θ(κ_BHC^{1/4})`
     and exact first-principles `κ_BHC` (proving optimality of `a = 1/4` in Conjecture 3);
   - All 6 Motzkin/Robinson SOSC families `(P10a-c)`, `(P11a-c)`: zero-logarithm `O(ε^{-1}) = O(κ_BHC^{1/4})`
     upper bounds, exact first-principles `κ_BHC`, and rigorous unboundedness `∀ d, ∃ ε, ¬ InTruncQM d`;
   - `(P13)` SC degeneration: zero-logarithm `O(ε^{-1/2}) = O(κ_BHC^{1/2})` upper bound and exact
     `κ_BHC = (3 + 2ε) / ε` on `(0, 1]`.

Scope & priority note: This `Challenge.lean` isolates 4 selected universal theorems developed in
the accompanying work under 300 lines for direct human audit (retaining the 2-line auxiliary def
`p6Eq10OddVal` solely to preserve Lean 4 `abstractProofs` `_proof_1` syntactic alignment with
`Statement.lean` for Palomar Comparator). Baldi–Kočvara (`arXiv:2612.07255v1`) supplies the
conjectured Eq. (7) formula, benchmark families, and BHC definition while this project supplies
the proofs; no exhaustive search of the wider real-algebra / polynomial-optimization literature
beyond the cited anchors was performed, so global priority outside those checked sources is
unknown. Companion results (`P12` Netzer `Ω(κ_BHC^{1/6})`, `P5 → P6` structural lift, exact
`Q(√2)` base orders `P5` `ω = 2` / `P6` `ω = 3`, `P6` even `ω = 4` rational separation, and
`NV1–NV5`) remain in `PutinarDegree/` outside `comparator.json`.
-/

@[expose] public section

namespace PutinarDegree
open Finset

/-! ### 1. Bivariate Polynomials, Truncated Quadratic Modules & Moment-SOS Hierarchy -/

abbrev Poly2 : Type := MvPolynomial (Fin 2) ℝ
noncomputable def X₀ : Poly2 := MvPolynomial.X 0
noncomputable def X₁ : Poly2 := MvPolynomial.X 1
noncomputable def eval2 (z : Fin 2 → ℝ) (p : Poly2) : ℝ := MvPolynomial.eval z p
def semialgSet (gs : List Poly2) : Set (Fin 2 → ℝ) := { z | ∀ g ∈ gs, 0 ≤ eval2 z g }
def zeroSet (f : Poly2) (gs : List Poly2) : Set (Fin 2 → ℝ) := { z | z ∈ semialgSet gs ∧ eval2 z f = 0 }
noncomputable def polyL1Norm (f : Poly2) : ℝ := f.support.sum fun α => |f.coeff α|
def IsSOS (s : Poly2) : Prop := ∃ ps : List Poly2, s = (ps.map fun p => p ^ 2).sum

/-- Truncated quadratic module `Q_d(g)` of total degree at most `d` (`arXiv:2612.07255v1`, p. 4). -/
def InTruncQM (d : ℕ) (gs : List Poly2) (f : Poly2) : Prop :=
  ∃ (σ₀ : Poly2) (σs : Fin gs.length → Poly2), IsSOS σ₀ ∧ σ₀.totalDegree ≤ d ∧
    (∀ i : Fin gs.length, IsSOS (σs i) ∧ (σs i * gs.get i).totalDegree ≤ d) ∧
    f = σ₀ + ∑ i : Fin gs.length, σs i * gs.get i

noncomputable def sosdeg (gs : List Poly2) (f : Poly2) : ℕ := sInf { d : ℕ | InTruncQM d gs f }
def DualCone (d : ℕ) (gs : List Poly2) (L : Poly2 →ₗ[ℝ] ℝ) : Prop := ∀ q : Poly2, InTruncQM d gs q → 0 ≤ L q
noncomputable def fSos (gs : List Poly2) (f : Poly2) (ω : ℕ) : ℝ :=
  sSup { ϑ : ℝ | InTruncQM (2 * ω) gs (f - MvPolynomial.C ϑ) }
noncomputable def fMom (gs : List Poly2) (f : Poly2) (ω : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ L : Poly2 →ₗ[ℝ] ℝ, DualCone (2 * ω) gs L ∧ L 1 = 1 ∧ L f = r }

/-- Non-vacuous exact relaxation value certificate: primal & dual attainment, boundedness, and zero gap. -/
def ExactRelaxationValue (gs : List Poly2) (f : Poly2) (ω : ℕ) (v : ℝ) : Prop :=
  InTruncQM (2 * ω) gs (f - MvPolynomial.C v) ∧
  (∃ L : Poly2 →ₗ[ℝ] ℝ, DualCone (2 * ω) gs L ∧ L 1 = 1 ∧ L f = v) ∧
  BddAbove { ϑ : ℝ | InTruncQM (2 * ω) gs (f - MvPolynomial.C ϑ) } ∧
  ({ ϑ : ℝ | InTruncQM (2 * ω) gs (f - MvPolynomial.C ϑ) }).Nonempty ∧
  BddBelow { r : ℝ | ∃ L : Poly2 →ₗ[ℝ] ℝ, DualCone (2 * ω) gs L ∧ L 1 = 1 ∧ L f = r } ∧
  ({ r : ℝ | ∃ L : Poly2 →ₗ[ℝ] ℝ, DualCone (2 * ω) gs L ∧ L 1 = 1 ∧ L f = r }).Nonempty ∧
  fSos gs f ω = v ∧ fMom gs f ω = v

/-! ### 2. First-Principles Boundary Hessian Condition (BHC) Conditioning (`Def. 1`, pp. 4–5) -/

noncomputable def grad2 (p : Poly2) (z : Fin 2 → ℝ) : Fin 2 → ℝ := fun k => eval2 z (MvPolynomial.pderiv k p)
noncomputable def hess2 (p : Poly2) (z : Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun i j => eval2 z (MvPolynomial.pderiv i (MvPolynomial.pderiv j p))
def dot2 (u v : Fin 2 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1
def norm2Sq (u : Fin 2 → ℝ) : ℝ := u 0 ^ 2 + u 1 ^ 2
noncomputable def hessQuad (p : Poly2) (z w : Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, w i * hess2 p z i j * w j
noncomputable def lagrangian (f : Poly2) (gs : List Poly2)
    (J : Finset (Fin gs.length)) (lam : Fin gs.length → ℝ) : Poly2 :=
  f - ∑ j ∈ J, MvPolynomial.C (lam j) * gs.get j

/-- Admissible active constraint subset `J ⊆ I_z` with unique positive KKT multipliers `λ`. -/
def IsAdmissibleWith (f : Poly2) (gs : List Poly2) (z : Fin 2 → ℝ)
    (J : Finset (Fin gs.length)) (lam : Fin gs.length → ℝ) : Prop :=
  (∀ j ∈ J, eval2 z (gs.get j) = 0) ∧
  (∀ u : Fin gs.length → ℝ, (∀ k : Fin 2, ∑ j ∈ J, u j * grad2 (gs.get j) z k = 0) → ∀ j ∈ J, u j = 0) ∧
  (∀ j ∈ J, 0 < lam j) ∧ (∀ j, j ∉ J → lam j = 0) ∧
  (∀ k : Fin 2, grad2 f z k = ∑ j ∈ J, lam j * grad2 (gs.get j) z k)

noncomputable def betaLICQ (gs : List Poly2) (z : Fin 2 → ℝ) (J : Finset (Fin gs.length)) : EReal :=
  sInf { r : EReal | ∃ u : Fin gs.length → ℝ, (∑ j ∈ J, u j ^ 2 = 1) ∧
    r = (Real.sqrt (norm2Sq fun k => ∑ j ∈ J, u j * grad2 (gs.get j) z k) : EReal) }
noncomputable def betaSC (f : Poly2) (gs : List Poly2) (J : Finset (Fin gs.length)) (lam : Fin gs.length → ℝ) : EReal :=
  sInf { r : EReal | ∃ j ∈ J, r = ((lam j / polyL1Norm f : ℝ) : EReal) }
noncomputable def betaSOSC (f : Poly2) (gs : List Poly2) (z : Fin 2 → ℝ)
    (J : Finset (Fin gs.length)) (lam : Fin gs.length → ℝ) : EReal :=
  sInf { r : EReal | ∃ w : Fin 2 → ℝ, norm2Sq w = 1 ∧ (∀ j ∈ J, dot2 (grad2 (gs.get j) z) w = 0) ∧
    r = ((hessQuad (lagrangian f gs J lam) z w / polyL1Norm f : ℝ) : EReal) }
noncomputable def betaSlack (gs : List Poly2) (z : Fin 2 → ℝ) : EReal :=
  sInf { r : EReal | ∃ i : Fin gs.length, eval2 z (gs.get i) ≠ 0 ∧ r = ((eval2 z (gs.get i) : ℝ) : EReal) }
noncomputable def betaPair (f : Poly2) (gs : List Poly2) (z : Fin 2 → ℝ)
    (J : Finset (Fin gs.length)) (lam : Fin gs.length → ℝ) : EReal :=
  min (betaLICQ gs z J) (min (betaSC f gs J lam) (min (betaSOSC f gs z J lam) (betaSlack gs z)))
noncomputable def bhcPointMargin (f : Poly2) (gs : List Poly2) (z : Fin 2 → ℝ) : EReal :=
  open Classical in
  if ∃ J lam, IsAdmissibleWith f gs z J lam then
    sSup { r : EReal | ∃ J lam, IsAdmissibleWith f gs z J lam ∧ r = betaPair f gs z J lam }
  else 0
noncomputable def bhcMarginEReal (f : Poly2) (gs : List Poly2) : EReal :=
  min (1 : EReal) (sInf { r : EReal | ∃ z ∈ zeroSet f gs, r = bhcPointMargin f gs z })
noncomputable def bhcMargin (f : Poly2) (gs : List Poly2) : ℝ := (bhcMarginEReal f gs).toReal
noncomputable def bhcCond (f : Poly2) (gs : List Poly2) : ℝ := (bhcMargin f gs)⁻¹

/-! ### 3. Benchmark Polynomial Optimization Problems (`arXiv:2612.07255v1`) -/

noncomputable def fP1 : Poly2 := X₀
noncomputable def gP1 : List Poly2 := [X₀ ^ 3 - X₁ ^ 2, 1 - X₀ ^ 2 - X₁ ^ 2]
noncomputable def fP2 : Poly2 := X₀
noncomputable def gP2 : List Poly2 := [X₀ ^ 3 - X₁ ^ 2, 1 - X₀]
noncomputable def p1ExactVal (ω : ℕ) : ℝ := -(1 : ℝ) / ((2 * (ω : ℝ) - 3) * (2 * (ω : ℝ) - 1))
-- Auxiliary formula retained verbatim from `Statement.lean` to keep Lean 4 `abstractProofs`
-- `_proof_1` syntactic alignment identical across `Challenge` and `Solution`.
noncomputable def p6Eq10OddVal (ω : ℕ) : ℝ :=
  let α : ℝ := 2 * (Real.sqrt 2 - 1); -(α ^ 4 / 4) / (((ω : ℝ) - 1) ^ 2 * (((ω : ℝ) - 1) ^ 2 - α ^ 2))

noncomputable def motzkinScaled (ε : ℝ) : Poly2 :=
  X₀ ^ 4 * X₁ ^ 2 + X₀ ^ 2 * X₁ ^ 4 - MvPolynomial.C (3 * ε ^ 2) * X₀ ^ 2 * X₁ ^ 2 + MvPolynomial.C (ε ^ 6)
noncomputable def motzkinEps (ε : ℝ) : Poly2 := MvPolynomial.C ((ε ^ 6)⁻¹) * motzkinScaled ε
noncomputable def robinsonScaled (ε : ℝ) : Poly2 :=
  X₀ ^ 6 + X₁ ^ 6 + MvPolynomial.C (ε ^ 6) - (X₀ ^ 4 * X₁ ^ 2 + X₀ ^ 2 * X₁ ^ 4) -
    MvPolynomial.C (ε ^ 2) * (X₀ ^ 4 + X₁ ^ 4) - MvPolynomial.C (ε ^ 4) * (X₀ ^ 2 + X₁ ^ 2) +
    MvPolynomial.C (3 * ε ^ 2) * X₀ ^ 2 * X₁ ^ 2
noncomputable def robinsonEps (ε : ℝ) : Poly2 := MvPolynomial.C ((ε ^ 6)⁻¹) * robinsonScaled ε
noncomputable def gDisk : List Poly2 := [1 - X₀ ^ 2 - X₁ ^ 2]
noncomputable def gSquare : List Poly2 := [1 - X₀ ^ 2, 1 - X₁ ^ 2]
noncomputable def gSquareProd : List Poly2 := [1 - X₀ ^ 2, 1 - X₁ ^ 2, (1 - X₀ ^ 2) * (1 - X₁ ^ 2)]

noncomputable def fP13 (ε : ℝ) : Poly2 := X₀ * X₁ + X₀ ^ 3 + X₁ ^ 3 + MvPolynomial.C ε * (X₀ + X₁)
noncomputable def gP13 : List Poly2 := [X₀, X₁, 1 - X₀ ^ 2 - X₁ ^ 2]
noncomputable def fP14 : Poly2 := -X₀
noncomputable def gP14 (ε : ℝ) : List Poly2 := [-X₀ ^ 3 - X₁ - MvPolynomial.C (3 * ε ^ 2) * X₀, X₁, 1 - X₀ ^ 2 - X₁ ^ 2]

/-! ### 4. Headline Specifications & Compared Original Theorems (4 Declarations) -/

/-- **Main Theorem 1 Spec (`P1` & `P2`, Eq. (7)):** exact all-`ω ≥ 2` value `-1 / ((2ω - 3)(2ω - 1))`. -/
def MainTheorem1Spec : Prop :=
  ∀ ω : ℕ, 2 ≤ ω → ExactRelaxationValue gP1 fP1 ω (p1ExactVal ω) ∧ ExactRelaxationValue gP2 fP2 ω (p1ExactVal ω)

/-- **Main Theorem 2 Spec (`P14` LICQ, Conjecture 3):** exact two-sided `Θ(ε^{-1/2}) = Θ(κ_BHC^{1/4})`. -/
def MainTheorem2Spec : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    let m : ℕ := Nat.ceil (2 / Real.sqrt ε)
    InTruncQM (4 * m) (gP14 ε) fP14 ∧ sosdeg (gP14 ε) fP14 ≤ 4 * m ∧ (4 * m : ℝ) ≤ 8 / Real.sqrt ε + 4 ∧
    (∀ d : ℕ, InTruncQM d (gP14 ε) fP14 → 1 / (3 * Real.sqrt ε) + 4 ≤ (d : ℝ)) ∧
    1 / (3 * Real.sqrt ε) + 4 ≤ (sosdeg (gP14 ε) fP14 : ℝ) ∧
    bhcMargin fP14 (gP14 ε) = Real.sqrt ((2 + 9 * ε ^ 4 - Real.sqrt (4 + 81 * ε ^ 8)) / 2) ∧
    bhcCond fP14 (gP14 ε) = Real.sqrt ((2 + 9 * ε ^ 4 + Real.sqrt (4 + 81 * ε ^ 8)) / (18 * ε ^ 4)) ∧
    Real.sqrt 2 / (3 * ε ^ 2) ≤ bhcCond fP14 (gP14 ε) ∧ bhcCond fP14 (gP14 ε) ≤ 2 / (3 * ε ^ 2) ∧
    (4 * m : ℝ) ≤ 10 * Real.sqrt (Real.sqrt (bhcCond fP14 (gP14 ε))) + 4 ∧
    (∀ d : ℕ, InTruncQM d (gP14 ε) fP14 → (1 / 3 : ℝ) * Real.sqrt (Real.sqrt (bhcCond fP14 (gP14 ε))) + 4 ≤ (d : ℝ))

/-- **Main Theorem 3A Spec (All 6 Motzkin/Robinson SOSC Families):** `O(ε^{-1}) = O(κ_BHC^{1/4})`, exact `κ_BHC`, and unboundedness. -/
def MainTheorem3ASpec : Prop :=
  (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    let kMa : ℕ := Nat.ceil (1 / (Real.sqrt 2 * ε))
    let kMb : ℕ := Nat.ceil (1 / ε)
    let kRa : ℕ := Nat.ceil (1 / ε)
    let kRb : ℕ := Nat.ceil (Real.sqrt 2 / ε)
    let κM : ℝ := (2 + 3 * ε ^ 2 + ε ^ 6) / (4 * ε ^ 4)
    let κR : ℝ := (4 + 5 * ε ^ 2 + 2 * ε ^ 4 + ε ^ 6) / (2 * ε ^ 4)
    InTruncQM (8 * kMa + 4) gDisk (motzkinEps ε) ∧ InTruncQM (8 * kMa + 4) gDisk (motzkinScaled ε) ∧
    (8 * kMa + 4 : ℝ) ≤ 6 / ε + 12 ∧ (8 * kMa + 4 : ℝ) ≤ 10 * Real.sqrt (Real.sqrt κM) + 12 ∧
    (∀ gs ∈ ([gSquare, gSquareProd] : List (List Poly2)),
      InTruncQM (8 * kMb + 4) gs (motzkinEps ε) ∧ InTruncQM (8 * kMb + 4) gs (motzkinScaled ε)) ∧
    (8 * kMb + 4 : ℝ) ≤ 8 / ε + 12 ∧ (8 * kMb + 4 : ℝ) ≤ 10 * Real.sqrt (Real.sqrt κM) + 12 ∧
    (∀ gs ∈ ([gDisk, gSquare, gSquareProd] : List (List Poly2)),
      bhcCond (motzkinEps ε) gs = κM ∧ bhcCond (motzkinScaled ε) gs = κM) ∧
    InTruncQM (8 * kRa + 8) gDisk (robinsonEps ε) ∧ InTruncQM (8 * kRa + 8) gDisk (robinsonScaled ε) ∧
    (8 * kRa + 8 : ℝ) ≤ 8 / ε + 16 ∧ (8 * kRa + 8 : ℝ) ≤ 10 * Real.sqrt (Real.sqrt κR) + 16 ∧
    (∀ gs ∈ ([gSquare, gSquareProd] : List (List Poly2)),
      InTruncQM (8 * kRb + 8) gs (robinsonEps ε) ∧ InTruncQM (8 * kRb + 8) gs (robinsonScaled ε)) ∧
    (8 * kRb + 8 : ℝ) ≤ 12 / ε + 16 ∧ (8 * kRb + 8 : ℝ) ≤ 10 * Real.sqrt (Real.sqrt κR) + 16 ∧
    (∀ gs ∈ ([gDisk, gSquare, gSquareProd] : List (List Poly2)),
      bhcCond (robinsonEps ε) gs = κR ∧ bhcCond (robinsonScaled ε) gs = κR)) ∧
  (∀ d : ℕ, ∀ gs ∈ ([gDisk, gSquare, gSquareProd] : List (List Poly2)),
    (∃ ε ∈ Set.Ioc (0 : ℝ) (1 / 2), ¬ InTruncQM d gs (motzkinEps ε)) ∧
    (∃ ε ∈ Set.Ioc (0 : ℝ) (1 / 2), ¬ InTruncQM d gs (robinsonEps ε)))

/-- **Main Theorem 3B Spec (`P13` SC Degeneration):** zero-logarithm `O(ε^{-1/2}) = O(κ_BHC^{1/2})` and exact `κ_BHC`. -/
def MainTheorem3BSpec : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    let m : ℕ := max 3 (Nat.ceil (3 / (4 * Real.sqrt ε)))
    InTruncQM (4 * m) gP13 (fP13 ε) ∧ sosdeg gP13 (fP13 ε) ≤ 4 * m ∧ (4 * m : ℝ) ≤ 3 / Real.sqrt ε + 12 ∧
    bhcMargin (fP13 ε) gP13 = ε / (3 + 2 * ε) ∧ bhcCond (fP13 ε) gP13 = (3 + 2 * ε) / ε ∧
    (4 * m : ℝ) ≤ 2 * Real.sqrt (bhcCond (fP13 ε) gP13) + 12

/-- Exact all-`ω ≥ 2` closed-form resolution of singular minimizers `(P1)` and `(P2)` (Eq. (7)). -/
theorem mainTheorem1 : MainTheorem1Spec := by sorry

/-- Complete two-sided resolution of Conjecture 3 (`Θ(κ_BHC^{1/4})`, `a = 1/4` optimal) on `(P14)`. -/
theorem mainTheorem2 : MainTheorem2Spec := by sorry

/-- Zero-logarithm `O(κ_BHC^{1/4})` upper bounds, exact `κ_BHC`, and unboundedness for all 6 Motzkin/Robinson SOSC families. -/
theorem mainTheorem3A_proved : MainTheorem3ASpec := by sorry

/-- Zero-logarithm `O(κ_BHC^{1/2})` upper bound and exact `κ_BHC = (3 + 2ε) / ε` on `(P13)`. -/
theorem mainTheorem3B_proved : MainTheorem3BSpec := by sorry

end PutinarDegree

end
