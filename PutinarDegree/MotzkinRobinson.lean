module

public import PutinarDegree.MotzkinRobinsonUpper
public import Mathlib.Topology.Compactness.Compact

/-!
# Putinar Degree Bounds — Module 7: Exact BHC, Unboundedness & Main Theorem 3A Assembly
(`PutinarDegree/MotzkinRobinson.lean`)

Imports `PutinarDegree/MotzkinRobinsonUpper.lean` (unified `k = 1` SOS, Robinson 1-line reduction,
and all six `O(ε⁻¹) = O(κ_BHC^{1/4})` upper bounds) and proves **Main Theorem 3A**
(`MainTheorem3ASpec`) and the Motzkin/Robinson part of `NV4` for `arXiv:2612.07255v1`
(Baldi–Kočvara):
1. **Section 1 (First-Principles Exact BHC Conditioning for All Six Families):**
   - Characterizes the strictly interior zero sets (`4` zeros for Motzkin, `8` zeros for
     Robinson), computes exact `polyL1Norm` and Hessian minima (`4ε⁴` resp. `2ε⁴`), and proves
     exact `bhcCond = κM` and `bhcCond = κR` across `gDisk`, `gSquare`, `gSquareProd`.
2. **Section 2 (Bolzano–Weierstrass Unboundedness & Main Theorem 3A Assembly):**
   - Proves `InTruncQM d gs f → InTruncQM d gDisk f`, closes the bounded-degree SOS cone via
     2D Lagrange-basis Gram compactness (`IsCompact.tendsto_subseq`) + inductive Cholesky,
     contradicts `¬ IsSOS motzkinPoly` and `¬ IsSOS robinsonPoly`, and assembles
     `mainTheorem3A_proved` and `nv4_motzkin_robinson_proved`.
-/

@[expose] public section

namespace PutinarDegree

open Finset Polynomial Real

/-! ### Section 1: First-Principles Exact BHC Conditioning for All Six SOSC Families -/

section MotzkinRobinsonBHC

private noncomputable def exp2 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b

private theorem exp2_injective : Function.Injective (fun p : ℕ × ℕ => exp2 p.1 p.2) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have h0 := Finsupp.ext_iff.mp h 0
  have h1 := Finsupp.ext_iff.mp h 1
  simp only [exp2, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1
  exact Prod.ext h0 h1

private theorem monomial_exp2 (a b : ℕ) (r : ℝ) :
    MvPolynomial.monomial (exp2 a b) r = MvPolynomial.C r * X₀ ^ a * X₁ ^ b := by
  have h0 : (X₀ : Poly2) ^ a = MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a) 1 := by
    rw [X₀, MvPolynomial.X_pow_eq_monomial]
  have h1 : (X₁ : Poly2) ^ b = MvPolynomial.monomial (Finsupp.single (1 : Fin 2) b) 1 := by
    rw [X₁, MvPolynomial.X_pow_eq_monomial]
  rw [h0, h1, ← MvPolynomial.monomial_zero', MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial, zero_add, mul_one, mul_one, exp2]

private theorem polyL1Norm_of_monomial_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (e : ι → Fin 2 →₀ ℕ) (he : Function.Injective e) (c : ι → ℝ) {f : Poly2}
    (hf : f = ∑ i ∈ s, MvPolynomial.monomial (e i) (c i)) :
    polyL1Norm f = ∑ i ∈ s, |c i| := by
  have hcoeff : ∀ m, f.coeff m = ∑ i ∈ s, if e i = m then c i else 0 := fun m => by
    rw [hf, MvPolynomial.coeff_sum]; exact Finset.sum_congr rfl fun i _ => MvPolynomial.coeff_monomial _ _ _
  have hsub : f.support ⊆ s.image e := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, hcoeff] at hm
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have heq : e i = m := by by_contra h; exact hne (by simp [h])
    exact Finset.mem_image.mpr ⟨i, hi, heq⟩
  unfold polyL1Norm
  rw [Finset.sum_subset hsub (fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm]),
    Finset.sum_image (fun a _ b _ h => he h)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hcoeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; rw [ite_eq_right_iff]; intro h; exact absurd (he h) hji
  · intro h; exact absurd hi h

private theorem bhcPointMargin_interior {f : Poly2} {gs : List Poly2} {z : Fin 2 → ℝ} {lamMin : ℝ}
    (hstrict : ∀ i : Fin gs.length, 0 < eval2 z (gs.get i))
    (hgrad0 : ∀ k : Fin 2, grad2 f z k = 0)
    (hnorm_pos : 0 < polyL1Norm f)
    (hhess_lb : ∀ w : Fin 2 → ℝ, norm2Sq w = 1 → lamMin ≤ hessQuad f z w)
    (hhess_att : ∃ w : Fin 2 → ℝ, norm2Sq w = 1 ∧ hessQuad f z w = lamMin)
    (hslack : ∀ i : Fin gs.length, lamMin / polyL1Norm f ≤ eval2 z (gs.get i)) :
    bhcPointMargin f gs z = ((lamMin / polyL1Norm f : ℝ) : EReal) := by
  have hadm0 : IsAdmissibleWith f gs z ∅ (fun _ => 0) :=
    ⟨by simp, by simp, by simp, by simp, fun k => by simp [hgrad0 k]⟩
  have hadm_uniq : ∀ J lam, IsAdmissibleWith f gs z J lam → J = ∅ ∧ lam = (fun _ => 0) := by
    intro J lam h
    have hJ : J = ∅ := by
      ext j; simp only [Finset.notMem_empty, iff_false]
      intro hj; linarith [h.1 j hj, hstrict j]
    refine ⟨hJ, funext fun j => h.2.2.2.1 j (by rw [hJ]; simp)⟩
  have hsosc : betaSOSC f gs z ∅ (fun _ => 0) = ((lamMin / polyL1Norm f : ℝ) : EReal) := by
    apply sInf_ereal_eq_coe
    · rcases hhess_att with ⟨w, hw1, hweq⟩
      exact ⟨w, hw1, by simp, by simp [lagrangian, hweq]⟩
    · rintro r ⟨w, hw1, _, rfl⟩
      simp only [lagrangian, Finset.sum_empty, sub_zero, EReal.coe_le_coe_iff]
      exact div_le_div_of_nonneg_right (hhess_lb w hw1) (le_of_lt hnorm_pos)
  have hslack_le : ((lamMin / polyL1Norm f : ℝ) : EReal) ≤ betaSlack gs z := by
    refine le_sInf ?_
    rintro r ⟨i, _, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hslack i)
  have hpair0 : betaPair f gs z ∅ (fun _ => 0) = ((lamMin / polyL1Norm f : ℝ) : EReal) := by
    unfold betaPair
    rw [betaLICQ_empty, betaSC_empty, hsosc, min_eq_left hslack_le, min_eq_right le_top,
      min_eq_right le_top]
  unfold bhcPointMargin
  have hex : ∃ J lam, IsAdmissibleWith f gs z J lam := ⟨∅, fun _ => 0, hadm0⟩
  simp only [hex, ↓reduceIte]
  have hset : { r : EReal | ∃ J lam, IsAdmissibleWith f gs z J lam ∧ r = betaPair f gs z J lam } =
      {((lamMin / polyL1Norm f : ℝ) : EReal)} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨J, lam, h, rfl⟩
      obtain ⟨rfl, rfl⟩ := hadm_uniq J lam h; exact hpair0
    · rintro rfl; exact ⟨∅, fun _ => 0, hadm0, hpair0.symm⟩
  rw [hset, sSup_singleton]

private theorem gs_eval_ge_half {gs : List Poly2}
    (hgs : gs ∈ ([gDisk, gSquare, gSquareProd] : List (List Poly2)))
    {z : Fin 2 → ℝ} (hz : z 0 ^ 2 + z 1 ^ 2 ≤ 1 / 2) :
    ∀ i : Fin gs.length, (1 / 2 : ℝ) ≤ eval2 z (gs.get i) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hgs
  rcases hgs with rfl | rfl | rfl
  · intro i; fin_cases i; simp only [gDisk, List.get_eq_getElem, List.getElem_cons_zero,
      eval2_sub, eval2_one, eval2_pow, eval2_X₀, eval2_X₁]; linarith
  · intro i; fin_cases i
    · simp only [gSquare, List.get_eq_getElem, List.getElem_cons_zero,
        eval2_sub, eval2_one, eval2_pow, eval2_X₀]; nlinarith [sq_nonneg (z 1)]
    · simp only [gSquare, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero,
        eval2_sub, eval2_one, eval2_pow, eval2_X₁]; nlinarith [sq_nonneg (z 0)]
  · intro i; fin_cases i
    · simp only [gSquareProd, List.get_eq_getElem, List.getElem_cons_zero,
        eval2_sub, eval2_one, eval2_pow, eval2_X₀]; nlinarith [sq_nonneg (z 1)]
    · simp only [gSquareProd, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero,
        eval2_sub, eval2_one, eval2_pow, eval2_X₁]; nlinarith [sq_nonneg (z 0)]
    · simp only [gSquareProd, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero,
        eval2_mul, eval2_sub, eval2_one, eval2_pow, eval2_X₀, eval2_X₁]
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 0 * z 1)]

private theorem pderiv_two (k : Fin 2) : MvPolynomial.pderiv k (2 : Poly2) = 0 := by
  rw [show (2 : Poly2) = MvPolynomial.C 2 by rw [map_ofNat]]; exact MvPolynomial.pderiv_C
private theorem pderiv_four (k : Fin 2) : MvPolynomial.pderiv k (4 : Poly2) = 0 := by
  rw [show (4 : Poly2) = MvPolynomial.C 4 by rw [map_ofNat]]; exact MvPolynomial.pderiv_C
private theorem pderiv_six (k : Fin 2) : MvPolynomial.pderiv k (6 : Poly2) = 0 := by
  rw [show (6 : Poly2) = MvPolynomial.C 6 by rw [map_ofNat]]; exact MvPolynomial.pderiv_C

private theorem motzkinScaled_polyL1Norm {ε : ℝ} (hε0 : 0 < ε) :
    polyL1Norm (motzkinScaled ε) = 2 + 3 * ε ^ 2 + ε ^ 6 := by
  let ab : Fin 4 → ℕ × ℕ := ![(4, 2), (2, 4), (2, 2), (0, 0)]
  let c : Fin 4 → ℝ := ![1, 1, -(3 * ε ^ 2), ε ^ 6]
  have hab : Function.Injective ab := by decide
  have hf : motzkinScaled ε = ∑ i : Fin 4, MvPolynomial.monomial (exp2 (ab i).1 (ab i).2) (c i) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ab, c, Matrix.cons_val_zero,
      Matrix.cons_val_succ, monomial_exp2, motzkinScaled, map_neg, map_one, pow_zero, mul_one,
      one_mul]
    ring
  rw [polyL1Norm_of_monomial_sum Finset.univ (fun i => exp2 (ab i).1 (ab i).2)
    (exp2_injective.comp hab) c hf]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, c, Matrix.cons_val_zero,
    Matrix.cons_val_succ, abs_one, abs_neg, abs_of_pos (by positivity : 0 < 3 * ε ^ 2),
    abs_of_pos (pow_pos hε0 6)]
  ring

private theorem robinsonScaled_polyL1Norm {ε : ℝ} (hε0 : 0 < ε) :
    polyL1Norm (robinsonScaled ε) = 4 + 5 * ε ^ 2 + 2 * ε ^ 4 + ε ^ 6 := by
  let ab : Fin 10 → ℕ × ℕ :=
    ![(6, 0), (0, 6), (0, 0), (4, 2), (2, 4), (4, 0), (0, 4), (2, 0), (0, 2), (2, 2)]
  let c : Fin 10 → ℝ :=
    ![1, 1, ε ^ 6, -1, -1, -(ε ^ 2), -(ε ^ 2), -(ε ^ 4), -(ε ^ 4), 3 * ε ^ 2]
  have hab : Function.Injective ab := by decide
  have hf : robinsonScaled ε = ∑ i : Fin 10, MvPolynomial.monomial (exp2 (ab i).1 (ab i).2) (c i) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ab, c, Matrix.cons_val_zero,
      Matrix.cons_val_succ, monomial_exp2, robinsonScaled, map_neg, map_one, pow_zero, mul_one,
      one_mul]
    ring
  rw [polyL1Norm_of_monomial_sum Finset.univ (fun i => exp2 (ab i).1 (ab i).2)
    (exp2_injective.comp hab) c hf]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, c, Matrix.cons_val_zero,
    Matrix.cons_val_succ, abs_one, abs_neg, abs_of_pos (pow_pos hε0 2),
    abs_of_pos (pow_pos hε0 4), abs_of_pos (pow_pos hε0 6),
    abs_of_pos (by positivity : 0 < 3 * ε ^ 2)]
  ring

private theorem motzkinScaled_eval_eq_zero_iff {ε : ℝ} (hε0 : 0 < ε) (z : Fin 2 → ℝ) :
    eval2 z (motzkinScaled ε) = 0 ↔ z 0 ^ 2 = ε ^ 2 ∧ z 1 ^ 2 = ε ^ 2 := by
  set u := z 0 ^ 2; set v := z 1 ^ 2; set c := ε ^ 2
  have hc : 0 < c := sq_pos_of_pos hε0
  have hev : eval2 z (motzkinScaled ε) = u ^ 2 * v + u * v ^ 2 - 3 * c * u * v + c ^ 3 := by
    simp only [motzkinScaled, eval2_add, eval2_sub, eval2_mul, eval2_pow, eval2_C, eval2_X₀,
      eval2_X₁, u, v, c]; ring
  rw [hev]
  constructor
  · intro h0
    have hv_pos : 0 < v := by
      rcases eq_or_lt_of_le (sq_nonneg (z 1)) with hv0 | hpos
      · exfalso; rw [show v = 0 from hv0.symm] at h0; nlinarith [pow_pos hc 3]
      · exact hpos
    have hv_lt : v < 4 * c := by
      by_contra hge; push Not at hge
      have h1 : 0 ≤ u ^ 2 * v := by positivity
      have h2 : 0 ≤ u * v * (v - 3 * c) := mul_nonneg (by positivity) (by linarith)
      linarith [pow_pos hc 3, show u ^ 2 * v + u * v ^ 2 - 3 * c * u * v + c ^ 3 =
        u ^ 2 * v + u * v * (v - 3 * c) + c ^ 3 by ring]
    have hid : 4 * v * (u ^ 2 * v + u * v ^ 2 - 3 * c * u * v + c ^ 3) =
        (2 * v * u - v * (3 * c - v)) ^ 2 + v * (4 * c - v) * (v - c) ^ 2 := by ring
    have hsum0 : (2 * v * u - v * (3 * c - v)) ^ 2 + v * (4 * c - v) * (v - c) ^ 2 = 0 := by
      linarith [show 4 * v * (u ^ 2 * v + u * v ^ 2 - 3 * c * u * v + c ^ 3) = 0 by rw [h0, mul_zero]]
    have hterm1 : 0 ≤ (2 * v * u - v * (3 * c - v)) ^ 2 := sq_nonneg _
    have hterm2 : 0 ≤ v * (4 * c - v) * (v - c) ^ 2 := mul_nonneg (mul_nonneg (le_of_lt hv_pos) (by linarith)) (sq_nonneg _)
    have hvc : (v - c) ^ 2 = 0 := by
      have hp : v * (4 * c - v) * (v - c) ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp hp).resolve_left (ne_of_gt (mul_pos hv_pos (by linarith)))
    have hv_eq : v = c := sub_eq_zero.mp (sq_eq_zero_iff.mp hvc)
    have hu_sq : (2 * v * u - v * (3 * c - v)) ^ 2 = 0 := by linarith
    have hu_eq : u = c := by
      have hlin := sq_eq_zero_iff.mp hu_sq
      rw [hv_eq] at hlin
      have : 2 * c * (u - c) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by positivity))
    exact ⟨hu_eq, hv_eq⟩
  · rintro ⟨hu, hv⟩; rw [hu, hv]; ring

private theorem robinsonScaled_eval_eq_zero_iff {ε : ℝ} (hε0 : 0 < ε) (z : Fin 2 → ℝ) :
    eval2 z (robinsonScaled ε) = 0 ↔
      (z 0 ^ 2 = ε ^ 2 ∧ z 1 ^ 2 = ε ^ 2) ∨
      (z 0 ^ 2 = ε ^ 2 ∧ z 1 ^ 2 = 0) ∨
      (z 0 ^ 2 = 0 ∧ z 1 ^ 2 = ε ^ 2) := by
  set u := z 0 ^ 2; set v := z 1 ^ 2; set c := ε ^ 2
  have hc : 0 < c := sq_pos_of_pos hε0
  have hu_nn : 0 ≤ u := sq_nonneg (z 0)
  have hv_nn : 0 ≤ v := sq_nonneg (z 1)
  have hev : eval2 z (robinsonScaled ε) =
      u ^ 3 + v ^ 3 + c ^ 3 - u ^ 2 * v - u * v ^ 2 - c * (u ^ 2 + v ^ 2) - c ^ 2 * (u + v) + 3 * c * u * v := by
    simp only [robinsonScaled, eval2_add, eval2_sub, eval2_mul, eval2_pow, eval2_C, eval2_X₀,
      eval2_X₁, u, v, c]; ring
  rw [hev]
  constructor
  · intro h0
    rcases lt_or_ge (5 / 4 * c) (u + v) with hgt | hle
    · have hid1 : u ^ 3 + v ^ 3 + c ^ 3 - u ^ 2 * v - u * v ^ 2 - c * (u ^ 2 + v ^ 2) -
          c ^ 2 * (u + v) + 3 * c * u * v =
          (u - v) ^ 2 * (u + v - 5 / 4 * c) + c / 4 * (u + v - 2 * c) ^ 2 := by ring
      have h1 : 0 ≤ (u - v) ^ 2 * (u + v - 5 / 4 * c) := mul_nonneg (sq_nonneg _) (by linarith)
      have h2 : 0 ≤ c / 4 * (u + v - 2 * c) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
      have hp1 : (u - v) ^ 2 * (u + v - 5 / 4 * c) = 0 := by linarith
      have hp2 : c / 4 * (u + v - 2 * c) ^ 2 = 0 := by linarith
      have huv : u = v := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hp1).resolve_right (by linarith)))
      have hsum : u + v = 2 * c := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hp2).resolve_left (by positivity)))
      left; exact ⟨by linarith, by linarith⟩
    · have hid2 : u ^ 3 + v ^ 3 + c ^ 3 - u ^ 2 * v - u * v ^ 2 - c * (u ^ 2 + v ^ 2) -
          c ^ 2 * (u + v) + 3 * c * u * v =
          4 * u * v * (5 / 4 * c - (u + v)) + (u + v + c) * (u + v - c) ^ 2 := by ring
      have h1 : 0 ≤ 4 * u * v * (5 / 4 * c - (u + v)) := mul_nonneg (by positivity) (by linarith)
      have h2 : 0 ≤ (u + v + c) * (u + v - c) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have hp2 : (u + v + c) * (u + v - c) ^ 2 = 0 := by linarith
      have hsum : u + v = c := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hp2).resolve_left (by linarith)))
      have hp1 : 4 * u * v * (5 / 4 * c - (u + v)) = 0 := by linarith
      rw [hsum] at hp1
      have huv0 : u * v = 0 := by
        have h4 : 4 * (u * v) * (5 / 4 * c - c) = 0 := by linarith
        have h' := (mul_eq_zero.mp h4).resolve_right (by linarith)
        exact (mul_eq_zero.mp h').resolve_left (by norm_num)
      rcases mul_eq_zero.mp huv0 with hu0 | hv0
      · right; right; exact ⟨hu0, by linarith⟩
      · right; left; exact ⟨by linarith, hv0⟩
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩) <;> rw [hu, hv] <;> ring

/-- Exact first-principles BHC conditioning `κ_BHC = κM` for Motzkin (`P10a-c`) on `(0, 1/2]`. -/
theorem motzkin_bhc_exact {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {gs : List Poly2} (hgs : gs ∈ ([gDisk, gSquare, gSquareProd] : List (List Poly2))) :
    bhcCond (motzkinEps ε) gs = (2 + 3 * ε ^ 2 + ε ^ 6) / (4 * ε ^ 4) ∧
    bhcCond (motzkinScaled ε) gs = (2 + 3 * ε ^ 2 + ε ^ 6) / (4 * ε ^ 4) := by
  set N : ℝ := 2 + 3 * ε ^ 2 + ε ^ 6
  have hN_eq : polyL1Norm (motzkinScaled ε) = N := motzkinScaled_polyL1Norm hε0
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have hε4 : ε ^ 4 ≤ 1 / 16 := by nlinarith [show ε ^ 4 = (ε ^ 2) ^ 2 by ring]
  have hβ_le_half : 4 * ε ^ 4 / N ≤ 1 / 2 := by
    rw [div_le_iff₀ hN_pos]; dsimp [N]
    nlinarith [sq_nonneg ε, pow_nonneg (le_of_lt hε0) 6]
  have hpt : ∀ z ∈ zeroSet (motzkinScaled ε) gs,
      bhcPointMargin (motzkinScaled ε) gs z = ((4 * ε ^ 4 / N : ℝ) : EReal) := by
    intro z hz
    obtain ⟨hx2, hy2⟩ := (motzkinScaled_eval_eq_zero_iff hε0 z).mp hz.2
    have hge_half := gs_eval_ge_half hgs (z := z) (by linarith)
    have hgrad0 : ∀ k : Fin 2, grad2 (motzkinScaled ε) z k = 0 := by
      intro k; fin_cases k
      · change grad2 (motzkinScaled ε) z 0 = 0
        have h : grad2 (motzkinScaled ε) z 0 =
            2 * z 0 * z 1 ^ 2 * (2 * z 0 ^ 2 + z 1 ^ 2 - 3 * ε ^ 2) := by
          simp [grad2, eval2, motzkinScaled, X₀, X₁]; ring
        rw [h, hx2, hy2]; ring
      · change grad2 (motzkinScaled ε) z 1 = 0
        have h : grad2 (motzkinScaled ε) z 1 =
            2 * z 0 ^ 2 * z 1 * (z 0 ^ 2 + 2 * z 1 ^ 2 - 3 * ε ^ 2) := by
          simp [grad2, eval2, motzkinScaled, X₀, X₁]; ring
        rw [h, hx2, hy2]; ring
    have hhq : ∀ w : Fin 2 → ℝ, hessQuad (motzkinScaled ε) z w =
        4 * ε ^ 4 * norm2Sq w + 4 * (ε ^ 2 * w 0 + z 0 * z 1 * w 1) ^ 2 := by
      intro w
      have h00 : hess2 (motzkinScaled ε) z 0 0 = 8 * ε ^ 4 := by
        have h : hess2 (motzkinScaled ε) z 0 0 =
            12 * z 0 ^ 2 * z 1 ^ 2 + 2 * z 1 ^ 4 - 6 * ε ^ 2 * z 1 ^ 2 := by
          simp [hess2, eval2, motzkinScaled, X₀, X₁, pderiv_two, pderiv_four]; ring
        rw [h, show z 1 ^ 4 = (z 1 ^ 2) ^ 2 by ring, hx2, hy2]; ring
      have h11 : hess2 (motzkinScaled ε) z 1 1 = 8 * ε ^ 4 := by
        have h : hess2 (motzkinScaled ε) z 1 1 =
            2 * z 0 ^ 4 + 12 * z 0 ^ 2 * z 1 ^ 2 - 6 * ε ^ 2 * z 0 ^ 2 := by
          simp [hess2, eval2, motzkinScaled, X₀, X₁, pderiv_two, pderiv_four]; ring
        rw [h, show z 0 ^ 4 = (z 0 ^ 2) ^ 2 by ring, hx2, hy2]; ring
      have h01 : hess2 (motzkinScaled ε) z 0 1 = 4 * ε ^ 2 * z 0 * z 1 := by
        have h : hess2 (motzkinScaled ε) z 0 1 =
            8 * z 0 ^ 2 * (z 0 * z 1) + 8 * z 1 ^ 2 * (z 0 * z 1) - 12 * ε ^ 2 * z 0 * z 1 := by
          simp [hess2, eval2, motzkinScaled, X₀, X₁, pderiv_two, pderiv_four]; ring
        rw [h, hx2, hy2]; ring
      have h10 : hess2 (motzkinScaled ε) z 1 0 = 4 * ε ^ 2 * z 0 * z 1 := by
        have h : hess2 (motzkinScaled ε) z 1 0 =
            8 * z 0 ^ 2 * (z 0 * z 1) + 8 * z 1 ^ 2 * (z 0 * z 1) - 12 * ε ^ 2 * z 0 * z 1 := by
          simp [hess2, eval2, motzkinScaled, X₀, X₁, pderiv_two, pderiv_four]; ring
        rw [h, hx2, hy2]; ring
      simp only [hessQuad, Fin.sum_univ_two, h00, h01, h10, h11, norm2Sq]
      have hxy2 : (z 0 * z 1) ^ 2 = ε ^ 4 := by rw [mul_pow, hx2, hy2]; ring
      linear_combination -4 * w 1 ^ 2 * hxy2
    rw [← hN_eq]
    refine bhcPointMargin_interior (fun i => by linarith [hge_half i]) hgrad0 (by rw [hN_eq]; exact hN_pos)
      (fun w hw1 => by rw [hhq w, hw1]; nlinarith [sq_nonneg (ε ^ 2 * w 0 + z 0 * z 1 * w 1)])
      ⟨![1 / Real.sqrt 2, -(z 0 * z 1) / (ε ^ 2 * Real.sqrt 2)], ?_, ?_⟩
      (fun i => le_trans (by rw [hN_eq]; exact hβ_le_half) (hge_half i))
    · simp only [norm2Sq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [hne, ne_of_gt hε0]
      rw [show z 0 ^ 2 * z 1 ^ 2 = ε ^ 4 by rw [hx2, hy2]; ring, hs2]; ring
    · rw [hhq]
      simp only [norm2Sq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [hne, ne_of_gt hε0]
      rw [show z 0 ^ 2 * z 1 ^ 2 = ε ^ 4 by rw [hx2, hy2]; ring, hs2]; ring
  have hz0 : (![ε, ε] : Fin 2 → ℝ) ∈ zeroSet (motzkinScaled ε) gs := by
    refine ⟨fun g hg => ?_, (motzkinScaled_eval_eq_zero_iff hε0 _).mpr ⟨by simp, by simp⟩⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
    linarith [gs_eval_ge_half hgs (z := ![ε, ε]) (by simp; linarith) i]
  have hmarginE : bhcMarginEReal (motzkinScaled ε) gs = ((4 * ε ^ 4 / N : ℝ) : EReal) := by
    unfold bhcMarginEReal
    have hs : sInf { r : EReal | ∃ z ∈ zeroSet (motzkinScaled ε) gs,
        r = bhcPointMargin (motzkinScaled ε) gs z } = ((4 * ε ^ 4 / N : ℝ) : EReal) := by
      apply sInf_ereal_eq_coe
      · exact ⟨![ε, ε], hz0, (hpt _ hz0).symm⟩
      · rintro r ⟨z, hz, rfl⟩; rw [hpt z hz]
    rw [hs, show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, min_eq_right (EReal.coe_le_coe_iff.mpr (by linarith))]
  have hsc : bhcCond (motzkinScaled ε) gs = N / (4 * ε ^ 4) := by
    simp only [bhcCond, bhcMargin, hmarginE, EReal.toReal_coe, inv_div]
  exact ⟨by rw [motzkinEps, bhcCond_C_mul (by positivity), hsc], hsc⟩

/-- Exact first-principles BHC conditioning `κ_BHC = κR` for Robinson (`P11a-c`) on `(0, 1/2]`. -/
theorem robinson_bhc_exact {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {gs : List Poly2} (hgs : gs ∈ ([gDisk, gSquare, gSquareProd] : List (List Poly2))) :
    bhcCond (robinsonEps ε) gs = (4 + 5 * ε ^ 2 + 2 * ε ^ 4 + ε ^ 6) / (2 * ε ^ 4) ∧
    bhcCond (robinsonScaled ε) gs = (4 + 5 * ε ^ 2 + 2 * ε ^ 4 + ε ^ 6) / (2 * ε ^ 4) := by
  set N : ℝ := 4 + 5 * ε ^ 2 + 2 * ε ^ 4 + ε ^ 6
  have hN_eq : polyL1Norm (robinsonScaled ε) = N := robinsonScaled_polyL1Norm hε0
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have hε4 : ε ^ 4 ≤ 1 / 16 := by nlinarith [show ε ^ 4 = (ε ^ 2) ^ 2 by ring]
  have hβ4_le_half : 4 * ε ^ 4 / N ≤ 1 / 2 := by
    rw [div_le_iff₀ hN_pos]; dsimp [N]
    nlinarith [sq_nonneg ε, pow_nonneg (le_of_lt hε0) 6]
  have hβ2_le_half : 2 * ε ^ 4 / N ≤ 1 / 2 := by
    have : 2 * ε ^ 4 / N ≤ 4 * ε ^ 4 / N := div_le_div_of_nonneg_right (by linarith [pow_pos hε0 4]) (le_of_lt hN_pos)
    linarith
  have hgrad_eval : ∀ z : Fin 2 → ℝ,
      grad2 (robinsonScaled ε) z 0 =
        2 * z 0 * (3 * z 0 ^ 4 - 2 * z 0 ^ 2 * z 1 ^ 2 - z 1 ^ 4 - 2 * ε ^ 2 * z 0 ^ 2 - ε ^ 4 + 3 * ε ^ 2 * z 1 ^ 2) ∧
      grad2 (robinsonScaled ε) z 1 =
        2 * z 1 * (3 * z 1 ^ 4 - z 0 ^ 4 - 2 * z 0 ^ 2 * z 1 ^ 2 - 2 * ε ^ 2 * z 1 ^ 2 - ε ^ 4 + 3 * ε ^ 2 * z 0 ^ 2) := by
    intro z; constructor <;>
      (simp [grad2, eval2, robinsonScaled, X₀, X₁]; ring)
  have hhess_eval : ∀ z : Fin 2 → ℝ,
      hess2 (robinsonScaled ε) z 0 0 =
        30 * z 0 ^ 4 - 12 * z 0 ^ 2 * z 1 ^ 2 - 2 * z 1 ^ 4 - 12 * ε ^ 2 * z 0 ^ 2 - 2 * ε ^ 4 + 6 * ε ^ 2 * z 1 ^ 2 ∧
      hess2 (robinsonScaled ε) z 1 1 =
        30 * z 1 ^ 4 - 2 * z 0 ^ 4 - 12 * z 0 ^ 2 * z 1 ^ 2 - 12 * ε ^ 2 * z 1 ^ 2 - 2 * ε ^ 4 + 6 * ε ^ 2 * z 0 ^ 2 ∧
      hess2 (robinsonScaled ε) z 0 1 = -8 * z 0 ^ 2 * (z 0 * z 1) - 8 * z 1 ^ 2 * (z 0 * z 1) + 12 * ε ^ 2 * z 0 * z 1 ∧
      hess2 (robinsonScaled ε) z 1 0 = -8 * z 0 ^ 2 * (z 0 * z 1) - 8 * z 1 ^ 2 * (z 0 * z 1) + 12 * ε ^ 2 * z 0 * z 1 := by
    intro z; refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp [hess2, eval2, robinsonScaled, X₀, X₁, pderiv_two, pderiv_four, pderiv_six]; ring)
  have hcase_axisX : ∀ z : Fin 2 → ℝ, z 0 ^ 2 = ε ^ 2 → z 1 = 0 →
      bhcPointMargin (robinsonScaled ε) gs z = ((2 * ε ^ 4 / N : ℝ) : EReal) := by
    intro z hx2 hy0
    obtain ⟨hg0, hg1⟩ := hgrad_eval z
    obtain ⟨h00, h11, h01, h10⟩ := hhess_eval z
    have hge_half := gs_eval_ge_half hgs (z := z) (by rw [hx2, hy0]; linarith)
    have hgrad0 : ∀ k : Fin 2, grad2 (robinsonScaled ε) z k = 0 := fun k => by
      fin_cases k
      · change grad2 (robinsonScaled ε) z 0 = 0
        rw [hg0, hy0, show z 0 ^ 4 = (z 0 ^ 2) ^ 2 by ring, hx2]; ring
      · change grad2 (robinsonScaled ε) z 1 = 0; rw [hg1, hy0]; ring
    have hhq : ∀ w : Fin 2 → ℝ, hessQuad (robinsonScaled ε) z w =
        16 * ε ^ 4 * w 0 ^ 2 + 2 * ε ^ 4 * w 1 ^ 2 := fun w => by
      simp only [hessQuad, Fin.sum_univ_two, h00, h01, h10, h11, hy0]
      rw [show z 0 ^ 4 = (z 0 ^ 2) ^ 2 by ring, hx2]; ring
    rw [← hN_eq]
    refine bhcPointMargin_interior (fun i => by linarith [hge_half i]) hgrad0 (by rw [hN_eq]; exact hN_pos)
      (fun w hw1 => by rw [hhq w]; simp only [norm2Sq] at hw1; nlinarith [pow_pos hε0 4, sq_nonneg (w 0)])
      ⟨![0, 1], by simp [norm2Sq], by rw [hhq]; simp⟩
      (fun i => le_trans (by rw [hN_eq]; exact hβ2_le_half) (hge_half i))
  have hpt_ge : ∀ z ∈ zeroSet (robinsonScaled ε) gs,
      ((2 * ε ^ 4 / N : ℝ) : EReal) ≤ bhcPointMargin (robinsonScaled ε) gs z := by
    intro z hz
    have hcase := (robinsonScaled_eval_eq_zero_iff hε0 z).mp hz.2
    obtain ⟨hg0, hg1⟩ := hgrad_eval z
    obtain ⟨h00, h11, h01, h10⟩ := hhess_eval z
    rcases hcase with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩
    · have hge_half := gs_eval_ge_half hgs (z := z) (by linarith)
      have hgrad0 : ∀ k : Fin 2, grad2 (robinsonScaled ε) z k = 0 := fun k => by
        fin_cases k
        · change grad2 (robinsonScaled ε) z 0 = 0
          rw [hg0, show z 0 ^ 4 = (z 0 ^ 2) ^ 2 by ring, show z 1 ^ 4 = (z 1 ^ 2) ^ 2 by ring, hx2, hy2]; ring
        · change grad2 (robinsonScaled ε) z 1 = 0
          rw [hg1, show z 0 ^ 4 = (z 0 ^ 2) ^ 2 by ring, show z 1 ^ 4 = (z 1 ^ 2) ^ 2 by ring, hx2, hy2]; ring
      have hhq : ∀ w : Fin 2 → ℝ, hessQuad (robinsonScaled ε) z w =
          4 * ε ^ 4 * norm2Sq w + 4 * (ε ^ 2 * w 0 - z 0 * z 1 * w 1) ^ 2 := fun w => by
        simp only [hessQuad, Fin.sum_univ_two, h00, h01, h10, h11, norm2Sq]
        have hx4 : z 0 ^ 4 = ε ^ 4 := by rw [show z 0 ^ 4 = (z 0 ^ 2) ^ 2 by ring, hx2]; ring
        have hy4 : z 1 ^ 4 = ε ^ 4 := by rw [show z 1 ^ 4 = (z 1 ^ 2) ^ 2 by ring, hy2]; ring
        rw [hx4, hy4, hx2, hy2]
        have hxy2 : (z 0 * z 1) ^ 2 = ε ^ 4 := by rw [mul_pow, hx2, hy2]; ring
        linear_combination -4 * w 1 ^ 2 * hxy2
      have hval : bhcPointMargin (robinsonScaled ε) gs z = ((4 * ε ^ 4 / N : ℝ) : EReal) := by
        rw [← hN_eq]
        refine bhcPointMargin_interior (fun i => by linarith [hge_half i]) hgrad0 (by rw [hN_eq]; exact hN_pos)
          (fun w hw1 => by rw [hhq w, hw1]; nlinarith [sq_nonneg (ε ^ 2 * w 0 - z 0 * z 1 * w 1)])
          ⟨![1 / Real.sqrt 2, (z 0 * z 1) / (ε ^ 2 * Real.sqrt 2)], ?_, ?_⟩
          (fun i => le_trans (by rw [hN_eq]; exact hβ4_le_half) (hge_half i))
        · simp only [norm2Sq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
          field_simp [hne, ne_of_gt hε0]
          rw [show z 0 ^ 2 * z 1 ^ 2 = ε ^ 4 by rw [hx2, hy2]; ring, hs2]; ring
        · rw [hhq]
          simp only [norm2Sq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
          field_simp [hne, ne_of_gt hε0]
          rw [show z 0 ^ 2 * z 1 ^ 2 = ε ^ 4 by rw [hx2, hy2]; ring, hs2]; ring
      rw [hval, EReal.coe_le_coe_iff]
      exact div_le_div_of_nonneg_right (by linarith [pow_pos hε0 4]) (le_of_lt hN_pos)
    · rw [hcase_axisX z hx2 (sq_eq_zero_iff.mp hy2)]
    · have hx0 : z 0 = 0 := sq_eq_zero_iff.mp hx2
      have hge_half := gs_eval_ge_half hgs (z := z) (by linarith)
      have hgrad0 : ∀ k : Fin 2, grad2 (robinsonScaled ε) z k = 0 := fun k => by
        fin_cases k
        · change grad2 (robinsonScaled ε) z 0 = 0; rw [hg0, hx0]; ring
        · change grad2 (robinsonScaled ε) z 1 = 0
          rw [hg1, hx0, show z 1 ^ 4 = (z 1 ^ 2) ^ 2 by ring, hy2]; ring
      have hhq : ∀ w : Fin 2 → ℝ, hessQuad (robinsonScaled ε) z w =
          2 * ε ^ 4 * w 0 ^ 2 + 16 * ε ^ 4 * w 1 ^ 2 := fun w => by
        simp only [hessQuad, Fin.sum_univ_two, h00, h01, h10, h11, hx0]
        rw [show z 1 ^ 4 = (z 1 ^ 2) ^ 2 by ring, hy2]; ring
      have hval : bhcPointMargin (robinsonScaled ε) gs z = ((2 * ε ^ 4 / N : ℝ) : EReal) := by
        rw [← hN_eq]
        refine bhcPointMargin_interior (fun i => by linarith [hge_half i]) hgrad0 (by rw [hN_eq]; exact hN_pos)
          (fun w hw1 => by rw [hhq w]; simp only [norm2Sq] at hw1; nlinarith [pow_pos hε0 4, sq_nonneg (w 1)])
          ⟨![1, 0], by simp [norm2Sq], by rw [hhq]; simp⟩
          (fun i => le_trans (by rw [hN_eq]; exact hβ2_le_half) (hge_half i))
      rw [hval]
  have hz0 : (![ε, 0] : Fin 2 → ℝ) ∈ zeroSet (robinsonScaled ε) gs := by
    refine ⟨fun g hg => ?_, (robinsonScaled_eval_eq_zero_iff hε0 _).mpr (Or.inr (Or.inl ⟨by simp, by simp⟩))⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
    linarith [gs_eval_ge_half hgs (z := ![ε, 0]) (by simp; linarith) i]
  have hmarginE : bhcMarginEReal (robinsonScaled ε) gs = ((2 * ε ^ 4 / N : ℝ) : EReal) := by
    unfold bhcMarginEReal
    have hs : sInf { r : EReal | ∃ z ∈ zeroSet (robinsonScaled ε) gs,
        r = bhcPointMargin (robinsonScaled ε) gs z } = ((2 * ε ^ 4 / N : ℝ) : EReal) := by
      apply sInf_ereal_eq_coe
      · exact ⟨![ε, 0], hz0, (hcase_axisX ![ε, 0] (by simp) (by simp)).symm⟩
      · rintro r ⟨z, hz, rfl⟩; exact hpt_ge z hz
    rw [hs, show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, min_eq_right (EReal.coe_le_coe_iff.mpr (by linarith))]
  have hsc : bhcCond (robinsonScaled ε) gs = N / (2 * ε ^ 4) := by
    simp only [bhcCond, bhcMargin, hmarginE, EReal.toReal_coe, inv_div]
  exact ⟨by rw [robinsonEps, bhcCond_C_mul (by positivity), hsc], hsc⟩

end MotzkinRobinsonBHC

/-! ### Section 2: Bolzano–Weierstrass Unboundedness & Main Theorem 3A Assembly -/

section MotzkinRobinsonUnbounded

private theorem inTruncQM_gs_to_disk {d : ℕ} {gs : List Poly2} {f : Poly2}
    (hgs : gs ∈ ([gDisk, gSquare, gSquareProd] : List (List Poly2)))
    (hf : InTruncQM d gs f) : InTruncQM d gDisk f := by
  have h1mx_ne : (1 - X₀ ^ 2 : Poly2) ≠ 0 := fun h => by
    have := congr_arg (eval2 0) h; norm_num at this
  have h1my_ne : (1 - X₁ ^ 2 : Poly2) ≠ 0 := fun h => by
    have := congr_arg (eval2 0) h; norm_num at this
  have h1mx_deg : (1 - X₀ ^ 2 : Poly2).totalDegree = 2 := by
    apply le_antisymm
    · exact le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp)
        (le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₀])))
    · have h := restrictY0_natDegree_le (1 - X₀ ^ 2)
      have h2 : (1 - X ^ 2 : ℝ[X]).natDegree = 2 := by
        rw [show (1 - X ^ 2 : ℝ[X]) = -(X ^ 2) + 1 by ring, natDegree_add_eq_left_of_natDegree_lt] <;> simp
      simpa [h2] using h
  have h1my_deg : (1 - X₁ ^ 2 : Poly2).totalDegree = 2 := by
    apply le_antisymm
    · exact le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp)
        (le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₁])))
    · have h := rayPoly_natDegree_le ![0, 1] (1 - X₁ ^ 2)
      have hr : rayPoly ![0, 1] (1 - X₁ ^ 2) = 1 - X ^ 2 := by
        simp [rayPoly, X₁, map_sub, map_one, map_pow]
      have h2 : (1 - X ^ 2 : ℝ[X]).natDegree = 2 := by
        rw [show (1 - X ^ 2 : ℝ[X]) = -(X ^ 2) + 1 by ring, natDegree_add_eq_left_of_natDegree_lt] <;> simp
      rw [hr, h2] at h; exact h
  have hdisk_deg : (1 - X₀ ^ 2 - X₁ ^ 2 : Poly2).totalDegree ≤ 2 :=
    le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by omega)
      (le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₁])))
  have hgenX : ∀ σ : Poly2, IsSOS σ → (σ * (1 - X₀ ^ 2)).totalDegree ≤ d →
      InTruncQM d gDisk (σ * (1 - X₀ ^ 2)) := by
    intro σ hσ hd
    by_cases h0 : σ = 0
    · simp [h0, inTruncQM_zero]
    · rw [totalDegree_mul_eq h0 h1mx_ne, h1mx_deg] at hd
      have hid : σ * (1 - X₀ ^ 2) = σ * X₁ ^ 2 + σ * (1 - X₀ ^ 2 - X₁ ^ 2) := by ring
      rw [hid]
      exact inTruncQM_add
        (inTruncQM_of_isSOS (isSOS_mul hσ (isSOS_sq X₁))
          (le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [totalDegree_sq]; simp [X₁]; omega)))
        (inTruncQM_gen_mul (gs := gDisk) ⟨0, by simp [gDisk]⟩ hσ
          (by change (σ * (1 - X₀ ^ 2 - X₁ ^ 2)).totalDegree ≤ d; exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)))
  have hgenY : ∀ σ : Poly2, IsSOS σ → (σ * (1 - X₁ ^ 2)).totalDegree ≤ d →
      InTruncQM d gDisk (σ * (1 - X₁ ^ 2)) := by
    intro σ hσ hd
    by_cases h0 : σ = 0
    · simp [h0, inTruncQM_zero]
    · rw [totalDegree_mul_eq h0 h1my_ne, h1my_deg] at hd
      have hid : σ * (1 - X₁ ^ 2) = σ * X₀ ^ 2 + σ * (1 - X₀ ^ 2 - X₁ ^ 2) := by ring
      rw [hid]
      exact inTruncQM_add
        (inTruncQM_of_isSOS (isSOS_mul hσ (isSOS_sq X₀))
          (le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [totalDegree_sq]; simp [X₀]; omega)))
        (inTruncQM_gen_mul (gs := gDisk) ⟨0, by simp [gDisk]⟩ hσ
          (by change (σ * (1 - X₀ ^ 2 - X₁ ^ 2)).totalDegree ≤ d; exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)))
  have hgenXY : ∀ σ : Poly2, IsSOS σ → (σ * ((1 - X₀ ^ 2) * (1 - X₁ ^ 2))).totalDegree ≤ d →
      InTruncQM d gDisk (σ * ((1 - X₀ ^ 2) * (1 - X₁ ^ 2))) := by
    intro σ hσ hd
    by_cases h0 : σ = 0
    · simp [h0, inTruncQM_zero]
    · have hp_ne : ((1 - X₀ ^ 2) * (1 - X₁ ^ 2) : Poly2) ≠ 0 := mul_ne_zero h1mx_ne h1my_ne
      have hp_deg : ((1 - X₀ ^ 2) * (1 - X₁ ^ 2) : Poly2).totalDegree = 4 := by
        rw [totalDegree_mul_eq h1mx_ne h1my_ne, h1mx_deg, h1my_deg]
      rw [totalDegree_mul_eq h0 hp_ne, hp_deg] at hd
      have hid : σ * ((1 - X₀ ^ 2) * (1 - X₁ ^ 2)) = σ * (X₀ * X₁) ^ 2 + σ * (1 - X₀ ^ 2 - X₁ ^ 2) := by ring
      rw [hid]
      have hxy1 : (X₀ * X₁ : Poly2).totalDegree ≤ 2 :=
        le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [X₀, X₁])
      have hxy2 : ((X₀ * X₁) ^ 2 : Poly2).totalDegree ≤ 4 := by rw [totalDegree_sq]; omega
      exact inTruncQM_add
        (inTruncQM_of_isSOS (isSOS_mul hσ (isSOS_sq (X₀ * X₁)))
          (le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)))
        (inTruncQM_gen_mul (gs := gDisk) ⟨0, by simp [gDisk]⟩ hσ
          (by change (σ * (1 - X₀ ^ 2 - X₁ ^ 2)).totalDegree ≤ d; exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hgs
  rcases hgs with rfl | rfl | rfl
  · exact hf
  · rcases hf with ⟨σ₀, σs, hσ₀, hd₀, hσs, rfl⟩
    change InTruncQM d gDisk (σ₀ + ∑ i : Fin 2, σs i * gSquare.get i)
    rw [Fin.sum_univ_two]
    exact inTruncQM_add (inTruncQM_of_isSOS hσ₀ hd₀)
      (inTruncQM_add (hgenX _ (hσs ⟨0, by simp [gSquare]⟩).1 (hσs ⟨0, by simp [gSquare]⟩).2)
        (hgenY _ (hσs ⟨1, by simp [gSquare]⟩).1 (hσs ⟨1, by simp [gSquare]⟩).2))
  · rcases hf with ⟨σ₀, σs, hσ₀, hd₀, hσs, rfl⟩
    change InTruncQM d gDisk (σ₀ + ∑ i : Fin 3, σs i * gSquareProd.get i)
    rw [Fin.sum_univ_three]
    exact inTruncQM_add (inTruncQM_of_isSOS hσ₀ hd₀)
      (inTruncQM_add
        (inTruncQM_add (hgenX _ (hσs ⟨0, by simp [gSquareProd]⟩).1 (hσs ⟨0, by simp [gSquareProd]⟩).2)
          (hgenY _ (hσs ⟨1, by simp [gSquareProd]⟩).1 (hσs ⟨1, by simp [gSquareProd]⟩).2))
        (hgenXY _ (hσs ⟨2, by simp [gSquareProd]⟩).1 (hσs ⟨2, by simp [gSquareProd]⟩).2))

private theorem isSOS_of_psd_gram : ∀ (N : ℕ) (φ : Fin N → Poly2) (G : Fin N → Fin N → ℝ),
    (∀ i j, G i j = G j i) →
    (∀ v : Fin N → ℝ, 0 ≤ ∑ i, ∑ j, v i * G i j * v j) →
    IsSOS (∑ i : Fin N, ∑ j : Fin N, MvPolynomial.C (G i j) * φ i * φ j)
  | 0, _, _, _, _ => by simp [isSOS_zero]
  | N + 1, φ, G, hsym, hpsd => by
    have ha_nn : 0 ≤ G 0 0 := by
      have h := hpsd (fun k => if k = 0 then 1 else 0)
      simp only [Fin.sum_univ_succ, ite_true, Fin.succ_ne_zero, ite_false, one_mul, mul_one,
        zero_mul, mul_zero, Finset.sum_const_zero, add_zero] at h
      exact h
    rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
    · have hrow0 : ∀ i : Fin N, G 0 i.succ = 0 := by
        intro i; by_contra hne
        set c := G 0 i.succ; set b := G i.succ i.succ; set t := -(b + 1) / (2 * c)
        have hv := hpsd (fun k => if k = 0 then t else if k = i.succ then 1 else 0)
        have hsum_i : ∀ f : Fin N → ℝ, (∑ j : Fin N, (if j.succ = i.succ then (1 : ℝ) else 0) * f j) = f i := fun f => by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Fin.succ_inj.ne.mpr hji]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hsum_i' : ∀ f : Fin N → ℝ, (∑ j : Fin N, f j * (if j.succ = i.succ then (1 : ℝ) else 0)) = f i := fun f => by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Fin.succ_inj.ne.mpr hji]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp only [Fin.sum_univ_succ, ite_true, Fin.succ_ne_zero, ite_false, ← ha0, mul_zero,
          zero_mul, zero_add] at hv
        rw [Finset.sum_add_distrib, hsum_i'] at hv
        have h2a : ∑ x : Fin N, (if x.succ = i.succ then (1 : ℝ) else 0) * G x.succ 0 * t = G i.succ 0 * t := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Fin.succ_inj.ne.mpr hji]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2b : ∑ x : Fin N, ∑ y : Fin N,
            (if x.succ = i.succ then (1 : ℝ) else 0) * G x.succ y.succ *
              (if y.succ = i.succ then (1 : ℝ) else 0) = G i.succ i.succ := by
          rw [Finset.sum_eq_single i]
          · simp only [ite_true, one_mul]; exact hsum_i' (fun y => G i.succ y.succ)
          · intro j _ hji; simp [Fin.succ_inj.ne.mpr hji]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h2a, h2b, ← hsym 0 i.succ] at hv
        have hval : t * c + c * t + b = -1 := by
          have hne' : G 0 i.succ ≠ 0 := hne
          dsimp [t, c, b]; field_simp [hne']; ring
        linarith
      have heq : (∑ p : Fin (N + 1), ∑ q : Fin (N + 1), MvPolynomial.C (G p q) * φ p * φ q) =
          ∑ i : Fin N, ∑ j : Fin N, MvPolynomial.C (G i.succ j.succ) * φ i.succ * φ j.succ := by
        simp only [Fin.sum_univ_succ, ← ha0, map_zero, zero_mul, zero_add, hrow0,
          fun i => (hsym 0 (Fin.succ i)).symm.trans (hrow0 i), Finset.sum_const_zero]
      rw [heq]
      exact isSOS_of_psd_gram N (fun i => φ i.succ) (fun i j => G i.succ j.succ)
        (fun i j => hsym i.succ j.succ) (fun w => by
          have hv := hpsd (Fin.cons 0 w)
          simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_mul, mul_zero,
            Finset.sum_const_zero, zero_add] at hv
          exact hv)
    · set a := G 0 0; set s := Real.sqrt a
      have hs_pos : 0 < s := Real.sqrt_pos.mpr ha_pos
      have hs2 : s ^ 2 = a := Real.sq_sqrt (le_of_lt ha_pos)
      let G' : Fin N → Fin N → ℝ := fun i j => G i.succ j.succ - G 0 i.succ * G 0 j.succ / a
      have hG'_psd : ∀ w : Fin N → ℝ, 0 ≤ ∑ i, ∑ j, w i * G' i j * w j := by
        intro w
        set S := ∑ j : Fin N, G 0 j.succ * w j
        have hv := hpsd (Fin.cons (-S / a) w)
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hv
        have h1 : ∑ j : Fin N, (-S / a) * G 0 j.succ * w j = (-S / a) * S := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        have h2 : ∑ i : Fin N, w i * G i.succ 0 * (-S / a) = (-S / a) * S := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [hsym i.succ 0]; ring
        have h3 : ∑ i : Fin N, ∑ j : Fin N, w i * G' i j * w j =
            (∑ i : Fin N, ∑ j : Fin N, w i * G i.succ j.succ * w j) - S ^ 2 / a := by
          have hsub : ∀ i : Fin N, ∑ j : Fin N, w i * G' i j * w j =
              (∑ j : Fin N, w i * G i.succ j.succ * w j) - (G 0 i.succ * w i) * S / a := fun i => by
            simp only [G', mul_sub, sub_mul, Finset.sum_sub_distrib]
            congr 1; rw [Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ => by ring
          simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul]
          congr 1; ring
        rw [Finset.sum_add_distrib, h1, h2] at hv
        have hcomb : (-S / a) * a * (-S / a) + (-S / a) * S + (-S / a) * S = -(S ^ 2 / a) := by
          field_simp [ne_of_gt ha_pos]; ring
        linarith
      let L : Poly2 := MvPolynomial.C s * φ 0 + ∑ i : Fin N, MvPolynomial.C (G 0 i.succ / s) * φ i.succ
      have hid : (∑ p : Fin (N + 1), ∑ q : Fin (N + 1), MvPolynomial.C (G p q) * φ p * φ q) =
          L ^ 2 + ∑ i : Fin N, ∑ j : Fin N, MvPolynomial.C (G' i j) * φ i.succ * φ j.succ := by
        apply MvPolynomial.funext; intro z
        set f : Fin (N + 1) → ℝ := fun k => MvPolynomial.eval z (φ k)
        set T : ℝ := ∑ i : Fin N, G 0 i.succ * f i.succ
        simp only [L, map_add, map_pow, map_sum, map_mul, MvPolynomial.eval_C, Fin.sum_univ_succ]
        have hL_sum : ∑ i : Fin N, G 0 i.succ / s * f i.succ = T / s := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
        have hR1 : ∑ j : Fin N, G 0 j.succ * f 0 * f j.succ = f 0 * T := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        have hR2 : ∑ i : Fin N, G i.succ 0 * f i.succ * f 0 = f 0 * T := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [hsym i.succ 0]; ring
        have hG'_sum : ∑ i : Fin N, ∑ j : Fin N, G' i j * f i.succ * f j.succ =
            (∑ i : Fin N, ∑ j : Fin N, G i.succ j.succ * f i.succ * f j.succ) - T ^ 2 / a := by
          have hsub : ∀ i : Fin N, ∑ j : Fin N, G' i j * f i.succ * f j.succ =
              (∑ j : Fin N, G i.succ j.succ * f i.succ * f j.succ) - (G 0 i.succ * f i.succ) * T / a := fun i => by
            simp only [G', sub_mul, Finset.sum_sub_distrib]
            congr 1; rw [Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ => by ring
          simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul]
          congr 1; ring
        rw [Finset.sum_add_distrib, hR1, hR2, hL_sum, hG'_sum]
        have halg : (s * f 0 + T / s) ^ 2 - T ^ 2 / a = a * f 0 * f 0 + f 0 * T + f 0 * T := by
          field_simp [ne_of_gt hs_pos, ne_of_gt ha_pos]
          rw [hs2]; ring
        linarith
      rw [hid]
      exact isSOS_add (isSOS_sq L)
        (isSOS_of_psd_gram N (fun i => φ i.succ) G' (fun i j => by dsimp [G']; rw [hsym i.succ j.succ]; ring) hG'_psd)

private noncomputable def sliceY (y : ℝ) : Poly2 →ₐ[ℝ] ℝ[X] :=
  MvPolynomial.aeval ![Polynomial.X, Polynomial.C y]

private noncomputable def sliceX (x : ℝ) : Poly2 →ₐ[ℝ] ℝ[X] :=
  MvPolynomial.aeval ![Polynomial.C x, Polynomial.X]

private theorem eval_sliceY (y x : ℝ) (p : Poly2) : (sliceY y p).eval x = eval2 ![x, y] p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [sliceY, eval2, Polynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [map_mul, eval_mul, eval2_mul, hp]; fin_cases i <;> simp [sliceY, eval2]

private theorem eval_sliceX (x y : ℝ) (p : Poly2) : (sliceX x p).eval y = eval2 ![x, y] p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [sliceX, eval2, Polynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [map_mul, eval_mul, eval2_mul, hp]; fin_cases i <;> simp [sliceX, eval2]

private theorem sliceY_natDegree_le (y : ℝ) (p : Poly2) : (sliceY y p).natDegree ≤ p.totalDegree := by
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun s hs => ?_)
  dsimp only [Function.comp_apply]
  rw [sliceY, MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← map_pow]
  rw [show Polynomial.C (p.coeff s) * (X ^ s 0 * Polynomial.C (y ^ s 1)) =
      Polynomial.C (p.coeff s * y ^ s 1) * X ^ s 0 by rw [map_mul]; ring]
  refine le_trans (natDegree_C_mul_le _ _) (by
    rw [natDegree_X_pow]
    have hmem : s.sum (fun _ e => e) ≤ p.totalDegree :=
      Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m.sum fun _ e => e) hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hmem; omega)

private theorem sliceX_natDegree_le (x : ℝ) (p : Poly2) : (sliceX x p).natDegree ≤ p.totalDegree := by
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun s hs => ?_)
  dsimp only [Function.comp_apply]
  rw [sliceX, MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← map_pow]
  rw [show Polynomial.C (p.coeff s) * (Polynomial.C (x ^ s 0) * X ^ s 1) =
      Polynomial.C (p.coeff s * x ^ s 0) * X ^ s 1 by rw [map_mul]; ring]
  refine le_trans (natDegree_C_mul_le _ _) (by
    rw [natDegree_X_pow]
    have hmem : s.sum (fun _ e => e) ≤ p.totalDegree :=
      Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m.sum fun _ e => e) hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hmem; omega)

private theorem poly2_eq_of_eval2_eq_box {P Q : Poly2}
    (h : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ y ∈ Set.Icc (0 : ℝ) (1 / 2), eval2 ![x, y] P = eval2 ![x, y] Q) :
    P = Q := by
  have hinf : (Set.Icc (0 : ℝ) (1 / 2)).Infinite := Set.Icc_infinite (by norm_num)
  have h1 : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ x : ℝ, eval2 ![x, y] (P - Q) = 0 := by
    intro y hy
    have h0 : sliceY y (P - Q) = 0 :=
      Polynomial.eq_zero_of_infinite_isRoot _ (hinf.mono fun x hx => by
        simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, eval_sliceY, eval2_sub]
        exact sub_eq_zero.mpr (h x hx y hy))
    intro x; rw [← eval_sliceY, h0, eval_zero]
  have h2 : ∀ x y : ℝ, eval2 ![x, y] (P - Q) = 0 := by
    intro x
    have h0 : sliceX x (P - Q) = 0 :=
      Polynomial.eq_zero_of_infinite_isRoot _ (hinf.mono fun y hy => by
        simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, eval_sliceX]; exact h1 y hy x)
    intro y; rw [← eval_sliceX, h0, eval_zero]
  apply sub_eq_zero.mp; apply MvPolynomial.funext; intro z
  have hz : ![z 0, z 1] = z := by ext k; fin_cases k <;> simp
  simpa [eval2, hz] using h2 (z 0) (z 1)

private noncomputable def gridPt (m : ℕ) (u : Fin m) : ℝ := (u : ℝ) / (2 * (m : ℝ))

private noncomputable def lagr1 (m : ℕ) (u : Fin m) : ℝ[X] :=
  ∏ v ∈ Finset.univ.erase u, Polynomial.C ((gridPt m u - gridPt m v)⁻¹) * (X - Polynomial.C (gridPt m v))

private noncomputable def lagr2 (m : ℕ) (α : Fin m × Fin m) : Poly2 :=
  embedPoly X₀ (lagr1 m α.1) * embedPoly X₁ (lagr1 m α.2)

private theorem poly2_eq_lagr2_sum {k : ℕ} {p : Poly2} (hp : p.totalDegree ≤ k) :
    p = ∑ α : Fin (k + 1) × Fin (k + 1),
      MvPolynomial.C (eval2 ![gridPt (k + 1) α.1, gridPt (k + 1) α.2] p) * lagr2 (k + 1) α := by
  set m := k + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hpt_inj : Function.Injective (gridPt m) := fun u v h => by
    dsimp [gridPt] at h
    have h1 := (div_left_inj₀ (by positivity : (2 : ℝ) * (m : ℝ) ≠ 0)).mp h
    exact Fin.ext (by exact_mod_cast h1)
  have hlag1_eval : ∀ u w : Fin m, (lagr1 m u).eval (gridPt m w) = if u = w then 1 else 0 := by
    intro u w; unfold lagr1; rw [Polynomial.eval_prod]
    by_cases huw : u = w
    · subst huw; simp only [ite_true]
      exact Finset.prod_eq_one fun v hv => by
        have hne : gridPt m u - gridPt m v ≠ 0 :=
          sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hv).1 (hpt_inj h).symm
        simp [inv_mul_cancel₀ hne]
    · simp only [huw, ite_false]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm huw, Finset.mem_univ _⟩) (by simp)
  have hlag1_deg : ∀ u : Fin m, (lagr1 m u).natDegree ≤ k := fun u => by
    unfold lagr1
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    have h1 : ∀ v ∈ Finset.univ.erase u,
        (Polynomial.C ((gridPt m u - gridPt m v)⁻¹) * (X - Polynomial.C (gridPt m v))).natDegree ≤ 1 := fun v _ =>
      le_trans (natDegree_C_mul_le _ _) (le_of_eq (natDegree_X_sub_C _))
    have hsum := Finset.sum_le_sum h1
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_fin] at hsum
    omega
  have hlag2_eval : ∀ (α : Fin m × Fin m) (x y : ℝ),
      eval2 ![x, y] (lagr2 m α) = (lagr1 m α.1).eval x * (lagr1 m α.2).eval y := fun α x y => by
    have h0 : eval2 ![x, y] (embedPoly X₀ (lagr1 m α.1)) = (lagr1 m α.1).eval x := by
      have := (Polynomial.aeval_algHom_apply (MvPolynomial.aeval (![x, y] : Fin 2 → ℝ)) X₀ (lagr1 m α.1)).symm
      simpa [embedPoly, eval2, X₀] using this
    have h1 : eval2 ![x, y] (embedPoly X₁ (lagr1 m α.2)) = (lagr1 m α.2).eval y := by
      have := (Polynomial.aeval_algHom_apply (MvPolynomial.aeval (![x, y] : Fin 2 → ℝ)) X₁ (lagr1 m α.2)).symm
      simpa [embedPoly, eval2, X₁] using this
    rw [lagr2, eval2_mul, h0, h1]
  have hzero_fin : ∀ q : ℝ[X], q.natDegree ≤ k → (∀ u : Fin m, q.eval (gridPt m u) = 0) → q = 0 := by
    intro q hdeg hroots; by_contra hq0
    have hsub : Finset.univ.image (gridPt m) ⊆ q.roots.toFinset := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq0]; exact hroots u
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_univ, Fintype.card_fin] at hcard
    have := le_trans hcard (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' q))
    omega
  set Q : Poly2 := p - ∑ α : Fin m × Fin m,
      MvPolynomial.C (eval2 ![gridPt m α.1, gridPt m α.2] p) * lagr2 m α
  have hQ_grid : ∀ u v : Fin m, eval2 ![gridPt m u, gridPt m v] Q = 0 := fun u v => by
    dsimp [Q]; rw [eval2_sub, eval2_finset_sum]
    rw [Finset.sum_eq_single (u, v)]
    · rw [eval2_mul, eval2_C, hlag2_eval, hlag1_eval, hlag1_eval]; simp
    · intro α _ hα; rw [eval2_mul, eval2_C, hlag2_eval, hlag1_eval, hlag1_eval]
      by_cases h1 : α.1 = u
      · have h2 : α.2 ≠ v := fun h2 => hα (Prod.ext h1 h2)
        simp [h1, h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  have haeval_C_poly : ∀ (r : ℝ) (q : ℝ[X]), Polynomial.aeval (Polynomial.C r) q = Polynomial.C (q.eval r) := by
    intro r q
    simpa [Polynomial.algebraMap_eq] using Polynomial.aeval_algHom_apply (Algebra.ofId ℝ ℝ[X]) r q
  have hQ_sliceY : ∀ y : ℝ, (sliceY y Q).natDegree ≤ k := fun y => by
    dsimp [Q]; rw [map_sub, map_sum]
    refine le_trans (natDegree_sub_le _ _) (max_le (le_trans (sliceY_natDegree_le y p) hp) ?_)
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun α _ => ?_)
    dsimp only [Function.comp_apply]
    have hsy : sliceY y (lagr2 m α) = Polynomial.C ((lagr1 m α.2).eval y) * lagr1 m α.1 := by
      rw [lagr2, map_mul]
      have h0 : sliceY y (embedPoly X₀ (lagr1 m α.1)) = lagr1 m α.1 := by
        have := (Polynomial.aeval_algHom_apply (sliceY y) X₀ (lagr1 m α.1)).symm
        simpa [embedPoly, sliceY, X₀] using this
      have h1 : sliceY y (embedPoly X₁ (lagr1 m α.2)) = Polynomial.C ((lagr1 m α.2).eval y) := by
        have := (Polynomial.aeval_algHom_apply (sliceY y) X₁ (lagr1 m α.2)).symm
        simpa [embedPoly, sliceY, X₁, haeval_C_poly] using this
      rw [h0, h1, mul_comm]
    rw [map_mul, hsy, sliceY, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, ← mul_assoc, ← map_mul]
    exact le_trans (natDegree_C_mul_le _ _) (hlag1_deg α.1)
  have hQ_sliceX : ∀ x : ℝ, (sliceX x Q).natDegree ≤ k := fun x => by
    dsimp [Q]; rw [map_sub, map_sum]
    refine le_trans (natDegree_sub_le _ _) (max_le (le_trans (sliceX_natDegree_le x p) hp) ?_)
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun α _ => ?_)
    dsimp only [Function.comp_apply]
    have hsx : sliceX x (lagr2 m α) = Polynomial.C ((lagr1 m α.1).eval x) * lagr1 m α.2 := by
      rw [lagr2, map_mul]
      have h0 : sliceX x (embedPoly X₀ (lagr1 m α.1)) = Polynomial.C ((lagr1 m α.1).eval x) := by
        have := (Polynomial.aeval_algHom_apply (sliceX x) X₀ (lagr1 m α.1)).symm
        simpa [embedPoly, sliceX, X₀, haeval_C_poly] using this
      have h1 : sliceX x (embedPoly X₁ (lagr1 m α.2)) = lagr1 m α.2 := by
        have := (Polynomial.aeval_algHom_apply (sliceX x) X₁ (lagr1 m α.2)).symm
        simpa [embedPoly, sliceX, X₁] using this
      rw [h0, h1]
    rw [map_mul, hsx, sliceX, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, ← mul_assoc, ← map_mul]
    exact le_trans (natDegree_C_mul_le _ _) (hlag1_deg α.2)
  have h1 : ∀ v : Fin m, ∀ x : ℝ, eval2 ![x, gridPt m v] Q = 0 := fun v x => by
    have h0 := hzero_fin (sliceY (gridPt m v) Q) (hQ_sliceY _) (fun u => by rw [eval_sliceY]; exact hQ_grid u v)
    rw [← eval_sliceY, h0, eval_zero]
  have h2 : ∀ x y : ℝ, eval2 ![x, y] Q = 0 := fun x y => by
    have h0 := hzero_fin (sliceX x Q) (hQ_sliceX _) (fun v => by rw [eval_sliceX]; exact h1 v x)
    rw [← eval_sliceX, h0, eval_zero]
  apply sub_eq_zero.mp; apply MvPolynomial.funext; intro z
  have hz : ![z 0, z 1] = z := by ext i; fin_cases i <;> simp
  have hQ0 : eval2 z Q = 0 := by rw [← hz]; exact h2 (z 0) (z 1)
  simpa [Q, eval2] using hQ0

private theorem eval2_abs_le_polyL1Norm (F : Poly2) {z : Fin 2 → ℝ}
    (hz0 : |z 0| ≤ 1) (hz1 : |z 1| ≤ 1) : |eval2 z F| ≤ polyL1Norm F := by
  rw [eval2, MvPolynomial.eval_eq']
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s _ => ?_)
  rw [abs_mul, Fin.prod_univ_two, abs_mul, abs_pow, abs_pow]
  have h0 : |z 0| ^ s 0 ≤ 1 := pow_le_one₀ (abs_nonneg _) hz0
  have h1 : |z 1| ^ s 1 ≤ 1 := pow_le_one₀ (abs_nonneg _) hz1
  have hprod : |z 0| ^ s 0 * |z 1| ^ s 1 ≤ 1 := by
    calc |z 0| ^ s 0 * |z 1| ^ s 1 ≤ 1 * 1 := mul_le_mul h0 h1 (by positivity) (by norm_num)
    _ = 1 := one_mul 1
  exact mul_le_of_le_one_right (abs_nonneg _) hprod

private theorem list_mul_sum_abs_le (L : List Poly2) (x y : Fin 2 → ℝ) :
    |(L.map fun q => eval2 x q * eval2 y q).sum| ≤
      ((L.map fun q => eval2 x q ^ 2).sum + (L.map fun q => eval2 y q ^ 2).sum) / 2 := by
  induction L with
  | nil => simp
  | cons q t ih =>
    simp only [List.map_cons, List.sum_cons]
    have hq : |eval2 x q * eval2 y q| ≤ (eval2 x q ^ 2 + eval2 y q ^ 2) / 2 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg (eval2 x q + eval2 y q)],
        by nlinarith [sq_nonneg (eval2 x q - eval2 y q)]⟩
    linarith [abs_add_le (eval2 x q * eval2 y q) ((t.map fun r => eval2 x r * eval2 y r).sum)]

private theorem aeval_scale_inv_cancel {ε : ℝ} (hε : ε ≠ 0) (F : Poly2) :
    MvPolynomial.aeval ![MvPolynomial.C ε * X₀, MvPolynomial.C ε * X₁]
      (MvPolynomial.aeval ![MvPolynomial.C ε⁻¹ * X₀, MvPolynomial.C ε⁻¹ * X₁] F) = F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    have hi : MvPolynomial.aeval ![MvPolynomial.C ε * X₀, MvPolynomial.C ε * X₁]
        (MvPolynomial.aeval ![MvPolynomial.C ε⁻¹ * X₀, MvPolynomial.C ε⁻¹ * X₁] (MvPolynomial.X i : Poly2)) =
        (MvPolynomial.X i : Poly2) := by
      fin_cases i
      · change MvPolynomial.aeval ![MvPolynomial.C ε * X₀, MvPolynomial.C ε * X₁]
            (MvPolynomial.aeval ![MvPolynomial.C ε⁻¹ * X₀, MvPolynomial.C ε⁻¹ * X₁] X₀) = X₀
        rw [X₀, MvPolynomial.aeval_X, Matrix.cons_val_zero, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, Matrix.cons_val_zero, ← mul_assoc,
          ← MvPolynomial.C_mul, inv_mul_cancel₀ hε, map_one, one_mul]
      · change MvPolynomial.aeval ![MvPolynomial.C ε * X₀, MvPolynomial.C ε * X₁]
            (MvPolynomial.aeval ![MvPolynomial.C ε⁻¹ * X₀, MvPolynomial.C ε⁻¹ * X₁] X₁) = X₁
        rw [X₁, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X,
          Matrix.cons_val_one, Matrix.cons_val_zero, ← mul_assoc, ← MvPolynomial.C_mul,
          inv_mul_cancel₀ hε, map_one, one_mul]
    rw [hi]

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun n => ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem disk_approx_sos_seq {d : ℕ} {F : Poly2} (n : ℕ)
    (hn : InTruncQM d gDisk
      (MvPolynomial.aeval ![MvPolynomial.C ((1 / (2 * ((n + 1 : ℕ) : ℝ)))⁻¹) * X₀,
        MvPolynomial.C ((1 / (2 * ((n + 1 : ℕ) : ℝ)))⁻¹) * X₁] F)) :
    ∃ L : List Poly2,
      (∀ q ∈ L, q.totalDegree ≤ d / 2) ∧
      (∀ z : Fin 2 → ℝ, |z 0| ≤ 1 / 2 → |z 1| ≤ 1 / 2 →
        let S := (L.map fun q => q ^ 2).sum
        let ε : ℝ := 1 / (2 * ((n + 1 : ℕ) : ℝ))
        let M : ℝ := polyL1Norm F + 1
        0 ≤ eval2 z S - eval2 z F ∧ eval2 z S - eval2 z F ≤ ε ^ 2 * M ∧ eval2 z S ≤ 2 * M) := by
  set ε : ℝ := 1 / (2 * ((n + 1 : ℕ) : ℝ))
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ 1 / 2 := by
    dsimp [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    linarith
  have hdisk_ne : (1 - X₀ ^ 2 - X₁ ^ 2 : Poly2) ≠ 0 := fun h0 => by
    have := congr_arg (eval2 0) h0; norm_num at this
  have hdisk_deg : (1 - X₀ ^ 2 - X₁ ^ 2 : Poly2).totalDegree = 2 := by
    apply le_antisymm
    · exact le_trans (MvPolynomial.totalDegree_sub _ _) (max_le
        (le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp)
          (le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₀]))))
        (le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₁])))
    · have h1 := restrictY0_natDegree_le (1 - X₀ ^ 2 - X₁ ^ 2)
      have h2 : (1 - X ^ 2 : ℝ[X]).natDegree = 2 := by
        rw [show (1 - X ^ 2 : ℝ[X]) = -(X ^ 2) + 1 by ring, natDegree_add_eq_left_of_natDegree_lt] <;> simp
      simpa [h2] using h1
  set M : ℝ := polyL1Norm F + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ polyL1Norm F := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [M]; linarith
  rcases hn with ⟨σ₀, σs, hσ₀, hd₀, hσs, heq⟩
  have hreq : MvPolynomial.aeval ![MvPolynomial.C ε⁻¹ * X₀, MvPolynomial.C ε⁻¹ * X₁] F =
      σ₀ + σs ⟨0, by simp [gDisk]⟩ * (1 - X₀ ^ 2 - X₁ ^ 2) := by
    rw [heq]; congr 1; rw [Finset.sum_eq_single ⟨0, by simp [gDisk]⟩]
    · rfl
    · intro i _ hi; exfalso; apply hi; ext; have := i.2; simp [gDisk] at this; omega
    · intro h'; exact absurd (Finset.mem_univ _) h'
  let φ : Fin 2 → Poly2 := ![MvPolynomial.C ε * X₀, MvPolynomial.C ε * X₁]
  have hφ_deg : ∀ i : Fin 2, (φ i).totalDegree ≤ 1 := fun i => by
    fin_cases i <;> exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [X₀, X₁])
  have hF_eq : F = MvPolynomial.aeval φ σ₀ +
      MvPolynomial.aeval φ (σs ⟨0, by simp [gDisk]⟩) * (1 - MvPolynomial.C (ε ^ 2) * (X₀ ^ 2 + X₁ ^ 2)) := by
    have h1 := congr_arg (MvPolynomial.aeval φ) hreq
    rw [aeval_scale_inv_cancel (ne_of_gt hε_pos) F, map_add, map_mul] at h1
    have hg : MvPolynomial.aeval φ (1 - X₀ ^ 2 - X₁ ^ 2) =
        1 - MvPolynomial.C (ε ^ 2) * (X₀ ^ 2 + X₁ ^ 2) := by
      apply MvPolynomial.funext; intro z
      simp only [φ, map_sub, map_one, map_pow, map_mul, map_add, MvPolynomial.aeval_X,
        MvPolynomial.eval_C, MvPolynomial.eval_X, X₀, X₁, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rwa [hg] at h1
  set σ₀' := MvPolynomial.aeval φ σ₀
  set σ₁' := MvPolynomial.aeval φ (σs ⟨0, by simp [gDisk]⟩)
  have hS_sos : IsSOS (σ₀' + σ₁') := isSOS_add (isSOS_aeval φ hσ₀) (isSOS_aeval φ (hσs ⟨0, by simp [gDisk]⟩).1)
  have hσ₁_deg : σ₁'.totalDegree ≤ d := by
    have h1 := totalDegree_aeval_le hφ_deg (σs ⟨0, by simp [gDisk]⟩)
    rw [one_mul] at h1
    by_cases h0 : σs ⟨0, by simp [gDisk]⟩ = 0
    · simp [σ₁', h0]
    · have h2 := (hσs ⟨0, by simp [gDisk]⟩).2
      change (σs ⟨0, by simp [gDisk]⟩ * (1 - X₀ ^ 2 - X₁ ^ 2)).totalDegree ≤ d at h2
      rw [totalDegree_mul_eq h0 hdisk_ne, hdisk_deg] at h2; dsimp only [σ₁']; omega
  have hS_deg : (σ₀' + σ₁').totalDegree ≤ d := by
    have h0 : σ₀'.totalDegree ≤ d := by
      have h1 := totalDegree_aeval_le hφ_deg σ₀; rw [one_mul] at h1; dsimp only [σ₀']; omega
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le h0 hσ₁_deg)
  rcases hS_sos with ⟨L, hL⟩
  refine ⟨L, fun q hq => ?_, fun z hz0 hz1 => ?_⟩
  · have hb := (isSOS_totalDegree_bounds (ps := L)).1 q hq
    rw [← hL] at hb; omega
  · dsimp only; rw [← hL]
    have hσ₀_nn : 0 ≤ eval2 z σ₀' := isSOS_eval2_nonneg (isSOS_aeval φ hσ₀) z
    have hσ₁_nn : 0 ≤ eval2 z σ₁' := isSOS_eval2_nonneg (isSOS_aeval φ (hσs ⟨0, by simp [gDisk]⟩).1) z
    have hF_le : eval2 z F ≤ M := by
      have := eval2_abs_le_polyL1Norm F (by linarith) (by linarith)
      linarith [(abs_le.mp this).2]
    have hrad : z 0 ^ 2 + z 1 ^ 2 ≤ 1 / 2 := by
      have h0 := abs_le.mp hz0; have h1 := abs_le.mp hz1
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    have hevF : eval2 z F = eval2 z σ₀' + eval2 z σ₁' * (1 - ε ^ 2 * (z 0 ^ 2 + z 1 ^ 2)) := by
      conv_lhs => rw [hF_eq]
      simp only [eval2_add, eval2_mul, eval2_sub, eval2_one, eval2_C, eval2_pow, eval2_X₀, eval2_X₁]
    have hfac : 1 / 2 ≤ 1 - ε ^ 2 * (z 0 ^ 2 + z 1 ^ 2) := by
      have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith [hε_pos, hε_le]
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    have hσ₁_le : eval2 z σ₁' ≤ 2 * M := by nlinarith
    have hdiff : eval2 z (σ₀' + σ₁') - eval2 z F = ε ^ 2 * (z 0 ^ 2 + z 1 ^ 2) * eval2 z σ₁' := by
      rw [eval2_add, hevF]; ring
    have hdiff_ub : eval2 z (σ₀' + σ₁') - eval2 z F ≤ ε ^ 2 * M := by
      rw [hdiff]
      have hprod : (z 0 ^ 2 + z 1 ^ 2) * eval2 z σ₁' ≤ M := by nlinarith
      have h1 := mul_le_mul_of_nonneg_left hprod (sq_nonneg ε)
      linarith
    refine ⟨by rw [hdiff]; positivity, hdiff_ub, ?_⟩
    have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith [hε_pos, hε_le]
    nlinarith

/-- Closedness of the bounded-degree SOS cone via Lagrange Gram compactness + Cholesky:
    if `F(x/ε, y/ε) ∈ Q_d(gDisk)` for all `ε = 1 / (2(n+1))`, then `F` is a global SOS. -/
private theorem sos_of_uniform_disk_approx {d : ℕ} {F : Poly2}
    (h : ∀ n : ℕ, InTruncQM d gDisk
      (MvPolynomial.aeval ![MvPolynomial.C ((1 / (2 * ((n + 1 : ℕ) : ℝ)))⁻¹) * X₀,
        MvPolynomial.C ((1 / (2 * ((n + 1 : ℕ) : ℝ)))⁻¹) * X₁] F)) :
    IsSOS F := by
  let ε : ℕ → ℝ := fun n => 1 / (2 * ((n + 1 : ℕ) : ℝ))
  set k : ℕ := d / 2; set m : ℕ := k + 1
  set M : ℝ := polyL1Norm F + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ polyL1Norm F := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [M]; linarith
  choose L hL_deg hL_bnd using fun n => disk_approx_sos_seq n (h n)
  let pt : Fin m × Fin m → Fin 2 → ℝ := fun α => ![gridPt m α.1, gridPt m α.2]
  have hpt_bnd : ∀ α : Fin m × Fin m, |pt α 0| ≤ 1 / 2 ∧ |pt α 1| ≤ 1 / 2 := fun α => by
    have h1 : ∀ u : Fin m, 0 ≤ gridPt m u ∧ gridPt m u ≤ 1 / 2 := fun u => by
      dsimp [gridPt]
      refine ⟨by positivity, ?_⟩
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (u : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_lt u.2
      linarith
    dsimp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨abs_le.mpr ⟨by linarith [(h1 α.1).1], (h1 α.1).2⟩,
      abs_le.mpr ⟨by linarith [(h1 α.2).1], (h1 α.2).2⟩⟩
  let Gseq : ℕ → (Fin m × Fin m) × (Fin m × Fin m) → ℝ :=
    fun n p => ((L n).map fun q => eval2 (pt p.1) q * eval2 (pt p.2) q).sum
  have hG_mem : ∀ n, Gseq n ∈ Set.pi Set.univ (fun _ : (Fin m × Fin m) × (Fin m × Fin m) => Set.Icc (-2 * M) (2 * M)) := by
    intro n p _
    have habs := list_mul_sum_abs_le (L n) (pt p.1) (pt p.2)
    have hsq : ∀ α : Fin m × Fin m, ((L n).map fun q => eval2 (pt α) q ^ 2).sum ≤ 2 * M := fun α => by
      have h1 := (hL_bnd n (pt α) (hpt_bnd α).1 (hpt_bnd α).2).2.2
      have hrew : eval2 (pt α) ((L n).map fun q => q ^ 2).sum = ((L n).map fun q => eval2 (pt α) q ^ 2).sum := by
        rw [eval2_list_sum, List.map_map]; congr 1; ext q; simp [Function.comp_def, eval2_pow]
      rwa [← hrew]
    have hle : |Gseq n p| ≤ 2 * M := le_trans habs (by linarith [hsq p.1, hsq p.2])
    exact ⟨by linarith [(abs_le.mp hle).1], (abs_le.mp hle).2⟩
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : (Fin m × Fin m) × (Fin m × Fin m) => Set.Icc (-2 * M) (2 * M))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨G, _, ψ, hψ_mono, hψ_lim⟩ := hcomp.tendsto_subseq hG_mem
  have hG_lim : ∀ α β, Filter.Tendsto (fun n => Gseq (ψ n) (α, β)) Filter.atTop (nhds (G (α, β))) :=
    fun α β => (tendsto_pi_nhds.mp hψ_lim) (α, β)
  have hG_sym : ∀ α β, G (α, β) = G (β, α) := fun α β => by
    refine tendsto_nhds_unique (hG_lim α β) ?_
    have heq : (fun n => Gseq (ψ n) (α, β)) = (fun n => Gseq (ψ n) (β, α)) := by
      ext n; dsimp [Gseq]; congr 1; apply List.map_congr_left; intro q _; ring
    rw [heq]; exact hG_lim β α
  have hG_psd : ∀ v : Fin m × Fin m → ℝ, 0 ≤ ∑ α, ∑ β, v α * G (α, β) * v β := by
    intro v
    have hnn : ∀ n, 0 ≤ ∑ α, ∑ β, v α * Gseq (ψ n) (α, β) * v β := fun n => by
      have hident : ∀ ls : List Poly2,
          (∑ α, ∑ β, v α * ((ls.map fun q => eval2 (pt α) q * eval2 (pt β) q).sum) * v β) =
          (ls.map fun q => (∑ α, v α * eval2 (pt α) q) ^ 2).sum := by
        intro ls; induction ls with
        | nil => simp
        | cons q t ih =>
          simp only [List.map_cons, List.sum_cons, mul_add, add_mul, Finset.sum_add_distrib, ih]
          congr 1; rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => by ring
      rw [hident (L (ψ n))]
      have hpos : ∀ ls : List Poly2, 0 ≤ (ls.map fun q => (∑ α, v α * eval2 (pt α) q) ^ 2).sum := fun ls => by
        induction ls with | nil => simp | cons q t ih => simp only [List.map_cons, List.sum_cons]; exact add_nonneg (sq_nonneg _) ih
      exact hpos (L (ψ n))
    have ht : Filter.Tendsto (fun n => ∑ α, ∑ β, v α * Gseq (ψ n) (α, β) * v β) Filter.atTop
        (nhds (∑ α, ∑ β, v α * G (α, β) * v β)) :=
      tendsto_finset_sum_real Finset.univ (fun α n => ∑ β, v α * Gseq (ψ n) (α, β) * v β)
        (fun α => ∑ β, v α * G (α, β) * v β) fun α _ =>
        tendsto_finset_sum_real Finset.univ (fun β n => v α * Gseq (ψ n) (α, β) * v β)
          (fun β => v α * G (α, β) * v β) fun β _ =>
          ((hG_lim α β).const_mul (v α)).mul_const (v β)
    exact ge_of_tendsto ht (Filter.Eventually.of_forall hnn)
  set P : Poly2 := ∑ α : Fin m × Fin m, ∑ β : Fin m × Fin m, MvPolynomial.C (G (α, β)) * lagr2 m α * lagr2 m β
  have hFP : F = P := by
    refine poly2_eq_of_eval2_eq_box fun x hx y hy => ?_
    set z : Fin 2 → ℝ := ![x, y]
    have hz0 : |z 0| ≤ 1 / 2 := by
      dsimp only [z, Matrix.cons_val_zero]; exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    have hz1 : |z 1| ≤ 1 / 2 := by
      simp only [z, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
    have hS_eq : ∀ n, eval2 z ((L n).map fun q => q ^ 2).sum =
        ∑ α, ∑ β, Gseq n (α, β) * eval2 z (lagr2 m α) * eval2 z (lagr2 m β) := fun n => by
      have hls : ∀ ls : List Poly2, (∀ q ∈ ls, q.totalDegree ≤ k) →
          eval2 z (ls.map fun q => q ^ 2).sum =
          ∑ α, ∑ β, ((ls.map fun q => eval2 (pt α) q * eval2 (pt β) q).sum) * eval2 z (lagr2 m α) * eval2 z (lagr2 m β) := by
        intro ls hdeg; induction ls with
        | nil => simp
        | cons q t ih =>
          simp only [List.map_cons, List.sum_cons, eval2_add, eval2_pow, add_mul, Finset.sum_add_distrib]
          rw [ih (fun r hr => hdeg r (List.mem_cons_of_mem _ hr))]
          congr 1
          have hq := congr_arg (eval2 z) (poly2_eq_lagr2_sum (hdeg q (List.mem_cons_self ..)))
          simp only [eval2_finset_sum, eval2_mul, eval2_C] at hq
          rw [hq, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => by dsimp [pt]; ring
      exact hls (L n) (hL_deg n)
    have htP : Filter.Tendsto (fun n => eval2 z ((L (ψ n)).map fun q => q ^ 2).sum) Filter.atTop (nhds (eval2 z P)) := by
      simp_rw [hS_eq]
      have hPev : eval2 z P = ∑ α, ∑ β, G (α, β) * eval2 z (lagr2 m α) * eval2 z (lagr2 m β) := by
        simp [P, eval2_finset_sum, eval2_mul, eval2_C]
      rw [hPev]
      exact tendsto_finset_sum_real Finset.univ (fun α n => ∑ β, Gseq (ψ n) (α, β) * eval2 z (lagr2 m α) * eval2 z (lagr2 m β))
        (fun α => ∑ β, G (α, β) * eval2 z (lagr2 m α) * eval2 z (lagr2 m β)) fun α _ =>
        tendsto_finset_sum_real Finset.univ (fun β n => Gseq (ψ n) (α, β) * eval2 z (lagr2 m α) * eval2 z (lagr2 m β))
          (fun β => G (α, β) * eval2 z (lagr2 m α) * eval2 z (lagr2 m β)) fun β _ =>
          ((hG_lim α β).mul_const _).mul_const _
    have htF : Filter.Tendsto (fun n => eval2 z ((L (ψ n)).map fun q => q ^ 2).sum) Filter.atTop (nhds (eval2 z F)) := by
      have h0 : Filter.Tendsto (fun n => eval2 z ((L (ψ n)).map fun q => q ^ 2).sum - eval2 z F) Filter.atTop (nhds 0) := by
        refine squeeze_zero (g := fun n : ℕ => M / ((n + 1 : ℕ) : ℝ))
          (fun n => (hL_bnd (ψ n) z hz0 hz1).1) (fun n => ?_) ?_
        · refine le_trans (hL_bnd (ψ n) z hz0 hz1).2.1 ?_
          have hle : ((n + 1 : ℕ) : ℝ) ≤ ((ψ n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (hψ_mono.id_le n)
          have hε_ub : ε (ψ n) ^ 2 ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
            dsimp [ε]; rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
            have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
            nlinarith
          have := mul_le_mul_of_nonneg_right hε_ub (le_of_lt hM_pos)
          rwa [one_div_mul_eq_div] at this
        · have htop : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
            simpa only [Nat.cast_add, Nat.cast_one] using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          exact tendsto_const_nhds.div_atTop htop
      simpa using h0.add_const (eval2 z F)
    exact tendsto_nhds_unique htF htP
  rw [hFP]
  let e : Fin m × Fin m ≃ Fin (m * m) := finProdFinEquiv
  have hreidx : P = ∑ i : Fin (m * m), ∑ j : Fin (m * m),
      MvPolynomial.C (G (e.symm i, e.symm j)) * lagr2 m (e.symm i) * lagr2 m (e.symm j) := by
    dsimp [P]
    rw [← Equiv.sum_comp e.symm]
    exact Finset.sum_congr rfl fun i _ => (Equiv.sum_comp e.symm _).symm
  rw [hreidx]
  exact isSOS_of_psd_gram (m * m) (fun i => lagr2 m (e.symm i)) (fun i j => G (e.symm i, e.symm j))
    (fun i j => hG_sym _ _) (fun v => by
      have h1 := hG_psd (fun α => v (e α))
      rw [← Equiv.sum_comp e.symm] at h1
      simpa only [Equiv.apply_symm_apply] using
        (show ∑ i : Fin (m * m), ∑ j : Fin (m * m), v i * G (e.symm i, e.symm j) * v j =
            ∑ i : Fin (m * m), ∑ β : Fin m × Fin m, v (e (e.symm i)) * G (e.symm i, β) * v (e β) from
          Finset.sum_congr rfl fun i _ => by rw [← Equiv.sum_comp e.symm]; simp).symm ▸ h1)

private theorem totalDegree_X₀_pow (n : ℕ) : (X₀ ^ n : Poly2).totalDegree ≤ n :=
  le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₀])

private theorem totalDegree_X₁_pow (n : ℕ) : (X₁ ^ n : Poly2).totalDegree ≤ n :=
  le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₁])

private theorem not_isSOS_motzkinPoly : ¬ IsSOS motzkinPoly := by
  rintro ⟨ps, hps⟩
  have hM_deg : motzkinPoly.totalDegree ≤ 6 := by
    unfold motzkinPoly
    refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le
      (le_trans (MvPolynomial.totalDegree_add _ _) (max_le
        (le_trans (MvPolynomial.totalDegree_add _ _) (max_le
          (le_trans (MvPolynomial.totalDegree_mul _ _) (by have := totalDegree_X₀_pow 4; have := totalDegree_X₁_pow 2; omega))
          (le_trans (MvPolynomial.totalDegree_mul _ _) (by have := totalDegree_X₀_pow 2; have := totalDegree_X₁_pow 4; omega))))
        (by simp)))
      (le_trans (MvPolynomial.totalDegree_mul _ _) (by
        have h1 : (3 * X₀ ^ 2 : Poly2).totalDegree ≤ 2 := by
          rw [show (3 * X₀ ^ 2 : Poly2) = MvPolynomial.C 3 * X₀ ^ 2 by rw [map_ofNat]]
          exact le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C]; have := totalDegree_X₀_pow 2; omega)
        have := totalDegree_X₁_pow 2; omega)))
  have hp_deg : ∀ p ∈ ps, p.totalDegree ≤ 3 := fun p hp => by
    have := (isSOS_totalDegree_bounds (ps := ps)).1 p hp; rw [← hps] at this; omega
  have hslice_const : ∀ p ∈ ps, (sliceY 0 p).natDegree = 0 ∧ (sliceX 0 p).natDegree = 0 := by
    intro p hp
    have hY1 : sliceY 0 motzkinPoly = 1 := by simp [sliceY, motzkinPoly, X₀, X₁]
    have hX1 : sliceX 0 motzkinPoly = 1 := by simp [sliceX, motzkinPoly, X₀, X₁]
    have hY0 : (sliceY 0 p).natDegree = 0 := by
      have h1 : (1 : Poly2) = ((ps.map fun q => embedPoly X₀ (sliceY 0 q)).map fun r => r ^ 2).sum := by
        have := congr_arg (fun r => embedPoly X₀ (sliceY 0 r)) hps
        rw [hY1, embedPoly, map_one] at this
        simpa [embedPoly, map_list_sum, List.map_map, Function.comp_def] using this
      have hb := (isSOS_totalDegree_bounds (ps := ps.map fun q => embedPoly X₀ (sliceY 0 q))).1
        (embedPoly X₀ (sliceY 0 p)) (List.mem_map_of_mem hp)
      rw [← h1, MvPolynomial.totalDegree_one] at hb
      have hle := restrictY0_natDegree_le (embedPoly X₀ (sliceY 0 p))
      rw [restrictY0_embedPoly_X₀] at hle; omega
    have hX0 : (sliceX 0 p).natDegree = 0 := by
      have h1 : (1 : Poly2) = ((ps.map fun q => embedPoly X₀ (sliceX 0 q)).map fun r => r ^ 2).sum := by
        have := congr_arg (fun r => embedPoly X₀ (sliceX 0 r)) hps
        rw [hX1, embedPoly, map_one] at this
        simpa [embedPoly, map_list_sum, List.map_map, Function.comp_def] using this
      have hb := (isSOS_totalDegree_bounds (ps := ps.map fun q => embedPoly X₀ (sliceX 0 q))).1
        (embedPoly X₀ (sliceX 0 p)) (List.mem_map_of_mem hp)
      rw [← h1, MvPolynomial.totalDegree_one] at hb
      have hle := restrictY0_natDegree_le (embedPoly X₀ (sliceX 0 p))
      rw [restrictY0_embedPoly_X₀] at hle; omega
    exact ⟨hY0, hX0⟩
  let diag : Poly2 →ₐ[ℝ] ℝ[X] := MvPolynomial.aeval ![X, X]
  have hdiag_deg : ∀ p : Poly2, (diag p).natDegree ≤ p.totalDegree := fun p => by
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum]
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun s hs => ?_)
    dsimp only [Function.comp_apply, diag]
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← pow_add]
    refine le_trans (natDegree_C_mul_le _ _) (by
      rw [natDegree_X_pow]
      have hmem : s.sum (fun _ e => e) ≤ p.totalDegree :=
        Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m.sum fun _ e => e) hs
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hmem; omega)
  have hdiag_c1 : ∀ p : Poly2, (diag p).coeff 1 = (sliceY 0 p).coeff 1 + (sliceX 0 p).coeff 1 := fun p => by
    conv_lhs => rw [MvPolynomial.as_sum p]
    conv_rhs => rw [MvPolynomial.as_sum p]
    simp only [map_sum]
    have hlc : ∀ q : ℝ[X], q.coeff 1 = Polynomial.lcoeff ℝ 1 q := fun _ => rfl
    simp_rw [hlc, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [← hlc, diag, sliceY, sliceX, MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
      map_zero]
    rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Finsupp.prod_fintype _ _ (fun _ => by simp),
      Finsupp.prod_fintype _ _ (fun _ => by simp)]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Polynomial.coeff_C_mul]
    generalize s 0 = a; generalize s 1 = b
    rcases a with _ | _ | a <;> rcases b with _ | _ | b <;>
      simp [← pow_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    intro h; omega
  have hsq_c4 : ∀ p ∈ ps, 0 ≤ ((diag p) ^ 2).coeff 4 := fun p hp => by
    have hd3 : (diag p).natDegree ≤ 3 := le_trans (hdiag_deg p) (hp_deg p hp)
    have hc1 : (diag p).coeff 1 = 0 := by
      rw [hdiag_c1, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(hslice_const p hp).1]; omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(hslice_const p hp).2]; omega), add_zero]
    have hc4 : (diag p).coeff 4 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [sq, Polynomial.coeff_mul]
    have hsum : ∑ x ∈ Finset.antidiagonal 4, (diag p).coeff x.1 * (diag p).coeff x.2 = ((diag p).coeff 2) ^ 2 := by
      rw [Finset.sum_eq_single (2, 2)]
      · ring
      · rintro ⟨a, b⟩ hab hne
        rw [Finset.mem_antidiagonal] at hab
        have hcase : a = 0 ∨ a = 1 ∨ a = 3 ∨ a = 4 := by
          have : a ≠ 2 := fun h => hne (Prod.ext h (by omega))
          omega
        rcases hcase with rfl | rfl | rfl | rfl
        · have hb : b = 4 := by dsimp at hab; omega
          subst hb; simp [hc4]
        · simp [hc1]
        · have hb : b = 1 := by dsimp at hab; omega
          subst hb; simp [hc1]
        · simp [hc4]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by norm_num : 2 + 2 = 4)) h
    rw [hsum]; exact sq_nonneg _
  have hsum_nn : 0 ≤ (diag motzkinPoly).coeff 4 := by
    have := congr_arg (fun r => (diag r).coeff 4) hps
    rw [this]; clear this hps
    induction ps with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, map_add, map_pow, Polynomial.coeff_add]
      exact add_nonneg (hsq_c4 a (List.mem_cons_self ..))
        (ih (fun q hq => hp_deg q (List.mem_cons_of_mem _ hq))
          (fun q hq => hslice_const q (List.mem_cons_of_mem _ hq))
          (fun q hq => hsq_c4 q (List.mem_cons_of_mem _ hq)))
  have hM_c4 : (diag motzkinPoly).coeff 4 = -3 := by
    have h : diag motzkinPoly = Polynomial.C 2 * X ^ 6 - Polynomial.C 3 * X ^ 4 + 1 := by
      simp only [diag, motzkinPoly, X₀, X₁, map_add, map_sub, map_mul, map_pow, map_one,
        map_ofNat, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    rw [h]; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  linarith

private theorem not_isSOS_robinsonPoly : ¬ IsSOS robinsonPoly := by
  rintro ⟨ps, hps⟩
  have hR_deg : robinsonPoly.totalDegree ≤ 6 := by
    unfold robinsonPoly
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le
      (le_trans (MvPolynomial.totalDegree_sub _ _) (max_le
        (le_trans (MvPolynomial.totalDegree_add _ _) (max_le
          (le_trans (MvPolynomial.totalDegree_add _ _) (max_le (totalDegree_X₀_pow 6) (totalDegree_X₁_pow 6)))
          (by simp)))
        (le_trans (MvPolynomial.totalDegree_add _ _) (max_le
          (le_trans (MvPolynomial.totalDegree_add _ _) (max_le
            (le_trans (MvPolynomial.totalDegree_add _ _) (max_le
              (le_trans (MvPolynomial.totalDegree_add _ _) (max_le
                (le_trans (MvPolynomial.totalDegree_add _ _) (max_le
                  (le_trans (MvPolynomial.totalDegree_mul _ _) (by have := totalDegree_X₀_pow 4; have := totalDegree_X₁_pow 2; omega))
                  (le_trans (totalDegree_X₀_pow 4) (by omega))))
                (le_trans (MvPolynomial.totalDegree_mul _ _) (by have := totalDegree_X₀_pow 2; have := totalDegree_X₁_pow 4; omega))))
              (le_trans (totalDegree_X₁_pow 4) (by omega))))
            (le_trans (totalDegree_X₀_pow 2) (by omega))))
          (le_trans (totalDegree_X₁_pow 2) (by omega))))))
      (le_trans (MvPolynomial.totalDegree_mul _ _) (by
        have h1 : (3 * X₀ ^ 2 : Poly2).totalDegree ≤ 2 := by
          rw [show (3 * X₀ ^ 2 : Poly2) = MvPolynomial.C 3 * X₀ ^ 2 by rw [map_ofNat]]
          exact le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C]; have := totalDegree_X₀_pow 2; omega)
        have := totalDegree_X₁_pow 2; omega)))
  have hp_deg : ∀ p ∈ ps, p.totalDegree ≤ 3 := fun p hp => by
    have := (isSOS_totalDegree_bounds (ps := ps)).1 p hp; rw [← hps] at this; omega
  have h8id : ∀ p : Poly2, p.totalDegree ≤ 3 →
      4 * eval2 ![0, 0] p =
        2 * (eval2 ![1, 0] p + eval2 ![-1, 0] p + eval2 ![0, 1] p + eval2 ![0, -1] p) -
        (eval2 ![1, 1] p + eval2 ![-1, 1] p + eval2 ![1, -1] p + eval2 ![-1, -1] p) := by
    intro p hdeg
    have hmon : ∀ s ∈ p.support,
        4 * (p.coeff s * (0 ^ s 0 * 0 ^ s 1)) =
        2 * (p.coeff s * (1 ^ s 0 * 0 ^ s 1) + p.coeff s * ((-1) ^ s 0 * 0 ^ s 1) +
             p.coeff s * (0 ^ s 0 * 1 ^ s 1) + p.coeff s * (0 ^ s 0 * (-1) ^ s 1)) -
            (p.coeff s * (1 ^ s 0 * 1 ^ s 1) + p.coeff s * ((-1) ^ s 0 * 1 ^ s 1) +
             p.coeff s * (1 ^ s 0 * (-1) ^ s 1) + p.coeff s * ((-1) ^ s 0 * (-1) ^ s 1)) := by
      intro s hs
      have hmem : s.sum (fun _ e => e) ≤ p.totalDegree :=
        Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m.sum fun _ e => e) hs
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hmem
      generalize s 0 = a at hmem ⊢
      generalize s 1 = b at hmem ⊢
      have ha : a ≤ 3 := by omega
      have hb : b ≤ 3 := by omega
      interval_cases a <;> interval_cases b <;> first | omega | ring
    have hev : ∀ x y : ℝ, eval2 ![x, y] p = ∑ s ∈ p.support, p.coeff s * (x ^ s 0 * y ^ s 1) := fun x y => by
      rw [eval2, MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun s _ => by rw [Fin.prod_univ_two]; simp
    simp only [hev, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s hs => by linarith [hmon s hs]
  have hzero_at : ∀ z : Fin 2 → ℝ, eval2 z robinsonPoly = 0 → ∀ p ∈ ps, eval2 z p = 0 := by
    intro z hz p hp
    have hsum : (ps.map fun q => eval2 z q ^ 2).sum = 0 := by
      have := congr_arg (eval2 z) hps
      rw [hz, eval2_list_sum, List.map_map] at this
      simpa [Function.comp_def, eval2_pow] using this.symm
    have hsq_nn : ∀ ls : List Poly2, 0 ≤ (ls.map fun r => eval2 z r ^ 2).sum := fun ls => by
      induction ls with
      | nil => simp
      | cons b u ihu => simp only [List.map_cons, List.sum_cons]; exact add_nonneg (sq_nonneg _) ihu
    have hle : ∀ ls : List Poly2, (ls.map fun q => eval2 z q ^ 2).sum = 0 → ∀ q ∈ ls, eval2 z q = 0 := by
      intro ls; induction ls with
      | nil => simp
      | cons a t ih =>
        intro h0 q hq
        simp only [List.map_cons, List.sum_cons] at h0
        have ht_nn := hsq_nn t
        rcases List.mem_cons.mp hq with rfl | hqt
        · exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (eval2 z q)])
        · exact ih (by linarith [sq_nonneg (eval2 z a)]) q hqt
    exact hle ps hsum p hp
  have hp0 : ∀ p ∈ ps, eval2 ![0, 0] p = 0 := fun p hp => by
    have h0 := h8id p (hp_deg p hp)
    have h1 : eval2 ![1, 0] p = 0 := hzero_at _ (by norm_num [robinsonPoly, eval2, X₀, X₁]) p hp
    have h2 : eval2 ![-1, 0] p = 0 := hzero_at _ (by norm_num [robinsonPoly, eval2, X₀, X₁]) p hp
    have h3 : eval2 ![0, 1] p = 0 := hzero_at _ (by norm_num [robinsonPoly, eval2, X₀, X₁]) p hp
    have h4 : eval2 ![0, -1] p = 0 := hzero_at _ (by norm_num [robinsonPoly, eval2, X₀, X₁]) p hp
    have h5 : eval2 ![1, 1] p = 0 := hzero_at _ (by norm_num [robinsonPoly, eval2, X₀, X₁]) p hp
    have h6 : eval2 ![-1, 1] p = 0 := hzero_at _ (by norm_num [robinsonPoly, eval2, X₀, X₁]) p hp
    have h7 : eval2 ![1, -1] p = 0 := hzero_at _ (by norm_num [robinsonPoly, eval2, X₀, X₁]) p hp
    have h8 : eval2 ![-1, -1] p = 0 := hzero_at _ (by norm_num [robinsonPoly, eval2, X₀, X₁]) p hp
    linarith
  have hR0 : eval2 ![0, 0] robinsonPoly = 0 := by
    have := congr_arg (eval2 ![0, 0]) hps
    rw [this, eval2_list_sum]; clear this hps
    induction ps with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, eval2_pow, hp0 a (List.mem_cons_self ..), zero_pow (by norm_num : 2 ≠ 0), zero_add]
      exact ih (fun q hq => hp_deg q (List.mem_cons_of_mem _ hq))
        (fun z hz q hq => hzero_at z hz q (List.mem_cons_of_mem _ hq))
        (fun q hq => hp0 q (List.mem_cons_of_mem _ hq))
  have hR1 : eval2 ![0, 0] robinsonPoly = 1 := by norm_num [robinsonPoly, eval2, X₀, X₁]
  linarith

private theorem motzkinEps_eq_aeval {ε : ℝ} (hε : ε ≠ 0) :
    motzkinEps ε = MvPolynomial.aeval ![MvPolynomial.C ε⁻¹ * X₀, MvPolynomial.C ε⁻¹ * X₁] motzkinPoly := by
  apply MvPolynomial.funext; intro z
  simp only [motzkinEps, motzkinScaled, motzkinPoly, map_add, map_sub, map_mul, map_pow, map_one,
    map_ofNat, MvPolynomial.aeval_X, MvPolynomial.eval_C, MvPolynomial.eval_X, X₀, X₁,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [hε]; ring

private theorem robinsonEps_eq_aeval {ε : ℝ} (hε : ε ≠ 0) :
    robinsonEps ε = MvPolynomial.aeval ![MvPolynomial.C ε⁻¹ * X₀, MvPolynomial.C ε⁻¹ * X₁] robinsonPoly := by
  apply MvPolynomial.funext; intro z
  simp only [robinsonEps, robinsonScaled, robinsonPoly, map_add, map_sub, map_mul, map_pow, map_one,
    map_ofNat, MvPolynomial.aeval_X, MvPolynomial.eval_C, MvPolynomial.eval_X, X₀, X₁,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [hε]; ring

/-- **Main Theorem 3A (`MainTheorem3ASpec`):** All six SOSC families `P10a-c` & `P11a-c`
    satisfy effective `O(ε⁻¹) = O(κ_BHC^{1/4})` upper bounds, exact first-principles `κ_BHC`,
    and unbounded `sosdeg` as `ε → 0⁺`. -/
theorem mainTheorem3A_proved : MainTheorem3ASpec := by
  constructor
  · intro ε hε0 hε1
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := motzkin_robinson_six_upper hε0
    exact ⟨h1, h2, h3, h4, h5, h6, h7,
      fun gs hgs => motzkin_bhc_exact hε0 hε1 hgs,
      h8, h9, h10, h11, h12, h13, h14,
      fun gs hgs => robinson_bhc_exact hε0 hε1 hgs⟩
  · intro d gs hgs
    have hmem_Ioc : ∀ n : ℕ, (1 / (2 * ((n + 1 : ℕ) : ℝ))) ∈ Set.Ioc (0 : ℝ) (1 / 2) := fun n => by
      refine ⟨by positivity, ?_⟩
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      linarith
    constructor
    · by_contra hall; push Not at hall
      refine not_isSOS_motzkinPoly (sos_of_uniform_disk_approx (d := d) fun n => ?_)
      rw [← motzkinEps_eq_aeval (ne_of_gt (hmem_Ioc n).1)]
      exact inTruncQM_gs_to_disk hgs (hall _ (hmem_Ioc n))
    · by_contra hall; push Not at hall
      refine not_isSOS_robinsonPoly (sos_of_uniform_disk_approx (d := d) fun n => ?_)
      rw [← robinsonEps_eq_aeval (ne_of_gt (hmem_Ioc n).1)]
      exact inTruncQM_gs_to_disk hgs (hall _ (hmem_Ioc n))

/-- Non-vacuity witness (`NV4`, Motzkin & Robinson part): concrete `ε = 1/2` membership
    and exact `κ_BHC` values `177/16` and `345/8`. -/
theorem nv4_motzkin_robinson_proved :
    InTruncQM 20 gDisk (motzkinEps (1 / 2)) ∧ bhcCond (motzkinEps (1 / 2)) gDisk = 177 / 16 ∧
    InTruncQM 24 gDisk (robinsonEps (1 / 2)) ∧ bhcCond (robinsonEps (1 / 2)) gDisk = 345 / 8 := by
  have h := mainTheorem3A_proved.1 (1 / 2) (by norm_num) le_rfl
  dsimp only at h
  have hkMa : Nat.ceil (1 / (Real.sqrt 2 * (1 / 2 : ℝ))) = 2 := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have heq : 1 / (Real.sqrt 2 * (1 / 2 : ℝ)) = Real.sqrt 2 := by
      field_simp [ne_of_gt hpos]; linarith [hs2]
    rw [heq, Nat.ceil_eq_iff (by norm_num)]
    exact ⟨by rw [show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num]; nlinarith,
      by rw [show ((2 : ℕ) : ℝ) = 2 by norm_num]; nlinarith⟩
  have hkRa : Nat.ceil (1 / (1 / 2 : ℝ)) = 2 := by norm_num
  have hM := h.1; rw [hkMa] at hM
  have hR := h.2.2.2.2.2.2.2.2.1; rw [hkRa] at hR
  have hκM := (h.2.2.2.2.2.2.2.1 gDisk (by simp)).1
  have hκR := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 gDisk (by simp)).1
  exact ⟨hM, by rw [hκM]; norm_num, hR, by rw [hκR]; norm_num⟩

end MotzkinRobinsonUnbounded

end PutinarDegree

end
