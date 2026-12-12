module

public import PutinarDegree.P12AndTransverse

/-!
# Putinar Degree Bounds — Module 10: Transverse `P6` Duals (`ω = 3, 4`), Main Theorem 4 & `NV5`
(`PutinarDegree/TransverseDual.lean`)

Companion leaf module to `PutinarDegree/P12AndTransverse.lean` (split proactively to keep
every module well below `1,400L`):
1. **Section 1 (Part 4B(ii) — Exact `Q(√2)` Pullback Dual for `P6` at `ω = 3`):**
   - Even-parity linear projection `evenHalfMap` lifting `L5Dual` (`DualCone 4 gP5`) to
     `L6Dual` (`DualCone 6 gP6`), certifying `ExactRelaxationValue gP6 fP6 3 (-(5 √2 - 7) / 8)`
     matching `p6Eq10OddVal 3`.
2. **Section 2 (Part 4B(iii) — Exact Rational Dual for `P6` at Even `ω = 4`, Main Thm 4 & `NV5`):**
   - Explicit 9-moment exact rational dual `L64Dual` with all 8 parity blocks certified
     strictly positive definite via `psd_quad2`/`psd_quad3`/`psd_quad4`, proving
     `L64Dual 1 = 1`, `L64Dual fP6 = -210177 / 142281685 < p6Eq10EvenVal 4`, and assembling
     `mainTheorem4_proved : MainTheorem4Spec` and `nv5_transverse_proved`.
-/

@[expose] public section

namespace PutinarDegree

open Finset

/-! ### Section 1: Exact `Q(√2)` Pullback Dual for Problem 6 at `ω = 3` -/

section P6Omega3Pullback

/-- Squaring substitution `(u, v) ↦ (x², y²)` for the even-parity pullback `P5 → P6`. -/
private noncomputable def subSq : Poly2 →ₐ[ℝ] Poly2 :=
  MvPolynomial.aeval ![X₀ ^ 2, X₁ ^ 2]

/-- Affine half-map `(u, v) ↦ ((1 + x)/2, (1 + y)/2)` sending `x² ↦ (1 + x)/2`. -/
private noncomputable def subHalf : Poly2 →ₐ[ℝ] Poly2 :=
  MvPolynomial.aeval ![MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀), MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁)]

/-- Even-parity linear projection `x^{2a} y^{2b} ↦ ((1+x)/2)^a ((1+y)/2)^b` (`a + b ≤ 3`,
    killing odd-parity monomials). -/
noncomputable def evenHalfMap : Poly2 →ₗ[ℝ] Poly2 :=
  ∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range (4 - a),
    (MvPolynomial.lcoeff ℝ (mon2 (2 * a) (2 * b))).smulRight
      ((MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀)) ^ a * (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁)) ^ b)

private theorem evenHalfMap_apply (p : Poly2) :
    evenHalfMap p = ∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range (4 - a),
      p.coeff (mon2 (2 * a) (2 * b)) •
        ((MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀)) ^ a * (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁)) ^ b) := by
  simp [evenHalfMap, LinearMap.sum_apply, MvPolynomial.lcoeff_apply]

private theorem evenHalfMap_monomial_even {a b : ℕ} (hab : a + b ≤ 3) :
    evenHalfMap (X₀ ^ (2 * a) * X₁ ^ (2 * b)) =
      (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀)) ^ a * (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁)) ^ b := by
  rw [evenHalfMap_apply, ← monomial_mon2_eq]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [MvPolynomial.coeff_monomial]
    · intro b' _ hb'
      have hne : mon2 (2 * a) (2 * b) ≠ mon2 (2 * a) (2 * b') := fun h =>
        hb' (by have := (mon2_eq_iff.mp h).2; omega)
      simp [MvPolynomial.coeff_monomial, hne]
    · intro hb; exfalso; apply hb; rw [Finset.mem_range]; omega
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b' _ => ?_
    have hne : mon2 (2 * a) (2 * b) ≠ mon2 (2 * a') (2 * b') := fun h =>
      ha' (by have := (mon2_eq_iff.mp h).1; omega)
    simp [MvPolynomial.coeff_monomial, hne]
  · intro ha; exfalso; apply ha; rw [Finset.mem_range]; omega

private theorem evenHalfMap_monomial_odd {i j : ℕ} (h : Odd i ∨ Odd j) :
    evenHalfMap (X₀ ^ i * X₁ ^ j) = 0 := by
  rw [evenHalfMap_apply, ← monomial_mon2_eq]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  have hne : mon2 i j ≠ mon2 (2 * a) (2 * b) := by
    intro heq
    obtain ⟨hi, hj⟩ := mon2_eq_iff.mp heq
    rcases h with ⟨k, hk⟩ | ⟨k, hk⟩ <;> omega
  simp [MvPolynomial.coeff_monomial, hne]

private theorem evenHalfMap_mul_subSq_odd {i j : ℕ} (h : Odd i ∨ Odd j) (f : Poly2) :
    evenHalfMap (X₀ ^ i * X₁ ^ j * subSq f) = 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial s c =>
    have hsub : subSq (MvPolynomial.monomial s c) =
        MvPolynomial.C c * (X₀ ^ (2 * s 0) * X₁ ^ (2 * s 1)) := by
      rw [subSq, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← pow_mul]
    have hmul : X₀ ^ i * X₁ ^ j * subSq (MvPolynomial.monomial s c) =
        c • (X₀ ^ (i + 2 * s 0) * X₁ ^ (j + 2 * s 1)) := by
      rw [hsub, Algebra.smul_def, MvPolynomial.algebraMap_eq, pow_add, pow_add]; ring
    rw [hmul, map_smul, evenHalfMap_monomial_odd, smul_zero]
    rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
    · left; exact ⟨k + s 0, by omega⟩
    · right; exact ⟨k + s 1, by omega⟩
  | add p q ihp ihq =>
    rw [map_add, mul_add, map_add, ihp, ihq, add_zero]

private theorem evenHalfMap_mul_subSq_even {r s : ℕ} {f : Poly2} (hf : f.totalDegree + r + s ≤ 3) :
    evenHalfMap (X₀ ^ (2 * r) * X₁ ^ (2 * s) * subSq f) =
      (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀)) ^ r *
      (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁)) ^ s * subHalf f := by
  conv_lhs => rw [poly2_eq_sum_deg_le (le_refl f.totalDegree)]
  conv_rhs => rw [poly2_eq_sum_deg_le (le_refl f.totalDegree)]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have ha' := Finset.mem_range.mp ha
  have hb' := Finset.mem_range.mp hb
  have hsub1 : subSq (MvPolynomial.C (f.coeff (mon2 a b)) * (X₀ ^ a * X₁ ^ b)) =
      MvPolynomial.C (f.coeff (mon2 a b)) * (X₀ ^ (2 * a) * X₁ ^ (2 * b)) := by
    simp only [subSq, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.aeval_X, X₀, X₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ← pow_mul]
  have hsub2 : subHalf (MvPolynomial.C (f.coeff (mon2 a b)) * (X₀ ^ a * X₁ ^ b)) =
      MvPolynomial.C (f.coeff (mon2 a b)) *
        ((MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀)) ^ a * (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁)) ^ b) := by
    simp only [subHalf, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.aeval_X, X₀, X₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  have hmul : X₀ ^ (2 * r) * X₁ ^ (2 * s) * (MvPolynomial.C (f.coeff (mon2 a b)) *
      (X₀ ^ (2 * a) * X₁ ^ (2 * b))) =
      f.coeff (mon2 a b) • (X₀ ^ (2 * (r + a)) * X₁ ^ (2 * (s + b))) := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_add, mul_add, pow_add, pow_add]; ring
  rw [hsub1, hsub2, hmul, map_smul, evenHalfMap_monomial_even (by omega),
    Algebra.smul_def, MvPolynomial.algebraMap_eq, pow_add, pow_add]
  ring

private theorem evenHalfMap_swapPoly (p : Poly2) :
    evenHalfMap (swapPoly p) = swapPoly (evenHalfMap p) := by
  have hcoeff : ∀ a b : ℕ, (swapPoly p).coeff (mon2 (2 * a) (2 * b)) =
      p.coeff (mon2 (2 * b) (2 * a)) := fun a b => by
    have hinv : (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1)) (mon2 (2 * b) (2 * a)) =
        mon2 (2 * a) (2 * b) := by
      ext k; fin_cases k <;> simp [mon2, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    rw [← hinv, swapPoly]
    exact MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective p _
  rw [evenHalfMap_apply, evenHalfMap_apply, map_sum]
  have h1 : ∀ f : ℕ → ℕ → Poly2,
      (∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range (4 - a), f a b) =
      ∑ ab ∈ (Finset.range 4 ×ˢ Finset.range 4).filter (fun ab => ab.1 + ab.2 ≤ 3),
        f ab.1 ab.2 := fun f => by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.mp ha
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext b; simp only [Finset.mem_range, Finset.mem_filter]; omega
  rw [h1]
  have hrhs : (∑ a ∈ Finset.range 4, swapPoly (∑ b ∈ Finset.range (4 - a),
      p.coeff (mon2 (2 * a) (2 * b)) •
        ((MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀)) ^ a * (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁)) ^ b))) =
      ∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range (4 - a),
        p.coeff (mon2 (2 * a) (2 * b)) •
          ((MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁)) ^ a * (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀)) ^ b) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [map_smul, map_mul, map_pow, map_add, map_one, swapPoly_X₀, swapPoly_X₁]
  rw [hrhs, h1]
  refine Finset.sum_bij (fun ab _ => (ab.2, ab.1)) ?_ ?_ ?_ ?_
  · intro ab hab; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢; omega
  · intro ab₁ _ ab₂ _ heq; ext <;> [exact congr_arg Prod.snd heq; exact congr_arg Prod.fst heq]
  · intro ab hab; refine ⟨(ab.2, ab.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢; omega
  · intro ab _; dsimp only; rw [hcoeff]; ring_nf

/-- Exact `Q(√2)` dual moment functional for Problem 6 at `ω = 3` via even-parity pullback of `L5Dual`. -/
noncomputable def L6Dual : Poly2 →ₗ[ℝ] ℝ := L5Dual.comp evenHalfMap

private theorem subHalf_deg_le_one {f : Poly2} (hf : f.totalDegree ≤ 1) :
    (subHalf f).totalDegree ≤ 1 := by
  set ψ : Fin 2 → Poly2 := ![MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀), MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁)]
  have hψ : ∀ j : Fin 2, (ψ j).totalDegree ≤ 1 := fun j => by
    fin_cases j
    · exact le_trans (MvPolynomial.totalDegree_mul _ _)
        (by rw [MvPolynomial.totalDegree_C, zero_add]
            exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) (by simp [X₀])))
    · exact le_trans (MvPolynomial.totalDegree_mul _ _)
        (by rw [MvPolynomial.totalDegree_C, zero_add]
            exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) (by simp [X₁])))
  have h := totalDegree_aeval_le hψ f
  change (MvPolynomial.aeval ψ f).totalDegree ≤ 1
  omega

private theorem lin_deg_le_one (a b c : ℝ) :
    (MvPolynomial.C a + MvPolynomial.C b * X₀ + MvPolynomial.C c * X₁ : Poly2).totalDegree ≤ 1 :=
  le_trans (MvPolynomial.totalDegree_add _ _) (max_le
    (le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by rw [MvPolynomial.totalDegree_C]; omega)
      (le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C]; simp [X₀]))))
    (le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C]; simp [X₁])))

private theorem L6Dual_sq_nonneg {p : Poly2} (hp2 : 2 * p.totalDegree ≤ 6) :
    0 ≤ L6Dual (p ^ 2) := by
  have hD5 := L5Dual_dualCone_and_vals.1
  have hM5 : ∀ a b : ℕ, a + b ≤ 4 → L5Dual (X₀ ^ a * X₁ ^ b) = m5Table a b := fun a b hab =>
    momentFunctional_monomial 4 m5Table hab
  have hC5 : ∀ (c : ℝ) (q : Poly2), L5Dual (MvPolynomial.C c * q) = c * L5Dual q := fun c q => by
    rw [show MvPolynomial.C c * q = c • q by rw [Algebra.smul_def, MvPolynomial.algebraMap_eq],
      map_smul, smul_eq_mul]
  have hsc1 : 0 ≤ L5Dual ((MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀)) *
      (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁))) := by
    have heq : (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀)) * (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁)) =
        MvPolynomial.C (1 / 4 : ℝ) * (X₀ ^ 0 * X₁ ^ 0 + X₀ ^ 1 * X₁ ^ 0 + X₀ ^ 0 * X₁ ^ 1 + X₀ ^ 1 * X₁ ^ 1) := by
      apply MvPolynomial.funext; intro z; simp [X₀, X₁]; ring
    have h00 : m5Table 0 0 = 1 := rfl
    have h10 : m5Table 1 0 = (3 * Real.sqrt 2 - 2) / 4 := rfl
    have h01 : m5Table 0 1 = (3 * Real.sqrt 2 - 2) / 4 := rfl
    have h11 : m5Table 1 1 = (3 - 2 * Real.sqrt 2) / 2 := rfl
    rw [heq, hC5, map_add, map_add, map_add, hM5 0 0 (by omega), hM5 1 0 (by omega),
      hM5 0 1 (by omega), hM5 1 1 (by omega), h00, h10, h01, h11]
    have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    linarith
  have hp : p.totalDegree ≤ 3 := by omega
  have hpeq := poly2_eq_sum_deg_le hp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    mul_one, one_mul] at hpeq
  set c00 := p.coeff (mon2 0 0); set c01 := p.coeff (mon2 0 1)
  set c02 := p.coeff (mon2 0 2); set c03 := p.coeff (mon2 0 3)
  set c10 := p.coeff (mon2 1 0); set c11 := p.coeff (mon2 1 1); set c12 := p.coeff (mon2 1 2)
  set c20 := p.coeff (mon2 2 0); set c21 := p.coeff (mon2 2 1); set c30 := p.coeff (mon2 3 0)
  set f00 : Poly2 := MvPolynomial.C c00 + MvPolynomial.C c20 * X₀ + MvPolynomial.C c02 * X₁
  set f10 : Poly2 := MvPolynomial.C c10 + MvPolynomial.C c30 * X₀ + MvPolynomial.C c12 * X₁
  set f01 : Poly2 := MvPolynomial.C c01 + MvPolynomial.C c21 * X₀ + MvPolynomial.C c03 * X₁
  set f11 : Poly2 := MvPolynomial.C c11
  have hp_split : p = subSq f00 + X₀ * subSq f10 + X₁ * subSq f01 + X₀ * X₁ * subSq f11 := by
    rw [hpeq]; simp only [f00, f10, f01, f11, subSq, map_add, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, X₀, X₁, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hp2_split : p ^ 2 =
      X₀ ^ (2 * 0) * X₁ ^ (2 * 0) * subSq (f00 ^ 2) +
      X₀ ^ (2 * 1) * X₁ ^ (2 * 0) * subSq (f10 ^ 2) +
      X₀ ^ (2 * 0) * X₁ ^ (2 * 1) * subSq (f01 ^ 2) +
      X₀ ^ (2 * 1) * X₁ ^ (2 * 1) * subSq (f11 ^ 2) +
      X₀ ^ 1 * X₁ ^ 0 * subSq (2 * f00 * f10 + 2 * X₁ * f01 * f11) +
      X₀ ^ 0 * X₁ ^ 1 * subSq (2 * f00 * f01 + 2 * X₀ * f10 * f11) +
      X₀ ^ 1 * X₁ ^ 1 * subSq (2 * f00 * f11 + 2 * f10 * f01) := by
    rw [hp_split]
    have hX0sq : subSq X₀ = X₀ ^ 2 := by simp [subSq, X₀]
    have hX1sq : subSq X₁ = X₁ ^ 2 := by simp [subSq, X₁]
    simp only [map_add, map_mul, map_pow, map_ofNat, hX0sq, hX1sq]
    ring
  have hf00_1 : f00.totalDegree ≤ 1 := lin_deg_le_one c00 c20 c02
  have hf10_1 : f10.totalDegree ≤ 1 := lin_deg_le_one c10 c30 c12
  have hf01_1 : f01.totalDegree ≤ 1 := lin_deg_le_one c01 c21 c03
  have hf00d : (f00 ^ 2).totalDegree ≤ 2 := le_trans (MvPolynomial.totalDegree_pow _ _) (by omega)
  have hf10d : (f10 ^ 2).totalDegree ≤ 2 := le_trans (MvPolynomial.totalDegree_pow _ _) (by omega)
  have hf01d : (f01 ^ 2).totalDegree ≤ 2 := le_trans (MvPolynomial.totalDegree_pow _ _) (by omega)
  have hf11d : (f11 ^ 2).totalDegree ≤ 0 :=
    le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [f11])
  change 0 ≤ L5Dual (evenHalfMap (p ^ 2))
  rw [hp2_split]
  simp only [LinearMap.map_add]
  rw [evenHalfMap_mul_subSq_even (by omega), evenHalfMap_mul_subSq_even (by omega),
    evenHalfMap_mul_subSq_even (by omega), evenHalfMap_mul_subSq_even (by omega),
    evenHalfMap_mul_subSq_odd (i := 1) (j := 0) (Or.inl ⟨0, rfl⟩),
    evenHalfMap_mul_subSq_odd (i := 0) (j := 1) (Or.inr ⟨0, rfl⟩),
    evenHalfMap_mul_subSq_odd (i := 1) (j := 1) (Or.inl ⟨0, rfl⟩)]
  simp only [map_zero, add_zero, pow_zero, pow_one, one_mul, mul_one, map_pow]
  have hq00 : 0 ≤ L5Dual (subHalf f00 ^ 2) := hD5 _ (inTruncQM_of_isSOS (isSOS_sq _)
    (le_trans (MvPolynomial.totalDegree_pow _ _)
      (by have := subHalf_deg_le_one hf00_1; omega)))
  have hq10 : 0 ≤ L5Dual ((MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀)) * subHalf f10 ^ 2) := by
    have hre : (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀)) * subHalf f10 ^ 2 =
        (MvPolynomial.C (1 / 2 : ℝ) * subHalf f10 ^ 2) * (1 + X₀) := by ring
    rw [hre]
    refine hD5 _ (inTruncQM_gen_mul (gs := gP5) ⟨1, by simp [gP5]⟩
      (isSOS_smul_nonneg (by norm_num) (isSOS_sq _)) ?_)
    simp only [gP5, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero]
    have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (1 / 2 : ℝ) * subHalf f10 ^ 2) (1 + X₀)
    have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.C (1 / 2 : ℝ)) (subHalf f10 ^ 2)
    have h3 : (MvPolynomial.C (1 / 2 : ℝ) : Poly2).totalDegree = 0 := MvPolynomial.totalDegree_C _
    have h4 : (subHalf f10 ^ 2).totalDegree ≤ 2 :=
      le_trans (MvPolynomial.totalDegree_pow _ _) (by have := subHalf_deg_le_one hf10_1; omega)
    have h5 : (1 + X₀ : Poly2).totalDegree ≤ 1 :=
      le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) (by simp [X₀]))
    omega
  have hq01 : 0 ≤ L5Dual ((MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁)) * subHalf f01 ^ 2) := by
    have hre : (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁)) * subHalf f01 ^ 2 =
        (MvPolynomial.C (1 / 2 : ℝ) * subHalf f01 ^ 2) * (1 + X₁) := by ring
    rw [hre]
    refine hD5 _ (inTruncQM_gen_mul (gs := gP5) ⟨3, by simp [gP5]⟩
      (isSOS_smul_nonneg (by norm_num) (isSOS_sq _)) ?_)
    simp only [gP5, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero]
    have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (1 / 2 : ℝ) * subHalf f01 ^ 2) (1 + X₁)
    have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.C (1 / 2 : ℝ)) (subHalf f01 ^ 2)
    have h3 : (MvPolynomial.C (1 / 2 : ℝ) : Poly2).totalDegree = 0 := MvPolynomial.totalDegree_C _
    have h4 : (subHalf f01 ^ 2).totalDegree ≤ 2 :=
      le_trans (MvPolynomial.totalDegree_pow _ _) (by have := subHalf_deg_le_one hf01_1; omega)
    have h5 : (1 + X₁ : Poly2).totalDegree ≤ 1 :=
      le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) (by simp [X₁]))
    omega
  have hq11 : 0 ≤ L5Dual ((MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀)) *
      (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁)) * subHalf f11 ^ 2) := by
    have hre : (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀)) *
        (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁)) * subHalf f11 ^ 2 =
        MvPolynomial.C (c11 ^ 2) * ((MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀)) *
          (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁))) := by
      simp only [f11, subHalf, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow]; ring
    rw [hre, hC5]; exact mul_nonneg (sq_nonneg c11) hsc1
  linarith

private theorem L6Dual_1mx2_nonneg {p : Poly2} (hp : p.totalDegree ≤ 2) :
    0 ≤ L6Dual (p ^ 2 * (1 - X₀ ^ 2)) := by
  have hD5 := L5Dual_dualCone_and_vals.1
  have hs2_lo : (1414 : ℝ) / 1000 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_hi : Real.sqrt 2 < (1415 : ℝ) / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h00 : m5Table 0 0 = 1 := rfl
  have h10 : m5Table 1 0 = (3 * Real.sqrt 2 - 2) / 4 := rfl
  have h01 : m5Table 0 1 = (3 * Real.sqrt 2 - 2) / 4 := rfl
  have h20 : m5Table 2 0 = (10 - 5 * Real.sqrt 2) / 4 := rfl
  have h11 : m5Table 1 1 = (3 - 2 * Real.sqrt 2) / 2 := rfl
  have h21 : m5Table 2 1 = (9 * Real.sqrt 2 - 12) / 4 := rfl
  have hM5 : ∀ a b : ℕ, a + b ≤ 4 → L5Dual (X₀ ^ a * X₁ ^ b) = m5Table a b := fun a b hab =>
    momentFunctional_monomial 4 m5Table hab
  have hC5 : ∀ (c : ℝ) (q : Poly2), L5Dual (MvPolynomial.C c * q) = c * L5Dual q := fun c q => by
    rw [show MvPolynomial.C c * q = c • q by rw [Algebra.smul_def, MvPolynomial.algebraMap_eq],
      map_smul, smul_eq_mul]
  have hsc2 : 0 ≤ L5Dual ((MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀)) *
      (MvPolynomial.C (1 / 2 : ℝ) * (1 - X₀))) := by
    have heq : (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀)) * (MvPolynomial.C (1 / 2 : ℝ) * (1 - X₀)) =
        MvPolynomial.C (1 / 4 : ℝ) * (X₀ ^ 0 * X₁ ^ 0 - X₀ ^ 2 * X₁ ^ 0) := by
      apply MvPolynomial.funext; intro z; simp [X₀, X₁]; ring
    rw [heq, hC5, map_sub, hM5 0 0 (by omega), hM5 2 0 (by omega), h00, h20]; linarith
  have hsc3 : 0 ≤ L5Dual ((MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁)) *
      (MvPolynomial.C (1 / 2 : ℝ) * (1 - X₀))) := by
    have heq : (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁)) * (MvPolynomial.C (1 / 2 : ℝ) * (1 - X₀)) =
        MvPolynomial.C (1 / 4 : ℝ) * (X₀ ^ 0 * X₁ ^ 0 - X₀ ^ 1 * X₁ ^ 0 + X₀ ^ 0 * X₁ ^ 1 - X₀ ^ 1 * X₁ ^ 1) := by
      apply MvPolynomial.funext; intro z; simp [X₀, X₁]; ring
    rw [heq, hC5, map_sub, map_add, map_sub, hM5 0 0 (by omega), hM5 1 0 (by omega),
      hM5 0 1 (by omega), hM5 1 1 (by omega), h00, h10, h01, h11]; linarith
  have hsc4 : 0 ≤ L5Dual ((MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀)) *
      (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁)) * (MvPolynomial.C (1 / 2 : ℝ) * (1 - X₀))) := by
    have heq : (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀)) * (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁)) *
        (MvPolynomial.C (1 / 2 : ℝ) * (1 - X₀)) =
        MvPolynomial.C (1 / 8 : ℝ) * (X₀ ^ 0 * X₁ ^ 0 + X₀ ^ 0 * X₁ ^ 1 - X₀ ^ 2 * X₁ ^ 0 - X₀ ^ 2 * X₁ ^ 1) := by
      apply MvPolynomial.funext; intro z; simp [X₀, X₁]; ring
    rw [heq, hC5, map_sub, map_sub, map_add, hM5 0 0 (by omega), hM5 0 1 (by omega),
      hM5 2 0 (by omega), hM5 2 1 (by omega), h00, h01, h20, h21]; linarith
  have hpeq := poly2_eq_sum_deg_le hp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    mul_one, one_mul] at hpeq
  set c00 := p.coeff (mon2 0 0); set c01 := p.coeff (mon2 0 1); set c02 := p.coeff (mon2 0 2)
  set c10 := p.coeff (mon2 1 0); set c11 := p.coeff (mon2 1 1); set c20 := p.coeff (mon2 2 0)
  set f00 : Poly2 := MvPolynomial.C c00 + MvPolynomial.C c20 * X₀ + MvPolynomial.C c02 * X₁
  have hp_split : p = subSq f00 + X₀ * subSq (MvPolynomial.C c10) +
      X₁ * subSq (MvPolynomial.C c01) + X₀ * X₁ * subSq (MvPolynomial.C c11) := by
    rw [hpeq]; simp only [f00, subSq, map_add, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, X₀, X₁, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hexp : p ^ 2 * (1 - X₀ ^ 2) =
      X₀ ^ (2 * 0) * X₁ ^ (2 * 0) * subSq (f00 ^ 2 * (1 - X₀)) +
      X₀ ^ (2 * 1) * X₁ ^ (2 * 0) * subSq (MvPolynomial.C c10 ^ 2 * (1 - X₀)) +
      X₀ ^ (2 * 0) * X₁ ^ (2 * 1) * subSq (MvPolynomial.C c01 ^ 2 * (1 - X₀)) +
      X₀ ^ (2 * 1) * X₁ ^ (2 * 1) * subSq (MvPolynomial.C c11 ^ 2 * (1 - X₀)) +
      X₀ ^ 1 * X₁ ^ 0 * subSq ((2 * f00 * MvPolynomial.C c10 +
        2 * X₁ * MvPolynomial.C c01 * MvPolynomial.C c11) * (1 - X₀)) +
      X₀ ^ 0 * X₁ ^ 1 * subSq ((2 * f00 * MvPolynomial.C c01 +
        2 * X₀ * MvPolynomial.C c10 * MvPolynomial.C c11) * (1 - X₀)) +
      X₀ ^ 1 * X₁ ^ 1 * subSq ((2 * f00 * MvPolynomial.C c11 +
        2 * MvPolynomial.C c10 * MvPolynomial.C c01) * (1 - X₀)) := by
    rw [hp_split]
    have hX0sq : subSq X₀ = X₀ ^ 2 := by simp [subSq, X₀]
    have hX1sq : subSq X₁ = X₁ ^ 2 := by simp [subSq, X₁]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hX0sq, hX1sq]
    ring
  have h1mx_d : (1 - X₀ : Poly2).totalDegree ≤ 1 :=
    le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) (by simp [X₀]))
  have hf00_1 : f00.totalDegree ≤ 1 := lin_deg_le_one c00 c20 c02
  have hd0 : (f00 ^ 2 * (1 - X₀)).totalDegree ≤ 3 :=
    le_trans (MvPolynomial.totalDegree_mul _ _) (by
      have h1 : (f00 ^ 2).totalDegree ≤ 2 := le_trans (MvPolynomial.totalDegree_pow _ _) (by omega)
      omega)
  have hdC : ∀ c : ℝ, (MvPolynomial.C c ^ 2 * (1 - X₀)).totalDegree ≤ 1 := fun c =>
    le_trans (MvPolynomial.totalDegree_mul _ _) (by
      have : (MvPolynomial.C c ^ 2 : Poly2).totalDegree = 0 := by rw [← map_pow, MvPolynomial.totalDegree_C]
      omega)
  have hsh1mx : subHalf (1 - X₀) = MvPolynomial.C (1 / 2 : ℝ) * (1 - X₀) := by
    apply MvPolynomial.funext; intro z; simp [subHalf, X₀]; ring
  change 0 ≤ L5Dual (evenHalfMap (p ^ 2 * (1 - X₀ ^ 2)))
  rw [hexp]
  simp only [LinearMap.map_add]
  rw [evenHalfMap_mul_subSq_even (by omega),
    evenHalfMap_mul_subSq_even (by have := hdC c10; omega),
    evenHalfMap_mul_subSq_even (by have := hdC c01; omega),
    evenHalfMap_mul_subSq_even (by have := hdC c11; omega),
    evenHalfMap_mul_subSq_odd (i := 1) (j := 0) (Or.inl ⟨0, rfl⟩),
    evenHalfMap_mul_subSq_odd (i := 0) (j := 1) (Or.inr ⟨0, rfl⟩),
    evenHalfMap_mul_subSq_odd (i := 1) (j := 1) (Or.inl ⟨0, rfl⟩)]
  simp only [map_zero, add_zero, pow_zero, pow_one, one_mul, mul_one, map_mul, map_pow, hsh1mx]
  have ht0 : 0 ≤ L5Dual (subHalf f00 ^ 2 * (MvPolynomial.C (1 / 2 : ℝ) * (1 - X₀))) := by
    have hre : subHalf f00 ^ 2 * (MvPolynomial.C (1 / 2 : ℝ) * (1 - X₀)) =
        (MvPolynomial.C (1 / 2 : ℝ) * subHalf f00 ^ 2) * (1 - X₀) := by ring
    rw [hre]
    refine hD5 _ (inTruncQM_gen_mul (gs := gP5) ⟨0, by simp [gP5]⟩
      (isSOS_smul_nonneg (by norm_num) (isSOS_sq _)) ?_)
    simp only [gP5, List.get_eq_getElem, List.getElem_cons_zero]
    have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (1 / 2 : ℝ) * subHalf f00 ^ 2) (1 - X₀)
    have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.C (1 / 2 : ℝ)) (subHalf f00 ^ 2)
    have h3 : (MvPolynomial.C (1 / 2 : ℝ) : Poly2).totalDegree = 0 := MvPolynomial.totalDegree_C _
    have h4 : (subHalf f00 ^ 2).totalDegree ≤ 2 :=
      le_trans (MvPolynomial.totalDegree_pow _ _) (by have := subHalf_deg_le_one hf00_1; omega)
    omega
  have ht1 : 0 ≤ L5Dual (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀) *
      (subHalf (MvPolynomial.C c10) ^ 2 * (MvPolynomial.C (1 / 2 : ℝ) * (1 - X₀)))) := by
    have hre : MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀) *
        (subHalf (MvPolynomial.C c10) ^ 2 * (MvPolynomial.C (1 / 2 : ℝ) * (1 - X₀))) =
        MvPolynomial.C (c10 ^ 2) * ((MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀)) *
          (MvPolynomial.C (1 / 2 : ℝ) * (1 - X₀))) := by
      simp only [subHalf, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow]; ring
    rw [hre, hC5]; exact mul_nonneg (sq_nonneg c10) hsc2
  have ht2 : 0 ≤ L5Dual (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁) *
      (subHalf (MvPolynomial.C c01) ^ 2 * (MvPolynomial.C (1 / 2 : ℝ) * (1 - X₀)))) := by
    have hre : MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁) *
        (subHalf (MvPolynomial.C c01) ^ 2 * (MvPolynomial.C (1 / 2 : ℝ) * (1 - X₀))) =
        MvPolynomial.C (c01 ^ 2) * ((MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁)) *
          (MvPolynomial.C (1 / 2 : ℝ) * (1 - X₀))) := by
      simp only [subHalf, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow]; ring
    rw [hre, hC5]; exact mul_nonneg (sq_nonneg c01) hsc3
  have ht3 : 0 ≤ L5Dual (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀) * (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁)) *
      (subHalf (MvPolynomial.C c11) ^ 2 * (MvPolynomial.C (1 / 2 : ℝ) * (1 - X₀)))) := by
    have hre : MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀) * (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁)) *
        (subHalf (MvPolynomial.C c11) ^ 2 * (MvPolynomial.C (1 / 2 : ℝ) * (1 - X₀))) =
        MvPolynomial.C (c11 ^ 2) * ((MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀)) *
          (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁)) * (MvPolynomial.C (1 / 2 : ℝ) * (1 - X₀))) := by
      simp only [subHalf, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow]; ring
    rw [hre, hC5]; exact mul_nonneg (sq_nonneg c11) hsc4
  linarith

/-- Exact `Q(√2)` certification for Problem 6 at `ω = 3` (matching Eq. (10), odd branch). -/
theorem p6_omega3_exact :
    ExactRelaxationValue gP6 fP6 3 (-(5 * Real.sqrt 2 - 7) / 8) ∧
    -(5 * Real.sqrt 2 - 7) / 8 = p6Eq10OddVal 3 := by
  have hp6 : InTruncQM 6 gP6 (fP6 - MvPolynomial.C (-(5 * Real.sqrt 2 - 7) / 8)) := by
    have h := p5_to_p6_lift (k := 2) (by omega) p5_omega2_primal
    have hv : (-(5 * Real.sqrt 2 - 7) / 2) / 4 = -(5 * Real.sqrt 2 - 7) / 8 := by ring
    rwa [hv] at h
  obtain ⟨_, hL5_1, hL5_f⟩ := L5Dual_dualCone_and_vals
  have hC5 : ∀ (c : ℝ) (q : Poly2), L5Dual (MvPolynomial.C c * q) = c * L5Dual q := fun c q => by
    rw [show MvPolynomial.C c * q = c • q by rw [Algebra.smul_def, MvPolynomial.algebraMap_eq],
      map_smul, smul_eq_mul]
  have hL6_1 : L6Dual 1 = 1 := by
    have h1 : (1 : Poly2) = X₀ ^ (2 * 0) * X₁ ^ (2 * 0) := by simp
    change L5Dual (evenHalfMap 1) = 1
    rw [h1, evenHalfMap_monomial_even (by omega)]
    simpa using hL5_1
  have hL6_f : L6Dual fP6 = -(5 * Real.sqrt 2 - 7) / 8 := by
    have hf6 : fP6 = X₀ ^ (2 * 0) * X₁ ^ (2 * 0) * subSq fP5 := by
      simp [fP6, fP5, subSq, X₀, X₁]
    have hdeg5 : fP5.totalDegree ≤ 2 := by
      have h1 : (1 - X₀ : Poly2).totalDegree ≤ 1 :=
        le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) (by simp [X₀]))
      have h2 : (1 - X₁ : Poly2).totalDegree ≤ 1 :=
        le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) (by simp [X₁]))
      exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
    change L5Dual (evenHalfMap fP6) = _
    rw [hf6, evenHalfMap_mul_subSq_even (by omega)]
    have hhalf5 : (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₀)) ^ 0 *
        (MvPolynomial.C (1 / 2 : ℝ) * (1 + X₁)) ^ 0 * subHalf fP5 =
        MvPolynomial.C (1 / 4 : ℝ) * fP5 := by
      apply MvPolynomial.funext; intro z
      simp [fP5, subHalf, X₀, X₁]; ring
    rw [hhalf5, hC5, hL5_f]; ring
  have h1mx2_deg2 : (1 - X₀ ^ 2 : Poly2).totalDegree = 2 ∧ (1 - X₀ ^ 2 : Poly2) ≠ 0 := by
    have hd : (1 - X₀ ^ 2 : Poly2).totalDegree = 2 := by
      apply le_antisymm
      · exact le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp)
          (le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₀])))
      · have hray : (rayPoly ![1, 0] (1 - X₀ ^ 2)).coeff 2 = -1 := by
          simp [rayPoly, X₀, Polynomial.coeff_one]
        exact le_trans (Polynomial.le_natDegree_of_ne_zero (by rw [hray]; norm_num))
          (rayPoly_natDegree_le ![1, 0] _)
    exact ⟨hd, fun h0 => by rw [h0, MvPolynomial.totalDegree_zero] at hd; omega⟩
  have h1my2_deg2 : (1 - X₁ ^ 2 : Poly2).totalDegree = 2 ∧ (1 - X₁ ^ 2 : Poly2) ≠ 0 := by
    have hd : (1 - X₁ ^ 2 : Poly2).totalDegree = 2 := by
      apply le_antisymm
      · exact le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp)
          (le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₁])))
      · have hray : (rayPoly ![0, 1] (1 - X₁ ^ 2)).coeff 2 = -1 := by
          simp [rayPoly, X₁, Polynomial.coeff_one]
        exact le_trans (Polynomial.le_natDegree_of_ne_zero (by rw [hray]; norm_num))
          (rayPoly_natDegree_le ![0, 1] _)
    exact ⟨hd, fun h0 => by rw [h0, MvPolynomial.totalDegree_zero] at hd; omega⟩
  have hD6 : DualCone 6 gP6 L6Dual := by
    refine dualCone_of_sq_nonneg (fun _ hp2 => L6Dual_sq_nonneg hp2) fun i p hp_deg => ?_
    fin_cases i
    · have hp2 : p.totalDegree ≤ 2 := by
        by_cases hp0 : p = 0
        · simp [hp0]
        · have hd : (p ^ 2 * (1 - X₀ ^ 2)).totalDegree ≤ 6 := by simpa [gP6] using hp_deg
          rw [totalDegree_mul_eq (pow_ne_zero 2 hp0) h1mx2_deg2.2, totalDegree_sq, h1mx2_deg2.1] at hd
          omega
      exact L6Dual_1mx2_nonneg hp2
    · have hp2 : p.totalDegree ≤ 2 := by
        by_cases hp0 : p = 0
        · simp [hp0]
        · have hd : (p ^ 2 * (1 - X₁ ^ 2)).totalDegree ≤ 6 := by simpa [gP6] using hp_deg
          rw [totalDegree_mul_eq (pow_ne_zero 2 hp0) h1my2_deg2.2, totalDegree_sq, h1my2_deg2.1] at hd
          omega
      have hsw : L6Dual (p ^ 2 * (1 - X₁ ^ 2)) = L6Dual ((swapPoly p) ^ 2 * (1 - X₀ ^ 2)) := by
        change L5Dual (evenHalfMap (p ^ 2 * (1 - X₁ ^ 2))) =
          L5Dual (evenHalfMap ((swapPoly p) ^ 2 * (1 - X₀ ^ 2)))
        have h1 : (swapPoly p) ^ 2 * (1 - X₀ ^ 2) = swapPoly (p ^ 2 * (1 - X₁ ^ 2)) := by
          simp [map_mul, map_pow, map_sub, map_one, swapPoly_X₁]
        rw [h1, evenHalfMap_swapPoly]
        unfold L5Dual
        exact (momentFunctional_swapPoly m5Table_sym _).symm
      change 0 ≤ L6Dual (p ^ 2 * (1 - X₁ ^ 2))
      rw [hsw]
      exact L6Dual_1mx2_nonneg (le_trans (swapPoly_totalDegree_le p) hp2)
  exact ⟨exactRelaxationValue_of_primal_dual hp6 ⟨L6Dual, hD6, hL6_1, hL6_f⟩, p6Eq10OddVal_three⟩

end P6Omega3Pullback

/-! ### Section 2: Exact Rational Dual for `P6` (`ω = 4`), Main Theorem 4 & `NV5` -/

section P6Omega4RationalDual

/-- Explicit 9-moment exact rational table for Problem 6 at even `ω = 4` (even-parity symmetric). -/
noncomputable def m64Table (a b : ℕ) : ℝ :=
  if a % 2 = 0 ∧ b % 2 = 0 then
    match max a b, min a b with
    | 0, 0 => 1
    | 2, 0 => 14037 / 16646
    | 2, 2 => 11711 / 17095
    | 4, 0 => 404 / 517
    | 4, 2 => 8147 / 13117
    | 4, 4 => 9283 / 16737
    | 6, 0 => 11353 / 15300
    | 6, 2 => 9475 / 16354
    | 8, 0 => 10368 / 14525
    | _, _ => 0
  else 0

theorem m64Table_sym (a b : ℕ) : m64Table a b = m64Table b a := by
  unfold m64Table; rw [max_comm, min_comm]; split_ifs <;> tauto

/-- Explicit exact rational moment functional `L₆₄` of order `ω = 4` (`d = 8`) for Problem 6. -/
noncomputable def L64Dual : Poly2 →ₗ[ℝ] ℝ := momentFunctional 8 m64Table

private theorem L64Dual_C_mul (c : ℝ) (q : Poly2) :
    L64Dual (MvPolynomial.C c * q) = c * L64Dual q := by
  rw [show MvPolynomial.C c * q = c • q by rw [Algebra.smul_def, MvPolynomial.algebraMap_eq],
    map_smul, smul_eq_mul]

private theorem L64Dual_monomial_odd {i j : ℕ} (h : Odd i ∨ Odd j) :
    L64Dual (X₀ ^ i * X₁ ^ j) = 0 := by
  unfold L64Dual
  rw [momentFunctional_apply, ← monomial_mon2_eq]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases hab : mon2 i j = mon2 a b
  · obtain ⟨rfl, rfl⟩ := mon2_eq_iff.mp hab
    have hnot : ¬ (i % 2 = 0 ∧ j % 2 = 0) := by
      rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> omega
    simp [m64Table, hnot]
  · simp [MvPolynomial.coeff_monomial, hab]

private theorem L64Dual_odd_mul_subSq {i j : ℕ} (h : Odd i ∨ Odd j) (f : Poly2) :
    L64Dual (X₀ ^ i * X₁ ^ j * subSq f) = 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial s c =>
    have hsub : subSq (MvPolynomial.monomial s c) =
        MvPolynomial.C c * (X₀ ^ (2 * s 0) * X₁ ^ (2 * s 1)) := by
      rw [subSq, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← pow_mul]
    have hmul : X₀ ^ i * X₁ ^ j * subSq (MvPolynomial.monomial s c) =
        c • (X₀ ^ (i + 2 * s 0) * X₁ ^ (j + 2 * s 1)) := by
      rw [hsub, Algebra.smul_def, MvPolynomial.algebraMap_eq, pow_add, pow_add]; ring
    rw [hmul, map_smul, L64Dual_monomial_odd, smul_zero]
    rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
    · left; exact ⟨k + s 0, by omega⟩
    · right; exact ⟨k + s 1, by omega⟩
  | add p q ihp ihq =>
    rw [map_add, mul_add, map_add, ihp, ihq, add_zero]

private theorem L64Dual_p00_sq_nonneg (c00 c20 c02 c40 c22 c04 : ℝ) :
    0 ≤ L64Dual ((MvPolynomial.C c00 + MvPolynomial.C c20 * X₀ ^ 2 + MvPolynomial.C c02 * X₁ ^ 2 +
      MvPolynomial.C c40 * X₀ ^ 4 + MvPolynomial.C c22 * (X₀ ^ 2 * X₁ ^ 2) +
      MvPolynomial.C c04 * X₁ ^ 4) ^ 2) := by
  have hM : ∀ a b : ℕ, a + b ≤ 8 → L64Dual (X₀ ^ a * X₁ ^ b) = m64Table a b := fun a b hab =>
    momentFunctional_monomial 8 m64Table hab
  have h00 : m64Table 0 0 = 1 := rfl
  have h20 : m64Table 2 0 = 14037 / 16646 := rfl; have h02 : m64Table 0 2 = 14037 / 16646 := rfl
  have h22 : m64Table 2 2 = 11711 / 17095 := rfl
  have h40 : m64Table 4 0 = 404 / 517 := rfl; have h04 : m64Table 0 4 = 404 / 517 := rfl
  have h42 : m64Table 4 2 = 8147 / 13117 := rfl; have h24 : m64Table 2 4 = 8147 / 13117 := rfl
  have h44 : m64Table 4 4 = 9283 / 16737 := rfl
  have h60 : m64Table 6 0 = 11353 / 15300 := rfl; have h06 : m64Table 0 6 = 11353 / 15300 := rfl
  have h62 : m64Table 6 2 = 9475 / 16354 := rfl; have h26 : m64Table 2 6 = 9475 / 16354 := rfl
  have h80 : m64Table 8 0 = 10368 / 14525 := rfl; have h08 : m64Table 0 8 = 10368 / 14525 := rfl
  have hexp : (MvPolynomial.C c00 + MvPolynomial.C c20 * X₀ ^ 2 + MvPolynomial.C c02 * X₁ ^ 2 +
      MvPolynomial.C c40 * X₀ ^ 4 + MvPolynomial.C c22 * (X₀ ^ 2 * X₁ ^ 2) +
      MvPolynomial.C c04 * X₁ ^ 4) ^ 2 =
      MvPolynomial.C (c00 ^ 2) * (X₀ ^ 0 * X₁ ^ 0) +
      MvPolynomial.C (2 * c00 * c20) * (X₀ ^ 2 * X₁ ^ 0) +
      MvPolynomial.C (2 * c00 * c02) * (X₀ ^ 0 * X₁ ^ 2) +
      MvPolynomial.C (c20 ^ 2 + 2 * c00 * c40) * (X₀ ^ 4 * X₁ ^ 0) +
      MvPolynomial.C (2 * c00 * c22 + 2 * c20 * c02) * (X₀ ^ 2 * X₁ ^ 2) +
      MvPolynomial.C (c02 ^ 2 + 2 * c00 * c04) * (X₀ ^ 0 * X₁ ^ 4) +
      MvPolynomial.C (2 * c20 * c40) * (X₀ ^ 6 * X₁ ^ 0) +
      MvPolynomial.C (2 * c20 * c22 + 2 * c02 * c40) * (X₀ ^ 4 * X₁ ^ 2) +
      MvPolynomial.C (2 * c20 * c04 + 2 * c02 * c22) * (X₀ ^ 2 * X₁ ^ 4) +
      MvPolynomial.C (2 * c02 * c04) * (X₀ ^ 0 * X₁ ^ 6) +
      MvPolynomial.C (c40 ^ 2) * (X₀ ^ 8 * X₁ ^ 0) +
      MvPolynomial.C (2 * c40 * c22) * (X₀ ^ 6 * X₁ ^ 2) +
      MvPolynomial.C (c22 ^ 2 + 2 * c40 * c04) * (X₀ ^ 4 * X₁ ^ 4) +
      MvPolynomial.C (2 * c22 * c04) * (X₀ ^ 2 * X₁ ^ 6) +
      MvPolynomial.C (c04 ^ 2) * (X₀ ^ 0 * X₁ ^ 8) := by
    simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  rw [hexp]; simp only [LinearMap.map_add, L64Dual_C_mul]
  rw [hM 0 0 (by omega), hM 2 0 (by omega), hM 0 2 (by omega), hM 4 0 (by omega),
    hM 2 2 (by omega), hM 0 4 (by omega), hM 6 0 (by omega), hM 4 2 (by omega),
    hM 2 4 (by omega), hM 0 6 (by omega), hM 8 0 (by omega), hM 6 2 (by omega),
    hM 4 4 (by omega), hM 2 6 (by omega), hM 0 8 (by omega),
    h00, h20, h02, h40, h22, h04, h60, h42, h24, h06, h80, h62, h44, h26, h08]
  set u0 := c00; set u1 := (c20 + c02) / 2; set u2 := c22; set u3 := (c40 + c04) / 2
  set w0 := (c20 - c02) / 2; set w1 := (c40 - c04) / 2
  have hq4 := psd_quad4
    (m00 := 1) (m01 := 14037 / 8323) (m02 := 11711 / 17095) (m03 := 808 / 517)
    (m11 := 25921934 / 8838115) (m12 := 16294 / 13117) (m13 := 273566401 / 100345050)
    (m22 := 9283 / 16737) (m23 := 9475 / 8177) (m33 := 12586318 / 4961325)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) u0 u1 u2 u3
  have hq2 := psd_quad2
    (a := 1703586 / 8838115) (b := 24268201 / 100345050) (c := 11055326 / 34729275)
    (by norm_num) (by norm_num) w0 w1
  have hsplit : (u0 ^ 2 * 1 + 2 * u0 * c20 * (14037 / 16646) + 2 * u0 * c02 * (14037 / 16646) +
      (c20 ^ 2 + 2 * u0 * c40) * (404 / 517) + (2 * u0 * u2 + 2 * c20 * c02) * (11711 / 17095) +
      (c02 ^ 2 + 2 * u0 * c04) * (404 / 517) + 2 * c20 * c40 * (11353 / 15300) +
      (2 * c20 * u2 + 2 * c02 * c40) * (8147 / 13117) +
      (2 * c20 * c04 + 2 * c02 * u2) * (8147 / 13117) + 2 * c02 * c04 * (11353 / 15300) +
      c40 ^ 2 * (10368 / 14525) + 2 * c40 * u2 * (9475 / 16354) +
      (u2 ^ 2 + 2 * c40 * c04) * (9283 / 16737) + 2 * u2 * c04 * (9475 / 16354) +
      c04 ^ 2 * (10368 / 14525)) =
      (1 * u0 ^ 2 + 25921934 / 8838115 * u1 ^ 2 + 9283 / 16737 * u2 ^ 2 +
        12586318 / 4961325 * u3 ^ 2 + 2 * (14037 / 8323) * u0 * u1 +
        2 * (11711 / 17095) * u0 * u2 + 2 * (808 / 517) * u0 * u3 +
        2 * (16294 / 13117) * u1 * u2 + 2 * (273566401 / 100345050) * u1 * u3 +
        2 * (9475 / 8177) * u2 * u3) +
      (1703586 / 8838115 * w0 ^ 2 + 2 * (24268201 / 100345050) * w0 * w1 +
        11055326 / 34729275 * w1 ^ 2) := by
    dsimp only [u0, u1, u2, u3, w0, w1]; ring
  rw [hsplit]; linarith

private theorem L64Dual_p10_sq_nonneg (c10 c30 c12 : ℝ) :
    0 ≤ L64Dual ((MvPolynomial.C c10 * X₀ + MvPolynomial.C c30 * X₀ ^ 3 +
      MvPolynomial.C c12 * (X₀ * X₁ ^ 2)) ^ 2) := by
  have hM : ∀ a b : ℕ, a + b ≤ 8 → L64Dual (X₀ ^ a * X₁ ^ b) = m64Table a b := fun a b hab =>
    momentFunctional_monomial 8 m64Table hab
  have h20 : m64Table 2 0 = 14037 / 16646 := rfl
  have h40 : m64Table 4 0 = 404 / 517 := rfl; have h22 : m64Table 2 2 = 11711 / 17095 := rfl
  have h60 : m64Table 6 0 = 11353 / 15300 := rfl; have h42 : m64Table 4 2 = 8147 / 13117 := rfl
  have h24 : m64Table 2 4 = 8147 / 13117 := rfl
  have hexp : (MvPolynomial.C c10 * X₀ + MvPolynomial.C c30 * X₀ ^ 3 +
      MvPolynomial.C c12 * (X₀ * X₁ ^ 2)) ^ 2 =
      MvPolynomial.C (c10 ^ 2) * (X₀ ^ 2 * X₁ ^ 0) +
      MvPolynomial.C (2 * c10 * c30) * (X₀ ^ 4 * X₁ ^ 0) +
      MvPolynomial.C (2 * c10 * c12) * (X₀ ^ 2 * X₁ ^ 2) +
      MvPolynomial.C (c30 ^ 2) * (X₀ ^ 6 * X₁ ^ 0) +
      MvPolynomial.C (2 * c30 * c12) * (X₀ ^ 4 * X₁ ^ 2) +
      MvPolynomial.C (c12 ^ 2) * (X₀ ^ 2 * X₁ ^ 4) := by
    simp only [map_mul, map_pow, map_ofNat]; ring
  rw [hexp]; simp only [LinearMap.map_add, L64Dual_C_mul]
  rw [hM 2 0 (by omega), hM 4 0 (by omega), hM 2 2 (by omega), hM 6 0 (by omega),
    hM 4 2 (by omega), hM 2 4 (by omega), h20, h40, h22, h60, h42, h24]
  have hq3 := psd_quad3
    (a := 14037 / 16646) (b := 404 / 517) (e := 11711 / 17095)
    (c := 11353 / 15300) (f := 8147 / 13117) (g := 8147 / 13117)
    (by norm_num) (by norm_num) (by norm_num) c10 c30 c12
  linarith

private theorem L64Dual_p11_sq_nonneg (c11 c31 c13 : ℝ) :
    0 ≤ L64Dual ((MvPolynomial.C c11 * (X₀ * X₁) + MvPolynomial.C c31 * (X₀ ^ 3 * X₁) +
      MvPolynomial.C c13 * (X₀ * X₁ ^ 3)) ^ 2) := by
  have hM : ∀ a b : ℕ, a + b ≤ 8 → L64Dual (X₀ ^ a * X₁ ^ b) = m64Table a b := fun a b hab =>
    momentFunctional_monomial 8 m64Table hab
  have h22 : m64Table 2 2 = 11711 / 17095 := rfl
  have h42 : m64Table 4 2 = 8147 / 13117 := rfl; have h24 : m64Table 2 4 = 8147 / 13117 := rfl
  have h62 : m64Table 6 2 = 9475 / 16354 := rfl; have h26 : m64Table 2 6 = 9475 / 16354 := rfl
  have h44 : m64Table 4 4 = 9283 / 16737 := rfl
  have hexp : (MvPolynomial.C c11 * (X₀ * X₁) + MvPolynomial.C c31 * (X₀ ^ 3 * X₁) +
      MvPolynomial.C c13 * (X₀ * X₁ ^ 3)) ^ 2 =
      MvPolynomial.C (c11 ^ 2) * (X₀ ^ 2 * X₁ ^ 2) +
      MvPolynomial.C (2 * c11 * c31) * (X₀ ^ 4 * X₁ ^ 2) +
      MvPolynomial.C (2 * c11 * c13) * (X₀ ^ 2 * X₁ ^ 4) +
      MvPolynomial.C (c31 ^ 2) * (X₀ ^ 6 * X₁ ^ 2) +
      MvPolynomial.C (2 * c31 * c13) * (X₀ ^ 4 * X₁ ^ 4) +
      MvPolynomial.C (c13 ^ 2) * (X₀ ^ 2 * X₁ ^ 6) := by
    simp only [map_mul, map_pow, map_ofNat]; ring
  rw [hexp]; simp only [LinearMap.map_add, L64Dual_C_mul]
  rw [hM 2 2 (by omega), hM 4 2 (by omega), hM 2 4 (by omega), hM 6 2 (by omega),
    hM 4 4 (by omega), hM 2 6 (by omega), h22, h42, h24, h62, h44, h26]
  set u0 := c11; set u1 := (c31 + c13) / 2; set w0 := (c31 - c13) / 2
  have hq2 := psd_quad2 (a := 11711 / 17095) (b := 16294 / 13117) (c := 310397257 / 136858449)
    (by norm_num) (by norm_num) u0 u1
  have hsplit : (u0 ^ 2 * (11711 / 17095) + 2 * u0 * c31 * (8147 / 13117) +
      2 * u0 * c13 * (8147 / 13117) + c31 ^ 2 * (9475 / 16354) +
      2 * c31 * c13 * (9283 / 16737) + c13 ^ 2 * (9475 / 16354)) =
      (11711 / 17095 * u0 ^ 2 + 2 * (16294 / 13117) * u0 * u1 +
        310397257 / 136858449 * u1 ^ 2) + 6768893 / 136858449 * w0 ^ 2 := by
    dsimp only [u0, u1, w0]; ring
  rw [hsplit]; nlinarith [sq_nonneg w0]

private theorem L64Dual_gen0_00_nonneg (c00 c20 c02 : ℝ) :
    0 ≤ L64Dual ((MvPolynomial.C c00 + MvPolynomial.C c20 * X₀ ^ 2 +
      MvPolynomial.C c02 * X₁ ^ 2) ^ 2 * (1 - X₀ ^ 2)) := by
  have hM : ∀ a b : ℕ, a + b ≤ 8 → L64Dual (X₀ ^ a * X₁ ^ b) = m64Table a b := fun a b hab =>
    momentFunctional_monomial 8 m64Table hab
  have h00 : m64Table 0 0 = 1 := rfl
  have h20 : m64Table 2 0 = 14037 / 16646 := rfl; have h02 : m64Table 0 2 = 14037 / 16646 := rfl
  have h40 : m64Table 4 0 = 404 / 517 := rfl; have h22 : m64Table 2 2 = 11711 / 17095 := rfl
  have h04 : m64Table 0 4 = 404 / 517 := rfl; have h60 : m64Table 6 0 = 11353 / 15300 := rfl
  have h42 : m64Table 4 2 = 8147 / 13117 := rfl; have h24 : m64Table 2 4 = 8147 / 13117 := rfl
  have hexp : (MvPolynomial.C c00 + MvPolynomial.C c20 * X₀ ^ 2 +
      MvPolynomial.C c02 * X₁ ^ 2) ^ 2 * (1 - X₀ ^ 2) =
      MvPolynomial.C (c00 ^ 2) * (X₀ ^ 0 * X₁ ^ 0) +
      MvPolynomial.C (2 * c00 * c20 - c00 ^ 2) * (X₀ ^ 2 * X₁ ^ 0) +
      MvPolynomial.C (2 * c00 * c02) * (X₀ ^ 0 * X₁ ^ 2) +
      MvPolynomial.C (c20 ^ 2 - 2 * c00 * c20) * (X₀ ^ 4 * X₁ ^ 0) +
      MvPolynomial.C (2 * c20 * c02 - 2 * c00 * c02) * (X₀ ^ 2 * X₁ ^ 2) +
      MvPolynomial.C (c02 ^ 2) * (X₀ ^ 0 * X₁ ^ 4) +
      MvPolynomial.C (-c20 ^ 2) * (X₀ ^ 6 * X₁ ^ 0) +
      MvPolynomial.C (-2 * c20 * c02) * (X₀ ^ 4 * X₁ ^ 2) +
      MvPolynomial.C (-c02 ^ 2) * (X₀ ^ 2 * X₁ ^ 4) := by
    simp only [map_sub, map_neg, map_mul, map_pow, map_ofNat]; ring
  rw [hexp]; simp only [LinearMap.map_add, L64Dual_C_mul]
  rw [hM 0 0 (by omega), hM 2 0 (by omega), hM 0 2 (by omega), hM 4 0 (by omega),
    hM 2 2 (by omega), hM 0 4 (by omega), hM 6 0 (by omega), hM 4 2 (by omega),
    hM 2 4 (by omega), h00, h20, h02, h40, h22, h04, h60, h42, h24]
  have hq3 := psd_quad3
    (a := 2609 / 16646) (b := 532145 / 8605982) (e := 45021209 / 284563370)
    (c := 311699 / 7910100) (f := 1103094 / 17248855) (g := 1087269 / 6781489)
    (by norm_num) (by norm_num) (by norm_num) c00 c20 c02
  linarith

private theorem L64Dual_gen0_10_nonneg (c10 c30 c12 : ℝ) :
    0 ≤ L64Dual ((MvPolynomial.C c10 * X₀ + MvPolynomial.C c30 * X₀ ^ 3 +
      MvPolynomial.C c12 * (X₀ * X₁ ^ 2)) ^ 2 * (1 - X₀ ^ 2)) := by
  have hM : ∀ a b : ℕ, a + b ≤ 8 → L64Dual (X₀ ^ a * X₁ ^ b) = m64Table a b := fun a b hab =>
    momentFunctional_monomial 8 m64Table hab
  have h20 : m64Table 2 0 = 14037 / 16646 := rfl; have h40 : m64Table 4 0 = 404 / 517 := rfl
  have h22 : m64Table 2 2 = 11711 / 17095 := rfl; have h60 : m64Table 6 0 = 11353 / 15300 := rfl
  have h42 : m64Table 4 2 = 8147 / 13117 := rfl; have h24 : m64Table 2 4 = 8147 / 13117 := rfl
  have h80 : m64Table 8 0 = 10368 / 14525 := rfl; have h62 : m64Table 6 2 = 9475 / 16354 := rfl
  have h44 : m64Table 4 4 = 9283 / 16737 := rfl
  have hexp : (MvPolynomial.C c10 * X₀ + MvPolynomial.C c30 * X₀ ^ 3 +
      MvPolynomial.C c12 * (X₀ * X₁ ^ 2)) ^ 2 * (1 - X₀ ^ 2) =
      MvPolynomial.C (c10 ^ 2) * (X₀ ^ 2 * X₁ ^ 0) +
      MvPolynomial.C (2 * c10 * c30 - c10 ^ 2) * (X₀ ^ 4 * X₁ ^ 0) +
      MvPolynomial.C (2 * c10 * c12) * (X₀ ^ 2 * X₁ ^ 2) +
      MvPolynomial.C (c30 ^ 2 - 2 * c10 * c30) * (X₀ ^ 6 * X₁ ^ 0) +
      MvPolynomial.C (2 * c30 * c12 - 2 * c10 * c12) * (X₀ ^ 4 * X₁ ^ 2) +
      MvPolynomial.C (c12 ^ 2) * (X₀ ^ 2 * X₁ ^ 4) +
      MvPolynomial.C (-c30 ^ 2) * (X₀ ^ 8 * X₁ ^ 0) +
      MvPolynomial.C (-2 * c30 * c12) * (X₀ ^ 6 * X₁ ^ 2) +
      MvPolynomial.C (-c12 ^ 2) * (X₀ ^ 4 * X₁ ^ 4) := by
    simp only [map_sub, map_neg, map_mul, map_pow, map_ofNat]; ring
  rw [hexp]; simp only [LinearMap.map_add, L64Dual_C_mul]
  rw [hM 2 0 (by omega), hM 4 0 (by omega), hM 2 2 (by omega), hM 6 0 (by omega),
    hM 4 2 (by omega), hM 2 4 (by omega), hM 8 0 (by omega), hM 6 2 (by omega),
    hM 4 4 (by omega), h20, h40, h22, h60, h42, h24, h80, h62, h44]
  have hq3 := psd_quad3
    (a := 532145 / 8605982) (b := 311699 / 7910100) (e := 1103094 / 17248855)
    (c := 250877 / 8889300) (f := 688651 / 16501186) (g := 14591228 / 219539229)
    (by norm_num) (by norm_num) (by norm_num) c10 c30 c12
  linarith

private theorem L64Dual_gen0_01_nonneg (c01 c21 c03 : ℝ) :
    0 ≤ L64Dual ((MvPolynomial.C c01 * X₁ + MvPolynomial.C c21 * (X₀ ^ 2 * X₁) +
      MvPolynomial.C c03 * X₁ ^ 3) ^ 2 * (1 - X₀ ^ 2)) := by
  have hM : ∀ a b : ℕ, a + b ≤ 8 → L64Dual (X₀ ^ a * X₁ ^ b) = m64Table a b := fun a b hab =>
    momentFunctional_monomial 8 m64Table hab
  have h02 : m64Table 0 2 = 14037 / 16646 := rfl; have h22 : m64Table 2 2 = 11711 / 17095 := rfl
  have h04 : m64Table 0 4 = 404 / 517 := rfl; have h42 : m64Table 4 2 = 8147 / 13117 := rfl
  have h24 : m64Table 2 4 = 8147 / 13117 := rfl; have h06 : m64Table 0 6 = 11353 / 15300 := rfl
  have h62 : m64Table 6 2 = 9475 / 16354 := rfl; have h44 : m64Table 4 4 = 9283 / 16737 := rfl
  have h26 : m64Table 2 6 = 9475 / 16354 := rfl
  have hexp : (MvPolynomial.C c01 * X₁ + MvPolynomial.C c21 * (X₀ ^ 2 * X₁) +
      MvPolynomial.C c03 * X₁ ^ 3) ^ 2 * (1 - X₀ ^ 2) =
      MvPolynomial.C (c01 ^ 2) * (X₀ ^ 0 * X₁ ^ 2) +
      MvPolynomial.C (2 * c01 * c21 - c01 ^ 2) * (X₀ ^ 2 * X₁ ^ 2) +
      MvPolynomial.C (2 * c01 * c03) * (X₀ ^ 0 * X₁ ^ 4) +
      MvPolynomial.C (c21 ^ 2 - 2 * c01 * c21) * (X₀ ^ 4 * X₁ ^ 2) +
      MvPolynomial.C (2 * c21 * c03 - 2 * c01 * c03) * (X₀ ^ 2 * X₁ ^ 4) +
      MvPolynomial.C (c03 ^ 2) * (X₀ ^ 0 * X₁ ^ 6) +
      MvPolynomial.C (-c21 ^ 2) * (X₀ ^ 6 * X₁ ^ 2) +
      MvPolynomial.C (-2 * c21 * c03) * (X₀ ^ 4 * X₁ ^ 4) +
      MvPolynomial.C (-c03 ^ 2) * (X₀ ^ 2 * X₁ ^ 6) := by
    simp only [map_sub, map_neg, map_mul, map_pow, map_ofNat]; ring
  rw [hexp]; simp only [LinearMap.map_add, L64Dual_C_mul]
  rw [hM 0 2 (by omega), hM 2 2 (by omega), hM 0 4 (by omega), hM 4 2 (by omega),
    hM 2 4 (by omega), hM 0 6 (by omega), hM 6 2 (by omega), hM 4 4 (by omega),
    hM 2 6 (by omega), h02, h22, h04, h42, h24, h06, h62, h44, h26]
  have hq3 := psd_quad3
    (a := 45021209 / 284563370) (b := 1103094 / 17248855) (e := 1087269 / 6781489)
    (c := 688651 / 16501186) (f := 14591228 / 219539229) (g := 1197043 / 7359300)
    (by norm_num) (by norm_num) (by norm_num) c01 c21 c03
  linarith

private theorem L64Dual_sq_nonneg {p : Poly2} (hp2 : 2 * p.totalDegree ≤ 8) :
    0 ≤ L64Dual (p ^ 2) := by
  have hp : p.totalDegree ≤ 4 := by omega
  have hpeq := poly2_eq_sum_deg_le hp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    mul_one, one_mul] at hpeq
  set c00 := p.coeff (mon2 0 0); set c01 := p.coeff (mon2 0 1); set c02 := p.coeff (mon2 0 2)
  set c03 := p.coeff (mon2 0 3); set c04 := p.coeff (mon2 0 4); set c10 := p.coeff (mon2 1 0)
  set c11 := p.coeff (mon2 1 1); set c12 := p.coeff (mon2 1 2); set c13 := p.coeff (mon2 1 3)
  set c20 := p.coeff (mon2 2 0); set c21 := p.coeff (mon2 2 1); set c22 := p.coeff (mon2 2 2)
  set c30 := p.coeff (mon2 3 0); set c31 := p.coeff (mon2 3 1); set c40 := p.coeff (mon2 4 0)
  set f00 : Poly2 := MvPolynomial.C c00 + MvPolynomial.C c20 * X₀ + MvPolynomial.C c02 * X₁ +
    MvPolynomial.C c40 * X₀ ^ 2 + MvPolynomial.C c22 * (X₀ * X₁) + MvPolynomial.C c04 * X₁ ^ 2
  set f10 : Poly2 := MvPolynomial.C c10 + MvPolynomial.C c30 * X₀ + MvPolynomial.C c12 * X₁
  set f01 : Poly2 := MvPolynomial.C c01 + MvPolynomial.C c21 * X₀ + MvPolynomial.C c03 * X₁
  set f11 : Poly2 := MvPolynomial.C c11 + MvPolynomial.C c31 * X₀ + MvPolynomial.C c13 * X₁
  have hp_split : p = subSq f00 + X₀ * subSq f10 + X₁ * subSq f01 + X₀ * X₁ * subSq f11 := by
    rw [hpeq]; simp only [f00, f10, f01, f11, subSq, map_add, map_mul, map_pow,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, X₀, X₁,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hp2_split : p ^ 2 =
      (subSq f00) ^ 2 + (X₀ * subSq f10) ^ 2 + (X₁ * subSq f01) ^ 2 + (X₀ * X₁ * subSq f11) ^ 2 +
      X₀ ^ 1 * X₁ ^ 0 * subSq (2 * f00 * f10 + 2 * X₁ * f01 * f11) +
      X₀ ^ 0 * X₁ ^ 1 * subSq (2 * f00 * f01 + 2 * X₀ * f10 * f11) +
      X₀ ^ 1 * X₁ ^ 1 * subSq (2 * f00 * f11 + 2 * f10 * f01) := by
    rw [hp_split]
    have hX0sq : subSq X₀ = X₀ ^ 2 := by simp [subSq, X₀]
    have hX1sq : subSq X₁ = X₁ ^ 2 := by simp [subSq, X₁]
    simp only [map_add, map_mul, map_ofNat, hX0sq, hX1sq]
    ring
  rw [hp2_split]; simp only [LinearMap.map_add]
  rw [L64Dual_odd_mul_subSq (i := 1) (j := 0) (Or.inl ⟨0, rfl⟩),
    L64Dual_odd_mul_subSq (i := 0) (j := 1) (Or.inr ⟨0, rfl⟩),
    L64Dual_odd_mul_subSq (i := 1) (j := 1) (Or.inl ⟨0, rfl⟩)]
  have h00 : 0 ≤ L64Dual ((subSq f00) ^ 2) := by
    have heq : subSq f00 = MvPolynomial.C c00 + MvPolynomial.C c20 * X₀ ^ 2 +
        MvPolynomial.C c02 * X₁ ^ 2 + MvPolynomial.C c40 * X₀ ^ 4 +
        MvPolynomial.C c22 * (X₀ ^ 2 * X₁ ^ 2) + MvPolynomial.C c04 * X₁ ^ 4 := by
      simp only [f00, subSq, map_add, map_mul, map_pow, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, X₀, X₁, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    rw [heq]; exact L64Dual_p00_sq_nonneg c00 c20 c02 c40 c22 c04
  have h10 : 0 ≤ L64Dual ((X₀ * subSq f10) ^ 2) := by
    have heq : X₀ * subSq f10 = MvPolynomial.C c10 * X₀ + MvPolynomial.C c30 * X₀ ^ 3 +
        MvPolynomial.C c12 * (X₀ * X₁ ^ 2) := by
      simp only [f10, subSq, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, X₀, X₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; ring
    rw [heq]; exact L64Dual_p10_sq_nonneg c10 c30 c12
  have h01 : 0 ≤ L64Dual ((X₁ * subSq f01) ^ 2) := by
    have hsw : L64Dual ((X₁ * subSq f01) ^ 2) =
        L64Dual ((MvPolynomial.C c01 * X₀ + MvPolynomial.C c03 * X₀ ^ 3 +
          MvPolynomial.C c21 * (X₀ * X₁ ^ 2)) ^ 2) := by
      unfold L64Dual
      rw [← momentFunctional_swapPoly m64Table_sym ((X₁ * subSq f01) ^ 2)]
      congr 1; simp only [f01, subSq, map_add, map_mul, map_pow, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, swapPoly, MvPolynomial.rename_C,
        MvPolynomial.rename_X, X₀, X₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
    rw [hsw]; exact L64Dual_p10_sq_nonneg c01 c03 c21
  have h11 : 0 ≤ L64Dual ((X₀ * X₁ * subSq f11) ^ 2) := by
    have heq : X₀ * X₁ * subSq f11 = MvPolynomial.C c11 * (X₀ * X₁) +
        MvPolynomial.C c31 * (X₀ ^ 3 * X₁) + MvPolynomial.C c13 * (X₀ * X₁ ^ 3) := by
      simp only [f11, subSq, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, X₀, X₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; ring
    rw [heq]; exact L64Dual_p11_sq_nonneg c11 c31 c13
  linarith

private theorem L64Dual_gen0_nonneg {p : Poly2} (hp : p.totalDegree ≤ 3) :
    0 ≤ L64Dual (p ^ 2 * (1 - X₀ ^ 2)) := by
  have hpeq := poly2_eq_sum_deg_le hp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    mul_one, one_mul] at hpeq
  set c00 := p.coeff (mon2 0 0); set c01 := p.coeff (mon2 0 1); set c02 := p.coeff (mon2 0 2)
  set c03 := p.coeff (mon2 0 3); set c10 := p.coeff (mon2 1 0); set c11 := p.coeff (mon2 1 1)
  set c12 := p.coeff (mon2 1 2); set c20 := p.coeff (mon2 2 0); set c21 := p.coeff (mon2 2 1)
  set c30 := p.coeff (mon2 3 0)
  set f00 : Poly2 := MvPolynomial.C c00 + MvPolynomial.C c20 * X₀ + MvPolynomial.C c02 * X₁
  set f10 : Poly2 := MvPolynomial.C c10 + MvPolynomial.C c30 * X₀ + MvPolynomial.C c12 * X₁
  set f01 : Poly2 := MvPolynomial.C c01 + MvPolynomial.C c21 * X₀ + MvPolynomial.C c03 * X₁
  set f11 : Poly2 := MvPolynomial.C c11
  have hp_split : p = subSq f00 + X₀ * subSq f10 + X₁ * subSq f01 + X₀ * X₁ * subSq f11 := by
    rw [hpeq]; simp only [f00, f10, f01, f11, subSq, map_add, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, X₀, X₁, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have hexp : p ^ 2 * (1 - X₀ ^ 2) =
      (subSq f00) ^ 2 * (1 - X₀ ^ 2) + (X₀ * subSq f10) ^ 2 * (1 - X₀ ^ 2) +
      (X₁ * subSq f01) ^ 2 * (1 - X₀ ^ 2) + (X₀ * X₁ * subSq f11) ^ 2 * (1 - X₀ ^ 2) +
      X₀ ^ 1 * X₁ ^ 0 * subSq ((2 * f00 * f10 + 2 * X₁ * f01 * f11) * (1 - X₀)) +
      X₀ ^ 0 * X₁ ^ 1 * subSq ((2 * f00 * f01 + 2 * X₀ * f10 * f11) * (1 - X₀)) +
      X₀ ^ 1 * X₁ ^ 1 * subSq ((2 * f00 * f11 + 2 * f10 * f01) * (1 - X₀)) := by
    rw [hp_split]
    have hX0sq : subSq X₀ = X₀ ^ 2 := by simp [subSq, X₀]
    have hX1sq : subSq X₁ = X₁ ^ 2 := by simp [subSq, X₁]
    simp only [map_add, map_sub, map_mul, map_one, map_ofNat, hX0sq, hX1sq]
    ring
  rw [hexp]; simp only [LinearMap.map_add]
  rw [L64Dual_odd_mul_subSq (i := 1) (j := 0) (Or.inl ⟨0, rfl⟩),
    L64Dual_odd_mul_subSq (i := 0) (j := 1) (Or.inr ⟨0, rfl⟩),
    L64Dual_odd_mul_subSq (i := 1) (j := 1) (Or.inl ⟨0, rfl⟩)]
  have h00 : 0 ≤ L64Dual ((subSq f00) ^ 2 * (1 - X₀ ^ 2)) := by
    have heq : subSq f00 = MvPolynomial.C c00 + MvPolynomial.C c20 * X₀ ^ 2 +
        MvPolynomial.C c02 * X₁ ^ 2 := by
      simp only [f00, subSq, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, X₀, X₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
    rw [heq]; exact L64Dual_gen0_00_nonneg c00 c20 c02
  have h10 : 0 ≤ L64Dual ((X₀ * subSq f10) ^ 2 * (1 - X₀ ^ 2)) := by
    have heq : X₀ * subSq f10 = MvPolynomial.C c10 * X₀ + MvPolynomial.C c30 * X₀ ^ 3 +
        MvPolynomial.C c12 * (X₀ * X₁ ^ 2) := by
      simp only [f10, subSq, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, X₀, X₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; ring
    rw [heq]; exact L64Dual_gen0_10_nonneg c10 c30 c12
  have h01 : 0 ≤ L64Dual ((X₁ * subSq f01) ^ 2 * (1 - X₀ ^ 2)) := by
    have heq : X₁ * subSq f01 = MvPolynomial.C c01 * X₁ + MvPolynomial.C c21 * (X₀ ^ 2 * X₁) +
        MvPolynomial.C c03 * X₁ ^ 3 := by
      simp only [f01, subSq, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, X₀, X₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; ring
    rw [heq]; exact L64Dual_gen0_01_nonneg c01 c21 c03
  have h11 : 0 ≤ L64Dual ((X₀ * X₁ * subSq f11) ^ 2 * (1 - X₀ ^ 2)) := by
    have heq : (X₀ * X₁ * subSq f11) ^ 2 * (1 - X₀ ^ 2) =
        MvPolynomial.C (c11 ^ 2) * (X₀ ^ 2 * X₁ ^ 2) - MvPolynomial.C (c11 ^ 2) * (X₀ ^ 4 * X₁ ^ 2) := by
      simp only [f11, subSq, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow]; ring
    have hM : ∀ a b : ℕ, a + b ≤ 8 → L64Dual (X₀ ^ a * X₁ ^ b) = m64Table a b := fun a b hab =>
      momentFunctional_monomial 8 m64Table hab
    have h22 : m64Table 2 2 = 11711 / 17095 := rfl
    have h42 : m64Table 4 2 = 8147 / 13117 := rfl
    rw [heq, LinearMap.map_sub, L64Dual_C_mul, L64Dual_C_mul,
      hM 2 2 (by omega), hM 4 2 (by omega), h22, h42]
    nlinarith [sq_nonneg c11]
  linarith

/-- Part 4B(iii): Exact rational dual certifying `fSos gP6 fP6 4 ≤ fMom gP6 fP6 4 ≤ -210177/142281685 < p6Eq10EvenVal 4`. -/
theorem p6_omega4_separation :
    (∃ L : Poly2 →ₗ[ℝ] ℝ, DualCone 8 gP6 L ∧ L 1 = 1 ∧ L fP6 = -(210177 : ℝ) / 142281685) ∧
    BddAbove { ϑ : ℝ | InTruncQM 8 gP6 (fP6 - MvPolynomial.C ϑ) } ∧
    ({ ϑ : ℝ | InTruncQM 8 gP6 (fP6 - MvPolynomial.C ϑ) }).Nonempty ∧
    BddBelow { r : ℝ | ∃ L : Poly2 →ₗ[ℝ] ℝ, DualCone 8 gP6 L ∧ L 1 = 1 ∧ L fP6 = r } ∧
    ({ r : ℝ | ∃ L : Poly2 →ₗ[ℝ] ℝ, DualCone 8 gP6 L ∧ L 1 = 1 ∧ L fP6 = r }).Nonempty ∧
    fSos gP6 fP6 4 ≤ fMom gP6 fP6 4 ∧
    fMom gP6 fP6 4 ≤ -(210177 : ℝ) / 142281685 ∧
    -(210177 : ℝ) / 142281685 < p6Eq10EvenVal 4 := by
  have h1mx2_deg2 : (1 - X₀ ^ 2 : Poly2).totalDegree = 2 ∧ (1 - X₀ ^ 2 : Poly2) ≠ 0 := by
    have hd : (1 - X₀ ^ 2 : Poly2).totalDegree = 2 := by
      apply le_antisymm
      · exact le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp)
          (le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₀])))
      · have hray : (rayPoly ![1, 0] (1 - X₀ ^ 2)).coeff 2 = -1 := by
          simp [rayPoly, X₀, Polynomial.coeff_one]
        exact le_trans (Polynomial.le_natDegree_of_ne_zero (by rw [hray]; norm_num))
          (rayPoly_natDegree_le ![1, 0] _)
    exact ⟨hd, fun h0 => by rw [h0, MvPolynomial.totalDegree_zero] at hd; omega⟩
  have h1my2_deg2 : (1 - X₁ ^ 2 : Poly2).totalDegree = 2 ∧ (1 - X₁ ^ 2 : Poly2) ≠ 0 := by
    have hd : (1 - X₁ ^ 2 : Poly2).totalDegree = 2 := by
      apply le_antisymm
      · exact le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp)
          (le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₁])))
      · have hray : (rayPoly ![0, 1] (1 - X₁ ^ 2)).coeff 2 = -1 := by
          simp [rayPoly, X₁, Polynomial.coeff_one]
        exact le_trans (Polynomial.le_natDegree_of_ne_zero (by rw [hray]; norm_num))
          (rayPoly_natDegree_le ![0, 1] _)
    exact ⟨hd, fun h0 => by rw [h0, MvPolynomial.totalDegree_zero] at hd; omega⟩
  have hD64 : DualCone 8 gP6 L64Dual := by
    refine dualCone_of_sq_nonneg (fun _ hp2 => L64Dual_sq_nonneg hp2) fun i p hp_deg => ?_
    fin_cases i
    · have hp3 : p.totalDegree ≤ 3 := by
        by_cases hp0 : p = 0
        · simp [hp0]
        · have hd : (p ^ 2 * (1 - X₀ ^ 2)).totalDegree ≤ 8 := by simpa [gP6] using hp_deg
          rw [totalDegree_mul_eq (pow_ne_zero 2 hp0) h1mx2_deg2.2, totalDegree_sq, h1mx2_deg2.1] at hd
          omega
      exact L64Dual_gen0_nonneg hp3
    · have hp3 : p.totalDegree ≤ 3 := by
        by_cases hp0 : p = 0
        · simp [hp0]
        · have hd : (p ^ 2 * (1 - X₁ ^ 2)).totalDegree ≤ 8 := by simpa [gP6] using hp_deg
          rw [totalDegree_mul_eq (pow_ne_zero 2 hp0) h1my2_deg2.2, totalDegree_sq, h1my2_deg2.1] at hd
          omega
      have hsw : L64Dual (p ^ 2 * (1 - X₁ ^ 2)) = L64Dual ((swapPoly p) ^ 2 * (1 - X₀ ^ 2)) := by
        unfold L64Dual
        rw [← momentFunctional_swapPoly m64Table_sym (p ^ 2 * (1 - X₁ ^ 2))]
        simp [map_mul, map_pow, map_sub, map_one, swapPoly_X₁]
      change 0 ≤ L64Dual (p ^ 2 * (1 - X₁ ^ 2))
      rw [hsw]
      exact L64Dual_gen0_nonneg (le_trans (swapPoly_totalDegree_le p) hp3)
  have hL64_1 : L64Dual 1 = 1 := by
    have h1 : (1 : Poly2) = X₀ ^ 0 * X₁ ^ 0 := by simp
    have h00 : m64Table 0 0 = 1 := rfl
    rw [h1, show L64Dual (X₀ ^ 0 * X₁ ^ 0) = m64Table 0 0 from
      momentFunctional_monomial 8 m64Table (by omega), h00]
  have hL64_f : L64Dual fP6 = -(210177 : ℝ) / 142281685 := by
    have hM : ∀ a b : ℕ, a + b ≤ 8 → L64Dual (X₀ ^ a * X₁ ^ b) = m64Table a b := fun a b hab =>
      momentFunctional_monomial 8 m64Table hab
    have hf : fP6 = X₀ ^ 0 * X₁ ^ 0 - X₀ ^ 2 * X₁ ^ 0 - X₀ ^ 0 * X₁ ^ 2 + X₀ ^ 2 * X₁ ^ 2 := by
      simp [fP6]; ring
    have h00 : m64Table 0 0 = 1 := rfl
    have h20 : m64Table 2 0 = 14037 / 16646 := rfl; have h02 : m64Table 0 2 = 14037 / 16646 := rfl
    have h22 : m64Table 2 2 = 11711 / 17095 := rfl
    rw [hf, LinearMap.map_add, LinearMap.map_sub, LinearMap.map_sub,
      hM 0 0 (by omega), hM 2 0 (by omega), hM 0 2 (by omega), hM 2 2 (by omega),
      h00, h20, h02, h22]
    norm_num
  have hpne : ({ ϑ : ℝ | InTruncQM 8 gP6 (fP6 - MvPolynomial.C ϑ) }).Nonempty :=
    ⟨-(5 * Real.sqrt 2 - 7) / 8, inTruncQM_mono (by omega) p6_omega3_exact.1.1⟩
  have hdne : ({ r : ℝ | ∃ L : Poly2 →ₗ[ℝ] ℝ, DualCone 8 gP6 L ∧ L 1 = 1 ∧ L fP6 = r }).Nonempty :=
    ⟨-(210177 : ℝ) / 142281685, L64Dual, hD64, hL64_1, hL64_f⟩
  obtain ⟨hba, hbb, hle⟩ := fSos_le_fMom (ω := 4) hpne hdne
  have hmom_le : fMom gP6 fP6 4 ≤ -(210177 : ℝ) / 142281685 :=
    csInf_le hbb ⟨L64Dual, hD64, hL64_1, hL64_f⟩
  have hstrict : -(210177 : ℝ) / 142281685 < p6Eq10EvenVal 4 := by
    have heq_val : p6Eq10EvenVal 4 = -(13 : ℝ) / 784 + 17 * Real.sqrt 2 / 1568 := by
      unfold p6Eq10EvenVal
      set s2 : ℝ := Real.sqrt 2
      have hs2 : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs3 : s2 ^ 3 = 2 * s2 := by rw [pow_succ, hs2]
      have hs4 : s2 ^ 4 = 4 := by nlinarith [hs2]
      have hs2_hi : s2 < (1415 : ℝ) / 1000 := by
        rw [show s2 = Real.sqrt 2 from rfl, Real.sqrt_lt' (by norm_num)]; norm_num
      have hden_eq : ((4 : ℝ) - 2 * (s2 - 1)) ^ 2 *
          (((4 : ℝ) - 2 * (s2 - 1)) ^ 2 - (2 * (s2 - 1)) ^ 2) = 2176 - 1472 * s2 := by
        ring_nf; simp only [hs3, hs2]; ring
      have hden : 2176 - 1472 * s2 ≠ 0 := by linarith
      dsimp only
      rw [Nat.cast_ofNat, hden_eq, div_eq_iff hden]
      ring_nf; simp only [hs4, hs3, hs2]; ring
    rw [heq_val]
    have hs2_lo : (1414 : ℝ) / 1000 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  exact ⟨⟨L64Dual, hD64, hL64_1, hL64_f⟩, hba, hpne, hbb, hdne, hle, hmom_le, hstrict⟩

/-- **Main Theorem 4 (`MainTheorem4Spec`):** Complete proof of Part 4A (Problem 12 lower bound &
    exact `κ_BHC = ε⁻³`) and Part 4B (`P5 → P6` lift, exact `Q(√2)` base-order certifications
    at `P5 ω = 2` and `P6 ω = 3`, and exact rational separation at `P6` even `ω = 4`). -/
theorem mainTheorem4_proved : MainTheorem4Spec := by
  obtain ⟨h4A1, h4A2⟩ := mainTheorem4A_proved
  obtain ⟨h5ex, h5eq⟩ := p5_omega2_exact
  obtain ⟨h6ex, h6eq⟩ := p6_omega3_exact
  obtain ⟨h64_dual, h64_ba, h64_pne, h64_bb, h64_dne, h64_le, h64_mom, h64_lt⟩ := p6_omega4_separation
  exact ⟨h4A1, h4A2, fun _ hk _ h5 => p5_to_p6_lift hk h5, p5_omega2_primal,
    h5ex, h5eq, h6ex, h6eq, h64_dual, h64_ba, h64_pne, h64_bb, h64_dne, h64_le, h64_mom, h64_lt⟩

/-- Non-vacuity witness (`NV5`): concrete negativity for `P5` `ω = 2` and `P6` `ω = 3`,
    plus strict separation `fMom gP6 fP6 4 < p6Eq10EvenVal 4`. -/
theorem nv5_transverse_proved :
    fSos gP5 fP5 2 < 0 ∧ fSos gP6 fP6 3 < 0 ∧ fMom gP6 fP6 4 < p6Eq10EvenVal 4 := by
  have hs2 : (7 / 5 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5 : fSos gP5 fP5 2 = -(5 * Real.sqrt 2 - 7) / 2 := p5_omega2_exact.1.2.2.2.2.2.2.1
  have h6 : fSos gP6 fP6 3 = -(5 * Real.sqrt 2 - 7) / 8 := p6_omega3_exact.1.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, hmom, hlt⟩ := p6_omega4_separation
  exact ⟨by linarith, by linarith, lt_of_le_of_lt hmom hlt⟩

end P6Omega4RationalDual

end PutinarDegree

end
