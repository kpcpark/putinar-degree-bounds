module

public import PutinarDegree.Chebyshev

/-!
# Putinar Degree Bounds — Module 9: Problem 12 Lower Bound & Transverse Intersections `P5`/`P6`
(`PutinarDegree/P12AndTransverse.lean`)

Proves Part 4A (Problem 12), Part 4B(i) (`P5 → P6` lift), Sylvester PSD helpers, and
Part 4B(ii) (`P5` at `ω = 2`) toward **Main Theorem 4** (`MainTheorem4Spec`) for
`arXiv:2612.07255v1` (Baldi–Kočvara):
1. **Section 1 (Part 4A — Netzer's Problem 12):**
   - Quantitative lower bound `1 / (2 √2 √ε) + 3 ≤ d` for all `ε ∈ (0, 1/6]` via `y = 0`
     restriction and unified Chebyshev extremal growth (`PutinarDegree/Chebyshev.lean`).
   - Exact first-principles BHC conditioning `bhcMargin = ε³`, `bhcCond = (ε³)⁻¹` on all
     `ε ∈ (0, 1/2]`, yielding `κ_BHC ≤ 512 (d - 3)⁶`.
2. **Section 2 (Part 4B(i) — All-`k` Structural Lift `P5 → P6` & Sylvester PSD Helpers):**
   - Exact `σ₀ = 0` quadratic-substitution lift `(P5, k) → (P6, 2k - 1)` for all `k ≥ 2`.
   - Exact 2×2, 3×3, and 4×4 Sylvester/Schur PSD quadratic-form lemmas and moment functionals.
3. **Section 3 (Part 4B(ii) — Exact `Q(√2)` Certification for `P5` at `ω = 2`):**
   - Exact primal SOS (`InTruncQMNoSig0 4`) + exact `Q(√2)` Sylvester dual `L5Dual` matching
     `p5Eq9Val 2 = -(5 √2 - 7) / 2` (with `P6` `ω = 3` pullback and `ω = 4` separation
     carried in the companion leaf module `PutinarDegree/TransverseDual.lean`).
-/

@[expose] public section

namespace PutinarDegree

open Finset Polynomial Polynomial.Chebyshev Real

/-! ### Section 1: Problem 12 (Netzer) Quantitative Lower Bound & First-Principles BHC -/

section P12LowerAndBHC

private theorem p12_g0_deg : (X₁ - X₀ ^ 3 : Poly2).totalDegree = 3 := by
  apply le_antisymm
  · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
    · simp [X₁]
    · exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₀])
  · have hray : rayPoly ![1, 0] (X₁ - X₀ ^ 3) = -(X ^ 3 : ℝ[X]) := by
      simp [rayPoly, X₀, X₁]
    have hcoeff : (rayPoly ![1, 0] (X₁ - X₀ ^ 3)).coeff 3 ≠ 0 := by
      rw [hray]; simp
    exact le_trans (Polynomial.le_natDegree_of_ne_zero hcoeff) (rayPoly_natDegree_le ![1, 0] _)

/-- Quantitative Putinar degree lower bound for Problem 12 (`arXiv:2612.07255v1`):
    for all `ε ∈ (0, 1/6]` and valid `d`, `1 / (2 √2 √ε) + 3 ≤ d`. -/
theorem p12_lower_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 6) {d : ℕ}
    (hd : InTruncQM d gP12 (fP12 ε)) :
    1 / (2 * Real.sqrt 2 * Real.sqrt ε) + 3 ≤ (d : ℝ) := by
  rcases hd with ⟨σ₀, σs, hσ₀, _, hσs, hfeq⟩
  set i0 : Fin gP12.length := ⟨0, by simp [gP12]⟩
  set i1 : Fin gP12.length := ⟨1, by simp [gP12]⟩
  set i2 : Fin gP12.length := ⟨2, by simp [gP12]⟩
  set i3 : Fin gP12.length := ⟨3, by simp [gP12]⟩
  set s₀' : ℝ[X] := restrictY0 σ₀ + restrictY0 (σs i3)
  set s₁ : ℝ[X] := restrictY0 (σs i0)
  set s₂ : ℝ[X] := restrictY0 (σs i1)
  have hs₀'_sos : IsSOS1 s₀' := isSOS1_add (isSOS1_restrictY0 hσ₀) (isSOS1_restrictY0 (hσs i3).1)
  have hs₁_sos : IsSOS1 s₁ := isSOS1_restrictY0 (hσs i0).1
  have hs₂_sos : IsSOS1 s₂ := isSOS1_restrictY0 (hσs i1).1
  have h1d : -Polynomial.C (3 * ε ^ 2) * X + Polynomial.C (2 * ε ^ 3) =
      s₀' + s₁ * (-X ^ 3) + s₂ * (X + 1) := by
    have h := congr_arg restrictY0 hfeq
    have hsum_eq : (∑ i : Fin gP12.length, σs i * gP12.get i) =
        σs i0 * gP12.get i0 + σs i1 * gP12.get i1 + σs i2 * gP12.get i2 + σs i3 * gP12.get i3 := by
      have hlen : gP12.length = 4 := rfl
      have hcast : (∑ i : Fin gP12.length, σs i * gP12.get i) =
          ∑ i : Fin 4, σs (Fin.cast hlen.symm i) * gP12.get (Fin.cast hlen.symm i) :=
        (Fintype.sum_equiv (finCongr hlen) _ _ fun _ => rfl)
      rw [hcast, Fin.sum_univ_four]
      rfl
    rw [hsum_eq] at h
    have hsum : restrictY0 (fP12 ε) = -Polynomial.C (3 * ε ^ 2) * X + Polynomial.C (2 * ε ^ 3) := by
      simp [fP12]
    rw [hsum] at h
    have hg0 : restrictY0 (gP12.get i0) = -X ^ 3 := by simp [gP12, i0]
    have hg1 : restrictY0 (gP12.get i1) = X + 1 := by simp [gP12, i1]
    have hg2 : restrictY0 (gP12.get i2) = 0 := by simp [gP12, i2]
    have hg3 : restrictY0 (gP12.get i3) = 1 := by simp [gP12, i3]
    simp only [map_add, map_mul, hg0, hg1, hg2, hg3, mul_zero, add_zero, mul_one] at h
    dsimp only [s₀', s₁, s₂]
    simp only [Polynomial.C_mul] at h ⊢
    linear_combination h
  -- Evaluate at x = ε to force s₁(ε) ≥ 1
  have hs₁_ε : 1 ≤ s₁.eval ε := by
    have hev := congr_arg (Polynomial.eval ε) h1d
    simp only [eval_add, eval_neg, eval_mul, eval_C, eval_X, eval_pow, eval_one] at hev
    have h0nn : 0 ≤ s₀'.eval ε := isSOS1_eval_nonneg hs₀'_sos ε
    have h2nn : 0 ≤ s₂.eval ε * (ε + 1) := mul_nonneg (isSOS1_eval_nonneg hs₂_sos ε) (by linarith)
    have hε3 : 0 < ε ^ 3 := pow_pos hε0 3
    have hmul : ε ^ 3 ≤ s₁.eval ε * ε ^ 3 := by linarith
    exact le_of_mul_le_mul_right (by linarith) hε3
  have hs₁_ne : s₁ ≠ 0 := by
    intro h0; rw [h0, eval_zero] at hs₁_ε; linarith
  have hσ0_ne : σs i0 ≠ 0 := by
    intro h0; apply hs₁_ne; simp [s₁, h0]
  have hg0_ne : gP12.get i0 ≠ 0 := by
    intro h0
    have hdeg := p12_g0_deg
    have hget : gP12.get i0 = X₁ - X₀ ^ 3 := by simp [gP12, i0]
    rw [hget] at h0; rw [h0, MvPolynomial.totalDegree_zero] at hdeg; omega
  have hdeg_le : (σs i0).totalDegree + 3 ≤ d := by
    have hd0 := (hσs i0).2
    rw [totalDegree_mul_eq hσ0_ne hg0_ne] at hd0
    have hget : (gP12.get i0).totalDegree = 3 := by
      have : gP12.get i0 = X₁ - X₀ ^ 3 := by simp [gP12, i0]
      rw [this]; exact p12_g0_deg
    omega
  have hd3 : 3 ≤ d := by omega
  have hs₁_deg : s₁.natDegree ≤ d - 3 := by
    have := restrictY0_natDegree_le (σs i0)
    dsimp only [s₁]; omega
  -- Apply Chebyshev extremal growth to p(x) = (54/11) s₁(x) - 1 on [-1, -3ε] at x₀ = ε
  set p : ℝ[X] := Polynomial.C (54 / 11 : ℝ) * s₁ - 1
  have hp_deg : p.natDegree ≤ d - 3 :=
    le_trans (natDegree_sub_le _ _) (max_le (le_trans (natDegree_C_mul_le _ _) hs₁_deg) (by simp))
  have hp_bnd : ∀ x ∈ Set.Icc (-1 : ℝ) (-(3 * ε)), |p.eval x| ≤ 1 := by
    intro x hx
    have hs1_nn : 0 ≤ s₁.eval x := isSOS1_eval_nonneg hs₁_sos x
    have hs1_ub : s₁.eval x ≤ 11 / 27 := by
      have hev := congr_arg (Polynomial.eval x) h1d
      simp only [eval_add, eval_neg, eval_mul, eval_C, eval_X, eval_pow, eval_one] at hev
      have h0nn : 0 ≤ s₀'.eval x := isSOS1_eval_nonneg hs₀'_sos x
      have h2nn : 0 ≤ s₂.eval x * (x + 1) := mul_nonneg (isSOS1_eval_nonneg hs₂_sos x) (by linarith [hx.1])
      set u : ℝ := -x
      have hu3 : 3 * ε ≤ u := by dsimp [u]; linarith [hx.2]
      have hu_pos : 0 < u := by linarith
      have hprod : s₁.eval x * u ^ 3 ≤ 3 * ε ^ 2 * u + 2 * ε ^ 3 := by
        dsimp only [u]
        nlinarith [show -x ^ 3 = (-x) ^ 3 by ring]
      have hcubic : 27 * (3 * ε ^ 2 * u + 2 * ε ^ 3) ≤ 11 * u ^ 3 := by
        have hfac : 11 * u ^ 3 - 27 * (3 * ε ^ 2 * u + 2 * ε ^ 3) =
            (u - 3 * ε) * (11 * u ^ 2 + 33 * ε * u + 18 * ε ^ 2) := by ring
        have hpos2 : 0 ≤ 11 * u ^ 2 + 33 * ε * u + 18 * ε ^ 2 := by positivity
        nlinarith
      have hmul : s₁.eval x * u ^ 3 ≤ (11 / 27 : ℝ) * u ^ 3 := by linarith
      exact le_of_mul_le_mul_right hmul (pow_pos hu_pos 3)
    have hpe : p.eval x = 54 / 11 * s₁.eval x - 1 := by simp [p]
    rw [hpe, abs_le]
    constructor <;> linarith
  have hp_val : cosh 2 < p.eval ε := by
    have hpe : p.eval ε = 54 / 11 * s₁.eval ε - 1 := by simp [p]
    linarith [cosh_two_lt]
  have ht_le : (2 * ε - (-1 : ℝ) - (-(3 * ε))) / (-(3 * ε) - (-1 : ℝ)) ≤ 1 + 16 * ε := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hD_gt := degree_ge_of_chebyshev_growth (a := -1) (b := -(3 * ε)) (x₀ := ε)
    (δ := 16 * ε) (c := 2) (by linarith) (by linarith) (by positivity) (by norm_num)
    ht_le hp_deg hp_bnd hp_val
  have hsimp : 2 / Real.sqrt (2 * (16 * ε)) = 1 / (2 * Real.sqrt 2 * Real.sqrt ε) := by
    have hsq : Real.sqrt (2 * (16 * ε)) = 4 * Real.sqrt 2 * Real.sqrt ε := by
      rw [show (2 : ℝ) * (16 * ε) = 16 * (2 * ε) by ring, Real.sqrt_mul (by norm_num),
        show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_mul (by norm_num)]
      ring
    rw [hsq]
    have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hse : Real.sqrt ε ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hε0)
    field_simp [hs2, hse]; ring
  rw [hsimp] at hD_gt
  have hcast : ((d - 3 : ℕ) : ℝ) + 3 = (d : ℝ) := by
    have : d - 3 + 3 = d := Nat.sub_add_cancel hd3
    exact_mod_cast this
  linarith

private theorem p12_zeroSet_eq_singleton {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    zeroSet (fP12 ε) gP12 = {![ε, ε ^ 3]} := by
  ext z
  simp only [zeroSet, semialgSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hfeas, hf0⟩
    have hg0 : 0 ≤ eval2 z (X₁ - X₀ ^ 3) := hfeas _ (by simp [gP12])
    have hg2 : 0 ≤ eval2 z X₁ := hfeas _ (by simp [gP12])
    simp only [eval2_sub, eval2_pow, eval2_X₀, eval2_X₁] at hg0 hg2
    simp only [fP12, eval2_add, eval2_sub, eval2_mul, eval2_C, eval2_X₀, eval2_X₁] at hf0
    have hz1 : z 1 = 3 * ε ^ 2 * z 0 - 2 * ε ^ 3 := by linarith
    have hz0_pos : 0 < z 0 + 2 * ε := by
      have h1 : 2 * ε ^ 3 ≤ 3 * ε ^ 2 * z 0 := by linarith
      have h2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
      have h3 : (2 / 3 : ℝ) * ε ≤ z 0 := by nlinarith
      linarith
    have hfac : z 1 - z 0 ^ 3 = -((z 0 - ε) ^ 2 * (z 0 + 2 * ε)) := by rw [hz1]; ring
    have hsq0 : (z 0 - ε) ^ 2 = 0 := by nlinarith [sq_nonneg (z 0 - ε)]
    have hz0 : z 0 = ε := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hz1' : z 1 = ε ^ 3 := by rw [hz1, hz0]; ring
    ext k; fin_cases k <;> simp [hz0, hz1']
  · rintro rfl
    refine ⟨fun g hg => ?_, ?_⟩
    · simp only [gP12, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · simp only [eval2_sub, eval2_pow, eval2_X₀, eval2_X₁, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring_nf; linarith
      · simp only [eval2_add, eval2_X₀, eval2_one, Matrix.cons_val_zero]; linarith
      · simp only [eval2_X₁, Matrix.cons_val_one, Matrix.cons_val_fin_one]; positivity
      · simp only [eval2_sub, eval2_one, eval2_X₁, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have : ε ^ 3 ≤ 1 / 8 := by
          have h2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
          nlinarith [show ε ^ 3 = ε * ε ^ 2 by ring]
        linarith
    · simp only [fP12, eval2_add, eval2_sub, eval2_mul, eval2_C, eval2_X₀, eval2_X₁,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring

private theorem p12_polyL1Norm {ε : ℝ} (hε0 : 0 < ε) :
    polyL1Norm (fP12 ε) = 1 + 3 * ε ^ 2 + 2 * ε ^ 3 := by
  set α01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  set α10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  set α00 : Fin 2 →₀ ℕ := 0
  have hf_eq : fP12 ε =
      MvPolynomial.monomial α01 1 + MvPolynomial.monomial α10 (-(3 * ε ^ 2)) +
      MvPolynomial.monomial α00 (2 * ε ^ 3) := by
    apply MvPolynomial.funext; intro z
    simp only [fP12, map_add, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      MvPolynomial.eval_monomial, X₀, X₁]
    repeat rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]
    simp only [Fin.prod_univ_two, α01, α10, α00, Finsupp.coe_zero, Pi.zero_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    ring
  have hne : α01 ≠ α10 ∧ α01 ≠ α00 ∧ α10 ≠ α00 := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · intro h
      have h0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h
      have h1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) h
      simp [α01, α10, α00] at h0 h1
  set S : Finset (Fin 2 →₀ ℕ) := {α01, α10, α00}
  have hcoeff : ∀ m : Fin 2 →₀ ℕ, (fP12 ε).coeff m =
      (if α01 = m then 1 else 0) + (if α10 = m then -(3 * ε ^ 2) else 0) +
      (if α00 = m then 2 * ε ^ 3 else 0) := fun m => by
    rw [hf_eq]; simp [MvPolynomial.coeff_monomial]; split_ifs <;> ring
  have hsub : (fP12 ε).support ⊆ S := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, hcoeff] at hm
    by_contra hnot
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rcases hnot with ⟨h1, h2, h3⟩
    have e1 : α01 ≠ m := Ne.symm h1
    have e2 : α10 ≠ m := Ne.symm h2
    have e3 : α00 ≠ m := Ne.symm h3
    simp [e1, e2, e3] at hm
  unfold polyL1Norm
  rw [Finset.sum_subset hsub (fun m _ hm => by
    rw [MvPolynomial.notMem_support_iff.mp hm, abs_zero])]
  simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
    Finset.sum_singleton, hne.1, hne.2.1, hne.2.2, not_false_eq_true, and_self]
  rw [hcoeff α01, hcoeff α10, hcoeff α00]
  simp only [↓reduceIte, hne.1, hne.2.1, hne.2.2, hne.1.symm, hne.2.1.symm, hne.2.2.symm,
    add_zero, zero_add, abs_one, abs_neg]
  rw [abs_of_pos (show 0 < 3 * ε ^ 2 by positivity), abs_of_pos (show 0 < 2 * ε ^ 3 by positivity)]
  ring

private theorem p12_grads_and_hess (ε : ℝ) :
    let z₀ : Fin 2 → ℝ := ![ε, ε ^ 3]
    grad2 (fP12 ε) z₀ = ![-3 * ε ^ 2, 1] ∧
    grad2 (gP12.get ⟨0, by simp [gP12]⟩) z₀ = ![-3 * ε ^ 2, 1] ∧
    eval2 z₀ (gP12.get ⟨0, by simp [gP12]⟩) = 0 ∧
    eval2 z₀ (gP12.get ⟨1, by simp [gP12]⟩) = ε + 1 ∧
    eval2 z₀ (gP12.get ⟨2, by simp [gP12]⟩) = ε ^ 3 ∧
    eval2 z₀ (gP12.get ⟨3, by simp [gP12]⟩) = 1 - ε ^ 3 ∧
    (∀ w : Fin 2 → ℝ,
      hessQuad (fP12 ε - MvPolynomial.C 1 * gP12.get ⟨0, by simp [gP12]⟩) z₀ w =
        6 * ε * w 0 ^ 2) := by
  intro z₀
  have hpd_X : ∀ (k j : Fin 2), MvPolynomial.pderiv k (MvPolynomial.X j : Poly2) =
      if j = k then 1 else 0 := fun k j => by
    rw [MvPolynomial.pderiv_X, Pi.single_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext k; fin_cases k <;> simp [grad2, fP12, X₀, X₁, hpd_X, eval2]
  · ext k; fin_cases k <;> simp [grad2, gP12, X₀, X₁, hpd_X, eval2, z₀]
  · simp [gP12, X₀, X₁, eval2, z₀]
  · simp [gP12, X₀, eval2, z₀]
  · simp [gP12, X₁, eval2, z₀]
  · simp [gP12, X₁, eval2, z₀]
  · intro w
    have hlag : fP12 ε - MvPolynomial.C 1 * gP12.get ⟨0, by simp [gP12]⟩ =
        X₀ ^ 3 - MvPolynomial.C (3 * ε ^ 2) * X₀ + MvPolynomial.C (2 * ε ^ 3) := by
      simp only [fP12, gP12, List.get_eq_getElem, List.getElem_cons_zero, map_one, one_mul]
      ring
    rw [hlag]
    have hpd_3 : ∀ k : Fin 2, MvPolynomial.pderiv k (3 : Poly2) = 0 := fun k => by
      rw [show (3 : Poly2) = MvPolynomial.C 3 by rw [map_ofNat], MvPolynomial.pderiv_C]
    unfold hessQuad hess2
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [X₀, hpd_X, hpd_3, eval2, z₀]
    ring

/-- Exact first-principles BHC margin `ε³` and conditioning `(ε³)⁻¹` for Problem 12 on `(0, 1/2]`. -/
theorem p12_bhc_exact {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    bhcMargin (fP12 ε) gP12 = ε ^ 3 ∧ bhcCond (fP12 ε) gP12 = (ε ^ 3)⁻¹ := by
  set z₀ : Fin 2 → ℝ := ![ε, ε ^ 3]
  set i0 : Fin gP12.length := ⟨0, by simp [gP12]⟩
  set i1 : Fin gP12.length := ⟨1, by simp [gP12]⟩
  set i2 : Fin gP12.length := ⟨2, by simp [gP12]⟩
  set i3 : Fin gP12.length := ⟨3, by simp [gP12]⟩
  have hne01 : i0 ≠ i1 := by decide
  have hne02 : i0 ≠ i2 := by decide
  have hne03 : i0 ≠ i3 := by decide
  obtain ⟨hgf, hgg0, he0, he1, he2, he3, hhess⟩ := p12_grads_and_hess ε
  change grad2 (fP12 ε) z₀ = ![-3 * ε ^ 2, 1] at hgf
  change grad2 (gP12.get i0) z₀ = ![-3 * ε ^ 2, 1] at hgg0
  change eval2 z₀ (gP12.get i0) = 0 at he0
  change eval2 z₀ (gP12.get i1) = ε + 1 at he1
  change eval2 z₀ (gP12.get i2) = ε ^ 3 at he2
  change eval2 z₀ (gP12.get i3) = 1 - ε ^ 3 at he3
  change ∀ w, hessQuad (fP12 ε - MvPolynomial.C 1 * gP12.get i0) z₀ w = 6 * ε * w 0 ^ 2 at hhess
  have hε3_pos : 0 < ε ^ 3 := pow_pos hε0 3
  have hε3_le : ε ^ 3 ≤ 1 / 8 := by
    have h2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [show ε ^ 3 = ε * ε ^ 2 by ring]
  set J₀ : Finset (Fin gP12.length) := {i0}
  let lam₀ : Fin gP12.length → ℝ := fun j => if j = i0 then 1 else 0
  have hadm_iff : ∀ J lam, IsAdmissibleWith (fP12 ε) gP12 z₀ J lam ↔ J = J₀ ∧ lam = lam₀ := by
    intro J lam
    constructor
    · rintro ⟨hact, _, _, hout, hgrad⟩
      have hi1_not : i1 ∉ J := fun h => by linarith [hact i1 h]
      have hi2_not : i2 ∉ J := fun h => by linarith [hact i2 h]
      have hi3_not : i3 ∉ J := fun h => by linarith [hact i3 h]
      have hsub : J ⊆ {i0} := fun j hj => by
        fin_cases j
        · exact Finset.mem_singleton_self i0
        · exact absurd hj hi1_not
        · exact absurd hj hi2_not
        · exact absurd hj hi3_not
      have hsum : ∀ k : Fin 2, ∑ j ∈ J, lam j * grad2 (gP12.get j) z₀ k =
          lam i0 * grad2 (gP12.get i0) z₀ k := fun k => by
        rw [Finset.sum_subset hsub (fun j _ hj => by rw [hout j hj, zero_mul]),
          Finset.sum_singleton]
      have h1 := hgrad 1; rw [hsum 1, hgf, hgg0] at h1
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one] at h1
      have hi0_mem : i0 ∈ J := by
        by_contra hnot; rw [hout i0 hnot] at h1; linarith
      have hJeq : J = J₀ := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hi0_mem)
      have hlam_eq : lam = lam₀ := by
        funext j; fin_cases j
        · simp [lam₀, ← h1, i0]
        · simp [lam₀, hout i1 hi1_not, i1, hne01.symm]
        · simp [lam₀, hout i2 hi2_not, i2, hne02.symm]
        · simp [lam₀, hout i3 hi3_not, i3, hne03.symm]
      exact ⟨hJeq, hlam_eq⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro j hj; rw [Finset.mem_singleton.mp hj]; exact he0
      · intro u hu j hj
        rw [Finset.mem_singleton.mp hj]
        have h1 := hu 1
        simp only [J₀, Finset.sum_singleton, hgg0, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          mul_one] at h1
        exact h1
      · intro j hj; rw [Finset.mem_singleton.mp hj]; simp [lam₀]
      · intro j hj; simp [J₀] at hj; simp [lam₀, hj]
      · intro k; simp only [J₀, Finset.sum_singleton, hgf, hgg0, lam₀, ↓reduceIte, one_mul]
  have hslack : betaSlack gP12 z₀ = ((ε ^ 3 : ℝ) : EReal) := by
    unfold betaSlack
    refine sInf_ereal_eq_coe ⟨i2, ne_of_gt (by linarith), by rw [he2]⟩ ?_
    rintro r ⟨i, hi_ne, rfl⟩
    rw [EReal.coe_le_coe_iff]
    fin_cases i
    · exact absurd he0 hi_ne
    · rw [he1]; linarith
    · rw [he2]
    · rw [he3]; linarith
  have hLICQ_ge : ((ε ^ 3 : ℝ) : EReal) ≤ betaLICQ gP12 z₀ J₀ := by
    unfold betaLICQ
    refine le_sInf ?_
    rintro r ⟨u, hu1, rfl⟩
    rw [EReal.coe_le_coe_iff]
    simp only [J₀, Finset.sum_singleton] at hu1
    have hnorm : (norm2Sq fun k => ∑ j ∈ J₀, u j * grad2 (gP12.get j) z₀ k) = 1 + 9 * ε ^ 4 := by
      simp only [norm2Sq, J₀, Finset.sum_singleton, hgg0, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]
      linear_combination (1 + 9 * ε ^ 4) * hu1
    rw [hnorm]
    have h1le : (1 : ℝ) ≤ Real.sqrt (1 + 9 * ε ^ 4) :=
      Real.le_sqrt_of_sq_le (by linarith [pow_nonneg (le_of_lt hε0) 4])
    linarith
  have hL1 : polyL1Norm (fP12 ε) = 1 + 3 * ε ^ 2 + 2 * ε ^ 3 := p12_polyL1Norm hε0
  have hL1_pos : 0 < polyL1Norm (fP12 ε) := by rw [hL1]; positivity
  have hL1_le2 : polyL1Norm (fP12 ε) ≤ 2 := by rw [hL1]; nlinarith
  have hSC_ge : ((ε ^ 3 : ℝ) : EReal) ≤ betaSC (fP12 ε) gP12 J₀ lam₀ := by
    unfold betaSC
    refine le_sInf ?_
    rintro r ⟨j, hj, rfl⟩
    rw [Finset.mem_singleton.mp hj, EReal.coe_le_coe_iff]
    simp only [lam₀, ↓reduceIte]
    rw [le_div_iff₀ hL1_pos]; nlinarith
  have hSOSC_ge : ((ε ^ 3 : ℝ) : EReal) ≤ betaSOSC (fP12 ε) gP12 z₀ J₀ lam₀ := by
    unfold betaSOSC
    refine le_sInf ?_
    rintro r ⟨w, hw1, horth, rfl⟩
    rw [EReal.coe_le_coe_iff]
    have hlag : lagrangian (fP12 ε) gP12 J₀ lam₀ = fP12 ε - MvPolynomial.C 1 * gP12.get i0 := by
      simp [lagrangian, J₀, lam₀]
    rw [hlag, hhess w]
    have hw_orth := horth i0 (Finset.mem_singleton_self i0)
    simp only [dot2, hgg0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_mul] at hw_orth
    have hw1_eq : w 1 = 3 * ε ^ 2 * w 0 := by linarith
    have hw0_sq : (1 + 9 * ε ^ 4) * w 0 ^ 2 = 1 := by
      unfold norm2Sq at hw1; rw [hw1_eq] at hw1; linarith
    rw [le_div_iff₀ hL1_pos]
    have hprod : ε ^ 3 * polyL1Norm (fP12 ε) * (1 + 9 * ε ^ 4) ≤ 6 * ε := by
      have he2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
      have he4 : ε ^ 4 ≤ 1 / 16 := by nlinarith [show ε ^ 4 = (ε ^ 2) ^ 2 by ring]
      have h1 : polyL1Norm (fP12 ε) * (1 + 9 * ε ^ 4) ≤ 25 / 8 := by nlinarith
      nlinarith [show ε ^ 3 = ε * ε ^ 2 by ring]
    have h19 : 0 < 1 + 9 * ε ^ 4 := by positivity
    nlinarith
  have hbetaPair : betaPair (fP12 ε) gP12 z₀ J₀ lam₀ = ((ε ^ 3 : ℝ) : EReal) := by
    unfold betaPair
    rw [hslack, min_eq_right hSOSC_ge, min_eq_right hSC_ge, min_eq_right hLICQ_ge]
  have hpoint : bhcPointMargin (fP12 ε) gP12 z₀ = ((ε ^ 3 : ℝ) : EReal) := by
    unfold bhcPointMargin
    have hex : ∃ J lam, IsAdmissibleWith (fP12 ε) gP12 z₀ J lam :=
      ⟨J₀, lam₀, (hadm_iff J₀ lam₀).mpr ⟨rfl, rfl⟩⟩
    simp only [hex, ↓reduceIte]
    have hset : { r : EReal | ∃ J lam, IsAdmissibleWith (fP12 ε) gP12 z₀ J lam ∧
        r = betaPair (fP12 ε) gP12 z₀ J lam } = {((ε ^ 3 : ℝ) : EReal)} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨J, lam, hadm, rfl⟩
        rcases (hadm_iff J lam).mp hadm with ⟨rfl, rfl⟩; exact hbetaPair
      · rintro rfl; exact ⟨J₀, lam₀, (hadm_iff J₀ lam₀).mpr ⟨rfl, rfl⟩, hbetaPair.symm⟩
    rw [hset, csSup_singleton]
  have hmarginER : bhcMarginEReal (fP12 ε) gP12 = ((ε ^ 3 : ℝ) : EReal) := by
    unfold bhcMarginEReal
    have hpoint' : bhcPointMargin (fP12 ε) gP12 ![ε, ε ^ 3] = ((ε ^ 3 : ℝ) : EReal) := hpoint
    have hset : { r : EReal | ∃ z ∈ zeroSet (fP12 ε) gP12, r = bhcPointMargin (fP12 ε) gP12 z } =
        {((ε ^ 3 : ℝ) : EReal)} := by
      rw [p12_zeroSet_eq_singleton hε0 hε1]; ext r; simp [hpoint']
    rw [hset, csInf_singleton]
    exact min_eq_right (EReal.coe_le_coe_iff.mpr (by linarith))
  have hmargin : bhcMargin (fP12 ε) gP12 = ε ^ 3 := by
    unfold bhcMargin; rw [hmarginER, EReal.toReal_coe]
  exact ⟨hmargin, by unfold bhcCond; rw [hmargin]⟩

/-- Part 4A bundled for Problem 12 (`MainTheorem4Spec`, first two conjuncts). -/
theorem mainTheorem4A_proved :
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      bhcMargin (fP12 ε) gP12 = ε ^ 3 ∧ bhcCond (fP12 ε) gP12 = (ε ^ 3)⁻¹) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 6 → ∀ d : ℕ, InTruncQM d gP12 (fP12 ε) →
      1 / (2 * Real.sqrt 2 * Real.sqrt ε) + 3 ≤ (d : ℝ) ∧
      bhcCond (fP12 ε) gP12 ≤ 512 * ((d : ℝ) - 3) ^ 6) := by
  refine ⟨fun ε h0 h1 => p12_bhc_exact h0 h1, fun ε h0 h1 d hd => ?_⟩
  have hlb := p12_lower_bound h0 h1 hd
  have hcond := (p12_bhc_exact h0 (by linarith)).2
  refine ⟨hlb, ?_⟩
  rw [hcond]
  have hpos : 0 < 2 * Real.sqrt 2 * Real.sqrt ε := by positivity
  have h1d : 1 / (2 * Real.sqrt 2 * Real.sqrt ε) ≤ (d : ℝ) - 3 := by linarith
  have hpow : (1 / (2 * Real.sqrt 2 * Real.sqrt ε)) ^ 6 ≤ ((d : ℝ) - 3) ^ 6 :=
    pow_le_pow_left₀ (by positivity) h1d 6
  have h6 : (2 * Real.sqrt 2 * Real.sqrt ε) ^ 6 = 512 * ε ^ 3 := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hse : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt (le_of_lt h0)
    calc (2 * Real.sqrt 2 * Real.sqrt ε) ^ 6
        = 64 * (Real.sqrt 2 ^ 2) ^ 3 * (Real.sqrt ε ^ 2) ^ 3 := by ring
      _ = 64 * 2 ^ 3 * ε ^ 3 := by rw [hs2, hse]
      _ = 512 * ε ^ 3 := by ring
  rw [one_div_pow, h6, one_div] at hpow
  have hmul : 512 * (512 * ε ^ 3)⁻¹ = (ε ^ 3)⁻¹ := by
    field_simp [ne_of_gt (pow_pos h0 3)]
  linarith [mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 512)]

end P12LowerAndBHC

/-! ### Section 2: All-`k` `P5 → P6` Structural Lift, Sylvester PSD & Moment Functionals -/

section TransverseLiftAndHelpers

/-- Part 4B(i): Exact all-`k ≥ 2` `σ₀ = 0` structural lift `(P5, k) → (P6, 2k - 1)` via
    the quadratic substitution `(x', y') = (2 x² - 1, 2 y² - 1)`. -/
theorem p5_to_p6_lift {k : ℕ} (hk : 2 ≤ k) {ϑ : ℝ}
    (h5 : InTruncQMNoSig0 (2 * k) gP5 (fP5 - MvPolynomial.C ϑ)) :
    InTruncQM (2 * (2 * k - 1)) gP6 (fP6 - MvPolynomial.C (ϑ / 4)) := by
  rcases h5 with ⟨σs, hσs, hfeq⟩
  set φ : Fin 2 → Poly2 := ![2 * X₀ ^ 2 - 1, 2 * X₁ ^ 2 - 1]
  have h2deg : (2 : Poly2).totalDegree = 0 := by
    rw [show (2 : Poly2) = MvPolynomial.C 2 by rw [map_ofNat], MvPolynomial.totalDegree_C]
  have hφ_deg : ∀ j : Fin 2, (φ j).totalDegree ≤ 2 := fun j => by
    fin_cases j
    · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ (by simp))
      have h1 := MvPolynomial.totalDegree_mul (2 : Poly2) (X₀ ^ 2)
      have hx : (X₀ ^ 2 : Poly2).totalDegree ≤ 2 :=
        le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₀])
      omega
    · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ (by simp))
      have h1 := MvPolynomial.totalDegree_mul (2 : Poly2) (X₁ ^ 2)
      have hy : (X₁ ^ 2 : Poly2).totalDegree ≤ 2 :=
        le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₁])
      omega
  set i0 : Fin gP5.length := ⟨0, by simp [gP5]⟩
  set i1 : Fin gP5.length := ⟨1, by simp [gP5]⟩
  set i2 : Fin gP5.length := ⟨2, by simp [gP5]⟩
  set i3 : Fin gP5.length := ⟨3, by simp [gP5]⟩
  have hlin_deg : ∀ (s : ℝ) (j : Fin 2), s ≠ 0 →
      (1 + MvPolynomial.C s * MvPolynomial.X j : Poly2).totalDegree = 1 ∧
      (1 + MvPolynomial.C s * MvPolynomial.X j : Poly2) ≠ 0 := by
    intro s j hs0
    have hdeg1 : (1 + MvPolynomial.C s * MvPolynomial.X j : Poly2).totalDegree = 1 := by
      apply le_antisymm
      · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
        exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
      · have hray : (rayPoly (fun m => if m = j then 1 else 0)
            (1 + MvPolynomial.C s * MvPolynomial.X j)).coeff 1 = s := by
          simp [rayPoly, Polynomial.algebraMap_eq, Polynomial.coeff_one]
        have hc : (rayPoly (fun m => if m = j then 1 else 0)
            (1 + MvPolynomial.C s * MvPolynomial.X j)).coeff 1 ≠ 0 := by rwa [hray]
        exact le_trans (Polynomial.le_natDegree_of_ne_zero hc) (rayPoly_natDegree_le _ _)
    refine ⟨hdeg1, fun h0 => by rw [h0, MvPolynomial.totalDegree_zero] at hdeg1; omega⟩
  have hg_deg1 : ∀ i : Fin gP5.length, (gP5.get i).totalDegree = 1 ∧ gP5.get i ≠ 0 := by
    intro i; fin_cases i
    · have heq : gP5.get ⟨0, by simp [gP5]⟩ = 1 + MvPolynomial.C (-1) * MvPolynomial.X 0 := by
        simp [gP5, X₀]; ring
      rw [heq]; exact hlin_deg (-1) 0 (by norm_num)
    · have heq : gP5.get ⟨1, by simp [gP5]⟩ = 1 + MvPolynomial.C 1 * MvPolynomial.X 0 := by
        simp [gP5, X₀]
      rw [heq]; exact hlin_deg 1 0 (by norm_num)
    · have heq : gP5.get ⟨2, by simp [gP5]⟩ = 1 + MvPolynomial.C (-1) * MvPolynomial.X 1 := by
        simp [gP5, X₁]; ring
      rw [heq]; exact hlin_deg (-1) 1 (by norm_num)
    · have heq : gP5.get ⟨3, by simp [gP5]⟩ = 1 + MvPolynomial.C 1 * MvPolynomial.X 1 := by
        simp [gP5, X₁]
      rw [heq]; exact hlin_deg 1 1 (by norm_num)
  have hσ_deg : ∀ i : Fin gP5.length, (MvPolynomial.aeval φ (σs i)).totalDegree ≤ 4 * k - 4 := by
    intro i
    have hsi_le : (σs i).totalDegree ≤ 2 * k - 2 := by
      by_cases h0 : σs i = 0
      · simp [h0]
      · have hd := (hσs i).2
        rw [totalDegree_mul_eq h0 (hg_deg1 i).2, (hg_deg1 i).1] at hd
        rcases isSOS_even_totalDegree (hσs i).1 with ⟨m, hm⟩
        omega
    have hae := totalDegree_aeval_le hφ_deg (σs i)
    omega
  have hsum_eq : (∑ i : Fin gP5.length, σs i * gP5.get i) =
      σs i0 * (1 - X₀) + σs i1 * (1 + X₀) + σs i2 * (1 - X₁) + σs i3 * (1 + X₁) := by
    have hlen : gP5.length = 4 := rfl
    have hcast : (∑ i : Fin gP5.length, σs i * gP5.get i) =
        ∑ i : Fin 4, σs (Fin.cast hlen.symm i) * gP5.get (Fin.cast hlen.symm i) :=
      (Fintype.sum_equiv (finCongr hlen) _ _ fun _ => rfl)
    rw [hcast, Fin.sum_univ_four]
    rfl
  have hlift_id : MvPolynomial.C (4 : ℝ) * (fP6 - MvPolynomial.C (ϑ / 4)) =
      (MvPolynomial.C (2 : ℝ) * MvPolynomial.aeval φ (σs i0)) * (1 - X₀ ^ 2) +
      (MvPolynomial.C (2 : ℝ) * X₀ ^ 2 * MvPolynomial.aeval φ (σs i1)) +
      (MvPolynomial.C (2 : ℝ) * MvPolynomial.aeval φ (σs i2)) * (1 - X₁ ^ 2) +
      (MvPolynomial.C (2 : ℝ) * X₁ ^ 2 * MvPolynomial.aeval φ (σs i3)) := by
    have h := congr_arg (MvPolynomial.aeval φ) hfeq
    rw [hsum_eq] at h
    have hlhs : MvPolynomial.aeval φ (fP5 - MvPolynomial.C ϑ) =
        MvPolynomial.C (4 : ℝ) * (fP6 - MvPolynomial.C (ϑ / 4)) := by
      apply MvPolynomial.funext; intro z
      simp only [fP5, fP6, map_sub, map_mul, map_one, map_pow, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, MvPolynomial.eval_C,
        MvPolynomial.eval_X, X₀, X₁, φ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_ofNat]
      ring
    rw [hlhs] at h
    have h0 : MvPolynomial.aeval φ (1 - X₀) = MvPolynomial.C (2 : ℝ) * (1 - X₀ ^ 2) := by
      simp [φ, X₀, map_ofNat]; ring
    have h1 : MvPolynomial.aeval φ (1 + X₀) = MvPolynomial.C (2 : ℝ) * X₀ ^ 2 := by
      simp [φ, X₀, map_ofNat]
    have h2 : MvPolynomial.aeval φ (1 - X₁) = MvPolynomial.C (2 : ℝ) * (1 - X₁ ^ 2) := by
      simp [φ, X₁, map_ofNat]; ring
    have h3 : MvPolynomial.aeval φ (1 + X₁) = MvPolynomial.C (2 : ℝ) * X₁ ^ 2 := by
      simp [φ, X₁, map_ofNat]
    simp only [map_add, map_mul, h0, h1, h2, h3] at h
    rw [h]; ring
  have h1mx_deg : (1 - X₀ ^ 2 : Poly2).totalDegree ≤ 2 :=
    le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp)
      (le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₀])))
  have h1my_deg : (1 - X₁ ^ 2 : Poly2).totalDegree ≤ 2 :=
    le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp)
      (le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₁])))
  have hx2_deg : (X₀ ^ 2 : Poly2).totalDegree ≤ 2 :=
    le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₀])
  have hy2_deg : (X₁ ^ 2 : Poly2).totalDegree ≤ 2 :=
    le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₁])
  have hT0 : InTruncQM (2 * (2 * k - 1)) gP6
      ((MvPolynomial.C (2 : ℝ) * MvPolynomial.aeval φ (σs i0)) * (1 - X₀ ^ 2)) :=
    inTruncQM_gen_mul (gs := gP6) ⟨0, by simp [gP6]⟩
      (isSOS_smul_nonneg (by norm_num) (isSOS_aeval φ (hσs i0).1)) (by
        simp only [gP6, List.get_eq_getElem, List.getElem_cons_zero]
        have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (2 : ℝ) * MvPolynomial.aeval φ (σs i0)) (1 - X₀ ^ 2)
        have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.C (2 : ℝ)) (MvPolynomial.aeval φ (σs i0))
        have h3 : (MvPolynomial.C (2 : ℝ) : Poly2).totalDegree = 0 := MvPolynomial.totalDegree_C _
        have h4 := hσ_deg i0
        omega)
  have hT1 : InTruncQM (2 * (2 * k - 1)) gP6
      (MvPolynomial.C (2 : ℝ) * X₀ ^ 2 * MvPolynomial.aeval φ (σs i1)) :=
    inTruncQM_of_isSOS
      (isSOS_mul (isSOS_smul_nonneg (by norm_num) (isSOS_sq X₀)) (isSOS_aeval φ (hσs i1).1)) (by
        have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (2 : ℝ) * X₀ ^ 2) (MvPolynomial.aeval φ (σs i1))
        have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.C (2 : ℝ)) (X₀ ^ 2)
        have h3 : (MvPolynomial.C (2 : ℝ) : Poly2).totalDegree = 0 := MvPolynomial.totalDegree_C _
        have h4 := hσ_deg i1
        omega)
  have hT2 : InTruncQM (2 * (2 * k - 1)) gP6
      ((MvPolynomial.C (2 : ℝ) * MvPolynomial.aeval φ (σs i2)) * (1 - X₁ ^ 2)) :=
    inTruncQM_gen_mul (gs := gP6) ⟨1, by simp [gP6]⟩
      (isSOS_smul_nonneg (by norm_num) (isSOS_aeval φ (hσs i2).1)) (by
        simp only [gP6, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero]
        have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (2 : ℝ) * MvPolynomial.aeval φ (σs i2)) (1 - X₁ ^ 2)
        have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.C (2 : ℝ)) (MvPolynomial.aeval φ (σs i2))
        have h3 : (MvPolynomial.C (2 : ℝ) : Poly2).totalDegree = 0 := MvPolynomial.totalDegree_C _
        have h4 := hσ_deg i2
        omega)
  have hT3 : InTruncQM (2 * (2 * k - 1)) gP6
      (MvPolynomial.C (2 : ℝ) * X₁ ^ 2 * MvPolynomial.aeval φ (σs i3)) :=
    inTruncQM_of_isSOS
      (isSOS_mul (isSOS_smul_nonneg (by norm_num) (isSOS_sq X₁)) (isSOS_aeval φ (hσs i3).1)) (by
        have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (2 : ℝ) * X₁ ^ 2) (MvPolynomial.aeval φ (σs i3))
        have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.C (2 : ℝ)) (X₁ ^ 2)
        have h3 : (MvPolynomial.C (2 : ℝ) : Poly2).totalDegree = 0 := MvPolynomial.totalDegree_C _
        have h4 := hσ_deg i3
        omega)
  have h4mem : InTruncQM (2 * (2 * k - 1)) gP6 (MvPolynomial.C (4 : ℝ) * (fP6 - MvPolynomial.C (ϑ / 4))) := by
    rw [hlift_id]
    exact inTruncQM_add (inTruncQM_add (inTruncQM_add hT0 hT1) hT2) hT3
  have hfinal := inTruncQM_smul_nonneg (c := (1 / 4 : ℝ)) (by norm_num) h4mem
  have hcancel : MvPolynomial.C (1 / 4 : ℝ) * (MvPolynomial.C (4 : ℝ) * (fP6 - MvPolynomial.C (ϑ / 4))) =
      fP6 - MvPolynomial.C (ϑ / 4) := by
    rw [← mul_assoc, ← map_mul]; norm_num
  rwa [hcancel] at hfinal

/-- Exact division-free 2×2 Sylvester PSD lemma over `ℝ`. -/
theorem psd_quad2 {a b c : ℝ} (ha : 0 < a) (hd : 0 ≤ a * c - b ^ 2) (x y : ℝ) :
    0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  have hid : a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) =
      (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by ring
  nlinarith [sq_nonneg (a * x + b * y), sq_nonneg y]

/-- Exact division-free 3×3 Sylvester PSD lemma over `ℝ` (handles both PD and rank-2 PSD). -/
theorem psd_quad3 {a b e c f g : ℝ} (ha : 0 < a) (hd1 : 0 < a * c - b ^ 2)
    (hd2 : 0 ≤ a * (c * g - f ^ 2) - b * (b * g - e * f) + e * (b * f - c * e))
    (x y z : ℝ) :
    0 ≤ a * x ^ 2 + c * y ^ 2 + g * z ^ 2 + 2 * b * x * y + 2 * e * x * z + 2 * f * y * z := by
  set d1 : ℝ := a * c - b ^ 2
  set d2 : ℝ := a * (c * g - f ^ 2) - b * (b * g - e * f) + e * (b * f - c * e)
  have hid : a * d1 *
      (a * x ^ 2 + c * y ^ 2 + g * z ^ 2 + 2 * b * x * y + 2 * e * x * z + 2 * f * y * z) =
      d1 * (a * x + b * y + e * z) ^ 2 + (d1 * y + (a * f - b * e) * z) ^ 2 + a * d2 * z ^ 2 := by
    dsimp [d1, d2]; ring
  have hpos : 0 < a * d1 := mul_pos ha hd1
  have hrhs : 0 ≤ d1 * (a * x + b * y + e * z) ^ 2 +
      (d1 * y + (a * f - b * e) * z) ^ 2 + a * d2 * z ^ 2 := by
    positivity
  nlinarith

/-- Exact division-free 4×4 Schur-Sylvester PSD lemma over `ℝ`. -/
theorem psd_quad4 {m00 m01 m02 m03 m11 m12 m13 m22 m23 m33 : ℝ}
    (hm00 : 0 < m00)
    (h1 : 0 < m00 * m11 - m01 ^ 2)
    (h2 : 0 < (m00 * m11 - m01 ^ 2) * (m00 * m22 - m02 ^ 2) - (m00 * m12 - m01 * m02) ^ 2)
    (h3 : 0 ≤ (m00 * m11 - m01 ^ 2) * ((m00 * m22 - m02 ^ 2) * (m00 * m33 - m03 ^ 2) -
        (m00 * m23 - m02 * m03) ^ 2) -
      (m00 * m12 - m01 * m02) * ((m00 * m12 - m01 * m02) * (m00 * m33 - m03 ^ 2) -
        (m00 * m13 - m01 * m03) * (m00 * m23 - m02 * m03)) +
      (m00 * m13 - m01 * m03) * ((m00 * m12 - m01 * m02) * (m00 * m23 - m02 * m03) -
        (m00 * m22 - m02 ^ 2) * (m00 * m13 - m01 * m03)))
    (x0 x1 x2 x3 : ℝ) :
    0 ≤ m00 * x0 ^ 2 + m11 * x1 ^ 2 + m22 * x2 ^ 2 + m33 * x3 ^ 2 +
      2 * m01 * x0 * x1 + 2 * m02 * x0 * x2 + 2 * m03 * x0 * x3 +
      2 * m12 * x1 * x2 + 2 * m13 * x1 * x3 + 2 * m23 * x2 * x3 := by
  have hq3 := psd_quad3 h1 h2 h3 x1 x2 x3
  have hid : m00 * (m00 * x0 ^ 2 + m11 * x1 ^ 2 + m22 * x2 ^ 2 + m33 * x3 ^ 2 +
      2 * m01 * x0 * x1 + 2 * m02 * x0 * x2 + 2 * m03 * x0 * x3 +
      2 * m12 * x1 * x2 + 2 * m13 * x1 * x3 + 2 * m23 * x2 * x3) =
      (m00 * x0 + m01 * x1 + m02 * x2 + m03 * x3) ^ 2 +
      ((m00 * m11 - m01 ^ 2) * x1 ^ 2 + (m00 * m22 - m02 ^ 2) * x2 ^ 2 +
       (m00 * m33 - m03 ^ 2) * x3 ^ 2 + 2 * (m00 * m12 - m01 * m02) * x1 * x2 +
       2 * (m00 * m13 - m01 * m03) * x1 * x3 + 2 * (m00 * m23 - m02 * m03) * x2 * x3) := by
    ring
  nlinarith [sq_nonneg (m00 * x0 + m01 * x1 + m02 * x2 + m03 * x3)]

/-- Bivariate exponent vector `(a, b) : Fin 2 →₀ ℕ`. -/
noncomputable def mon2 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

theorem mon2_eq_iff {a b c d : ℕ} : mon2 a b = mon2 c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h
    have h1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) h
    simp [mon2] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem monomial_mon2_eq (a b : ℕ) :
    (MvPolynomial.monomial (mon2 a b) (1 : ℝ) : Poly2) = X₀ ^ a * X₁ ^ b := by
  apply MvPolynomial.funext; intro z
  simp only [MvPolynomial.eval_monomial, map_mul, map_pow, MvPolynomial.eval_X, X₀, X₁]
  rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
  simp [mon2]

/-- Truncated moment linear functional on `Poly2` of order `D` defined by moment table `m a b`. -/
noncomputable def momentFunctional (D : ℕ) (m : ℕ → ℕ → ℝ) : Poly2 →ₗ[ℝ] ℝ :=
  ∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1 - a),
    m a b • MvPolynomial.lcoeff ℝ (mon2 a b)

theorem momentFunctional_apply (D : ℕ) (m : ℕ → ℕ → ℝ) (p : Poly2) :
    momentFunctional D m p =
      ∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1 - a), m a b * p.coeff (mon2 a b) := by
  simp [momentFunctional, LinearMap.sum_apply, MvPolynomial.lcoeff_apply]

theorem momentFunctional_monomial (D : ℕ) (m : ℕ → ℕ → ℝ) {a b : ℕ} (hab : a + b ≤ D) :
    momentFunctional D m (X₀ ^ a * X₁ ^ b) = m a b := by
  rw [momentFunctional_apply, ← monomial_mon2_eq]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [MvPolynomial.coeff_monomial]
    · intro b' _ hb'
      have hne : mon2 a b ≠ mon2 a b' := fun h => hb' (mon2_eq_iff.mp h).2.symm
      simp [MvPolynomial.coeff_monomial, hne]
    · intro hb; exfalso; apply hb; rw [Finset.mem_range]; omega
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b' _ => ?_
    have hne : mon2 a b ≠ mon2 a' b' := fun h => ha' (mon2_eq_iff.mp h).1.symm
    simp [MvPolynomial.coeff_monomial, hne]
  · intro ha; exfalso; apply ha; rw [Finset.mem_range]; omega

theorem poly2_eq_sum_deg_le {D : ℕ} {p : Poly2} (hp : p.totalDegree ≤ D) :
    p = ∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1 - a),
      MvPolynomial.C (p.coeff (mon2 a b)) * (X₀ ^ a * X₁ ^ b) := by
  ext s
  have hs_eq : s = mon2 (s 0) (s 1) := by
    ext k; fin_cases k <;> simp [mon2]
  have hcoeff_sum : ∀ (S : Finset ℕ) (f : ℕ → Poly2),
      (∑ i ∈ S, f i).coeff s = ∑ i ∈ S, (f i).coeff s := fun S f =>
    map_sum (MvPolynomial.lcoeff ℝ s) f S
  rw [hcoeff_sum]
  by_cases hsD : s 0 + s 1 ≤ D
  · rw [Finset.sum_eq_single (s 0)]
    · rw [hcoeff_sum, Finset.sum_eq_single (s 1)]
      · rw [← monomial_mon2_eq, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
        simp [← hs_eq]
      · intro b' _ hb'
        rw [← monomial_mon2_eq, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
        have hne : mon2 (s 0) b' ≠ s := by rw [hs_eq]; intro h; exact hb' (mon2_eq_iff.mp h).2
        simp [hne]
      · intro hb; exfalso; apply hb; rw [Finset.mem_range]; omega
    · intro a' _ ha'
      rw [hcoeff_sum]
      refine Finset.sum_eq_zero fun b' _ => ?_
      rw [← monomial_mon2_eq, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      have hne : mon2 a' b' ≠ s := by rw [hs_eq]; intro h; exact ha' (mon2_eq_iff.mp h).1
      simp [hne]
    · intro ha; exfalso; apply ha; rw [Finset.mem_range]; omega
  · have hp0 : p.coeff s = 0 := by
      by_contra hne
      have hmem : s ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
      have hle : s.sum (fun _ e => e) ≤ p.totalDegree :=
        Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m.sum fun _ e => e) hmem
      have hsum : s.sum (fun _ e => e) = s 0 + s 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    rw [hp0]
    symm
    refine Finset.sum_eq_zero fun a' ha' => ?_
    rw [hcoeff_sum]
    refine Finset.sum_eq_zero fun b' hb' => ?_
    rw [← monomial_mon2_eq, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
    have ha1 := Finset.mem_range.mp ha'
    have hb1 := Finset.mem_range.mp hb'
    have hne : mon2 a' b' ≠ s := by
      rw [hs_eq]; intro h; obtain ⟨rfl, rfl⟩ := mon2_eq_iff.mp h; omega
    simp [hne]

/-- Variable-swap automorphism `(x, y) ↦ (y, x)` on `Poly2`. -/
noncomputable def swapPoly : Poly2 →ₐ[ℝ] Poly2 :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)

theorem swapPoly_totalDegree_le (p : Poly2) : (swapPoly p).totalDegree ≤ p.totalDegree :=
  MvPolynomial.totalDegree_rename_le _ p

theorem swapPoly_X₀ : swapPoly X₀ = X₁ := by simp [swapPoly, X₀, X₁]

theorem swapPoly_X₁ : swapPoly X₁ = X₀ := by simp [swapPoly, X₀, X₁]

theorem momentFunctional_swapPoly {D : ℕ} {m : ℕ → ℕ → ℝ}
    (hsym : ∀ a b, m a b = m b a) (p : Poly2) :
    momentFunctional D m (swapPoly p) = momentFunctional D m p := by
  have hcoeff : ∀ a b : ℕ, (swapPoly p).coeff (mon2 a b) = p.coeff (mon2 b a) := fun a b => by
    have hinv : (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1)) (mon2 b a) = mon2 a b := by
      ext k; fin_cases k <;> simp [mon2, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    rw [← hinv, swapPoly]
    exact MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective p (mon2 b a)
  rw [momentFunctional_apply, momentFunctional_apply]
  have h1 : ∀ f : ℕ → ℕ → ℝ,
      (∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1 - a), f a b) =
      ∑ ab ∈ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter (fun ab => ab.1 + ab.2 ≤ D),
        f ab.1 ab.2 := fun f => by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.mp ha
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext b; simp only [Finset.mem_range, Finset.mem_filter]; omega
  rw [h1, h1]
  refine Finset.sum_bij (fun ab _ => (ab.2, ab.1)) ?_ ?_ ?_ ?_
  · intro ab hab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
    omega
  · intro ab₁ _ ab₂ _ heq; ext <;> [exact congr_arg Prod.snd heq; exact congr_arg Prod.fst heq]
  · intro ab hab
    refine ⟨(ab.2, ab.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
    omega
  · intro ab _
    dsimp only
    rw [hcoeff, hsym]

end TransverseLiftAndHelpers

/-! ### Section 3: Exact `Q(√2)` Certifications for `P5` (`ω = 2`) & `P6` (`ω = 3`) -/

section BaseOrderQSqrt2

/-- Exact `InTruncQMNoSig0 4` primal SOS certificate for Problem 5 at `ω = 2`. -/
theorem p5_omega2_primal :
    InTruncQMNoSig0 4 gP5 (fP5 - MvPolynomial.C (-(5 * Real.sqrt 2 - 7) / 2)) := by
  set s2 : ℝ := Real.sqrt 2
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : 1 < s2 := by rw [show s2 = Real.sqrt 2 from rfl, Real.lt_sqrt (by norm_num)]; norm_num
  set c : ℝ := (s2 - 1) / 8
  have hc_nn : 0 ≤ c := by dsimp [c]; linarith
  set p1 : Poly2 := MvPolynomial.C 3 + X₀ - MvPolynomial.C (1 + s2) * X₁
  set p2 : Poly2 := 1 - X₀ - MvPolynomial.C (s2 - 1) * X₁
  set p1s : Poly2 := MvPolynomial.C 3 + X₁ - MvPolynomial.C (1 + s2) * X₀
  set p2s : Poly2 := 1 - X₁ - MvPolynomial.C (s2 - 1) * X₀
  have hlin_deg : ∀ (a b d : ℝ), (MvPolynomial.C a + MvPolynomial.C b * X₀ + MvPolynomial.C d * X₁ : Poly2).totalDegree ≤ 1 := by
    intro a b d
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by rw [MvPolynomial.totalDegree_C]; omega) ?_)
      exact le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C]; simp [X₀])
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C]; simp [X₁])
  have hp1_d : p1.totalDegree ≤ 1 := by
    have : p1 = MvPolynomial.C 3 + MvPolynomial.C 1 * X₀ + MvPolynomial.C (-(1 + s2)) * X₁ := by
      simp [p1]; ring
    rw [this]; exact hlin_deg _ _ _
  have hp2_d : p2.totalDegree ≤ 1 := by
    have : p2 = MvPolynomial.C 1 + MvPolynomial.C (-1) * X₀ + MvPolynomial.C (-(s2 - 1)) * X₁ := by
      simp [p2]; ring
    rw [this]; exact hlin_deg _ _ _
  have hp1s_d : p1s.totalDegree ≤ 1 := by
    have : p1s = MvPolynomial.C 3 + MvPolynomial.C (-(1 + s2)) * X₀ + MvPolynomial.C 1 * X₁ := by
      simp [p1s]; ring
    rw [this]; exact hlin_deg _ _ _
  have hp2s_d : p2s.totalDegree ≤ 1 := by
    have : p2s = MvPolynomial.C 1 + MvPolynomial.C (-(s2 - 1)) * X₀ + MvPolynomial.C (-1) * X₁ := by
      simp [p2s]; ring
    rw [this]; exact hlin_deg _ _ _
  have hterm_deg : ∀ (p g : Poly2), p.totalDegree ≤ 1 → g.totalDegree ≤ 1 →
      (MvPolynomial.C c * p ^ 2 * g).totalDegree ≤ 4 := fun p g hp hg => by
    have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C c * p ^ 2) g
    have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.C c) (p ^ 2)
    have h3 : (MvPolynomial.C c : Poly2).totalDegree = 0 := MvPolynomial.totalDegree_C _
    have h4 : (p ^ 2).totalDegree ≤ 2 := le_trans (MvPolynomial.totalDegree_pow _ _) (by omega)
    omega
  let σs : Fin gP5.length → Poly2 := fun i =>
    match i.1 with
    | 0 => MvPolynomial.C c * p1 ^ 2
    | 1 => MvPolynomial.C c * p2 ^ 2
    | 2 => MvPolynomial.C c * p1s ^ 2
    | _ => MvPolynomial.C c * p2s ^ 2
  refine ⟨σs, ?_, ?_⟩
  · intro i; fin_cases i
    · exact ⟨isSOS_smul_nonneg hc_nn (isSOS_sq _), hterm_deg p1 _ hp1_d
        (le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) (by simp [X₀])))⟩
    · exact ⟨isSOS_smul_nonneg hc_nn (isSOS_sq _), hterm_deg p2 _ hp2_d
        (le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) (by simp [X₀])))⟩
    · exact ⟨isSOS_smul_nonneg hc_nn (isSOS_sq _), hterm_deg p1s _ hp1s_d
        (le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) (by simp [X₁])))⟩
    · exact ⟨isSOS_smul_nonneg hc_nn (isSOS_sq _), hterm_deg p2s _ hp2s_d
        (le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) (by simp [X₁])))⟩
  · have hlen : gP5.length = 4 := rfl
    have hcast : (∑ i : Fin gP5.length, σs i * gP5.get i) =
        ∑ i : Fin 4, σs (Fin.cast hlen.symm i) * gP5.get (Fin.cast hlen.symm i) :=
      Fintype.sum_equiv (finCongr hlen) _ _ fun _ => rfl
    rw [hcast, Fin.sum_univ_four]
    change fP5 - MvPolynomial.C (-(5 * s2 - 7) / 2) =
      MvPolynomial.C c * p1 ^ 2 * (1 - X₀) + MvPolynomial.C c * p2 ^ 2 * (1 + X₀) +
      MvPolynomial.C c * p1s ^ 2 * (1 - X₁) + MvPolynomial.C c * p2s ^ 2 * (1 + X₁)
    apply MvPolynomial.funext; intro z
    simp only [fP5, p1, p2, p1s, p2s, c, map_add, map_sub, map_mul, map_pow,
      map_one, MvPolynomial.eval_C, MvPolynomial.eval_X, X₀, X₁]
    have hs3 : s2 ^ 3 = 2 * s2 := by rw [pow_succ, hs2_sq]
    ring_nf; rw [hs3, hs2_sq]; ring

theorem p5Eq9Val_two : -(5 * Real.sqrt 2 - 7) / 2 = p5Eq9Val 2 := by
  unfold p5Eq9Val
  set s2 : ℝ := Real.sqrt 2
  have hs2 : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : s2 ^ 3 = 2 * s2 := by rw [pow_succ, hs2]
  have hs4 : s2 ^ 4 = 4 := by nlinarith [hs2]
  have hs2_gt1 : 1 < s2 := by rw [show s2 = Real.sqrt 2 from rfl, Real.lt_sqrt (by norm_num)]; norm_num
  have hden_eq : ((2 : ℝ) - 1) ^ 2 * (((2 : ℝ) - 1) ^ 2 - (s2 - 1) ^ 2) = 2 * s2 - 2 := by
    linear_combination -hs2
  have hden : 2 * s2 - 2 ≠ 0 := by linarith
  dsimp only
  rw [Nat.cast_ofNat, hden_eq]
  field_simp [hden]
  ring_nf; rw [hs3, hs2]; ring

theorem p6Eq10OddVal_three : -(5 * Real.sqrt 2 - 7) / 8 = p6Eq10OddVal 3 := by
  unfold p6Eq10OddVal
  set s2 : ℝ := Real.sqrt 2
  have hs2 : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : s2 ^ 3 = 2 * s2 := by rw [pow_succ, hs2]
  have hs2_gt1 : 1 < s2 := by rw [show s2 = Real.sqrt 2 from rfl, Real.lt_sqrt (by norm_num)]; norm_num
  have hden_eq : ((3 : ℝ) - 1) ^ 2 * (((3 : ℝ) - 1) ^ 2 - (2 * (s2 - 1)) ^ 2) = 32 * s2 - 32 := by
    linear_combination -16 * hs2
  have hden : 32 * s2 - 32 ≠ 0 := by linarith
  dsimp only
  rw [Nat.cast_ofNat, hden_eq]
  field_simp [hden]
  ring_nf; rw [hs3, hs2]; ring

/-- Exact `Q(√2)` moment table for Problem 5 at `ω = 2` (symmetric in `(a, b)`). -/
noncomputable def m5Table (a b : ℕ) : ℝ :=
  let s2 := Real.sqrt 2
  match max a b, min a b with
  | 0, 0 => 1
  | 1, 0 => (3 * s2 - 2) / 4
  | 2, 0 => (10 - 5 * s2) / 4
  | 1, 1 => (3 - 2 * s2) / 2
  | 3, 0 => (7 * s2 - 9) / 2
  | 2, 1 => (9 * s2 - 12) / 4
  | 4, 0 => 3
  | 3, 1 => 0
  | 2, 2 => 1
  | _, _ => 0

theorem m5Table_sym (a b : ℕ) : m5Table a b = m5Table b a := by
  unfold m5Table; rw [max_comm, min_comm]

/-- Exact `Q(√2)` dual moment functional for Problem 5 at `ω = 2`. -/
noncomputable def L5Dual : Poly2 →ₗ[ℝ] ℝ := momentFunctional 4 m5Table

private theorem L5Dual_C_mul (c : ℝ) (q : Poly2) : L5Dual (MvPolynomial.C c * q) = c * L5Dual q := by
  rw [show MvPolynomial.C c * q = c • q by rw [Algebra.smul_def, MvPolynomial.algebraMap_eq],
    map_smul, smul_eq_mul]

private theorem L5Dual_sq_nonneg {p : Poly2} (hp2 : 2 * p.totalDegree ≤ 4) :
    0 ≤ L5Dual (p ^ 2) := by
  set s2 : ℝ := Real.sqrt 2
  have hs2 : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : s2 ^ 3 = 2 * s2 := by rw [pow_succ, hs2]
  have hs4 : s2 ^ 4 = 4 := by nlinarith [hs2]
  have hs2_lo : (1414 : ℝ) / 1000 < s2 := by
    rw [show s2 = Real.sqrt 2 from rfl, Real.lt_sqrt (by norm_num)]; norm_num
  have h00 : m5Table 0 0 = 1 := rfl
  have h10 : m5Table 1 0 = (3 * s2 - 2) / 4 := rfl
  have h01 : m5Table 0 1 = (3 * s2 - 2) / 4 := rfl
  have h20 : m5Table 2 0 = (10 - 5 * s2) / 4 := rfl
  have h02 : m5Table 0 2 = (10 - 5 * s2) / 4 := rfl
  have h11 : m5Table 1 1 = (3 - 2 * s2) / 2 := rfl
  have h30 : m5Table 3 0 = (7 * s2 - 9) / 2 := rfl
  have h03 : m5Table 0 3 = (7 * s2 - 9) / 2 := rfl
  have h21 : m5Table 2 1 = (9 * s2 - 12) / 4 := rfl
  have h12 : m5Table 1 2 = (9 * s2 - 12) / 4 := rfl
  have h40 : m5Table 4 0 = 3 := rfl
  have h04 : m5Table 0 4 = 3 := rfl
  have h31 : m5Table 3 1 = 0 := rfl
  have h13 : m5Table 1 3 = 0 := rfl
  have h22 : m5Table 2 2 = 1 := rfl
  have hM : ∀ a b : ℕ, a + b ≤ 4 → L5Dual (X₀ ^ a * X₁ ^ b) = m5Table a b := fun a b hab =>
    momentFunctional_monomial 4 m5Table hab
  have hp : p.totalDegree ≤ 2 := by omega
  have hpeq := poly2_eq_sum_deg_le hp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    mul_one, one_mul] at hpeq
  set c00 := p.coeff (mon2 0 0); set c01 := p.coeff (mon2 0 1); set c02 := p.coeff (mon2 0 2)
  set c10 := p.coeff (mon2 1 0); set c11 := p.coeff (mon2 1 1); set c20 := p.coeff (mon2 2 0)
  have hp_exp : p = MvPolynomial.C c00 + MvPolynomial.C c10 * X₀ + MvPolynomial.C c01 * X₁ +
      MvPolynomial.C c20 * X₀ ^ 2 + MvPolynomial.C c11 * (X₀ * X₁) + MvPolynomial.C c02 * X₁ ^ 2 := by
    rw [hpeq]; ring
  have hp2_exp : p ^ 2 =
      MvPolynomial.C (c00 ^ 2) * (X₀ ^ 0 * X₁ ^ 0) +
      MvPolynomial.C (2 * c00 * c10) * (X₀ ^ 1 * X₁ ^ 0) +
      MvPolynomial.C (2 * c00 * c01) * (X₀ ^ 0 * X₁ ^ 1) +
      MvPolynomial.C (c10 ^ 2 + 2 * c00 * c20) * (X₀ ^ 2 * X₁ ^ 0) +
      MvPolynomial.C (2 * c00 * c11 + 2 * c10 * c01) * (X₀ ^ 1 * X₁ ^ 1) +
      MvPolynomial.C (c01 ^ 2 + 2 * c00 * c02) * (X₀ ^ 0 * X₁ ^ 2) +
      MvPolynomial.C (2 * c10 * c20) * (X₀ ^ 3 * X₁ ^ 0) +
      MvPolynomial.C (2 * c10 * c11 + 2 * c01 * c20) * (X₀ ^ 2 * X₁ ^ 1) +
      MvPolynomial.C (2 * c10 * c02 + 2 * c01 * c11) * (X₀ ^ 1 * X₁ ^ 2) +
      MvPolynomial.C (2 * c01 * c02) * (X₀ ^ 0 * X₁ ^ 3) +
      MvPolynomial.C (c20 ^ 2) * (X₀ ^ 4 * X₁ ^ 0) +
      MvPolynomial.C (2 * c20 * c11) * (X₀ ^ 3 * X₁ ^ 1) +
      MvPolynomial.C (c11 ^ 2 + 2 * c20 * c02) * (X₀ ^ 2 * X₁ ^ 2) +
      MvPolynomial.C (2 * c11 * c02) * (X₀ ^ 1 * X₁ ^ 3) +
      MvPolynomial.C (c02 ^ 2) * (X₀ ^ 0 * X₁ ^ 4) := by
    rw [hp_exp]; simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  rw [hp2_exp]
  simp only [LinearMap.map_add, L5Dual_C_mul]
  rw [hM 0 0 (by omega), hM 1 0 (by omega), hM 0 1 (by omega), hM 2 0 (by omega),
    hM 1 1 (by omega), hM 0 2 (by omega), hM 3 0 (by omega), hM 2 1 (by omega),
    hM 1 2 (by omega), hM 0 3 (by omega), hM 4 0 (by omega), hM 3 1 (by omega),
    hM 2 2 (by omega), hM 1 3 (by omega), hM 0 4 (by omega),
    h00, h10, h01, h20, h11, h02, h30, h21, h12, h03, h40, h31, h22, h13, h04]
  set u0 := c00; set u1 := c11; set u2 := (c10 + c01) / 2; set u3 := (c20 + c02) / 2
  set w0 := (c10 - c01) / 2; set w1 := (c20 - c02) / 2
  have hq4 := psd_quad4
    (m00 := 1) (m01 := 3 / 2 - s2) (m02 := -1 + 3 * s2 / 2) (m03 := 5 - 5 * s2 / 2)
    (m11 := 1) (m12 := -6 + 9 * s2 / 2) (m13 := 0)
    (m22 := 8 - 9 * s2 / 2) (m23 := -15 + 23 * s2 / 2) (m33 := 8)
    (by norm_num)
    (by nlinarith [hs2, hs2_lo])
    (by
      have hval2 : (1 * 1 - (3 / 2 - s2) ^ 2) * (1 * (8 - 9 * s2 / 2) - (-1 + 3 * s2 / 2) ^ 2) -
          (1 * (-6 + 9 * s2 / 2) - (3 / 2 - s2) * (-1 + 3 * s2 / 2)) ^ 2 =
          -45 / 2 + 129 * s2 / 8 := by
        ring_nf; rw [hs3, hs2]; ring
      linarith)
    (by
      have hval3 : (1 * 1 - (3 / 2 - s2) ^ 2) * ((1 * (8 - 9 * s2 / 2) - (-1 + 3 * s2 / 2) ^ 2) *
            (1 * 8 - (5 - 5 * s2 / 2) ^ 2) -
            (1 * (-15 + 23 * s2 / 2) - (-1 + 3 * s2 / 2) * (5 - 5 * s2 / 2)) ^ 2) -
          (1 * (-6 + 9 * s2 / 2) - (3 / 2 - s2) * (-1 + 3 * s2 / 2)) *
            ((1 * (-6 + 9 * s2 / 2) - (3 / 2 - s2) * (-1 + 3 * s2 / 2)) *
              (1 * 8 - (5 - 5 * s2 / 2) ^ 2) -
              (1 * 0 - (3 / 2 - s2) * (5 - 5 * s2 / 2)) *
              (1 * (-15 + 23 * s2 / 2) - (-1 + 3 * s2 / 2) * (5 - 5 * s2 / 2))) +
          (1 * 0 - (3 / 2 - s2) * (5 - 5 * s2 / 2)) *
            ((1 * (-6 + 9 * s2 / 2) - (3 / 2 - s2) * (-1 + 3 * s2 / 2)) *
              (1 * (-15 + 23 * s2 / 2) - (-1 + 3 * s2 / 2) * (5 - 5 * s2 / 2)) -
              (1 * (8 - 9 * s2 / 2) - (-1 + 3 * s2 / 2) ^ 2) *
              (1 * 0 - (3 / 2 - s2) * (5 - 5 * s2 / 2))) =
          -2043 / 8 + 727 * s2 / 4 := by
        ring_nf; rw [hs4, hs3, hs2]; ring
      linarith)
    u0 u1 u2 u3
  have hq2 := psd_quad2 (a := 2 - s2 / 2) (b := -3 + 5 * s2 / 2) (c := 4)
    (by
      have hs2_hi : s2 < 2 := by rw [show s2 = Real.sqrt 2 from rfl, Real.sqrt_lt' (by norm_num)]; norm_num
      linarith)
    (by nlinarith [hs2, hs2_lo]) w0 w1
  have hsplit : (u0 ^ 2 * 1 + 2 * u0 * c10 * ((3 * s2 - 2) / 4) +
      2 * u0 * c01 * ((3 * s2 - 2) / 4) + (c10 ^ 2 + 2 * u0 * c20) * ((10 - 5 * s2) / 4) +
      (2 * u0 * u1 + 2 * c10 * c01) * ((3 - 2 * s2) / 2) +
      (c01 ^ 2 + 2 * u0 * c02) * ((10 - 5 * s2) / 4) +
      2 * c10 * c20 * ((7 * s2 - 9) / 2) +
      (2 * c10 * u1 + 2 * c01 * c20) * ((9 * s2 - 12) / 4) +
      (2 * c10 * c02 + 2 * c01 * u1) * ((9 * s2 - 12) / 4) +
      2 * c01 * c02 * ((7 * s2 - 9) / 2) + c20 ^ 2 * 3 + 2 * c20 * u1 * 0 +
      (u1 ^ 2 + 2 * c20 * c02) * 1 + 2 * u1 * c02 * 0 + c02 ^ 2 * 3) =
      (1 * u0 ^ 2 + 1 * u1 ^ 2 + (8 - 9 * s2 / 2) * u2 ^ 2 + 8 * u3 ^ 2 +
        2 * (3 / 2 - s2) * u0 * u1 + 2 * (-1 + 3 * s2 / 2) * u0 * u2 +
        2 * (5 - 5 * s2 / 2) * u0 * u3 + 2 * (-6 + 9 * s2 / 2) * u1 * u2 +
        2 * 0 * u1 * u3 + 2 * (-15 + 23 * s2 / 2) * u2 * u3) +
      ((2 - s2 / 2) * w0 ^ 2 + 2 * (-3 + 5 * s2 / 2) * w0 * w1 + 4 * w1 ^ 2) := by
    dsimp only [u0, u1, u2, u3, w0, w1]; ring
  rw [hsplit]; linarith

private theorem L5Dual_1mx_nonneg {p : Poly2} (hp : p.totalDegree ≤ 1) :
    0 ≤ L5Dual (p ^ 2 * (1 - X₀)) := by
  set s2 : ℝ := Real.sqrt 2
  have hs2 : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : s2 ^ 3 = 2 * s2 := by rw [pow_succ, hs2]
  have hs2_hi : s2 < (1415 : ℝ) / 1000 := by
    rw [show s2 = Real.sqrt 2 from rfl, Real.sqrt_lt' (by norm_num)]; norm_num
  have h00 : m5Table 0 0 = 1 := rfl
  have h10 : m5Table 1 0 = (3 * s2 - 2) / 4 := rfl
  have h01 : m5Table 0 1 = (3 * s2 - 2) / 4 := rfl
  have h20 : m5Table 2 0 = (10 - 5 * s2) / 4 := rfl
  have h02 : m5Table 0 2 = (10 - 5 * s2) / 4 := rfl
  have h11 : m5Table 1 1 = (3 - 2 * s2) / 2 := rfl
  have h30 : m5Table 3 0 = (7 * s2 - 9) / 2 := rfl
  have h21 : m5Table 2 1 = (9 * s2 - 12) / 4 := rfl
  have h12 : m5Table 1 2 = (9 * s2 - 12) / 4 := rfl
  have hM : ∀ a b : ℕ, a + b ≤ 4 → L5Dual (X₀ ^ a * X₁ ^ b) = m5Table a b := fun a b hab =>
    momentFunctional_monomial 4 m5Table hab
  have hpeq := poly2_eq_sum_deg_le hp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    mul_one, one_mul] at hpeq
  set c00 := p.coeff (mon2 0 0); set c01 := p.coeff (mon2 0 1); set c10 := p.coeff (mon2 1 0)
  have hp_exp : p = MvPolynomial.C c00 + MvPolynomial.C c10 * X₀ + MvPolynomial.C c01 * X₁ := by
    rw [hpeq]; ring
  have hexp : p ^ 2 * (1 - X₀) =
      MvPolynomial.C (c00 ^ 2) * (X₀ ^ 0 * X₁ ^ 0) +
      MvPolynomial.C (2 * c00 * c10 - c00 ^ 2) * (X₀ ^ 1 * X₁ ^ 0) +
      MvPolynomial.C (2 * c00 * c01) * (X₀ ^ 0 * X₁ ^ 1) +
      MvPolynomial.C (c10 ^ 2 - 2 * c00 * c10) * (X₀ ^ 2 * X₁ ^ 0) +
      MvPolynomial.C (2 * c10 * c01 - 2 * c00 * c01) * (X₀ ^ 1 * X₁ ^ 1) +
      MvPolynomial.C (c01 ^ 2) * (X₀ ^ 0 * X₁ ^ 2) +
      MvPolynomial.C (-c10 ^ 2) * (X₀ ^ 3 * X₁ ^ 0) +
      MvPolynomial.C (-2 * c10 * c01) * (X₀ ^ 2 * X₁ ^ 1) +
      MvPolynomial.C (-c01 ^ 2) * (X₀ ^ 1 * X₁ ^ 2) := by
    rw [hp_exp]; simp only [map_sub, map_neg, map_mul, map_pow, map_ofNat]; ring
  rw [hexp]; simp only [LinearMap.map_add, L5Dual_C_mul]
  rw [hM 0 0 (by omega), hM 1 0 (by omega), hM 0 1 (by omega), hM 2 0 (by omega),
    hM 1 1 (by omega), hM 0 2 (by omega), hM 3 0 (by omega), hM 2 1 (by omega),
    hM 1 2 (by omega), h00, h10, h01, h20, h11, h02, h30, h21, h12]
  have hq3 := psd_quad3
    (a := 3 / 2 - 3 * s2 / 4) (b := -2 + 7 * s2 / 4) (e := -3 + 2 * s2)
    (c := 11 / 2 - 7 * s2 / 2) (f := 9 / 2 - 13 * s2 / 4) (g := 7 - 19 * s2 / 4)
    (by linarith) (by nlinarith [hs2, hs2_hi])
    (by
      have heq : (3 / 2 - 3 * s2 / 4) * ((11 / 2 - 7 * s2 / 2) * (7 - 19 * s2 / 4) -
            (9 / 2 - 13 * s2 / 4) ^ 2) -
          (-2 + 7 * s2 / 4) * ((-2 + 7 * s2 / 4) * (7 - 19 * s2 / 4) -
            (-3 + 2 * s2) * (9 / 2 - 13 * s2 / 4)) +
          (-3 + 2 * s2) * ((-2 + 7 * s2 / 4) * (9 / 2 - 13 * s2 / 4) -
            (11 / 2 - 7 * s2 / 2) * (-3 + 2 * s2)) = 0 := by
        ring_nf; rw [hs3, hs2]; ring
      linarith)
    c00 c01 c10
  have hsplit : (c00 ^ 2 * 1 + (2 * c00 * c10 - c00 ^ 2) * ((3 * s2 - 2) / 4) +
      2 * c00 * c01 * ((3 * s2 - 2) / 4) + (c10 ^ 2 - 2 * c00 * c10) * ((10 - 5 * s2) / 4) +
      (2 * c10 * c01 - 2 * c00 * c01) * ((3 - 2 * s2) / 2) + c01 ^ 2 * ((10 - 5 * s2) / 4) +
      -c10 ^ 2 * ((7 * s2 - 9) / 2) + -(2 * c10 * c01) * ((9 * s2 - 12) / 4) +
      -c01 ^ 2 * ((9 * s2 - 12) / 4)) =
      (3 / 2 - 3 * s2 / 4) * c00 ^ 2 + (11 / 2 - 7 * s2 / 2) * c01 ^ 2 +
      (7 - 19 * s2 / 4) * c10 ^ 2 + 2 * (-2 + 7 * s2 / 4) * c00 * c01 +
      2 * (-3 + 2 * s2) * c00 * c10 + 2 * (9 / 2 - 13 * s2 / 4) * c01 * c10 := by ring
  linarith

private theorem L5Dual_1px_nonneg {p : Poly2} (hp : p.totalDegree ≤ 1) :
    0 ≤ L5Dual (p ^ 2 * (1 + X₀)) := by
  set s2 : ℝ := Real.sqrt 2
  have hs2 : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : s2 ^ 3 = 2 * s2 := by rw [pow_succ, hs2]
  have hs2_lo : (1414 : ℝ) / 1000 < s2 := by
    rw [show s2 = Real.sqrt 2 from rfl, Real.lt_sqrt (by norm_num)]; norm_num
  have h00 : m5Table 0 0 = 1 := rfl
  have h10 : m5Table 1 0 = (3 * s2 - 2) / 4 := rfl
  have h01 : m5Table 0 1 = (3 * s2 - 2) / 4 := rfl
  have h20 : m5Table 2 0 = (10 - 5 * s2) / 4 := rfl
  have h02 : m5Table 0 2 = (10 - 5 * s2) / 4 := rfl
  have h11 : m5Table 1 1 = (3 - 2 * s2) / 2 := rfl
  have h30 : m5Table 3 0 = (7 * s2 - 9) / 2 := rfl
  have h21 : m5Table 2 1 = (9 * s2 - 12) / 4 := rfl
  have h12 : m5Table 1 2 = (9 * s2 - 12) / 4 := rfl
  have hM : ∀ a b : ℕ, a + b ≤ 4 → L5Dual (X₀ ^ a * X₁ ^ b) = m5Table a b := fun a b hab =>
    momentFunctional_monomial 4 m5Table hab
  have hpeq := poly2_eq_sum_deg_le hp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    mul_one, one_mul] at hpeq
  set c00 := p.coeff (mon2 0 0); set c01 := p.coeff (mon2 0 1); set c10 := p.coeff (mon2 1 0)
  have hp_exp : p = MvPolynomial.C c00 + MvPolynomial.C c10 * X₀ + MvPolynomial.C c01 * X₁ := by
    rw [hpeq]; ring
  have hexp : p ^ 2 * (1 + X₀) =
      MvPolynomial.C (c00 ^ 2) * (X₀ ^ 0 * X₁ ^ 0) +
      MvPolynomial.C (2 * c00 * c10 + c00 ^ 2) * (X₀ ^ 1 * X₁ ^ 0) +
      MvPolynomial.C (2 * c00 * c01) * (X₀ ^ 0 * X₁ ^ 1) +
      MvPolynomial.C (c10 ^ 2 + 2 * c00 * c10) * (X₀ ^ 2 * X₁ ^ 0) +
      MvPolynomial.C (2 * c10 * c01 + 2 * c00 * c01) * (X₀ ^ 1 * X₁ ^ 1) +
      MvPolynomial.C (c01 ^ 2) * (X₀ ^ 0 * X₁ ^ 2) +
      MvPolynomial.C (c10 ^ 2) * (X₀ ^ 3 * X₁ ^ 0) +
      MvPolynomial.C (2 * c10 * c01) * (X₀ ^ 2 * X₁ ^ 1) +
      MvPolynomial.C (c01 ^ 2) * (X₀ ^ 1 * X₁ ^ 2) := by
    rw [hp_exp]; simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  rw [hexp]; simp only [LinearMap.map_add, L5Dual_C_mul]
  rw [hM 0 0 (by omega), hM 1 0 (by omega), hM 0 1 (by omega), hM 2 0 (by omega),
    hM 1 1 (by omega), hM 0 2 (by omega), hM 3 0 (by omega), hM 2 1 (by omega),
    hM 1 2 (by omega), h00, h10, h01, h20, h11, h02, h30, h21, h12]
  have hq3 := psd_quad3
    (a := 1 / 2 + 3 * s2 / 4) (b := 2 - s2 / 2) (e := 1 - s2 / 4)
    (c := -2 + 9 * s2 / 4) (f := -3 / 2 + 5 * s2 / 4) (g := -1 / 2 + s2)
    (by linarith) (by nlinarith [hs2, hs2_lo])
    (by
      have heq : (1 / 2 + 3 * s2 / 4) * ((-2 + 9 * s2 / 4) * (-1 / 2 + s2) -
            (-3 / 2 + 5 * s2 / 4) ^ 2) -
          (2 - s2 / 2) * ((2 - s2 / 2) * (-1 / 2 + s2) - (1 - s2 / 4) * (-3 / 2 + 5 * s2 / 4)) +
          (1 - s2 / 4) * ((2 - s2 / 2) * (-3 / 2 + 5 * s2 / 4) -
            (-2 + 9 * s2 / 4) * (1 - s2 / 4)) = 0 := by
        ring_nf; rw [hs3, hs2]; ring
      linarith)
    c00 c10 c01
  have hsplit : (c00 ^ 2 * 1 + (2 * c00 * c10 + c00 ^ 2) * ((3 * s2 - 2) / 4) +
      2 * c00 * c01 * ((3 * s2 - 2) / 4) + (c10 ^ 2 + 2 * c00 * c10) * ((10 - 5 * s2) / 4) +
      (2 * c10 * c01 + 2 * c00 * c01) * ((3 - 2 * s2) / 2) + c01 ^ 2 * ((10 - 5 * s2) / 4) +
      c10 ^ 2 * ((7 * s2 - 9) / 2) + 2 * c10 * c01 * ((9 * s2 - 12) / 4) +
      c01 ^ 2 * ((9 * s2 - 12) / 4)) =
      (1 / 2 + 3 * s2 / 4) * c00 ^ 2 + (-2 + 9 * s2 / 4) * c10 ^ 2 +
      (-1 / 2 + s2) * c01 ^ 2 + 2 * (2 - s2 / 2) * c00 * c10 +
      2 * (1 - s2 / 4) * c00 * c01 + 2 * (-3 / 2 + 5 * s2 / 4) * c10 * c01 := by ring
  linarith

theorem L5Dual_dualCone_and_vals :
    DualCone 4 gP5 L5Dual ∧ L5Dual 1 = 1 ∧ L5Dual fP5 = -(5 * Real.sqrt 2 - 7) / 2 := by
  have hM : ∀ a b : ℕ, a + b ≤ 4 → L5Dual (X₀ ^ a * X₁ ^ b) = m5Table a b := fun a b hab =>
    momentFunctional_monomial 4 m5Table hab
  have hL1 : L5Dual 1 = 1 := by
    have := hM 0 0 (by omega); simpa [m5Table] using this
  have hLf : L5Dual fP5 = -(5 * Real.sqrt 2 - 7) / 2 := by
    have hf : fP5 = X₀ ^ 0 * X₁ ^ 0 - X₀ ^ 1 * X₁ ^ 0 - X₀ ^ 0 * X₁ ^ 1 + X₀ ^ 1 * X₁ ^ 1 := by
      simp [fP5]; ring
    rw [hf, map_add, map_sub, map_sub, hM 0 0 (by omega), hM 1 0 (by omega),
      hM 0 1 (by omega), hM 1 1 (by omega)]
    simp [m5Table]; ring
  have hdeg_le1 : ∀ (g p : Poly2), g.totalDegree = 1 → g ≠ 0 → (p ^ 2 * g).totalDegree ≤ 4 →
      p.totalDegree ≤ 1 := by
    intro g p hgd hgne hle
    by_cases hp0 : p = 0
    · simp [hp0]
    · rw [totalDegree_mul_eq (pow_ne_zero 2 hp0) hgne, totalDegree_sq, hgd] at hle; omega
  have hlin1 : ∀ (s : ℝ) (j : Fin 2), s ≠ 0 →
      (1 + MvPolynomial.C s * MvPolynomial.X j : Poly2).totalDegree = 1 ∧
      (1 + MvPolynomial.C s * MvPolynomial.X j : Poly2) ≠ 0 := by
    intro s j hs0
    have hd : (1 + MvPolynomial.C s * MvPolynomial.X j : Poly2).totalDegree = 1 := by
      apply le_antisymm
      · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
        exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
      · have hray : (rayPoly (fun m => if m = j then 1 else 0)
            (1 + MvPolynomial.C s * MvPolynomial.X j)).coeff 1 = s := by
          simp [rayPoly, Polynomial.algebraMap_eq, Polynomial.coeff_one]
        have hc : (rayPoly (fun m => if m = j then 1 else 0)
            (1 + MvPolynomial.C s * MvPolynomial.X j)).coeff 1 ≠ 0 := by rwa [hray]
        exact le_trans (Polynomial.le_natDegree_of_ne_zero hc) (rayPoly_natDegree_le _ _)
    exact ⟨hd, fun h0 => by rw [h0, MvPolynomial.totalDegree_zero] at hd; omega⟩
  have hdual : DualCone 4 gP5 L5Dual := by
    refine dualCone_of_sq_nonneg (fun _ hp2 => L5Dual_sq_nonneg hp2) fun i p hp_deg => ?_
    fin_cases i
    · have hg : (1 - X₀ : Poly2) = 1 + MvPolynomial.C (-1) * MvPolynomial.X 0 := by simp [X₀]; ring
      have h1 := hlin1 (-1) 0 (by norm_num); rw [← hg] at h1
      exact L5Dual_1mx_nonneg (hdeg_le1 _ p h1.1 h1.2 (by simpa [gP5] using hp_deg))
    · have hg : (1 + X₀ : Poly2) = 1 + MvPolynomial.C 1 * MvPolynomial.X 0 := by simp [X₀]
      have h1 := hlin1 1 0 (by norm_num); rw [← hg] at h1
      exact L5Dual_1px_nonneg (hdeg_le1 _ p h1.1 h1.2 (by simpa [gP5] using hp_deg))
    · have hg : (1 - X₁ : Poly2) = 1 + MvPolynomial.C (-1) * MvPolynomial.X 1 := by simp [X₁]; ring
      have h1 := hlin1 (-1) 1 (by norm_num); rw [← hg] at h1
      have hp1 : p.totalDegree ≤ 1 := hdeg_le1 _ p h1.1 h1.2 (by simpa [gP5] using hp_deg)
      have hsw : L5Dual (p ^ 2 * (1 - X₁)) = L5Dual ((swapPoly p) ^ 2 * (1 - X₀)) := by
        unfold L5Dual
        rw [← momentFunctional_swapPoly m5Table_sym (p ^ 2 * (1 - X₁))]
        simp [map_mul, map_pow, map_sub, map_one, swapPoly_X₁]
      change 0 ≤ L5Dual (p ^ 2 * (1 - X₁))
      rw [hsw]
      exact L5Dual_1mx_nonneg (le_trans (swapPoly_totalDegree_le p) hp1)
    · have hg : (1 + X₁ : Poly2) = 1 + MvPolynomial.C 1 * MvPolynomial.X 1 := by simp [X₁]
      have h1 := hlin1 1 1 (by norm_num); rw [← hg] at h1
      have hp1 : p.totalDegree ≤ 1 := hdeg_le1 _ p h1.1 h1.2 (by simpa [gP5] using hp_deg)
      have hsw : L5Dual (p ^ 2 * (1 + X₁)) = L5Dual ((swapPoly p) ^ 2 * (1 + X₀)) := by
        unfold L5Dual
        rw [← momentFunctional_swapPoly m5Table_sym (p ^ 2 * (1 + X₁))]
        simp [map_mul, map_pow, map_add, map_one, swapPoly_X₁]
      change 0 ≤ L5Dual (p ^ 2 * (1 + X₁))
      rw [hsw]
      exact L5Dual_1px_nonneg (le_trans (swapPoly_totalDegree_le p) hp1)
  exact ⟨hdual, hL1, hLf⟩

/-- Exact `Q(√2)` certification for Problem 5 at `ω = 2` (matching Eq. (9)). -/
theorem p5_omega2_exact :
    ExactRelaxationValue gP5 fP5 2 (-(5 * Real.sqrt 2 - 7) / 2) ∧
    -(5 * Real.sqrt 2 - 7) / 2 = p5Eq9Val 2 :=
  ⟨exactRelaxationValue_of_primal_dual (inTruncQM_of_noSig0 p5_omega2_primal)
    ⟨L5Dual, L5Dual_dualCone_and_vals⟩, p5Eq9Val_two⟩

end BaseOrderQSqrt2

end PutinarDegree

end
