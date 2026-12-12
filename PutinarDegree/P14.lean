module

public import PutinarDegree.Chebyshev
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Putinar Degree Bounds — Module 5: Complete Two-Sided Resolution of Conjecture 3 for Problem 14
(`PutinarDegree/P14.lean`)

Proves **Main Theorem 2** (`MainTheorem2Spec`) for `arXiv:2612.07255v1` (Baldi–Kočvara),
resolving Conjecture 3 for the LICQ-degenerating Problem 14 on all `ε ∈ (0, 1/2]`:
1. **Section 1 (Two-Sided Degree Bounds):**
   - Upper bound: with `m = ⌈2 / √ε⌉` and `s₁(x) = (U_{m-1}(1+x) / m)⁴ / (3ε²)`, proves
     `InTruncQM (4 * m) (gP14 ε) fP14` and `4m ≤ 8 / √ε + 4`.
   - Lower bound: for every `d` with `InTruncQM d (gP14 ε) fP14`, proves `D := deg(s₁) ≤ d - 4`
     for both even and odd `d`, and applies Chebyshev extremal growth (`PutinarDegree/Chebyshev.lean`)
     to conclude `1 / (3 √ε) + 4 ≤ d`.
2. **Section 2 (First-Principles BHC Conditioning & Main Theorem 2):**
   - Computes `zeroSet`, `polyL1Norm fP14 = 1`, unique admissible KKT pair `(J₀, λ₀)`,
     `β_slack = 1`, `β_SC = 1/(3ε²)`, `β_SOSC = ⊤`, and exact `β_LICQ = σ_min(A_{J₀})`
     via 2×2 Cauchy–Schwarz + explicit minimizer, establishing
     `κ_BHC ∈ [√2 / (3ε²), 2 / (3ε²)]`, `sosdeg = Θ(κ_BHC^{1/4})`, `mainTheorem2_proved`,
     and `nv3_p14_proved`.
-/

@[expose] public section

namespace PutinarDegree

open Finset Polynomial Polynomial.Chebyshev Real

/-! ### Section 1: Two-Sided `Θ(ε⁻¹/²)` Putinar Degree Bounds for Problem 14 -/

section P14DegreeBounds

private theorem natDegree_U_le : ∀ n : ℕ, (U ℝ n).natDegree ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · have h1 : U ℝ ((0 + 1 : ℕ) : ℤ) = Polynomial.C 2 * X := by
        change U ℝ 1 = Polynomial.C 2 * X
        rw [U_one, map_ofNat]
      rw [h1]
      exact le_trans (natDegree_C_mul_le _ _) (by simp)
    · have hrec := U_add_two ℝ (k : ℤ)
      have ha : ((k : ℤ) + 2 : ℤ) = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
      have hb : ((k : ℤ) + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [ha, hb] at hrec
      rw [hrec]
      refine le_trans (natDegree_sub_le _ _) (max_le ?_ (le_trans (ih k (by omega)) (by omega)))
      have h2X : (2 * X : ℝ[X]).natDegree ≤ 1 := by
        rw [show (2 * X : ℝ[X]) = Polynomial.C 2 * X by rw [map_ofNat]]
        exact le_trans (natDegree_C_mul_le _ _) (by simp)
      have hmul := natDegree_mul_le (p := (2 * X : ℝ[X])) (q := U ℝ (k + 1 : ℕ))
      have ih1 := ih (k + 1) (by omega)
      omega

private theorem one_sub_cos_le_half_sq {θ : ℝ} (hθ : 0 ≤ θ) :
    1 - cos θ ≤ θ ^ 2 / 2 := by
  have hmono : MonotoneOn (fun r : ℝ => cos r - (1 - r ^ 2 / 2)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
    · exact (differentiable_cos.sub
        (differentiable_const _ |>.sub ((differentiable_pow 2).div_const 2))).differentiableOn
    · intro r hr
      have hd : HasDerivAt (fun r : ℝ => cos r - (1 - r ^ 2 / 2)) (-sin r + r) r := by
        have hp : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by
          simpa using (hasDerivAt_pow 2 r)
        have h1 : HasDerivAt (fun r : ℝ => 1 - r ^ 2 / 2) (-r) r := by
          have h := (hasDerivAt_const r (1 : ℝ)).sub (hp.div_const 2)
          exact h.congr_deriv (by ring)
        exact ((hasDerivAt_cos r).sub h1).congr_deriv (by ring)
      rw [hd.deriv]
      have hr0 : 0 ≤ r := le_of_lt (by simpa using hr)
      linarith [sin_le hr0]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hθ hθ
  simp at h0
  linarith

private theorem p14_upper_caseB {ε mR θ t : ℝ} (hε0 : 0 < ε) (hm3 : 3 ≤ mR)
    (hm4ε2 : 48 ≤ 3 * ε ^ 2 * mR ^ 4) (hθ_pos : 0 < θ) (ht_pos : 0 < t)
    (hcos : cos θ = 1 - t) (hsin_pos : 0 < sin θ) (hcase : mR * θ < 2) :
    (sin (mR * θ) / (mR * sin θ)) ^ 4 * (1 + t ^ 2 / (3 * ε ^ 2)) ≤ 1 := by
  have hm_pos : 0 < mR := by linarith
  set u : ℝ := mR * θ
  have hu_pos : 0 < u := mul_pos hm_pos hθ_pos
  have hu_lt2 : u < 2 := hcase
  have hu2_lt4 : u ^ 2 < 4 := by
    have := mul_lt_mul'' hu_lt2 hu_lt2 (le_of_lt hu_pos) (le_of_lt hu_pos)
    linarith [show u * u = u ^ 2 by ring]
  have hsin_u_pos : 0 < sin u := sin_pos_of_pos_of_lt_pi hu_pos (lt_trans hu_lt2 (by linarith [Real.pi_gt_three]))
  have hsin_u_le : sin u ≤ u * (1 - 2 / 15 * u ^ 2) := by
    have h := sin_le_sub_cube_add_fifth (le_of_lt hu_pos)
    have h5 : u ^ 5 ≤ 4 * u ^ 3 := by
      have := mul_le_mul_of_nonneg_right (le_of_lt hu2_lt4) (pow_nonneg (le_of_lt hu_pos) 3)
      linarith [show u ^ 2 * u ^ 3 = u ^ 5 by ring]
    linarith
  have hmsin_ge : u * (1 - u ^ 2 / 54) ≤ mR * sin θ := by
    have hmul : mR * (θ - θ ^ 3 / 6) ≤ mR * sin θ :=
      mul_le_mul_of_nonneg_left (sin_ge_sub_cube (le_of_lt hθ_pos)) (le_of_lt hm_pos)
    have hm2_ge9 : 9 ≤ mR ^ 2 := by nlinarith
    have hcmp : u ^ 3 / (6 * mR ^ 2) ≤ u ^ 3 / 54 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (le_of_lt hu_pos) 3)
    have hlin : mR * (θ - θ ^ 3 / 6) = u - u ^ 3 / (6 * mR ^ 2) := by
      dsimp [u]; field_simp [ne_of_gt hm_pos]
    have hfac : u * (1 - u ^ 2 / 54) = u - u ^ 3 / 54 := by ring
    linarith
  have hrat_le : sin u / (mR * sin θ) ≤ 1 - u ^ 2 / 9 := by
    rw [div_le_iff₀ (mul_pos hm_pos hsin_pos)]
    have hcross : 1 - 2 / 15 * u ^ 2 ≤ (1 - u ^ 2 / 9) * (1 - u ^ 2 / 54) := by
      have hdiff : (1 - u ^ 2 / 9) * (1 - u ^ 2 / 54) - (1 - 2 / 15 * u ^ 2) =
          u ^ 2 / 270 + u ^ 4 / 486 := by ring
      have hnn : 0 ≤ u ^ 2 / 270 + u ^ 4 / 486 := by positivity
      linarith
    have h1 : u * (1 - 2 / 15 * u ^ 2) ≤ (1 - u ^ 2 / 9) * (u * (1 - u ^ 2 / 54)) := by
      rw [show (1 - u ^ 2 / 9) * (u * (1 - u ^ 2 / 54)) =
        u * ((1 - u ^ 2 / 9) * (1 - u ^ 2 / 54)) by ring]
      exact mul_le_mul_of_nonneg_left hcross (le_of_lt hu_pos)
    have h2 : (1 - u ^ 2 / 9) * (u * (1 - u ^ 2 / 54)) ≤ (1 - u ^ 2 / 9) * (mR * sin θ) :=
      mul_le_mul_of_nonneg_left hmsin_ge (by linarith)
    exact le_trans hsin_u_le (le_trans h1 h2)
  have hrat_nn : 0 ≤ sin u / (mR * sin θ) :=
    div_nonneg (le_of_lt hsin_u_pos) (le_of_lt (mul_pos hm_pos hsin_pos))
  have ht_le_u2 : t ≤ u ^ 2 / (2 * mR ^ 2) := by
    have h := one_sub_cos_le_half_sq (le_of_lt hθ_pos)
    rw [hcos] at h
    have hθ2 : θ ^ 2 / 2 = u ^ 2 / (2 * mR ^ 2) := by
      dsimp [u]; field_simp [ne_of_gt hm_pos]
    linarith
  have ht2_bnd : t ^ 2 / (3 * ε ^ 2) ≤ u ^ 2 / 48 := by
    have ht2_u : t ^ 2 ≤ u ^ 4 / (4 * mR ^ 4) := by
      have hsq := mul_le_mul ht_le_u2 ht_le_u2 (le_of_lt ht_pos) (by positivity)
      have heq : u ^ 2 / (2 * mR ^ 2) * (u ^ 2 / (2 * mR ^ 2)) = u ^ 4 / (4 * mR ^ 4) := by ring
      linarith [show t * t = t ^ 2 by ring]
    have h1 : t ^ 2 / (3 * ε ^ 2) ≤ u ^ 4 / (4 * (3 * ε ^ 2 * mR ^ 4)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul : t ^ 2 * (4 * mR ^ 4) ≤ u ^ 4 := by rwa [le_div_iff₀ (by positivity)] at ht2_u
      have h2 := mul_le_mul_of_nonneg_right hmul (show (0 : ℝ) ≤ 3 * ε ^ 2 by positivity)
      linarith [show t ^ 2 * (4 * (3 * ε ^ 2 * mR ^ 4)) = t ^ 2 * (4 * mR ^ 4) * (3 * ε ^ 2) by ring]
    have h2 : u ^ 4 / (4 * (3 * ε ^ 2 * mR ^ 4)) ≤ u ^ 4 / 192 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (le_of_lt hu_pos) 4)
    have h3 : u ^ 4 / 192 ≤ u ^ 2 / 48 := by
      have := mul_le_mul_of_nonneg_right (le_of_lt hu2_lt4) (sq_nonneg u)
      linarith [show u ^ 2 * u ^ 2 = u ^ 4 by ring]
    linarith
  set w : ℝ := u ^ 2
  have hw_nn : 0 ≤ w := sq_nonneg u
  have hpow4 : (sin u / (mR * sin θ)) ^ 4 ≤ 1 - w / 6 := by
    have hsq : (sin u / (mR * sin θ)) ^ 2 ≤ (1 - w / 9) ^ 2 := by nlinarith [hrat_nn, hrat_le]
    have h1 : (1 - w / 9) ^ 2 ≤ 1 - w / 6 := by nlinarith
    have h2 : (sin u / (mR * sin θ)) ^ 2 ≤ 1 - w / 6 := le_trans hsq h1
    have h3 : (sin u / (mR * sin θ)) ^ 4 ≤ (1 - w / 6) ^ 2 := by
      have := mul_le_mul h2 h2 (sq_nonneg _) (by linarith)
      linarith [show (sin u / (mR * sin θ)) ^ 2 * (sin u / (mR * sin θ)) ^ 2 =
        (sin u / (mR * sin θ)) ^ 4 by ring, show (1 - w / 6) * (1 - w / 6) = (1 - w / 6) ^ 2 by ring]
    nlinarith
  have hfinal : (1 - w / 6) * (1 + w / 48) ≤ 1 := by nlinarith
  have hmul : (sin u / (mR * sin θ)) ^ 4 * (1 + t ^ 2 / (3 * ε ^ 2)) ≤
      (1 - w / 6) * (1 + w / 48) :=
    mul_le_mul hpow4 (by linarith) (by positivity) (by linarith)
  linarith

private theorem p14_upper_pointwise {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {m : ℕ} (hm_ge : 2 / Real.sqrt ε ≤ (m : ℝ)) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 0) :
    ((U ℝ ((m - 1 : ℕ) : ℤ)).eval (1 + x) / (m : ℝ)) ^ 4 * (1 + x ^ 2 / (3 * ε ^ 2)) ≤ 1 := by
  have hsqε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hsqε_le : Real.sqrt ε ≤ 1 / Real.sqrt 2 := by
    rw [show (1 : ℝ) / Real.sqrt 2 = Real.sqrt (1 / 2) by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]]
    exact Real.sqrt_le_sqrt hε1
  have hm_ge2 : (2.5 : ℝ) ≤ (m : ℝ) := by
    have hs2 : (1.4 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hinv : (2 * Real.sqrt 2 : ℝ) ≤ 2 / Real.sqrt ε := by
      rw [le_div_iff₀ hsqε]
      have h1 : 2 * Real.sqrt 2 * Real.sqrt ε ≤ 2 * Real.sqrt 2 * (1 / Real.sqrt 2) :=
        mul_le_mul_of_nonneg_left hsqε_le (by positivity)
      have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have h2 : 2 * Real.sqrt 2 * (1 / Real.sqrt 2) = 2 := by field_simp [hs2_ne]
      linarith
    linarith
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by
    have hm3_nat : 3 ≤ m := by
      by_contra hlt; push Not at hlt
      have : (m : ℝ) ≤ 2 := by exact_mod_cast (show m ≤ 2 by omega)
      linarith
    exact_mod_cast hm3_nat
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm2ε : 4 ≤ (m : ℝ) ^ 2 * ε := by
    have hmul : 2 ≤ (m : ℝ) * Real.sqrt ε := by rwa [div_le_iff₀ hsqε] at hm_ge
    have hsq : 4 ≤ ((m : ℝ) * Real.sqrt ε) ^ 2 := by nlinarith
    rwa [mul_pow, Real.sq_sqrt (le_of_lt hε0)] at hsq
  have hm4ε2 : 48 ≤ 3 * ε ^ 2 * (m : ℝ) ^ 4 := by
    have h16 : 16 ≤ ((m : ℝ) ^ 2 * ε) ^ 2 := by nlinarith
    linarith [show ((m : ℝ) ^ 2 * ε) ^ 2 = ε ^ 2 * (m : ℝ) ^ 4 by ring]
  by_cases hx0 : x = 0
  · subst hx0
    simp only [add_zero, U_eval_one, Int.cast_natCast, zero_pow two_ne_zero, zero_div, add_zero, mul_one]
    have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      have : m - 1 + 1 = m := by
        have hm1_nat : 1 ≤ m := by
          by_contra h0; push Not at h0
          have : (m : ℝ) = 0 := by exact_mod_cast (show m = 0 by omega)
          linarith
        omega
      exact_mod_cast this
    rw [hm1, div_self (ne_of_gt hm_pos), one_pow]
  · set t : ℝ := -x
    have ht_pos : 0 < t := by dsimp [t]; linarith [lt_of_le_of_ne hx.2 hx0]
    have ht_le1 : t ≤ 1 := by dsimp [t]; linarith [hx.1]
    set θ : ℝ := arccos (1 - t)
    have h1mt_eq : 1 + x = 1 - t := by dsimp [t]; ring
    have hcos : cos θ = 1 - t := cos_arccos (by linarith) (by linarith)
    have hθ_pos : 0 < θ := arccos_pos.mpr (by linarith)
    have hθ_le : θ ≤ π / 2 := arccos_le_pi_div_two.mpr (by linarith)
    have hsin_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [pi_pos])
    have hU_trig : (U ℝ ((m - 1 : ℕ) : ℤ)).eval (1 + x) * sin θ = sin ((m : ℝ) * θ) := by
      rw [h1mt_eq, ← hcos]
      have h := U_real_cos θ ((m - 1 : ℕ) : ℤ)
      simp only [Int.cast_natCast] at h
      have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        have hm1_nat : 1 ≤ m := by
          by_contra h0; push Not at h0
          have : (m : ℝ) = 0 := by exact_mod_cast (show m = 0 by omega)
          linarith
        exact_mod_cast (Nat.sub_add_cancel hm1_nat)
      rwa [hm1] at h
    have hratio : (U ℝ ((m - 1 : ℕ) : ℤ)).eval (1 + x) / (m : ℝ) =
        sin ((m : ℝ) * θ) / ((m : ℝ) * sin θ) := by
      have hms_ne : (m : ℝ) * sin θ ≠ 0 := mul_ne_zero (ne_of_gt hm_pos) (ne_of_gt hsin_pos)
      rw [div_eq_div_iff (ne_of_gt hm_pos) hms_ne]
      linear_combination (m : ℝ) * hU_trig
    rw [hratio, show x ^ 2 = t ^ 2 by dsimp [t]; ring]
    by_cases hcase : 2 ≤ (m : ℝ) * θ
    · have hmsin : 5 / 4 < (m : ℝ) * sin θ := by
        have hlin := Real.mul_le_sin (le_of_lt hθ_pos) hθ_le
        have hpi : π < 3.15 := Real.pi_lt_d2
        have h2pi : (5 / 8 : ℝ) < 2 / π := by
          rw [lt_div_iff₀ pi_pos]; linarith
        have h1 : (2 / π) * ((m : ℝ) * θ) ≤ (m : ℝ) * sin θ := by
          have := mul_le_mul_of_nonneg_left hlin (le_of_lt hm_pos)
          linarith
        have h2 : (5 / 8 : ℝ) * 2 < (2 / π) * ((m : ℝ) * θ) := by nlinarith
        linarith
      have hsin4_ge : 2 < ((m : ℝ) * sin θ) ^ 4 := by
        have hsq : (25 / 16 : ℝ) < ((m : ℝ) * sin θ) ^ 2 := by nlinarith
        nlinarith
      have hnum_le1 : sin ((m : ℝ) * θ) ^ 4 ≤ 1 := by
        have h1 := sin_sq_le_one ((m : ℝ) * θ)
        have h0 : 0 ≤ sin ((m : ℝ) * θ) ^ 2 := sq_nonneg _
        nlinarith [show sin ((m : ℝ) * θ) ^ 4 = (sin ((m : ℝ) * θ) ^ 2) ^ 2 by ring]
      have ht_le_sin2 : t ≤ sin θ ^ 2 := by
        have := one_sub_cos_le_sin_sq ⟨le_of_lt hθ_pos, hθ_le⟩
        linarith
      have ht2_le : t ^ 2 ≤ sin θ ^ 4 := by
        have : t ^ 2 ≤ (sin θ ^ 2) ^ 2 := by nlinarith
        linarith [show (sin θ ^ 2) ^ 2 = sin θ ^ 4 by ring]
      have hden_pos : 0 < ((m : ℝ) * sin θ) ^ 4 := by positivity
      rw [div_pow, mul_add, mul_one]
      have hterm1 : sin ((m : ℝ) * θ) ^ 4 / ((m : ℝ) * sin θ) ^ 4 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hden_pos (by norm_num)]
        linarith
      have hterm2 : sin ((m : ℝ) * θ) ^ 4 / ((m : ℝ) * sin θ) ^ 4 * (t ^ 2 / (3 * ε ^ 2)) ≤ 1 / 48 := by
        have h1 : sin ((m : ℝ) * θ) ^ 4 * t ^ 2 ≤ 1 * sin θ ^ 4 :=
          mul_le_mul hnum_le1 ht2_le (sq_nonneg t) (by norm_num)
        have h2 : ((m : ℝ) * sin θ) ^ 4 * (3 * ε ^ 2) = (3 * ε ^ 2 * (m : ℝ) ^ 4) * sin θ ^ 4 := by ring
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hden_pos (by positivity)) (by norm_num), h2]
        have hs4_pos : 0 < sin θ ^ 4 := by positivity
        nlinarith
      linarith
    · push Not at hcase
      exact p14_upper_caseB hε0 hm3 hm4ε2 hθ_pos ht_pos hcos hsin_pos hcase

/-- Effective Putinar degree upper bound for Problem 14 (`∀ ε ∈ (0, 1/2]`):
    `InTruncQM (4 * ⌈2 / √ε⌉) (gP14 ε) fP14` and `4m ≤ 8 / √ε + 4`. -/
theorem p14_upper_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    let m : ℕ := Nat.ceil (2 / Real.sqrt ε)
    InTruncQM (4 * m) (gP14 ε) fP14 ∧
    sosdeg (gP14 ε) fP14 ≤ 4 * m ∧
    (4 * m : ℝ) ≤ 8 / Real.sqrt ε + 4 := by
  intro m
  have hm_ge : 2 / Real.sqrt ε ≤ (m : ℝ) := Nat.le_ceil _
  have hm_pos_nat : 1 ≤ m := by
    have hpos : 0 < (m : ℝ) := lt_of_lt_of_le (div_pos (by norm_num) (Real.sqrt_pos.mpr hε0)) hm_ge
    exact Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hpos; simp at hpos)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos_nat
  have hm_ub : (4 * m : ℝ) ≤ 8 / Real.sqrt ε + 4 := by
    have hlt : (m : ℝ) < 2 / Real.sqrt ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h4 : 4 * (2 / Real.sqrt ε) = 8 / Real.sqrt ε := by ring
    linarith
  set uPoly : ℝ[X] := (U ℝ ((m - 1 : ℕ) : ℤ)).comp (1 + X)
  have hu_deg : uPoly.natDegree ≤ m - 1 := by
    refine le_trans natDegree_comp_le ?_
    have h1 : (1 + X : ℝ[X]).natDegree ≤ 1 :=
      le_trans (natDegree_add_le _ _) (max_le (by simp) (by simp))
    have h2 := Nat.mul_le_mul (natDegree_U_le (m - 1)) h1
    omega
  set c₁ : ℝ := (3 * ε ^ 2 * (m : ℝ) ^ 4)⁻¹
  have hc₁_pos : 0 < c₁ := by positivity
  set s₁ : ℝ[X] := Polynomial.C c₁ * uPoly ^ 4
  have hs₁_sos : IsSOS1 s₁ := by
    have hsq : uPoly ^ 4 = (uPoly ^ 2) ^ 2 := by ring
    rw [show s₁ = Polynomial.C c₁ * (uPoly ^ 2) ^ 2 by dsimp [s₁]; rw [hsq]]
    exact isSOS1_mul (isSOS1_C_nonneg (le_of_lt hc₁_pos)) (isSOS1_sq _)
  have hs₁_deg : s₁.natDegree ≤ 4 * m - 4 := by
    refine le_trans (natDegree_C_mul_le _ _) (le_trans natDegree_pow_le ?_)
    omega
  set r : ℝ[X] := -X - s₁ * (-X ^ 3 - Polynomial.C (3 * ε ^ 2) * X)
  have hr_deg : r.natDegree ≤ 2 * (2 * m) := by
    have hg0 : (-X ^ 3 - Polynomial.C (3 * ε ^ 2) * X : ℝ[X]).natDegree ≤ 3 := by
      refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
      · rw [natDegree_neg, natDegree_X_pow]
      · exact le_trans (natDegree_C_mul_le _ _) (by simp)
    have hmul := natDegree_mul_le (p := s₁) (q := -X ^ 3 - Polynomial.C (3 * ε ^ 2) * X)
    have hsub := natDegree_sub_le (-X : ℝ[X]) (s₁ * (-X ^ 3 - Polynomial.C (3 * ε ^ 2) * X))
    have hnegX : (-X : ℝ[X]).natDegree ≤ 1 := by rw [natDegree_neg]; simp
    change (-X - s₁ * (-X ^ 3 - Polynomial.C (3 * ε ^ 2) * X)).natDegree ≤ 2 * (2 * m)
    omega
  have hr_nonneg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ r.eval x := by
    intro x hx
    have hreval : r.eval x =
        x * (((U ℝ ((m - 1 : ℕ) : ℤ)).eval (1 + x) / (m : ℝ)) ^ 4 * (1 + x ^ 2 / (3 * ε ^ 2)) - 1) := by
      dsimp only [r, s₁, uPoly, c₁]
      simp only [eval_sub, eval_neg, eval_X, eval_mul, eval_pow, eval_C, eval_comp, eval_add, eval_one]
      have hne : 3 * ε ^ 2 * (m : ℝ) ^ 4 ≠ 0 := by positivity
      field_simp [ne_of_gt hε0, ne_of_gt hm_pos]
      ring
    rw [hreval]
    rcases le_total x 0 with hxle | hxge
    · have hle := p14_upper_pointwise hε0 hε1 hm_ge ⟨hx.1, hxle⟩
      nlinarith
    · have hU_ge := U_eval_one_add_ge hm_pos_nat hxge
      have hU_ge_m : (m : ℝ) ≤ (U ℝ ((m - 1 : ℕ) : ℤ)).eval (1 + x) := by
        have hm2 : 0 ≤ (m : ℝ) ^ 2 - 1 := by
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos_nat
          nlinarith
        have hnn : 0 ≤ (m : ℝ) * ((m : ℝ) ^ 2 - 1) / 3 * x := by positivity
        linarith
      have hrat_ge1 : 1 ≤ (U ℝ ((m - 1 : ℕ) : ℤ)).eval (1 + x) / (m : ℝ) := by
        rwa [le_div_iff₀ hm_pos, one_mul]
      have hpow_ge1 : 1 ≤ ((U ℝ ((m - 1 : ℕ) : ℤ)).eval (1 + x) / (m : ℝ)) ^ 4 := by
        have hsq : 1 ≤ ((U ℝ ((m - 1 : ℕ) : ℤ)).eval (1 + x) / (m : ℝ)) ^ 2 := by nlinarith
        nlinarith [show ((U ℝ ((m - 1 : ℕ) : ℤ)).eval (1 + x) / (m : ℝ)) ^ 4 =
          (((U ℝ ((m - 1 : ℕ) : ℤ)).eval (1 + x) / (m : ℝ)) ^ 2) ^ 2 by ring]
      have hfac_ge1 : 1 ≤ 1 + x ^ 2 / (3 * ε ^ 2) := by
        have : 0 ≤ x ^ 2 / (3 * ε ^ 2) := by positivity
        linarith
      exact mul_nonneg hxge (by nlinarith [hpow_ge1, hfac_ge1])
  have hdisk := lukacs_Icc_neg_one_one_inTruncQM_disk hr_deg hr_nonneg
  have hdisk_lift : InTruncQM (4 * m) (gP14 ε) (embedPoly X₀ r) := by
    rcases hdisk with ⟨σ₀, σs, hσ₀, hd₀, hσs, hreq⟩
    have hrew : embedPoly X₀ r = σ₀ + σs ⟨0, by simp [gDisk]⟩ * (1 - X₀ ^ 2 - X₁ ^ 2) := by
      rw [hreq]
      congr 1
      rw [Finset.sum_eq_single ⟨0, by simp [gDisk]⟩]
      · rfl
      · intro i _ hi
        exfalso; apply hi; ext; have := i.2; simp [gDisk] at this; omega
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrew]
    refine inTruncQM_add (inTruncQM_of_isSOS hσ₀ (by omega)) ?_
    exact inTruncQM_gen_mul (gs := gP14 ε) ⟨2, by simp [gP14]⟩ (hσs ⟨0, by simp [gDisk]⟩).1
      (by simpa [gP14, gDisk] using le_trans (hσs ⟨0, by simp [gDisk]⟩).2 (by omega))
  set S1 : Poly2 := embedPoly X₀ s₁
  have hS1_sos : IsSOS S1 := isSOS_embedPoly X₀ hs₁_sos
  have hS1_deg : S1.totalDegree ≤ 4 * m - 4 := by
    have := totalDegree_embedPoly_le X₀ s₁
    have hX : X₀.totalDegree = 1 := by simp [X₀]
    rw [hX, mul_one] at this; exact le_trans this hs₁_deg
  have h2d : fP14 = embedPoly X₀ r +
      S1 * (-X₀ ^ 3 - X₁ - MvPolynomial.C (3 * ε ^ 2) * X₀) + S1 * X₁ := by
    unfold fP14
    simp only [r, S1, embedPoly, map_sub, map_neg, map_mul, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
    ring
  have hg0_deg : (-X₀ ^ 3 - X₁ - MvPolynomial.C (3 * ε ^ 2) * X₀ : Poly2).totalDegree ≤ 3 := by
    have hX0 : X₀.totalDegree = 1 := by simp [X₀]
    have hX1 : X₁.totalDegree = 1 := by simp [X₁]
    refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ (by omega))
      rw [MvPolynomial.totalDegree_neg]
      exact le_trans (MvPolynomial.totalDegree_pow _ _) (by omega)
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C]; omega)
  have hT1_deg : (S1 * (gP14 ε).get ⟨0, by simp [gP14]⟩).totalDegree ≤ 4 * m := by
    change (S1 * (-X₀ ^ 3 - X₁ - MvPolynomial.C (3 * ε ^ 2) * X₀)).totalDegree ≤ 4 * m
    have := MvPolynomial.totalDegree_mul S1 (-X₀ ^ 3 - X₁ - MvPolynomial.C (3 * ε ^ 2) * X₀)
    omega
  have hT2_deg : (S1 * (gP14 ε).get ⟨1, by simp [gP14]⟩).totalDegree ≤ 4 * m := by
    change (S1 * X₁).totalDegree ≤ 4 * m
    have := MvPolynomial.totalDegree_mul S1 X₁
    have hX1 : X₁.totalDegree = 1 := by simp [X₁]
    omega
  have hT1 : InTruncQM (4 * m) (gP14 ε) (S1 * (-X₀ ^ 3 - X₁ - MvPolynomial.C (3 * ε ^ 2) * X₀)) :=
    inTruncQM_gen_mul (gs := gP14 ε) ⟨0, by simp [gP14]⟩ hS1_sos hT1_deg
  have hT2 : InTruncQM (4 * m) (gP14 ε) (S1 * X₁) :=
    inTruncQM_gen_mul (gs := gP14 ε) ⟨1, by simp [gP14]⟩ hS1_sos hT2_deg
  have hmem : InTruncQM (4 * m) (gP14 ε) fP14 := by
    rw [h2d]; exact inTruncQM_add (inTruncQM_add hdisk_lift hT1) hT2
  exact ⟨hmem, sosdeg_le_of_inTruncQM hmem, hm_ub⟩

private theorem isSOS1_deriv_zero_of_eval_zero {s : ℝ[X]} (hs : IsSOS1 s) (h0 : s.eval 0 = 0) :
    (Polynomial.derivative s).eval 0 = 0 := by
  rcases hs with ⟨ps, rfl⟩
  induction ps with
  | nil => simp
  | cons p t ih =>
    simp only [List.map_cons, List.sum_cons, eval_add, eval_pow] at h0 ⊢
    have ht_nn : 0 ≤ (t.map fun q => q ^ 2).sum.eval 0 :=
      isSOS1_eval_nonneg ⟨t, rfl⟩ 0
    have hp0 : p.eval 0 = 0 := by nlinarith [sq_nonneg (p.eval 0)]
    have ht0 : (t.map fun q => q ^ 2).sum.eval 0 = 0 := by linarith [sq_nonneg (p.eval 0)]
    rw [Polynomial.derivative_add, Polynomial.derivative_pow, eval_add, eval_mul, eval_mul,
      eval_pow, hp0]
    simp [ih ht0]

/-- Quantitative Putinar degree lower bound for Problem 14 (`∀ ε ∈ (0, 1/2]`):
    for every `d : ℕ` with `InTruncQM d (gP14 ε) fP14`, `1 / (3 √ε) + 4 ≤ d`. -/
theorem p14_lower_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {d : ℕ} (hd : InTruncQM d (gP14 ε) fP14) :
    1 / (3 * Real.sqrt ε) + 4 ≤ (d : ℝ) := by
  rcases hd with ⟨σ₀, σs, hσ₀, hd₀, hσs, hfeq⟩
  set i0 : Fin (gP14 ε).length := ⟨0, by simp [gP14]⟩
  set i2 : Fin (gP14 ε).length := ⟨2, by simp [gP14]⟩
  set s₀ : ℝ[X] := restrictY0 σ₀
  set s₁ : ℝ[X] := restrictY0 (σs i0)
  set s₃ : ℝ[X] := restrictY0 (σs i2)
  have hs₀_sos : IsSOS1 s₀ := isSOS1_restrictY0 hσ₀
  have hs₁_sos : IsSOS1 s₁ := isSOS1_restrictY0 (hσs i0).1
  have hs₃_sos : IsSOS1 s₃ := isSOS1_restrictY0 (hσs i2).1
  have h1d : -X = s₀ + s₁ * (-X ^ 3 - Polynomial.C (3 * ε ^ 2) * X) + s₃ * (1 - X ^ 2) := by
    have h := congr_arg restrictY0 hfeq
    rw [map_add, map_sum] at h
    set i1 : Fin (gP14 ε).length := ⟨1, by simp [gP14]⟩
    have huniv : (Finset.univ : Finset (Fin (gP14 ε).length)) = {i0, i1, i2} := by
      ext j; fin_cases j <;> simp [i0, i1, i2]
    have hne01 : i0 ≠ i1 := fun heq => by have := congr_arg Fin.val heq; norm_num at this
    have hne02 : i0 ≠ i2 := fun heq => by have := congr_arg Fin.val heq; norm_num at this
    have hne12 : i1 ≠ i2 := fun heq => by have := congr_arg Fin.val heq; norm_num at this
    rw [huniv, Finset.sum_insert (by simp [hne01, hne02]),
      Finset.sum_insert (by simp [hne12]), Finset.sum_singleton] at h
    simpa [fP14, gP14, s₀, s₁, s₃, i0, i1, i2, add_assoc] using h
  have h0_eval := congr_arg (Polynomial.eval 0) h1d
  simp only [eval_neg, eval_X, eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_one,
    zero_pow (by norm_num : 3 ≠ 0), zero_pow two_ne_zero, neg_zero, mul_zero, sub_zero, mul_one] at h0_eval
  have hs0_0 : s₀.eval 0 = 0 := by linarith [isSOS1_eval_nonneg hs₀_sos 0, isSOS1_eval_nonneg hs₃_sos 0]
  have hs3_0 : s₃.eval 0 = 0 := by linarith [isSOS1_eval_nonneg hs₀_sos 0, isSOS1_eval_nonneg hs₃_sos 0]
  have hs0_d0 := isSOS1_deriv_zero_of_eval_zero hs₀_sos hs0_0
  have hs3_d0 := isSOS1_deriv_zero_of_eval_zero hs₃_sos hs3_0
  have hder0 := congr_arg (fun q : ℝ[X] => (Polynomial.derivative q).eval 0) h1d
  simp only [Polynomial.derivative_neg, Polynomial.derivative_X, Polynomial.derivative_add,
    Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_pow,
    Polynomial.derivative_one, eval_neg, eval_one, eval_add,
    eval_mul, eval_sub, eval_pow, eval_C, eval_X, hs0_d0, hs3_d0, hs3_0,
    zero_pow two_ne_zero, zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_mul, neg_zero,
    add_zero, zero_add, sub_zero, mul_one] at hder0
  have hs1_0 : s₁.eval 0 = 1 / (3 * ε ^ 2) := by
    have hne : 3 * ε ^ 2 ≠ 0 := by positivity
    rw [eq_div_iff hne]; linarith
  have hs1_ne : s₁ ≠ 0 := by
    intro h0; rw [h0, eval_zero] at hs1_0
    have : 0 < 1 / (3 * ε ^ 2) := by positivity
    linarith
  have hσ1_ne : σs i0 ≠ 0 := fun h0 => hs1_ne (by simp [s₁, h0])
  have hg0_ne : (-X₀ ^ 3 - X₁ - MvPolynomial.C (3 * ε ^ 2) * X₀ : Poly2) ≠ 0 := by
    intro h0; have := congr_arg (eval2 ![1, 0]) h0
    simp only [eval2_sub, eval2_neg, eval2_pow, eval2_X₀, eval2_X₁, eval2_mul, eval2_C,
      eval2_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
    nlinarith [sq_nonneg ε]
  have hg0_deg : (-X₀ ^ 3 - X₁ - MvPolynomial.C (3 * ε ^ 2) * X₀ : Poly2).totalDegree = 3 := by
    apply le_antisymm
    · have hX0 : X₀.totalDegree = 1 := by simp [X₀]
      have hX1 : X₁.totalDegree = 1 := by simp [X₁]
      refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
      · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ (by omega))
        rw [MvPolynomial.totalDegree_neg]
        exact le_trans (MvPolynomial.totalDegree_pow _ _) (by omega)
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C]; omega)
    · have h := restrictY0_natDegree_le (-X₀ ^ 3 - X₁ - MvPolynomial.C (3 * ε ^ 2) * X₀)
      have h3 : (-X ^ 3 - Polynomial.C (3 * ε ^ 2) * X : ℝ[X]).natDegree = 3 := by
        rw [natDegree_sub_eq_left_of_natDegree_lt]
        · rw [natDegree_neg, natDegree_X_pow]
        · rw [natDegree_neg, natDegree_X_pow]
          exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
      have hreq : restrictY0 (-X₀ ^ 3 - X₁ - MvPolynomial.C (3 * ε ^ 2) * X₀) =
          -X ^ 3 - Polynomial.C (3 * ε ^ 2) * X := by
        rw [map_sub, map_sub, map_neg, map_pow, map_mul, restrictY0_X₀, restrictY0_X₁,
          restrictY0_C, sub_zero]
      rw [hreq, h3] at h
      exact h
  set D : ℕ := s₁.natDegree
  have hD_even : Even D := isSOS1_even_natDegree hs₁_sos
  have hD_le3 : D + 3 ≤ d := by
    have hmul := totalDegree_mul_eq hσ1_ne hg0_ne
    have hle : (σs i0 * (-X₀ ^ 3 - X₁ - MvPolynomial.C (3 * ε ^ 2) * X₀)).totalDegree ≤ d := by
      simpa [gP14, i0] using (hσs i0).2
    have hD_le : D ≤ (σs i0).totalDegree := restrictY0_natDegree_le (σs i0)
    omega
  have hD_le4 : D + 4 ≤ d := by
    by_cases hdeven : Even d
    · rcases hD_even with ⟨a, ha⟩; rcases hdeven with ⟨b, hb⟩; omega
    · by_contra hgt
      have hdeq : d = D + 3 := by omega
      have hcoeff := congr_arg (fun q : ℝ[X] => q.coeff d) h1d
      rw [coeff_add, coeff_add] at hcoeff
      have hc_lhs : (-X : ℝ[X]).coeff d = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_neg, natDegree_X]; omega)
      have hc_s0 : s₀.coeff d = 0 := by
        have hs0_ev := isSOS1_even_natDegree hs₀_sos
        have hs0_le : s₀.natDegree ≤ d := le_trans (restrictY0_natDegree_le σ₀) hd₀
        have hs0_lt : s₀.natDegree < d := by
          rcases hs0_ev with ⟨a, ha⟩; rcases hD_even with ⟨b, hb⟩; omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hs0_lt
      have hc_s3 : (s₃ * (1 - X ^ 2)).coeff d = 0 := by
        by_cases hs30 : s₃ = 0
        · simp [hs30]
        · have h1m_ne : (1 - X ^ 2 : ℝ[X]) ≠ 0 := by
            intro h0; have := congr_arg (Polynomial.eval 0) h0; norm_num at this
          have h1m_deg : (1 - X ^ 2 : ℝ[X]).natDegree = 2 := by
            rw [show (1 - X ^ 2 : ℝ[X]) = -(X ^ 2) + 1 by ring, natDegree_add_eq_left_of_natDegree_lt] <;> simp
          have hdeg_eq : (s₃ * (1 - X ^ 2)).natDegree = s₃.natDegree + 2 := by
            rw [Polynomial.natDegree_mul hs30 h1m_ne, h1m_deg]
          have hdeg_le : (s₃ * (1 - X ^ 2)).natDegree ≤ d := by
            have h := restrictY0_natDegree_le (σs i2 * (1 - X₀ ^ 2 - X₁ ^ 2))
            have h2 : (σs i2 * (1 - X₀ ^ 2 - X₁ ^ 2)).totalDegree ≤ d := by
              simpa [gP14, i2] using (hσs i2).2
            simpa [s₃] using le_trans h h2
          have hs3_ev := isSOS1_even_natDegree hs₃_sos
          have hlt : (s₃ * (1 - X ^ 2)).natDegree < d := by
            rcases hs3_ev with ⟨a, ha⟩; rcases hD_even with ⟨b, hb⟩; omega
          exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      have h1g_ne : (-X ^ 3 - Polynomial.C (3 * ε ^ 2) * X : ℝ[X]) ≠ 0 := by
        intro h0; have := congr_arg (Polynomial.eval 1) h0; norm_num at this; nlinarith [sq_nonneg ε]
      have h1g_deg : (-X ^ 3 - Polynomial.C (3 * ε ^ 2) * X : ℝ[X]).natDegree = 3 := by
        rw [natDegree_sub_eq_left_of_natDegree_lt]
        · rw [natDegree_neg, natDegree_X_pow]
        · rw [natDegree_neg, natDegree_X_pow]
          exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
      have hprod_ne : s₁ * (-X ^ 3 - Polynomial.C (3 * ε ^ 2) * X) ≠ 0 := mul_ne_zero hs1_ne h1g_ne
      have hprod_deg : (s₁ * (-X ^ 3 - Polynomial.C (3 * ε ^ 2) * X)).natDegree = d := by
        rw [Polynomial.natDegree_mul hs1_ne h1g_ne, h1g_deg]; omega
      rw [hc_lhs, hc_s0, hc_s3, zero_add, add_zero, ← hprod_deg] at hcoeff
      exact Polynomial.leadingCoeff_ne_zero.mpr hprod_ne hcoeff.symm
  -- Apply Chebyshev extremal growth on [-1, -ε] evaluated at x₀ = 0
  set p : ℝ[X] := Polynomial.C (8 * ε ^ 2) * s₁ - 1
  have hp_deg : p.natDegree ≤ D :=
    le_trans (natDegree_sub_le _ _) (max_le (natDegree_C_mul_le _ _) (by simp))
  have hp_bnd : ∀ x ∈ Set.Icc (-1 : ℝ) (-ε), |p.eval x| ≤ 1 := by
    intro x hx
    have hs1_nn : 0 ≤ s₁.eval x := isSOS1_eval_nonneg hs₁_sos x
    have hs1_ub : s₁.eval x ≤ 1 / (4 * ε ^ 2) := by
      have hev := congr_arg (Polynomial.eval x) h1d
      simp only [eval_neg, eval_X, eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_one] at hev
      have h0nn : 0 ≤ s₀.eval x := isSOS1_eval_nonneg hs₀_sos x
      have h3nn : 0 ≤ s₃.eval x * (1 - x ^ 2) :=
        mul_nonneg (isSOS1_eval_nonneg hs₃_sos x) (by nlinarith [hx.1, hx.2])
      have hnegx : 0 < -x := by linarith [hx.2]
      have hfac : 4 * ε ^ 2 ≤ x ^ 2 + 3 * ε ^ 2 := by nlinarith [hx.2]
      have hprod : s₁.eval x * (x ^ 2 + 3 * ε ^ 2) ≤ 1 := by
        have : (-x) * (s₁.eval x * (x ^ 2 + 3 * ε ^ 2)) ≤ (-x) * 1 := by nlinarith
        exact le_of_mul_le_mul_left this hnegx
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hpe : p.eval x = 8 * ε ^ 2 * s₁.eval x - 1 := by simp [p]
    rw [hpe, abs_le]
    have hmul_ub : 8 * ε ^ 2 * s₁.eval x ≤ 2 := by
      have := mul_le_mul_of_nonneg_left hs1_ub (show (0 : ℝ) ≤ 8 * ε ^ 2 by positivity)
      have heq : 8 * ε ^ 2 * (1 / (4 * ε ^ 2)) = 2 := by field_simp [ne_of_gt hε0]; ring
      linarith
    constructor <;> nlinarith [show (0 : ℝ) ≤ 8 * ε ^ 2 by positivity]
  have hp_val : cosh (2 * Real.sqrt 2 / 3) < p.eval 0 := by
    have hpe : p.eval 0 = 5 / 3 := by
      simp only [p, eval_sub, eval_mul, eval_C, eval_one, hs1_0]
      field_simp [ne_of_gt hε0]; ring
    rw [hpe]; exact cosh_two_sqrt2_div_three_lt
  have ht_le : (2 * (0 : ℝ) - (-1 : ℝ) - (-ε)) / (-ε - (-1 : ℝ)) ≤ 1 + 4 * ε := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hD_gt := degree_ge_of_chebyshev_growth (a := -1) (b := -ε) (x₀ := 0) (δ := 4 * ε)
    (c := 2 * Real.sqrt 2 / 3) (by linarith) (by linarith) (by positivity) (by positivity)
    ht_le hp_deg hp_bnd hp_val
  have hsimp : 2 * Real.sqrt 2 / 3 / Real.sqrt (2 * (4 * ε)) = 1 / (3 * Real.sqrt ε) := by
    have hsq : Real.sqrt (2 * (4 * ε)) = 2 * Real.sqrt 2 * Real.sqrt ε := by
      rw [show (2 : ℝ) * (4 * ε) = 4 * (2 * ε) by ring, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_mul (by norm_num)]
      ring
    rw [hsq]
    have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hse : Real.sqrt ε ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hε0)
    field_simp [hs2, hse]
  rw [hsimp] at hD_gt
  have hcast : (D : ℝ) + 4 ≤ (d : ℝ) := by exact_mod_cast hD_le4
  linarith

end P14DegreeBounds

/-! ### Section 2: First-Principles BHC Conditioning & Main Theorem 2 (`MainTheorem2Spec`) -/

section P14BHCAndMain2

private theorem p14_zeroSet_eq_singleton (ε : ℝ) :
    zeroSet fP14 (gP14 ε) = {(0 : Fin 2 → ℝ)} := by
  ext z
  simp only [zeroSet, semialgSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hfeas, hf0⟩
    have hz0 : z 0 = 0 := by
      simp only [fP14, eval2_neg, eval2_X₀, neg_eq_zero] at hf0
      exact hf0
    have hg0 : 0 ≤ eval2 z (-X₀ ^ 3 - X₁ - MvPolynomial.C (3 * ε ^ 2) * X₀) :=
      hfeas _ (by simp [gP14])
    have hg1 : 0 ≤ eval2 z X₁ := hfeas _ (by simp [gP14])
    simp only [eval2_sub, eval2_neg, eval2_pow, eval2_X₀, eval2_X₁, eval2_mul, eval2_C, hz0] at hg0 hg1
    have hz1 : z 1 = 0 := by linarith
    ext k; fin_cases k <;> simp [hz0, hz1]
  · rintro rfl
    refine ⟨fun g hg => ?_, by simp [fP14]⟩
    simp only [gP14, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> norm_num [eval2, X₀, X₁]

private theorem p14_polyL1Norm : polyL1Norm fP14 = 1 := by
  have hmon : fP14 = MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) (-1) := by
    ext m
    simp only [fP14, X₀, MvPolynomial.coeff_neg, MvPolynomial.coeff_X, MvPolynomial.coeff_monomial]
    split_ifs <;> simp
  unfold polyL1Norm
  rw [hmon, MvPolynomial.support_monomial]
  simp [MvPolynomial.coeff_monomial]

private theorem p14_grads (ε : ℝ) :
    grad2 fP14 0 = ![-1, 0] ∧
    grad2 ((gP14 ε).get ⟨0, by simp [gP14]⟩) 0 = ![-3 * ε ^ 2, -1] ∧
    grad2 ((gP14 ε).get ⟨1, by simp [gP14]⟩) 0 = ![0, 1] ∧
    eval2 0 ((gP14 ε).get ⟨0, by simp [gP14]⟩) = 0 ∧
    eval2 0 ((gP14 ε).get ⟨1, by simp [gP14]⟩) = 0 ∧
    eval2 0 ((gP14 ε).get ⟨2, by simp [gP14]⟩) = 1 := by
  have hpd_X : ∀ (k j : Fin 2), MvPolynomial.pderiv k (MvPolynomial.X j : Poly2) =
      if j = k then 1 else 0 := fun k j => by
    rw [MvPolynomial.pderiv_X, Pi.single_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext k; fin_cases k <;> simp [grad2, fP14, X₀, hpd_X]
  · ext k; fin_cases k <;>
      simp [grad2, gP14, X₀, X₁, map_sub, map_neg, map_pow, map_mul, hpd_X, eval2]
  · ext k; fin_cases k <;> simp [grad2, gP14, X₁, hpd_X]
  · norm_num [gP14, eval2, X₀, X₁]
  · norm_num [gP14, eval2, X₁]
  · norm_num [gP14, eval2, X₀, X₁]

/-- Exact first-principles BHC margin and conditioning number for Problem 14 (`∀ ε ∈ (0, 1/2]`). -/
theorem p14_bhc_exact {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    bhcMargin fP14 (gP14 ε) = Real.sqrt ((2 + 9 * ε ^ 4 - Real.sqrt (4 + 81 * ε ^ 8)) / 2) ∧
    bhcCond fP14 (gP14 ε) = Real.sqrt ((2 + 9 * ε ^ 4 + Real.sqrt (4 + 81 * ε ^ 8)) / (18 * ε ^ 4)) ∧
    Real.sqrt 2 / (3 * ε ^ 2) ≤ bhcCond fP14 (gP14 ε) ∧
    bhcCond fP14 (gP14 ε) ≤ 2 / (3 * ε ^ 2) := by
  obtain ⟨hgf, hgg0, hgg1, he0, he1, he2⟩ := p14_grads ε
  set i0 : Fin (gP14 ε).length := ⟨0, by simp [gP14]⟩
  set i1 : Fin (gP14 ε).length := ⟨1, by simp [gP14]⟩
  set i2 : Fin (gP14 ε).length := ⟨2, by simp [gP14]⟩
  have hne01 : i0 ≠ i1 := fun h => by have := congr_arg Fin.val h; norm_num at this
  have hne02 : i0 ≠ i2 := fun h => by have := congr_arg Fin.val h; norm_num at this
  have hne12 : i1 ≠ i2 := fun h => by have := congr_arg Fin.val h; norm_num at this
  set J₀ : Finset (Fin (gP14 ε).length) := {i0, i1}
  set lam₀ : Fin (gP14 ε).length → ℝ := fun j => if j = i0 ∨ j = i1 then (3 * ε ^ 2)⁻¹ else 0
  have h3e2_pos : 0 < 3 * ε ^ 2 := by positivity
  have h3e2_ne : 3 * ε ^ 2 ≠ 0 := ne_of_gt h3e2_pos
  have hadm_iff : ∀ J lam, IsAdmissibleWith fP14 (gP14 ε) 0 J lam ↔ J = J₀ ∧ lam = lam₀ := by
    intro J lam
    constructor
    · rintro ⟨hact, _, _, hout, hkkt⟩
      have hi2_not : i2 ∉ J := fun hi2 => by have := hact i2 hi2; linarith
      have hsub : J ⊆ {i0, i1} := fun j hj => by
        fin_cases j
        · exact Finset.mem_insert_self i0 _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self i1)
        · exact absurd hj hi2_not
      have hsum_eq : ∀ k : Fin 2, ∑ j ∈ J, lam j * grad2 ((gP14 ε).get j) 0 k =
          lam i0 * grad2 ((gP14 ε).get i0) 0 k + lam i1 * grad2 ((gP14 ε).get i1) 0 k := fun k => by
        rw [Finset.sum_subset hsub (fun j _ hj => by simp [hout j hj]), Finset.sum_pair hne01]
      have hk0 := hkkt 0
      have hk1 := hkkt 1
      rw [hgf, hsum_eq 0, hgg0, hgg1] at hk0
      rw [hgf, hsum_eq 1, hgg0, hgg1] at hk1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
        mul_one, add_zero] at hk0 hk1
      have hlam0 : lam i0 = (3 * ε ^ 2)⁻¹ := by
        apply mul_left_cancel₀ h3e2_ne
        rw [mul_inv_cancel₀ h3e2_ne]; linarith
      have hlam1 : lam i1 = (3 * ε ^ 2)⁻¹ := by linarith
      have hinv_pos : (0 : ℝ) < (3 * ε ^ 2)⁻¹ := inv_pos.mpr h3e2_pos
      have hi0_in : i0 ∈ J := by
        by_contra h0; have := hout i0 h0; linarith
      have hi1_in : i1 ∈ J := by
        by_contra h1; have := hout i1 h1; linarith
      have hJeq : J = J₀ := by
        ext j; fin_cases j
        · simp [J₀, hi0_in, i0]
        · simp [J₀, hi1_in, i1]
        · simp [J₀, hi2_not, i2, hne02.symm, hne12.symm]
      have hlam_eq : lam = lam₀ := by
        funext j; fin_cases j
        · simp [lam₀, hlam0, i0]
        · simp [lam₀, hlam1, i1]
        · simp [lam₀, hout i2 hi2_not, i2, hne02.symm, hne12.symm]
      exact ⟨hJeq, hlam_eq⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro j hj; simp [J₀] at hj; rcases hj with rfl | rfl <;> assumption
      · intro u hu j hj
        have h0 := hu 0; have h1 := hu 1
        simp only [J₀, Finset.sum_pair hne01, hgg0, hgg1, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, mul_one, add_zero] at h0 h1
        have hu0 : u i0 = 0 := by
          have : u i0 * (3 * ε ^ 2) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_right h3e2_ne
        have hu1 : u i1 = 0 := by linarith
        simp [J₀] at hj; rcases hj with rfl | rfl <;> assumption
      · intro j hj; simp [J₀] at hj
        rcases hj with rfl | rfl <;> (simp [lam₀]; positivity)
      · intro j hj; simp [J₀] at hj; simp [lam₀, hj.1, hj.2]
      · intro k
        simp only [J₀, Finset.sum_pair hne01, hgf, hgg0, hgg1, lam₀, true_or, or_true, ↓reduceIte]
        fin_cases k
        · change (-1 : ℝ) = (3 * ε ^ 2)⁻¹ * (-3 * ε ^ 2) + (3 * ε ^ 2)⁻¹ * 0
          field_simp [h3e2_ne]; ring
        · change (0 : ℝ) = (3 * ε ^ 2)⁻¹ * (-1) + (3 * ε ^ 2)⁻¹ * 1
          ring
  have hslack : betaSlack (gP14 ε) 0 = (1 : EReal) := by
    unfold betaSlack
    refine sInf_ereal_eq_coe ⟨i2, by linarith, by rw [he2]⟩ ?_
    rintro r ⟨i, hi_ne, rfl⟩
    fin_cases i
    · exact absurd he0 hi_ne
    · exact absurd he1 hi_ne
    · rw [he2]
  have hSC : betaSC fP14 (gP14 ε) J₀ lam₀ = (((3 * ε ^ 2)⁻¹ : ℝ) : EReal) := by
    unfold betaSC
    refine sInf_ereal_eq_coe ⟨i0, by simp [J₀], by simp [lam₀, p14_polyL1Norm]⟩ ?_
    rintro r ⟨j, hj, rfl⟩
    simp [J₀] at hj
    rcases hj with rfl | rfl <;> simp [lam₀, p14_polyL1Norm]
  have hSOSC : betaSOSC fP14 (gP14 ε) 0 J₀ lam₀ = ⊤ := by
    unfold betaSOSC
    have hemp : { r : EReal | ∃ w : Fin 2 → ℝ, norm2Sq w = 1 ∧
        (∀ j ∈ J₀, dot2 (grad2 ((gP14 ε).get j) 0) w = 0) ∧
        r = ((hessQuad (lagrangian fP14 (gP14 ε) J₀ lam₀) 0 w / polyL1Norm fP14 : ℝ) : EReal) } = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨w, hw1, horth, _⟩
      have h0 := horth i0 (by simp [J₀])
      have h1 := horth i1 (by simp [J₀])
      simp only [dot2, hgg0, hgg1, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, one_mul, zero_add] at h0 h1
      have hw0 : w 0 = 0 := by
        have : 3 * ε ^ 2 * w 0 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left h3e2_ne
      simp only [norm2Sq, hw0, h1, zero_pow two_ne_zero, add_zero] at hw1
      norm_num at hw1
    rw [hemp, _root_.sInf_empty]
  set R : ℝ := Real.sqrt (4 + 81 * ε ^ 8)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = 4 + 81 * ε ^ 8 := Real.sq_sqrt (by positivity)
  set mval : ℝ := Real.sqrt ((2 + 9 * ε ^ 4 - R) / 2)
  have hrad_pos : 0 < (2 + 9 * ε ^ 4 - R) / 2 := by
    have hlt : R < 2 + 9 * ε ^ 4 := by
      rw [Real.sqrt_lt' (by positivity)]; nlinarith [pow_pos hε0 4]
    linarith
  have hmval_pos : 0 < mval := Real.sqrt_pos.mpr hrad_pos
  have hmval_le1 : mval ≤ 1 := by
    rw [Real.sqrt_le_one]
    have hge : 9 * ε ^ 4 ≤ R := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  have hLICQ : betaLICQ (gP14 ε) 0 J₀ = (mval : EReal) := by
    unfold betaLICQ
    refine sInf_ereal_eq_coe ?_ ?_
    · set t : ℝ := -(9 * ε ^ 4) / R
      have ht2_lt : t ^ 2 < 1 := by
        rw [div_pow, div_lt_one (sq_pos_of_pos hR_pos), hR_sq]; ring_nf; linarith
      have h1pt : 0 ≤ (1 + t) / 2 := by nlinarith [sq_nonneg (t + 1)]
      have h1mt : 0 ≤ (1 - t) / 2 := by nlinarith [sq_nonneg (t - 1)]
      set u0 : ℝ := Real.sqrt ((1 + t) / 2)
      set u1 : ℝ := Real.sqrt ((1 - t) / 2)
      let u : Fin (gP14 ε).length → ℝ := fun j => if j = i0 then u0 else if j = i1 then u1 else 0
      refine ⟨u, ?_, ?_⟩
      · simp only [J₀, Finset.sum_pair hne01, u, ↓reduceIte, hne01.symm]
        rw [Real.sq_sqrt h1pt, Real.sq_sqrt h1mt]; ring
      · dsimp only [mval]; congr 1; congr 1
        simp only [norm2Sq, J₀, Finset.sum_pair hne01, hgg0, hgg1, u, ↓reduceIte, hne01.symm,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, mul_one,
          add_zero]
        have hu0sq : u0 ^ 2 = (1 + t) / 2 := Real.sq_sqrt h1pt
        have hu1sq : u1 ^ 2 = (1 - t) / 2 := Real.sq_sqrt h1mt
        have h2u0u1 : 2 * u0 * u1 = 2 / R := by
          have hprod : u0 * u1 = Real.sqrt ((1 - t ^ 2) / 4) := by
            rw [← Real.sqrt_mul h1pt]; congr 1; ring
          have h1mt2 : (1 - t ^ 2) / 4 = (1 / R) ^ 2 := by
            dsimp [t]; field_simp [ne_of_gt hR_pos]; linarith [hR_sq]
          rw [mul_assoc, hprod, h1mt2, Real.sqrt_sq (by positivity)]; ring
        have hquad : (u0 * (-3 * ε ^ 2)) ^ 2 + (u0 * -1 + u1) ^ 2 =
            (2 + 9 * ε ^ 4) / 2 + 9 * ε ^ 4 / 2 * (u0 ^ 2 - u1 ^ 2) - 2 * u0 * u1 := by
          have hu_sum : u0 ^ 2 + u1 ^ 2 = 1 := by linarith
          linear_combination ((2 + 9 * ε ^ 4) / 2) * hu_sum
        rw [hquad, hu0sq, hu1sq, h2u0u1]
        dsimp [t]; field_simp [ne_of_gt hR_pos]; linarith [hR_sq]
    · rintro r ⟨u, hu1, rfl⟩
      rw [EReal.coe_le_coe_iff]
      apply Real.sqrt_le_sqrt
      simp only [J₀, Finset.sum_pair hne01] at hu1
      simp only [norm2Sq, J₀, Finset.sum_pair hne01, hgg0, hgg1, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, mul_one, add_zero]
      set t : ℝ := u i0 ^ 2 - u i1 ^ 2
      set s : ℝ := 2 * u i0 * u i1
      have hts : t ^ 2 + s ^ 2 = 1 := by
        dsimp [t, s]; linear_combination (u i0 ^ 2 + u i1 ^ 2 + 1) * hu1
      have hcs : (9 * ε ^ 4 / 2 * t - s) ^ 2 ≤ (R / 2) ^ 2 := by
        have h1 : (9 * ε ^ 4 / 2 * t - s) ^ 2 + (9 * ε ^ 4 / 2 * s + t) ^ 2 =
            ((9 * ε ^ 4 / 2) ^ 2 + 1) * (t ^ 2 + s ^ 2) := by ring
        rw [hts, mul_one] at h1
        have h2 : (R / 2) ^ 2 = (9 * ε ^ 4 / 2) ^ 2 + 1 := by rw [div_pow, hR_sq]; ring
        nlinarith [sq_nonneg (9 * ε ^ 4 / 2 * s + t)]
      have hlb : -(R / 2) ≤ 9 * ε ^ 4 / 2 * t - s := by nlinarith [hR_pos]
      have hquad : (u i0 * (-3 * ε ^ 2)) ^ 2 + (u i0 * -1 + u i1) ^ 2 =
          (2 + 9 * ε ^ 4) / 2 + (9 * ε ^ 4 / 2 * t - s) := by
        dsimp [t, s]; linear_combination ((2 + 9 * ε ^ 4) / 2) * hu1
      linarith
  have hbetaPair : betaPair fP14 (gP14 ε) 0 J₀ lam₀ = (mval : EReal) := by
    unfold betaPair
    rw [hLICQ, hSC, hSOSC, hslack, min_top_left]
    have h1le_sc : (1 : ℝ) ≤ (3 * ε ^ 2)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) h3e2_pos]; nlinarith
    have hmin1 : min (((3 * ε ^ 2)⁻¹ : ℝ) : EReal) (1 : EReal) = (1 : EReal) :=
      min_eq_right (EReal.coe_le_coe_iff.mpr h1le_sc)
    rw [hmin1]
    exact min_eq_left (EReal.coe_le_coe_iff.mpr hmval_le1)
  have hpoint : bhcPointMargin fP14 (gP14 ε) 0 = (mval : EReal) := by
    unfold bhcPointMargin
    have hex : ∃ J lam, IsAdmissibleWith fP14 (gP14 ε) 0 J lam :=
      ⟨J₀, lam₀, (hadm_iff J₀ lam₀).mpr ⟨rfl, rfl⟩⟩
    simp only [hex, ↓reduceIte]
    have hset : { r : EReal | ∃ J lam, IsAdmissibleWith fP14 (gP14 ε) 0 J lam ∧
        r = betaPair fP14 (gP14 ε) 0 J lam } = {(mval : EReal)} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨J, lam, hadm, rfl⟩
        rcases (hadm_iff J lam).mp hadm with ⟨rfl, rfl⟩
        exact hbetaPair
      · rintro rfl; exact ⟨J₀, lam₀, (hadm_iff J₀ lam₀).mpr ⟨rfl, rfl⟩, hbetaPair.symm⟩
    rw [hset, csSup_singleton]
  have hmarginER : bhcMarginEReal fP14 (gP14 ε) = (mval : EReal) := by
    unfold bhcMarginEReal
    have hset : { r : EReal | ∃ z ∈ zeroSet fP14 (gP14 ε), r = bhcPointMargin fP14 (gP14 ε) z } =
        {(mval : EReal)} := by
      rw [p14_zeroSet_eq_singleton]
      ext r; simp [hpoint]
    rw [hset, csInf_singleton]
    exact min_eq_right (EReal.coe_le_coe_iff.mpr hmval_le1)
  have hmargin : bhcMargin fP14 (gP14 ε) = mval := by
    unfold bhcMargin; rw [hmarginER, EReal.toReal_coe]
  have hcond : bhcCond fP14 (gP14 ε) =
      Real.sqrt ((2 + 9 * ε ^ 4 + R) / (18 * ε ^ 4)) := by
    unfold bhcCond; rw [hmargin]
    have hprod : mval * Real.sqrt ((2 + 9 * ε ^ 4 + R) / (18 * ε ^ 4)) = 1 := by
      rw [← Real.sqrt_mul (le_of_lt hrad_pos)]
      have hmul : (2 + 9 * ε ^ 4 - R) / 2 * ((2 + 9 * ε ^ 4 + R) / (18 * ε ^ 4)) = 1 := by
        have hne : 18 * ε ^ 4 ≠ 0 := by positivity
        field_simp [hne]; linarith [hR_sq]
      rw [hmul, Real.sqrt_one]
    exact inv_eq_of_mul_eq_one_right hprod
  have hcond_lb : Real.sqrt 2 / (3 * ε ^ 2) ≤ bhcCond fP14 (gP14 ε) := by
    rw [hcond]
    have hsq_eq : Real.sqrt 2 / (3 * ε ^ 2) = Real.sqrt (4 / (18 * ε ^ 4)) := by
      rw [Real.sqrt_div (by norm_num)]
      have hden : Real.sqrt (18 * ε ^ 4) = 3 * Real.sqrt 2 * ε ^ 2 := by
        rw [show (18 * ε ^ 4 : ℝ) = (3 * ε ^ 2) ^ 2 * 2 by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
      rw [hden, show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [hs2, ne_of_gt hε0]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hsq_eq]
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff_of_pos_right (by positivity)]
    have hR2 : 2 ≤ R := Real.le_sqrt_of_sq_le (by linarith [pow_nonneg (le_of_lt hε0) 8])
    linarith [pow_nonneg (le_of_lt hε0) 4]
  have hcond_ub : bhcCond fP14 (gP14 ε) ≤ 2 / (3 * ε ^ 2) := by
    rw [hcond]
    have hsq_eq : 2 / (3 * ε ^ 2) = Real.sqrt (8 / (18 * ε ^ 4)) := by
      rw [show (8 : ℝ) / (18 * ε ^ 4) = (2 / (3 * ε ^ 2)) ^ 2 by field_simp [ne_of_gt hε0]; ring,
        Real.sqrt_sq (by positivity)]
    rw [hsq_eq]
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff_of_pos_right (by positivity)]
    have hR_le : R ≤ 2 + 9 * ε ^ 4 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [pow_nonneg (le_of_lt hε0) 4]⟩
    have he2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
    have he4 : ε ^ 4 ≤ 1 / 16 := by nlinarith [show ε ^ 4 = (ε ^ 2) ^ 2 by ring]
    linarith
  exact ⟨hmargin, hcond, hcond_lb, hcond_ub⟩

/-- **Main Theorem 2 (`MainTheorem2Spec`):** Complete two-sided `Θ(κ_BHC^{1/4})` resolution of
    Conjecture 3 for LICQ degeneration (Problem 14, `arXiv:2612.07255v1`) on all `ε ∈ (0, 1/2]`. -/
theorem mainTheorem2_proved : MainTheorem2Spec := by
  intro ε hε0 hε1
  obtain ⟨hmem, hsos_ub, h4m_ub⟩ := p14_upper_bound hε0 hε1
  have hlb : ∀ d : ℕ, InTruncQM d (gP14 ε) fP14 → 1 / (3 * Real.sqrt ε) + 4 ≤ (d : ℝ) :=
    fun _ hd => p14_lower_bound hε0 hε1 hd
  have hsos_lb : 1 / (3 * Real.sqrt ε) + 4 ≤ (sosdeg (gP14 ε) fP14 : ℝ) :=
    le_sosdeg_of_forall_inTruncQM ⟨_, hmem⟩ hlb
  obtain ⟨hmarg, hcond, hclb, hcub⟩ := p14_bhc_exact hε0 hε1
  have hsqε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hκ4_lb : 8 / Real.sqrt ε ≤ 10 * Real.sqrt (Real.sqrt (bhcCond fP14 (gP14 ε))) := by
    have h1 : Real.sqrt (Real.sqrt (Real.sqrt 2 / (3 * ε ^ 2))) ≤
        Real.sqrt (Real.sqrt (bhcCond fP14 (gP14 ε))) :=
      Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hclb)
    have h2 : (4 / 5 : ℝ) / Real.sqrt ε ≤ Real.sqrt (Real.sqrt (Real.sqrt 2 / (3 * ε ^ 2))) := by
      have hsq1 : (16 / 25 : ℝ) / ε ≤ Real.sqrt (Real.sqrt 2 / (3 * ε ^ 2)) := by
        rw [Real.le_sqrt (by positivity) (by positivity), div_pow]
        have hconst : (256 / 625 : ℝ) ≤ Real.sqrt 2 / 3 := by
          rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
          have hs2 : (768 / 625 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
          linarith
        have hmul := mul_le_mul_of_nonneg_right hconst (show (0 : ℝ) ≤ (ε ^ 2)⁻¹ by positivity)
        have hl : (16 / 25 : ℝ) ^ 2 / ε ^ 2 = (256 / 625 : ℝ) * (ε ^ 2)⁻¹ := by ring
        have hr : Real.sqrt 2 / (3 * ε ^ 2) = Real.sqrt 2 / 3 * (ε ^ 2)⁻¹ := by ring
        linarith
      rw [Real.le_sqrt (by positivity) (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (le_of_lt hε0)]
      linarith
    have h10 : 10 * ((4 / 5 : ℝ) / Real.sqrt ε) = 8 / Real.sqrt ε := by ring
    linarith
  have hκ4_ub : Real.sqrt (Real.sqrt (bhcCond fP14 (gP14 ε))) ≤ 1 / Real.sqrt ε := by
    have h1 : bhcCond fP14 (gP14 ε) ≤ 1 / ε ^ 2 := by
      have : 2 / (3 * ε ^ 2) ≤ 1 / ε ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_pos_of_pos hε0]
      linarith
    have h2 : Real.sqrt (bhcCond fP14 (gP14 ε)) ≤ 1 / ε := by
      calc Real.sqrt (bhcCond fP14 (gP14 ε)) ≤ Real.sqrt (1 / ε ^ 2) := Real.sqrt_le_sqrt h1
        _ = 1 / ε := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq (le_of_lt hε0)]
    calc Real.sqrt (Real.sqrt (bhcCond fP14 (gP14 ε))) ≤ Real.sqrt (1 / ε) := Real.sqrt_le_sqrt h2
      _ = 1 / Real.sqrt ε := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  refine ⟨hmem, hsos_ub, h4m_ub, hlb, hsos_lb, hmarg, hcond, hclb, hcub, by linarith, ?_⟩
  intro d hd
  have hdl := hlb d hd
  have h3eq : (1 / 3 : ℝ) * (1 / Real.sqrt ε) = 1 / (3 * Real.sqrt ε) := by ring
  linarith

/-- Concrete Problem 14 non-vacuity witnesses (`NV3`) at `ε = 1/2`. -/
theorem nv3_p14_proved :
    InTruncQM 12 (gP14 (1 / 2)) fP14 ∧
    ¬ InTruncQM 4 (gP14 (1 / 2)) fP14 ∧
    0 < bhcCond fP14 (gP14 (1 / 2)) := by
  have h := mainTheorem2_proved (1 / 2) (by norm_num) le_rfl
  have hceil : Nat.ceil (2 / Real.sqrt (1 / 2 : ℝ)) = 3 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    have hval : 2 / Real.sqrt (1 / 2 : ℝ) = 2 * Real.sqrt 2 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
      have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [hs2]
    rw [hval]
    have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2_le : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    constructor
    · change (2 : ℝ) < 2 * Real.sqrt 2; linarith
    · change 2 * Real.sqrt 2 ≤ (3 : ℝ); linarith
  have h12 : InTruncQM 12 (gP14 (1 / 2)) fP14 := by
    have hm := h.1
    rwa [hceil] at hm
  have hnot4 : ¬ InTruncQM 4 (gP14 (1 / 2)) fP14 := by
    intro h4
    have hlb := h.2.2.2.1 4 h4
    have hs2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    norm_num at hlb
    linarith
  have hcond_pos : 0 < bhcCond fP14 (gP14 (1 / 2)) := by
    have hlb := h.2.2.2.2.2.2.2.1
    have hpos : (0 : ℝ) < Real.sqrt 2 / (3 * (1 / 2 : ℝ) ^ 2) := by positivity
    linarith
  exact ⟨h12, hnot4, hcond_pos⟩

end P14BHCAndMain2

end PutinarDegree

end
