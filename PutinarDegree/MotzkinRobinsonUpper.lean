module

public import PutinarDegree.Chebyshev
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Putinar Degree Bounds — Module 6: Unified `k = 1` SOS & Six-Family Upper Bounds
(`PutinarDegree/MotzkinRobinsonUpper.lean`)

Provides the unified `k = 1` worst-case SOS trigonometric reduction, Robinson 1-line reduction,
universal disk-to-square scaling lift, and all six `O(ε⁻¹) = O(κ_BHC^{1/4})` upper bounds for
`P10(a)-(c)` (Motzkin) and `P11(a)-(c)` (Robinson) on `arXiv:2612.07255v1` (Baldi–Kočvara).
Imported by `PutinarDegree/MotzkinRobinson.lean` to assemble `MainTheorem3ASpec` and `NV4`.
-/

@[expose] public section

namespace PutinarDegree

open Finset Polynomial Polynomial.Chebyshev Real

section MotzkinRobinsonUpper

private theorem natDegree_T_le : ∀ n : ℕ, (T ℝ n).natDegree ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp
    · have hrec := T_add_two ℝ (k : ℤ)
      have ha : ((k : ℤ) + 2 : ℤ) = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
      have hb : ((k : ℤ) + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [ha, hb] at hrec; rw [hrec]
      refine le_trans (natDegree_sub_le _ _) (max_le ?_ (le_trans (ih k (by omega)) (by omega)))
      have h2X : (2 * X : ℝ[X]).natDegree ≤ 1 := by
        rw [show (2 * X : ℝ[X]) = Polynomial.C 2 * X by rw [map_ofNat]]
        exact le_trans (natDegree_C_mul_le _ _) (by simp)
      have hmul := natDegree_mul_le (p := (2 * X : ℝ[X])) (q := T ℝ (k + 1 : ℕ))
      have ih1 := ih (k + 1) (by omega)
      omega

private theorem T_odd_eval_neg (k : ℕ) (s : ℝ) :
    (T ℝ (2 * k + 1 : ℕ)).eval (-s) = -(T ℝ (2 * k + 1 : ℕ)).eval s := by
  have heq : (T ℝ (2 * k + 1 : ℕ)).comp (-X) = -(T ℝ (2 * k + 1 : ℕ)) := by
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_infinite_isRoot _
    refine (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono ?_
    intro x hx
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, sub_neg_eq_add, eval_add, eval_comp,
      eval_neg, eval_X]
    set t := arccos x
    have hcos : cos t = x := cos_arccos (le_of_lt hx.1) (le_of_lt hx.2)
    have hneg : cos (π - t) = -x := by rw [cos_pi_sub, hcos]
    rw [← hneg, ← hcos, T_real_cos, T_real_cos, Int.cast_natCast]
    have harg : ((2 * k + 1 : ℕ) : ℝ) * (π - t) =
        ((2 * k + 1 : ℕ) : ℝ) * π - ((2 * k + 1 : ℕ) : ℝ) * t := by ring
    rw [harg, cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
    have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hpow]; ring
  have h := congr_arg (Polynomial.eval s) heq
  rw [eval_comp, eval_neg, eval_X, eval_neg] at h
  exact h

/-- Degree-`k` polynomial `Q_k(u)` satisfying `sin φ * Q_k(sin² φ) = sin((2k + 1) φ)`. -/
noncomputable def chebSinPoly (k : ℕ) : ℝ[X] :=
  Polynomial.C ((-1 : ℝ) ^ k) * oddPart (T ℝ (2 * k + 1 : ℕ))

theorem chebSinPoly_natDegree_le (k : ℕ) : (chebSinPoly k).natDegree ≤ k := by
  unfold chebSinPoly
  refine le_trans (natDegree_C_mul_le _ _) ?_
  exact oddPart_natDegree_le_of_odd _ (natDegree_T_le (2 * k + 1))

theorem chebSinPoly_eval_sin_sq (k : ℕ) (φ : ℝ) :
    sin φ * (chebSinPoly k).eval (sin φ ^ 2) = sin (((2 * k + 1 : ℕ) : ℝ) * φ) := by
  have h1 := eval_eq_evenPart_add_oddPart (T ℝ (2 * k + 1 : ℕ)) (sin φ)
  have h2 := eval_eq_evenPart_add_oddPart (T ℝ (2 * k + 1 : ℕ)) (-sin φ)
  rw [neg_sq, T_odd_eval_neg k (sin φ)] at h2
  have hodd : sin φ * (oddPart (T ℝ (2 * k + 1 : ℕ))).eval (sin φ ^ 2) =
      (T ℝ (2 * k + 1 : ℕ)).eval (sin φ) := by linarith
  have hT : (T ℝ (2 * k + 1 : ℕ)).eval (sin φ) =
      (-1 : ℝ) ^ k * sin (((2 * k + 1 : ℕ) : ℝ) * φ) := by
    rw [← cos_pi_div_two_sub φ, T_real_cos, Int.cast_natCast]
    have harg : ((2 * k + 1 : ℕ) : ℝ) * (π / 2 - φ) =
        (k : ℝ) * π + (π / 2 - ((2 * k + 1 : ℕ) : ℝ) * φ) := by push_cast; ring
    rw [harg, cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, cos_pi_div_two_sub]
    ring
  unfold chebSinPoly
  rw [eval_mul, eval_C]
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hlhs : sin φ * ((-1 : ℝ) ^ k * (oddPart (T ℝ (2 * k + 1 : ℕ))).eval (sin φ ^ 2)) =
      (-1 : ℝ) ^ k * (sin φ * (oddPart (T ℝ (2 * k + 1 : ℕ))).eval (sin φ ^ 2)) := by ring
  rw [hlhs, hodd, hT]
  linear_combination sin (((2 * k + 1 : ℕ) : ℝ) * φ) * hsq

private theorem poly_eval_zero_nonneg_of_Ioc {p : ℝ[X]}
    (h : ∀ r ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ p.eval r) : 0 ≤ p.eval 0 := by
  by_contra hlt; push Not at hlt
  have hev := p.continuous.continuousAt.eventually (gt_mem_nhds hlt)
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hb⟩
  set r : ℝ := min (1 / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ)
  have hr_le1 : r ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hr_dist : dist r 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  linarith [h r ⟨hr_pos, hr_le1⟩, hb hr_dist]

/-- **Unified `k = 1` worst-case inequality (`[M1](a)`):**
    For every `k ≥ 1`, `φ ∈ (0, π / 2]` with `t = sin² φ / sin²(π / (2(2k+1))) ≤ 3/2`,
    `t² (3 - 2t) ≤ sin⁴((2k + 1) φ)`. -/
theorem motzkin_all_k_trig_ineq {k : ℕ} (hk : 1 ≤ k) {φ : ℝ}
    (hφ : φ ∈ Set.Ioc 0 (π / 2))
    (ht_le : sin φ ^ 2 / sin (π / (2 * ((2 * k + 1 : ℕ) : ℝ))) ^ 2 ≤ 3 / 2) :
    let s0 : ℝ := sin (π / (2 * ((2 * k + 1 : ℕ) : ℝ))) ^ 2
    let t : ℝ := sin φ ^ 2 / s0
    t ^ 2 * (3 - 2 * t) ≤ sin (((2 * k + 1 : ℕ) : ℝ) * φ) ^ 4 := by
  intro s0 t
  set αk : ℝ := π / (2 * ((2 * k + 1 : ℕ) : ℝ))
  set α1 : ℝ := π / 6
  have h2k1_ge3 : (3 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ 2 * k + 1 by omega)
  have hαk_pos : 0 < αk := by dsimp [αk]; positivity
  have hαk_le : αk ≤ α1 := by
    dsimp [αk, α1]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [pi_pos]
  have hα1_lt : α1 < π / 2 := by dsimp [α1]; linarith [pi_pos]
  have hsαk_pos : 0 < sin αk := sin_pos_of_pos_of_lt_pi hαk_pos (by linarith [pi_pos])
  have hsα1_eq : sin α1 = 1 / 2 := Real.sin_pi_div_six
  have hs0_pos : 0 < s0 := sq_pos_of_pos hsαk_pos
  have hsφ_pos : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, pi_pos])
  set y : ℝ := φ / αk
  have hy_pos : 0 < y := div_pos hφ.1 hαk_pos
  have hyαk : y * αk = φ := div_mul_cancel₀ φ (ne_of_gt hαk_pos)
  have h3yα1 : 3 * (y * α1) = ((2 * k + 1 : ℕ) : ℝ) * φ := by
    dsimp [y, αk, α1]; field_simp [ne_of_gt pi_pos]; ring
  set u1 : ℝ := sin (y * α1) ^ 2
  set t1 : ℝ := 4 * u1
  have hk1_base : t1 ^ 2 * (3 - 2 * t1) ≤ sin (3 * (y * α1)) ^ 4 := by
    have hsin3 : sin (3 * (y * α1)) = sin (y * α1) * (3 - 4 * u1) := by
      have h := Real.sin_three_mul (y * α1)
      dsimp [u1]; linarith
    have hpow4 : sin (3 * (y * α1)) ^ 4 = u1 ^ 2 * (3 - 4 * u1) ^ 4 := by
      rw [hsin3]; dsimp [u1]; ring
    rw [hpow4]
    have hident : u1 ^ 2 * (3 - 4 * u1) ^ 4 - t1 ^ 2 * (3 - 2 * t1) =
        u1 ^ 2 * (4 * u1 - 1) ^ 2 * ((4 * u1 - 5) ^ 2 + 8) := by dsimp [t1]; ring
    have hnn : 0 ≤ u1 ^ 2 * (4 * u1 - 1) ^ 2 * ((4 * u1 - 5) ^ 2 + 8) := by positivity
    linarith
  rw [← h3yα1]
  have ht_eq : t = (sin (y * αk) / sin αk) ^ 2 := by dsimp [t, s0]; rw [hyαk, div_pow]
  have ht1_eq : t1 = (sin (y * α1) / sin α1) ^ 2 := by
    dsimp [t1, u1]; rw [hsα1_eq]; ring
  have hα1_pos : 0 < α1 := div_pos pi_pos (by norm_num)
  rcases le_or_gt y 1 with hy1 | hy1
  · have hcmp := sin_div_sin_le_of_y_le_one hαk_pos hαk_le hα1_lt hy_pos hy1
    have hle1 : sin (y * α1) / sin α1 ≤ 1 := by
      rw [div_le_one (by rw [hsα1_eq]; norm_num)]
      have hyα1_le : y * α1 ≤ α1 := mul_le_of_le_one_left (le_of_lt hα1_pos) hy1
      exact Real.strictMonoOn_sin.monotoneOn
        (Set.mem_Icc.mpr ⟨by linarith [mul_pos hy_pos hα1_pos, pi_pos], le_trans hyα1_le (le_of_lt hα1_lt)⟩)
        (Set.mem_Icc.mpr ⟨by linarith [pi_pos], le_of_lt hα1_lt⟩) hyα1_le
    have hnn_k : 0 ≤ sin (y * αk) / sin αk := by rw [hyαk]; positivity
    have hnn_1 : 0 ≤ sin (y * α1) / sin α1 := le_trans hnn_k hcmp
    have ht_le_t1 : t ≤ t1 := by rw [ht_eq, ht1_eq]; exact sq_le_sq' (by linarith) hcmp
    have ht1_le1 : t1 ≤ 1 := by
      rw [ht1_eq]
      have := mul_le_mul hle1 hle1 hnn_1 (by norm_num)
      linarith [sq (sin (y * α1) / sin α1)]
    have ht_nn : 0 ≤ t := by rw [ht_eq]; positivity
    have ht1_nn : 0 ≤ t1 := le_trans ht_nn ht_le_t1
    have hmono : t ^ 2 * (3 - 2 * t) ≤ t1 ^ 2 * (3 - 2 * t1) := by
      have hdiff : t1 ^ 2 * (3 - 2 * t1) - t ^ 2 * (3 - 2 * t) =
          (t1 - t) * (2 * t1 * (1 - t1) + 2 * t * (1 - t) + t1 * (1 - t) + t * (1 - t1)) := by ring
      have h1mt : 0 ≤ 1 - t := by linarith
      have h1mt1 : 0 ≤ 1 - t1 := by linarith
      have hprod : 0 ≤ (t1 - t) * (2 * t1 * (1 - t1) + 2 * t * (1 - t) + t1 * (1 - t) + t * (1 - t1)) :=
        mul_nonneg (sub_nonneg.mpr ht_le_t1) (by positivity)
      linarith
    exact le_trans hmono hk1_base
  · have hy_lt3 : y < 3 := by
      by_contra hge3; push Not at hge3
      have h3αk_le_φ : 3 * αk ≤ φ := by rw [← hyαk]; exact mul_le_mul_of_nonneg_right hge3 (le_of_lt hαk_pos)
      have h3αk_le_pi2 : 3 * αk ≤ π / 2 := le_trans h3αk_le_φ hφ.2
      have hsin_ge : sin (3 * αk) ≤ sin φ :=
        Real.strictMonoOn_sin.monotoneOn
          (Set.mem_Icc.mpr ⟨by linarith [pi_pos], h3αk_le_pi2⟩)
          (Set.mem_Icc.mpr ⟨by linarith [hφ.1, pi_pos], hφ.2⟩) h3αk_le_φ
      have hsαk_le_half : sin αk ≤ 1 / 2 := by
        rw [← hsα1_eq]
        exact Real.strictMonoOn_sin.monotoneOn
          (Set.mem_Icc.mpr ⟨by linarith [pi_pos], le_trans hαk_le (le_of_lt hα1_lt)⟩)
          (Set.mem_Icc.mpr ⟨by linarith [pi_pos], le_of_lt hα1_lt⟩) hαk_le
      have hsin3_ge : 2 * sin αk ≤ sin (3 * αk) := by
        rw [Real.sin_three_mul]
        have hs2 : sin αk ^ 2 ≤ 1 / 4 := by
          have := mul_le_mul hsαk_le_half hsαk_le_half (le_of_lt hsαk_pos) (by norm_num)
          linarith [sq (sin αk)]
        have hmul : 4 * sin αk ^ 3 ≤ sin αk := by
          have := mul_le_mul_of_nonneg_left hs2 (le_of_lt hsαk_pos)
          linarith [show sin αk ^ 3 = sin αk * sin αk ^ 2 by ring]
        linarith
      have h2_le : 2 * sin αk ≤ sin φ := le_trans hsin3_ge hsin_ge
      have h4_le : 4 ≤ t := by
        rw [ht_eq, hyαk]
        have h2r : 2 ≤ sin φ / sin αk := (le_div_iff₀ hsαk_pos).mpr h2_le
        have := mul_le_mul h2r h2r (by norm_num) (by linarith)
        linarith [sq (sin φ / sin αk)]
      linarith
    have hyα1_lt : y * α1 < π / 2 := by
      calc y * α1 < 3 * (π / 6) := mul_lt_mul_of_pos_right hy_lt3 hα1_pos
      _ = π / 2 := by ring
    have hcmp := sin_div_sin_ge_of_one_le_y hαk_pos hαk_le (le_of_lt hy1) hyα1_lt
    have hge1 : 1 ≤ sin (y * α1) / sin α1 := by
      rw [le_div_iff₀ (by rw [hsα1_eq]; norm_num), one_mul]
      have hα1_le : α1 ≤ y * α1 := le_mul_of_one_le_left (le_of_lt hα1_pos) (le_of_lt hy1)
      exact Real.strictMonoOn_sin.monotoneOn
        (Set.mem_Icc.mpr ⟨by linarith [pi_pos], le_of_lt hα1_lt⟩)
        (Set.mem_Icc.mpr ⟨by linarith [mul_pos hy_pos hα1_pos, pi_pos], le_of_lt hyα1_lt⟩) hα1_le
    have ht1_ge1 : 1 ≤ t1 := by
      rw [ht1_eq]
      have := mul_le_mul hge1 hge1 (by norm_num) (by linarith)
      linarith [sq (sin (y * α1) / sin α1)]
    have ht1_le_t : t1 ≤ t := by rw [ht_eq, ht1_eq]; exact sq_le_sq' (by linarith) hcmp
    have hanti : t ^ 2 * (3 - 2 * t) ≤ t1 ^ 2 * (3 - 2 * t1) := by
      have hdiff : t1 ^ 2 * (3 - 2 * t1) - t ^ 2 * (3 - 2 * t) =
          (t - t1) * (2 * (t - 1) ^ 2 + 2 * (t - 1) * (t1 - 1) + 2 * (t1 - 1) ^ 2 +
            3 * (t - 1) + 3 * (t1 - 1)) := by ring
      have ht1_sub : 0 ≤ t1 - 1 := by linarith
      have ht_sub : 0 ≤ t - 1 := by linarith
      have hprod : 0 ≤ (t - t1) * (2 * (t - 1) ^ 2 + 2 * (t - 1) * (t1 - 1) + 2 * (t1 - 1) ^ 2 +
          3 * (t - 1) + 3 * (t1 - 1)) := mul_nonneg (sub_nonneg.mpr ht1_le_t) (by positivity)
      linarith
    exact le_trans hanti hk1_base

/-- Effective disk Putinar certificate for scaled Motzkin (`P10a`) at degree `8k + 4`. -/
theorem motzkin_disk_upper {ε : ℝ} (hε0 : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hsin : sin (π / (2 * ((2 * k + 1 : ℕ) : ℝ))) ^ 2 ≤ 2 * ε ^ 2) :
    InTruncQM (8 * k + 4) gDisk (motzkinScaled ε) := by
  set c : ℝ := ε ^ 2
  have hc_pos : 0 < c := sq_pos_of_pos hε0
  set αk : ℝ := π / (2 * ((2 * k + 1 : ℕ) : ℝ))
  have hαk_pos : 0 < αk := by dsimp [αk]; positivity
  have hαk_lt : αk < π / 2 := by
    have : (3 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ 2 * k + 1 by omega)
    dsimp [αk]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [pi_pos]
  set s0 : ℝ := sin αk ^ 2
  have hs0_pos : 0 < s0 := sq_pos_of_pos (sin_pos_of_pos_of_lt_pi hαk_pos (by linarith [pi_pos]))
  set lam : ℝ := s0 / (2 * c)
  have hlam_pos : 0 < lam := by positivity
  have hlam_le1 : lam ≤ 1 := by dsimp [lam]; rw [div_le_one (by positivity)]; exact hsin
  set Qlam : ℝ[X] := (chebSinPoly k).comp (Polynomial.C lam * X)
  have hQlam_deg : Qlam.natDegree ≤ k := by
    refine le_trans natDegree_comp_le ?_
    have hlin : (Polynomial.C lam * X : ℝ[X]).natDegree ≤ 1 := le_trans (natDegree_C_mul_le _ _) (by simp)
    have hmul := Nat.mul_le_mul (chebSinPoly_natDegree_le k) hlin
    omega
  set B : ℝ[X] := Polynomial.C (c ^ 3 * lam ^ 2) * Qlam ^ 4
  have hB_deg : B.natDegree ≤ 4 * k := by
    refine le_trans (natDegree_C_mul_le _ _) (le_trans natDegree_pow_le ?_); omega
  set CM : ℝ[X] := X - Polynomial.C (3 * c) + Polynomial.C 4 * B
  set EM : ℝ[X] := Polynomial.C (c ^ 3) - X ^ 2 * B
  have hCM_deg : CM.natDegree ≤ 2 * (2 * k) := by
    dsimp only [CM]
    have h1 : (X - Polynomial.C (3 * c) : ℝ[X]).natDegree ≤ 1 := le_of_eq (natDegree_X_sub_C _)
    have h2 : (Polynomial.C 4 * B : ℝ[X]).natDegree ≤ 4 * k := le_trans (natDegree_C_mul_le _ _) hB_deg
    refine le_trans (natDegree_add_le _ _) (max_le (by omega) (by omega))
  have hEM_deg : EM.natDegree ≤ 2 * (2 * k + 1) := by
    dsimp only [EM]
    have h1 : (X ^ 2 * B : ℝ[X]).natDegree ≤ 4 * k + 2 :=
      le_trans natDegree_mul_le (by rw [natDegree_X_pow]; omega)
    refine le_trans (natDegree_sub_le _ _) (max_le (by rw [natDegree_C]; omega) (by omega))
  have hCM_nonneg : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ CM.eval r := by
    have hIoc : ∀ r ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ CM.eval r := by
      intro r hr
      have hCM_val : CM.eval r = r - 3 * c + 4 * (c ^ 3 * lam ^ 2 * (chebSinPoly k).eval (lam * r) ^ 4) := by
        simp [CM, B, Qlam, eval_comp]
      rw [hCM_val]
      set t : ℝ := r / (2 * c)
      rcases le_or_gt (3 / 2 : ℝ) t with ht_ge | ht_lt
      · have hr_ge : 3 * c ≤ r := by dsimp [t] at ht_ge; rw [le_div_iff₀ (by positivity)] at ht_ge; linarith
        have hnn : 0 ≤ 4 * (c ^ 3 * lam ^ 2 * (chebSinPoly k).eval (lam * r) ^ 4) := by positivity
        linarith
      · set u : ℝ := lam * r
        have hu_pos : 0 < u := mul_pos hlam_pos hr.1
        have hu_le1 : u ≤ 1 := by nlinarith [hr.2, hlam_le1]
        set φ : ℝ := arcsin (Real.sqrt u)
        have hsinφ : sin φ = Real.sqrt u :=
          sin_arcsin (by linarith [Real.sqrt_nonneg u]) (Real.sqrt_le_one.mpr hu_le1)
        have hsinφ2 : sin φ ^ 2 = u := by rw [hsinφ, Real.sq_sqrt (le_of_lt hu_pos)]
        have hφ_mem : φ ∈ Set.Ioc 0 (π / 2) :=
          ⟨arcsin_pos.mpr (Real.sqrt_pos.mpr hu_pos), arcsin_le_pi_div_two _⟩
        have ht_eq : sin φ ^ 2 / s0 = t := by
          rw [hsinφ2]; dsimp [u, lam, t]; field_simp [ne_of_gt hc_pos, ne_of_gt hs0_pos]
        have hineq := motzkin_all_k_trig_ineq hk hφ_mem (by rw [ht_eq]; exact le_of_lt ht_lt)
        dsimp only at hineq; rw [ht_eq] at hineq
        have hcheb := chebSinPoly_eval_sin_sq k φ
        have hu2Q4 : u ^ 2 * (chebSinPoly k).eval u ^ 4 = sin (((2 * k + 1 : ℕ) : ℝ) * φ) ^ 4 := by
          rw [← hsinφ2, ← hcheb]; ring
        have hscale : t ^ 2 * (r - 3 * c + 4 * (c ^ 3 * lam ^ 2 * (chebSinPoly k).eval u ^ 4)) =
            c * (sin (((2 * k + 1 : ℕ) : ℝ) * φ) ^ 4 - t ^ 2 * (3 - 2 * t)) := by
          rw [← hu2Q4]; dsimp [u, t, lam]; field_simp [ne_of_gt hc_pos, ne_of_gt hs0_pos]; ring
        have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos (div_pos hr.1 (by positivity))
        have hprod_nn : 0 ≤ t ^ 2 * (r - 3 * c + 4 * (c ^ 3 * lam ^ 2 * (chebSinPoly k).eval u ^ 4)) := by
          rw [hscale]; exact mul_nonneg (le_of_lt hc_pos) (by linarith)
        exact nonneg_of_mul_nonneg_right hprod_nn ht2_pos
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hpos
    · exact poly_eval_zero_nonneg_of_Ioc hIoc
    · exact hIoc r ⟨hpos, hr.2⟩
  have hEM_nonneg : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ EM.eval r := by
    intro r hr
    have hEM_val : EM.eval r = c ^ 3 - r ^ 2 * (c ^ 3 * lam ^ 2 * (chebSinPoly k).eval (lam * r) ^ 4) := by
      simp [EM, B, Qlam, eval_comp]
    rw [hEM_val]
    set u : ℝ := lam * r
    have hu_nn : 0 ≤ u := mul_nonneg (le_of_lt hlam_pos) hr.1
    have hu_le1 : u ≤ 1 := by nlinarith [hr.2, hlam_le1]
    set φ : ℝ := arcsin (Real.sqrt u)
    have hsinφ2 : sin φ ^ 2 = u := by
      rw [sin_arcsin (by linarith [Real.sqrt_nonneg u]) (Real.sqrt_le_one.mpr hu_le1), Real.sq_sqrt hu_nn]
    have hcheb := chebSinPoly_eval_sin_sq k φ
    have hrew : r ^ 2 * (c ^ 3 * lam ^ 2 * (chebSinPoly k).eval u ^ 4) =
        c ^ 3 * sin (((2 * k + 1 : ℕ) : ℝ) * φ) ^ 4 := by
      have hu2 : r ^ 2 * lam ^ 2 = sin φ ^ 4 := by
        have : u ^ 2 = sin φ ^ 4 := by rw [← hsinφ2]; ring
        dsimp [u] at this; linarith [show (lam * r) ^ 2 = r ^ 2 * lam ^ 2 by ring]
      rw [← hcheb, ← hsinφ2]
      linear_combination c ^ 3 * (chebSinPoly k).eval (sin φ ^ 2) ^ 4 * hu2
    rw [hrew]
    have hs4 : sin (((2 * k + 1 : ℕ) : ℝ) * φ) ^ 4 ≤ 1 := by
      have h1 := sin_sq_le_one (((2 * k + 1 : ℕ) : ℝ) * φ)
      nlinarith [sq_nonneg (sin (((2 * k + 1 : ℕ) : ℝ) * φ)),
        show sin (((2 * k + 1 : ℕ) : ℝ) * φ) ^ 4 = (sin (((2 * k + 1 : ℕ) : ℝ) * φ) ^ 2) ^ 2 by ring]
    nlinarith [pow_pos hc_pos 3]
  set r2 : Poly2 := X₀ ^ 2 + X₁ ^ 2
  have hT1 : InTruncQM (8 * k + 4) gDisk ((X₀ * X₁) ^ 2 * embedPoly r2 CM) := by
    have h := lukacs_Icc_zero_one_radial_inTruncQM_disk (X₀ * X₁) hCM_deg hCM_nonneg
    have hdeg_xy : (X₀ * X₁ : Poly2).totalDegree ≤ 2 :=
      le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [X₀, X₁])
    exact inTruncQM_mono (by omega) h
  have hT2 : InTruncQM (8 * k + 4) gDisk (embedPoly r2 EM) := by
    have h := lukacs_Icc_zero_one_radial_inTruncQM_disk (1 : Poly2) hEM_deg hEM_nonneg
    simp only [one_pow, one_mul, MvPolynomial.totalDegree_one, mul_zero, add_zero] at h
    exact inTruncQM_mono (by omega) h
  have hT3 : InTruncQM (8 * k + 4) gDisk ((X₀ ^ 2 - X₁ ^ 2) ^ 2 * embedPoly r2 B) := by
    have hB_sos : IsSOS1 B := by
      have : B = Polynomial.C (c ^ 3 * lam ^ 2) * (Qlam ^ 2) ^ 2 := by dsimp [B]; ring
      rw [this]; exact isSOS1_mul (isSOS1_C_nonneg (by positivity)) (isSOS1_sq _)
    refine inTruncQM_of_isSOS (isSOS_mul (isSOS_sq _) (isSOS_embedPoly r2 hB_sos)) ?_
    have hr2_deg : r2.totalDegree ≤ 2 :=
      le_trans (MvPolynomial.totalDegree_add _ _) (max_le
        (le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₀]))
        (le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₁])))
    have hBe : (embedPoly r2 B).totalDegree ≤ 8 * k := by
      have := totalDegree_embedPoly_le r2 B
      have hmul := Nat.mul_le_mul hB_deg hr2_deg; omega
    have hq_deg : ((X₀ ^ 2 - X₁ ^ 2) ^ 2 : Poly2).totalDegree ≤ 4 := by
      rw [totalDegree_sq]
      have h1 : (X₀ ^ 2 - X₁ ^ 2 : Poly2).totalDegree ≤ 2 :=
        le_trans (MvPolynomial.totalDegree_sub _ _) (max_le
          (le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₀]))
          (le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₁])))
      omega
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
  have hid : motzkinScaled ε =
      (X₀ * X₁) ^ 2 * embedPoly r2 CM + (X₀ ^ 2 - X₁ ^ 2) ^ 2 * embedPoly r2 B + embedPoly r2 EM := by
    apply MvPolynomial.funext; intro z
    simp only [motzkinScaled, CM, EM, r2, c, embedPoly, map_add, map_sub, map_mul, map_pow,
      Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
      MvPolynomial.eval_X, X₀, X₁]
    ring
  rw [hid]
  exact inTruncQM_add (inTruncQM_add hT1 hT3) hT2

/-- Effective disk Putinar certificate for scaled Robinson (`P11a`) at degree `8k + 8`
    via the 1-line reduction `(5 - 4t) - (3 - 2t)(2 - t)² = (t - 1)² (2t - 7) ≤ 0`. -/
theorem robinson_disk_upper {ε : ℝ} (hε0 : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hsin : sin (π / (2 * ((2 * k + 1 : ℕ) : ℝ))) ^ 2 ≤ ε ^ 2) :
    InTruncQM (8 * k + 8) gDisk (robinsonScaled ε) := by
  set c : ℝ := ε ^ 2
  have hc_pos : 0 < c := sq_pos_of_pos hε0
  set αk : ℝ := π / (2 * ((2 * k + 1 : ℕ) : ℝ))
  have hαk_pos : 0 < αk := by dsimp [αk]; positivity
  have hαk_lt : αk < π / 2 := by
    have : (3 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ 2 * k + 1 by omega)
    dsimp [αk]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [pi_pos]
  set s0 : ℝ := sin αk ^ 2
  have hs0_pos : 0 < s0 := sq_pos_of_pos (sin_pos_of_pos_of_lt_pi hαk_pos (by linarith [pi_pos]))
  set lam : ℝ := s0 / c
  have hlam_pos : 0 < lam := by positivity
  have hlam_le1 : lam ≤ 1 := by dsimp [lam]; rw [div_le_one hc_pos]; exact hsin
  set Qlam : ℝ[X] := (chebSinPoly k).comp (Polynomial.C lam * X)
  have hQlam_deg : Qlam.natDegree ≤ k := by
    refine le_trans natDegree_comp_le ?_
    have hlin : (Polynomial.C lam * X : ℝ[X]).natDegree ≤ 1 := le_trans (natDegree_C_mul_le _ _) (by simp)
    have hmul := Nat.mul_le_mul (chebSinPoly_natDegree_le k) hlin
    omega
  set BR : ℝ[X] := Polynomial.C (c / 4 * lam ^ 2) * (X - Polynomial.C (2 * c)) ^ 2 * Qlam ^ 4
  have hBR_deg : BR.natDegree ≤ 4 * k + 2 := by
    have h1 : ((X - Polynomial.C (2 * c)) ^ 2 : ℝ[X]).natDegree ≤ 2 :=
      le_trans natDegree_pow_le (by have := natDegree_X_sub_C (2 * c); omega)
    have h2 : (Qlam ^ 4 : ℝ[X]).natDegree ≤ 4 * k := le_trans natDegree_pow_le (by omega)
    have h3 : (Polynomial.C (c / 4 * lam ^ 2) * (X - Polynomial.C (2 * c)) ^ 2 : ℝ[X]).natDegree ≤ 2 :=
      le_trans (natDegree_C_mul_le _ _) h1
    exact le_trans natDegree_mul_le (by omega)
  set DR : ℝ[X] := X - Polynomial.C (5 / 4 * c) + BR
  set ER : ℝ[X] := Polynomial.C (c / 4) * (X - Polynomial.C (2 * c)) ^ 2 - X ^ 2 * BR
  have hDR_deg : DR.natDegree ≤ 2 * (2 * k + 1) := by
    dsimp only [DR]
    have h1 : (X - Polynomial.C (5 / 4 * c) : ℝ[X]).natDegree ≤ 1 := le_of_eq (natDegree_X_sub_C _)
    refine le_trans (natDegree_add_le _ _) (max_le (by omega) (by omega))
  have hER_deg : ER.natDegree ≤ 2 * (2 * k + 2) := by
    dsimp only [ER]
    have h1 : (Polynomial.C (c / 4) * (X - Polynomial.C (2 * c)) ^ 2 : ℝ[X]).natDegree ≤ 2 :=
      le_trans (natDegree_C_mul_le _ _) (le_trans natDegree_pow_le (by have := natDegree_X_sub_C (2 * c); omega))
    have h2 : (X ^ 2 * BR : ℝ[X]).natDegree ≤ 4 * k + 4 :=
      le_trans natDegree_mul_le (by rw [natDegree_X_pow]; omega)
    refine le_trans (natDegree_sub_le _ _) (max_le (by omega) (by omega))
  have hDR_nonneg : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ DR.eval r := by
    have hIoc : ∀ r ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ DR.eval r := by
      intro r hr
      have hDR_val : DR.eval r =
          r - 5 / 4 * c + c / 4 * lam ^ 2 * (r - 2 * c) ^ 2 * (chebSinPoly k).eval (lam * r) ^ 4 := by
        simp [DR, BR, Qlam, eval_comp]
      rw [hDR_val]
      set t : ℝ := r / c
      rcases le_or_gt (5 / 4 : ℝ) t with ht_ge | ht_lt
      · have hr_ge : 5 / 4 * c ≤ r := by dsimp [t] at ht_ge; rw [le_div_iff₀ hc_pos] at ht_ge; linarith
        have hnn : 0 ≤ c / 4 * lam ^ 2 * (r - 2 * c) ^ 2 * (chebSinPoly k).eval (lam * r) ^ 4 := by positivity
        linarith
      · set u : ℝ := lam * r
        have hu_pos : 0 < u := mul_pos hlam_pos hr.1
        have hu_le1 : u ≤ 1 := by nlinarith [hr.2, hlam_le1]
        set φ : ℝ := arcsin (Real.sqrt u)
        have hsinφ2 : sin φ ^ 2 = u := by
          rw [sin_arcsin (by linarith [Real.sqrt_nonneg u]) (Real.sqrt_le_one.mpr hu_le1),
            Real.sq_sqrt (le_of_lt hu_pos)]
        have hφ_mem : φ ∈ Set.Ioc 0 (π / 2) :=
          ⟨arcsin_pos.mpr (Real.sqrt_pos.mpr hu_pos), arcsin_le_pi_div_two _⟩
        have ht_eq : sin φ ^ 2 / s0 = t := by
          rw [hsinφ2]; dsimp [u, lam, t]; field_simp [ne_of_gt hc_pos, ne_of_gt hs0_pos]
        have hineq := motzkin_all_k_trig_ineq hk hφ_mem (by rw [ht_eq]; linarith)
        dsimp only at hineq; rw [ht_eq] at hineq
        have hcheb := chebSinPoly_eval_sin_sq k φ
        have hu2Q4 : u ^ 2 * (chebSinPoly k).eval u ^ 4 = sin (((2 * k + 1 : ℕ) : ℝ) * φ) ^ 4 := by
          rw [← hsinφ2, ← hcheb]; ring
        have hscale : 4 * t ^ 2 * (r - 5 / 4 * c +
            c / 4 * lam ^ 2 * (r - 2 * c) ^ 2 * (chebSinPoly k).eval u ^ 4) =
            c * ((2 - t) ^ 2 * sin (((2 * k + 1 : ℕ) : ℝ) * φ) ^ 4 - t ^ 2 * (5 - 4 * t)) := by
          rw [← hu2Q4]; dsimp [u, t, lam]; field_simp [ne_of_gt hc_pos, ne_of_gt hs0_pos]; ring
        have hrob_red : (2 - t) ^ 2 * (t ^ 2 * (3 - 2 * t)) - t ^ 2 * (5 - 4 * t) =
            t ^ 2 * (t - 1) ^ 2 * (7 - 2 * t) := by ring
        have hrob_nn : 0 ≤ (2 - t) ^ 2 * sin (((2 * k + 1 : ℕ) : ℝ) * φ) ^ 4 - t ^ 2 * (5 - 4 * t) := by
          have h1 : (2 - t) ^ 2 * (t ^ 2 * (3 - 2 * t)) ≤ (2 - t) ^ 2 * sin (((2 * k + 1 : ℕ) : ℝ) * φ) ^ 4 :=
            mul_le_mul_of_nonneg_left hineq (sq_nonneg _)
          have h7 : 0 ≤ 7 - 2 * t := by linarith
          have h2 : 0 ≤ t ^ 2 * (t - 1) ^ 2 * (7 - 2 * t) := by positivity
          linarith
        have ht_pos : 0 < t := div_pos hr.1 hc_pos
        have h4t2_pos : 0 < 4 * t ^ 2 := by positivity
        have hprod_nn : 0 ≤ 4 * t ^ 2 * (r - 5 / 4 * c +
            c / 4 * lam ^ 2 * (r - 2 * c) ^ 2 * (chebSinPoly k).eval u ^ 4) := by
          rw [hscale]; exact mul_nonneg (le_of_lt hc_pos) hrob_nn
        exact nonneg_of_mul_nonneg_right hprod_nn h4t2_pos
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hpos
    · exact poly_eval_zero_nonneg_of_Ioc hIoc
    · exact hIoc r ⟨hpos, hr.2⟩
  have hER_nonneg : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ER.eval r := by
    intro r hr
    have hER_val : ER.eval r =
        c / 4 * (r - 2 * c) ^ 2 * (1 - r ^ 2 * lam ^ 2 * (chebSinPoly k).eval (lam * r) ^ 4) := by
      simp [ER, BR, Qlam, eval_comp]; ring
    rw [hER_val]
    set u : ℝ := lam * r
    have hu_nn : 0 ≤ u := mul_nonneg (le_of_lt hlam_pos) hr.1
    have hu_le1 : u ≤ 1 := by nlinarith [hr.2, hlam_le1]
    set φ : ℝ := arcsin (Real.sqrt u)
    have hsinφ2 : sin φ ^ 2 = u := by
      rw [sin_arcsin (by linarith [Real.sqrt_nonneg u]) (Real.sqrt_le_one.mpr hu_le1), Real.sq_sqrt hu_nn]
    have hcheb := chebSinPoly_eval_sin_sq k φ
    have hrew : r ^ 2 * lam ^ 2 * (chebSinPoly k).eval u ^ 4 =
        sin (((2 * k + 1 : ℕ) : ℝ) * φ) ^ 4 := by
      have hu2 : r ^ 2 * lam ^ 2 = sin φ ^ 4 := by
        have : u ^ 2 = sin φ ^ 4 := by rw [← hsinφ2]; ring
        dsimp [u] at this; linarith [show (lam * r) ^ 2 = r ^ 2 * lam ^ 2 by ring]
      rw [← hcheb, ← hsinφ2]
      linear_combination (chebSinPoly k).eval (sin φ ^ 2) ^ 4 * hu2
    rw [hrew]
    have hs4 : sin (((2 * k + 1 : ℕ) : ℝ) * φ) ^ 4 ≤ 1 := by
      have h1 := sin_sq_le_one (((2 * k + 1 : ℕ) : ℝ) * φ)
      nlinarith [sq_nonneg (sin (((2 * k + 1 : ℕ) : ℝ) * φ)),
        show sin (((2 * k + 1 : ℕ) : ℝ) * φ) ^ 4 = (sin (((2 * k + 1 : ℕ) : ℝ) * φ) ^ 2) ^ 2 by ring]
    exact mul_nonneg (by positivity) (by linarith)
  set r2 : Poly2 := X₀ ^ 2 + X₁ ^ 2
  have hT1 : InTruncQM (8 * k + 8) gDisk ((X₀ ^ 2 - X₁ ^ 2) ^ 2 * embedPoly r2 DR) := by
    have h := lukacs_Icc_zero_one_radial_inTruncQM_disk (X₀ ^ 2 - X₁ ^ 2) hDR_deg hDR_nonneg
    have hdeg_q : (X₀ ^ 2 - X₁ ^ 2 : Poly2).totalDegree ≤ 2 :=
      le_trans (MvPolynomial.totalDegree_sub _ _) (max_le
        (le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₀]))
        (le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₁])))
    exact inTruncQM_mono (by omega) h
  have hT2 : InTruncQM (8 * k + 8) gDisk (embedPoly r2 ER) := by
    have h := lukacs_Icc_zero_one_radial_inTruncQM_disk (1 : Poly2) hER_deg hER_nonneg
    simp only [one_pow, one_mul, MvPolynomial.totalDegree_one, mul_zero, add_zero] at h
    exact inTruncQM_mono (by omega) h
  have hT3 : InTruncQM (8 * k + 8) gDisk ((2 * X₀ * X₁) ^ 2 * embedPoly r2 BR) := by
    have hBR_sos : IsSOS1 BR := by
      have : BR = Polynomial.C (c / 4 * lam ^ 2) * ((X - Polynomial.C (2 * c)) * Qlam ^ 2) ^ 2 := by
        dsimp [BR]; ring
      rw [this]; exact isSOS1_mul (isSOS1_C_nonneg (by positivity)) (isSOS1_sq _)
    refine inTruncQM_of_isSOS (isSOS_mul (isSOS_sq _) (isSOS_embedPoly r2 hBR_sos)) ?_
    have hr2_deg : r2.totalDegree ≤ 2 :=
      le_trans (MvPolynomial.totalDegree_add _ _) (max_le
        (le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₀]))
        (le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₁])))
    have hBe : (embedPoly r2 BR).totalDegree ≤ 8 * k + 4 := by
      have := totalDegree_embedPoly_le r2 BR
      have hmul := Nat.mul_le_mul hBR_deg hr2_deg; omega
    have hq_deg : ((2 * X₀ * X₁) ^ 2 : Poly2).totalDegree ≤ 4 := by
      rw [totalDegree_sq]
      have h2 : (2 * X₀ : Poly2).totalDegree ≤ 1 := by
        rw [show (2 * X₀ : Poly2) = MvPolynomial.C 2 * X₀ by rw [map_ofNat]]
        exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [X₀])
      have h1 := MvPolynomial.totalDegree_mul (2 * X₀) X₁
      have hX1 : X₁.totalDegree = 1 := by simp [X₁]
      omega
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
  have hid : robinsonScaled ε =
      (X₀ ^ 2 - X₁ ^ 2) ^ 2 * embedPoly r2 DR + (2 * X₀ * X₁) ^ 2 * embedPoly r2 BR + embedPoly r2 ER := by
    apply MvPolynomial.funext; intro z
    simp only [robinsonScaled, DR, ER, r2, c, embedPoly, map_add, map_sub, map_mul, map_pow,
      map_ofNat, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.eval_C, MvPolynomial.eval_X, X₀, X₁]
    ring
  rw [hid]
  exact inTruncQM_add (inTruncQM_add hT1 hT3) hT2

/-- Universal disk-to-square scaling lift `(x, y) ↦ (x / √2, y / √2)`:
    maps `InTruncQM d gDisk f` into `InTruncQM d gs (aeval ![x/√2, y/√2] f)` for `gSquare` and `gSquareProd`. -/
theorem disk_to_square_scale_lift {d : ℕ} {f : Poly2} (hf : InTruncQM d gDisk f)
    {gs : List Poly2} (hgs : gs ∈ ([gSquare, gSquareProd] : List (List Poly2))) :
    InTruncQM d gs
      (MvPolynomial.aeval ![MvPolynomial.C (Real.sqrt 2)⁻¹ * X₀, MvPolynomial.C (Real.sqrt 2)⁻¹ * X₁] f) := by
  set φ : Fin 2 → Poly2 := ![MvPolynomial.C (Real.sqrt 2)⁻¹ * X₀, MvPolynomial.C (Real.sqrt 2)⁻¹ * X₁]
  have hφ_deg : ∀ i : Fin 2, (φ i).totalDegree ≤ 1 := fun i => by
    fin_cases i <;> exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [X₀, X₁])
  rcases hf with ⟨σ₀, σs, hσ₀, hd₀, hσs, hfeq⟩
  have hreq : f = σ₀ + σs ⟨0, by simp [gDisk]⟩ * (1 - X₀ ^ 2 - X₁ ^ 2) := by
    rw [hfeq]; congr 1
    rw [Finset.sum_eq_single ⟨0, by simp [gDisk]⟩]
    · rfl
    · intro i _ hi; exfalso; apply hi; ext; have := i.2; simp [gDisk] at this; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  set τ := MvPolynomial.aeval φ (σs ⟨0, by simp [gDisk]⟩)
  have hτ_sos : IsSOS τ := isSOS_aeval φ (hσs ⟨0, by simp [gDisk]⟩).1
  have hgen_eq : MvPolynomial.aeval φ (1 - X₀ ^ 2 - X₁ ^ 2) =
      MvPolynomial.C (1 / 2 : ℝ) * (1 - X₀ ^ 2) + MvPolynomial.C (1 / 2 : ℝ) * (1 - X₁ ^ 2) := by
    apply MvPolynomial.funext; intro z
    simp only [φ, map_sub, map_one, map_pow, map_add, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.eval_C, MvPolynomial.eval_X, X₀, X₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hs2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linear_combination -(z 0 ^ 2 + z 1 ^ 2) * hs2
  have hdeg_τ2 : (MvPolynomial.C (1 / 2 : ℝ) * τ * (1 - X₀ ^ 2)).totalDegree ≤ d ∧
      (MvPolynomial.C (1 / 2 : ℝ) * τ * (1 - X₁ ^ 2)).totalDegree ≤ d := by
    by_cases hσ1 : σs ⟨0, by simp [gDisk]⟩ = 0
    · simp [τ, hσ1]
    · have hdisk_ne : (1 - X₀ ^ 2 - X₁ ^ 2 : Poly2) ≠ 0 := by
        intro h0; have := congr_arg (eval2 0) h0; norm_num at this
      have hdisk_deg : (1 - X₀ ^ 2 - X₁ ^ 2 : Poly2).totalDegree = 2 := by
        apply le_antisymm
        · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le
            (le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp)
              (le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₀]))))
            (le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₁])))
        · have h := restrictY0_natDegree_le (1 - X₀ ^ 2 - X₁ ^ 2)
          have h2 : (1 - X ^ 2 : ℝ[X]).natDegree = 2 := by
            rw [show (1 - X ^ 2 : ℝ[X]) = -(X ^ 2) + 1 by ring, natDegree_add_eq_left_of_natDegree_lt] <;> simp
          simpa [h2] using h
      have hd1 : (σs ⟨0, by simp [gDisk]⟩).totalDegree + 2 ≤ d := by
        have h := (hσs ⟨0, by simp [gDisk]⟩).2
        change (σs ⟨0, by simp [gDisk]⟩ * (1 - X₀ ^ 2 - X₁ ^ 2)).totalDegree ≤ d at h
        rw [totalDegree_mul_eq hσ1 hdisk_ne, hdisk_deg] at h; exact h
      have hτ_deg : τ.totalDegree ≤ (σs ⟨0, by simp [gDisk]⟩).totalDegree := by
        have h := totalDegree_aeval_le hφ_deg (σs ⟨0, by simp [gDisk]⟩)
        rwa [one_mul] at h
      have h1mx : (1 - X₀ ^ 2 : Poly2).totalDegree ≤ 2 :=
        le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp)
          (le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₀])))
      have h1my : (1 - X₁ ^ 2 : Poly2).totalDegree ≤ 2 :=
        le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp)
          (le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₁])))
      have hC : (MvPolynomial.C (1 / 2 : ℝ) * τ).totalDegree ≤ τ.totalDegree :=
        le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C, zero_add])
      constructor
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
  have hsq_mem : InTruncQM d gSquare (MvPolynomial.aeval φ f) := by
    rw [hreq, map_add, map_mul, hgen_eq]
    have hrew : MvPolynomial.aeval φ σ₀ + τ * (MvPolynomial.C (1 / 2 : ℝ) * (1 - X₀ ^ 2) +
        MvPolynomial.C (1 / 2 : ℝ) * (1 - X₁ ^ 2)) =
        MvPolynomial.aeval φ σ₀ +
          (MvPolynomial.C (1 / 2 : ℝ) * τ) * (1 - X₀ ^ 2) +
          (MvPolynomial.C (1 / 2 : ℝ) * τ) * (1 - X₁ ^ 2) := by ring
    rw [hrew]
    refine inTruncQM_add (inTruncQM_add ?_ ?_) ?_
    · exact inTruncQM_of_isSOS (isSOS_aeval φ hσ₀)
        (le_trans (by have h := totalDegree_aeval_le hφ_deg σ₀; rwa [one_mul] at h) hd₀)
    · exact inTruncQM_gen_mul (gs := gSquare) ⟨0, by simp [gSquare]⟩
        (isSOS_smul_nonneg (by norm_num) hτ_sos) hdeg_τ2.1
    · exact inTruncQM_gen_mul (gs := gSquare) ⟨1, by simp [gSquare]⟩
        (isSOS_smul_nonneg (by norm_num) hτ_sos) hdeg_τ2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hgs
  rcases hgs with rfl | rfl
  · exact hsq_mem
  · have hcat : gSquareProd = gSquare ++ [(1 - X₀ ^ 2) * (1 - X₁ ^ 2)] := rfl
    rw [hcat]; exact inTruncQM_append_right hsq_mem

private theorem sin_pi_div_two_mul_sq_le {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r)
    (hkr : 1 / r ≤ (k : ℝ)) :
    sin (π / (2 * ((2 * k + 1 : ℕ) : ℝ))) ^ 2 ≤ r ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  set αk : ℝ := π / (2 * ((2 * k + 1 : ℕ) : ℝ))
  have hαk_pos : 0 < αk := by dsimp [αk]; positivity
  have hαk_lt_inv : αk < 1 / (k : ℝ) := by
    dsimp [αk]
    rw [div_lt_div_iff₀ (by positivity) hk_pos]
    have hpi : π < 4 := Real.pi_lt_four
    have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
    rw [hcast]; nlinarith
  have hinv_le_r : 1 / (k : ℝ) ≤ r := by
    rw [div_le_iff₀ hk_pos]
    have h1 := (div_le_iff₀ hr).mp hkr
    linarith
  have hsin_nn : 0 ≤ sin αk :=
    sin_nonneg_of_nonneg_of_le_pi (le_of_lt hαk_pos) (by
      have : (3 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ 2 * k + 1 by omega)
      dsimp [αk]; rw [div_le_iff₀ (by positivity)]; nlinarith [pi_pos])
  have hsin_le_r : sin αk ≤ r := le_trans (Real.sin_le (le_of_lt hαk_pos)) (le_trans (le_of_lt hαk_lt_inv) hinv_le_r)
  have := mul_le_mul hsin_le_r hsin_le_r hsin_nn (le_of_lt hr)
  linarith [sq (sin αk), sq r]

private theorem aeval_scale_motzkinScaled (ε : ℝ) :
    MvPolynomial.aeval ![MvPolynomial.C (Real.sqrt 2)⁻¹ * X₀, MvPolynomial.C (Real.sqrt 2)⁻¹ * X₁]
      (motzkinScaled (ε / Real.sqrt 2)) = MvPolynomial.C (1 / 8 : ℝ) * motzkinScaled ε := by
  apply MvPolynomial.funext; intro z
  simp only [motzkinScaled, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, MvPolynomial.eval_X,
    X₀, X₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hne]
  have hs6 : Real.sqrt 2 ^ 6 = 8 := by
    calc Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 := by ring
    _ = 8 := by rw [hs2]; norm_num
  linear_combination (z 0 ^ 4 * z 1 ^ 2 + z 0 ^ 2 * z 1 ^ 4 - 3 * ε ^ 2 * z 0 ^ 2 * z 1 ^ 2 + ε ^ 6) *
    (by linarith [hs6] : (8 : ℝ) - Real.sqrt 2 ^ 6 = 0)

private theorem aeval_scale_robinsonScaled (ε : ℝ) :
    MvPolynomial.aeval ![MvPolynomial.C (Real.sqrt 2)⁻¹ * X₀, MvPolynomial.C (Real.sqrt 2)⁻¹ * X₁]
      (robinsonScaled (ε / Real.sqrt 2)) = MvPolynomial.C (1 / 8 : ℝ) * robinsonScaled ε := by
  apply MvPolynomial.funext; intro z
  simp only [robinsonScaled, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, MvPolynomial.eval_X,
    X₀, X₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hne]
  have hs6 : Real.sqrt 2 ^ 6 = 8 := by
    calc Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 := by ring
    _ = 8 := by rw [hs2]; norm_num
  rw [hs6]; ring

/-- All six `O(ε⁻¹) = O(κ_BHC^{1/4})` upper bounds for Motzkin (`P10a-c`) and Robinson (`P11a-c`). -/
theorem motzkin_robinson_six_upper {ε : ℝ} (hε0 : 0 < ε) :
    let kMa : ℕ := Nat.ceil (1 / (Real.sqrt 2 * ε))
    let kMb : ℕ := Nat.ceil (1 / ε)
    let kRa : ℕ := Nat.ceil (1 / ε)
    let kRb : ℕ := Nat.ceil (Real.sqrt 2 / ε)
    let κM : ℝ := (2 + 3 * ε ^ 2 + ε ^ 6) / (4 * ε ^ 4)
    let κR : ℝ := (4 + 5 * ε ^ 2 + 2 * ε ^ 4 + ε ^ 6) / (2 * ε ^ 4)
    InTruncQM (8 * kMa + 4) gDisk (motzkinEps ε) ∧
    InTruncQM (8 * kMa + 4) gDisk (motzkinScaled ε) ∧
    (8 * kMa + 4 : ℝ) ≤ 6 / ε + 12 ∧
    (8 * kMa + 4 : ℝ) ≤ 10 * Real.sqrt (Real.sqrt κM) + 12 ∧
    (∀ gs ∈ ([gSquare, gSquareProd] : List (List Poly2)),
      InTruncQM (8 * kMb + 4) gs (motzkinEps ε) ∧
      InTruncQM (8 * kMb + 4) gs (motzkinScaled ε)) ∧
    (8 * kMb + 4 : ℝ) ≤ 8 / ε + 12 ∧
    (8 * kMb + 4 : ℝ) ≤ 10 * Real.sqrt (Real.sqrt κM) + 12 ∧
    InTruncQM (8 * kRa + 8) gDisk (robinsonEps ε) ∧
    InTruncQM (8 * kRa + 8) gDisk (robinsonScaled ε) ∧
    (8 * kRa + 8 : ℝ) ≤ 8 / ε + 16 ∧
    (8 * kRa + 8 : ℝ) ≤ 10 * Real.sqrt (Real.sqrt κR) + 16 ∧
    (∀ gs ∈ ([gSquare, gSquareProd] : List (List Poly2)),
      InTruncQM (8 * kRb + 8) gs (robinsonEps ε) ∧
      InTruncQM (8 * kRb + 8) gs (robinsonScaled ε)) ∧
    (8 * kRb + 8 : ℝ) ≤ 12 / ε + 16 ∧
    (8 * kRb + 8 : ℝ) ≤ 10 * Real.sqrt (Real.sqrt κR) + 16 := by
  intro kMa kMb kRa kRb κM κR
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hkMa_ge : 1 ≤ kMa := Nat.ceil_pos.mpr (by positivity)
  have hkMb_ge : 1 ≤ kMb := Nat.ceil_pos.mpr (by positivity)
  have hkRb_ge : 1 ≤ kRb := Nat.ceil_pos.mpr (by positivity)
  have hMa_sc : InTruncQM (8 * kMa + 4) gDisk (motzkinScaled ε) := by
    refine motzkin_disk_upper hε0 hkMa_ge ?_
    have h := sin_pi_div_two_mul_sq_le hkMa_ge (mul_pos hs2_pos hε0) (Nat.le_ceil _)
    rwa [mul_pow, hs2_sq] at h
  have hMa_eps : InTruncQM (8 * kMa + 4) gDisk (motzkinEps ε) :=
    inTruncQM_smul_nonneg (by positivity) hMa_sc
  have hMb_disk : InTruncQM (8 * kMb + 4) gDisk (motzkinScaled (ε / Real.sqrt 2)) := by
    refine motzkin_disk_upper (div_pos hε0 hs2_pos) hkMb_ge ?_
    have h := sin_pi_div_two_mul_sq_le hkMb_ge hε0 (Nat.le_ceil _)
    have hrew : 2 * (ε / Real.sqrt 2) ^ 2 = ε ^ 2 := by rw [div_pow, hs2_sq]; ring
    rwa [hrew]
  have hMb_sq : ∀ gs ∈ ([gSquare, gSquareProd] : List (List Poly2)),
      InTruncQM (8 * kMb + 4) gs (motzkinEps ε) ∧ InTruncQM (8 * kMb + 4) gs (motzkinScaled ε) := by
    intro gs hgs
    have hl := disk_to_square_scale_lift hMb_disk hgs
    rw [aeval_scale_motzkinScaled] at hl
    have hsc : InTruncQM (8 * kMb + 4) gs (motzkinScaled ε) := by
      have h8 := inTruncQM_smul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hl
      have heq : MvPolynomial.C (8 : ℝ) * (MvPolynomial.C (1 / 8 : ℝ) * motzkinScaled ε) =
          motzkinScaled ε := by rw [← mul_assoc, ← map_mul]; norm_num
      rwa [heq] at h8
    exact ⟨inTruncQM_smul_nonneg (by positivity) hsc, hsc⟩
  have hRa_sc : InTruncQM (8 * kRa + 8) gDisk (robinsonScaled ε) :=
    robinson_disk_upper hε0 hkMb_ge (sin_pi_div_two_mul_sq_le hkMb_ge hε0 (Nat.le_ceil _))
  have hRa_eps : InTruncQM (8 * kRa + 8) gDisk (robinsonEps ε) :=
    inTruncQM_smul_nonneg (by positivity) hRa_sc
  have hRb_disk : InTruncQM (8 * kRb + 8) gDisk (robinsonScaled (ε / Real.sqrt 2)) := by
    refine robinson_disk_upper (div_pos hε0 hs2_pos) hkRb_ge ?_
    refine sin_pi_div_two_mul_sq_le hkRb_ge (div_pos hε0 hs2_pos) ?_
    rw [one_div_div]; exact Nat.le_ceil _
  have hRb_sq : ∀ gs ∈ ([gSquare, gSquareProd] : List (List Poly2)),
      InTruncQM (8 * kRb + 8) gs (robinsonEps ε) ∧ InTruncQM (8 * kRb + 8) gs (robinsonScaled ε) := by
    intro gs hgs
    have hl := disk_to_square_scale_lift hRb_disk hgs
    rw [aeval_scale_robinsonScaled] at hl
    have hsc : InTruncQM (8 * kRb + 8) gs (robinsonScaled ε) := by
      have h8 := inTruncQM_smul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hl
      have heq : MvPolynomial.C (8 : ℝ) * (MvPolynomial.C (1 / 8 : ℝ) * robinsonScaled ε) =
          robinsonScaled ε := by rw [← mul_assoc, ← map_mul]; norm_num
      rwa [heq] at h8
    exact ⟨inTruncQM_smul_nonneg (by positivity) hsc, hsc⟩
  have hkMa_lt : (kMa : ℝ) < 1 / (Real.sqrt 2 * ε) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hkMb_lt : (kMb : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hkRb_lt : (kRb : ℝ) < Real.sqrt 2 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have h8_le_6s2 : 8 / (Real.sqrt 2 * ε) ≤ 6 / ε := by
    rw [div_le_div_iff₀ (by positivity) hε0]
    have h6s2 : (8 : ℝ) ≤ 6 * Real.sqrt 2 := by nlinarith [hs2_sq, hs2_pos]
    nlinarith
  have h8s2_le_12 : 8 * Real.sqrt 2 / ε ≤ 12 / ε := by
    rw [div_le_div_iff₀ hε0 hε0]
    have h12 : 8 * Real.sqrt 2 ≤ (12 : ℝ) := by nlinarith [hs2_sq, hs2_pos]
    nlinarith
  have hκM_lb : (4 / (5 * ε)) ^ 4 ≤ κM := by
    dsimp [κM]
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hε0 4, sq_nonneg ε, pow_nonneg (le_of_lt hε0) 6]
  have h8_le_10M : 8 / ε ≤ 10 * Real.sqrt (Real.sqrt κM) := by
    have h1 : (4 / (5 * ε)) ^ 2 ≤ Real.sqrt κM := by
      have h := Real.sqrt_le_sqrt hκM_lb
      rw [show (4 / (5 * ε)) ^ 4 = ((4 / (5 * ε)) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)] at h
      exact h
    have h2 : 4 / (5 * ε) ≤ Real.sqrt (Real.sqrt κM) := by
      have h := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at h
    have hrew : 10 * (4 / (5 * ε)) = 8 / ε := by field_simp [ne_of_gt hε0]; ring
    linarith [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 10)]
  have hκR_lb : (4 * Real.sqrt 2 / (5 * ε)) ^ 4 ≤ κR := by
    dsimp [κR]
    rw [div_pow, mul_pow, show Real.sqrt 2 ^ 4 = 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2_sq]; norm_num,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hε0 4, sq_nonneg ε, pow_nonneg (le_of_lt hε0) 6]
  have h8s2_le_10R : 8 * Real.sqrt 2 / ε ≤ 10 * Real.sqrt (Real.sqrt κR) := by
    have h1 : (4 * Real.sqrt 2 / (5 * ε)) ^ 2 ≤ Real.sqrt κR := by
      have h := Real.sqrt_le_sqrt hκR_lb
      rw [show (4 * Real.sqrt 2 / (5 * ε)) ^ 4 = ((4 * Real.sqrt 2 / (5 * ε)) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)] at h
      exact h
    have h2 : 4 * Real.sqrt 2 / (5 * ε) ≤ Real.sqrt (Real.sqrt κR) := by
      have h := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at h
    have hrew : 10 * (4 * Real.sqrt 2 / (5 * ε)) = 8 * Real.sqrt 2 / ε := by
      field_simp [ne_of_gt hε0]; ring
    linarith [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 10)]
  have h8_le_8s2 : 8 / ε ≤ 8 * Real.sqrt 2 / ε := by
    rw [div_le_div_iff₀ hε0 hε0]
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith [hs2_sq, hs2_pos]
    nlinarith
  have hkMa_8 : (8 * kMa + 4 : ℝ) ≤ 8 / (Real.sqrt 2 * ε) + 12 := by
    have h := mul_le_mul_of_nonneg_left (le_of_lt hkMa_lt) (by norm_num : (0 : ℝ) ≤ 8)
    rw [mul_add, mul_one_div] at h; linarith
  have hkMb_8 : (8 * kMb + 4 : ℝ) ≤ 8 / ε + 12 := by
    have h := mul_le_mul_of_nonneg_left (le_of_lt hkMb_lt) (by norm_num : (0 : ℝ) ≤ 8)
    rw [mul_add, mul_one_div] at h; linarith
  have hkRa_8 : (8 * kRa + 8 : ℝ) ≤ 8 / ε + 16 := by
    change (8 * kMb + 8 : ℝ) ≤ 8 / ε + 16; linarith
  have hkRb_8 : (8 * kRb + 8 : ℝ) ≤ 8 * Real.sqrt 2 / ε + 16 := by
    have h := mul_le_mul_of_nonneg_left (le_of_lt hkRb_lt) (by norm_num : (0 : ℝ) ≤ 8)
    rw [mul_add, ← mul_div_assoc] at h; linarith
  have h6_le_8 : 6 / ε ≤ 8 / ε := by rw [div_le_div_iff₀ hε0 hε0]; linarith
  refine ⟨hMa_eps, hMa_sc, by linarith, by linarith,
    hMb_sq, by linarith, by linarith,
    hRa_eps, hRa_sc, by linarith, by linarith,
    hRb_sq, by linarith, by linarith⟩

end MotzkinRobinsonUpper

end PutinarDegree

end
