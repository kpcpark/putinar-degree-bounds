module

public import PutinarDegree.Lukacs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Putinar Degree Bounds — Module 3: Chebyshev Extremal Growth & Analytic Trigonometry
(`PutinarDegree/Chebyshev.lean`)

Provides the unified analytic toolkit shared across Problems `P1`/`P2`, `P10a-c`, `P11a-c`,
`P12`, `P13`, and `P14`:
1. Chebyshev `T_n` / `U_n` bounds on `[-1, 1]` (`|T_n| ≤ 1`, `|U_n| ≤ n + 1`) and strict
   monotonicity + quantitative lower bound `U_{m-1}(1 + x) ≥ m + m(m² - 1) x / 3` on `[1, ∞)`
   (serving both `P14` and `P13`).
2. Unified Chebyshev extremal growth outside `[-1, 1]` via Mathlib's
   `Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one` (`k = 0`),
   hyperbolic upper bound `T_D(1 + δ) ≤ cosh(D √(2δ))`, and the 1-line degree lower bound
   `degree_ge_of_chebyshev_growth` (discharging both `P14` and `P12`).
3. Elementary Taylor bounds for `sin`, strict monotonicity of `u ↦ u cot u` on `(0, π/2)`
   giving the unified `k = 1` worst-case reduction for Motzkin & Robinson (`[M1](a)`),
   and `StrictMono Real.tanh` for the negative root `r₀` in `P1`/`P2` (`[m1]`).
-/

@[expose] public section

namespace PutinarDegree

open Polynomial Polynomial.Chebyshev Real

/-! ### Section 1: Chebyshev `T_n` & `U_n` Bounds on `[-1, 1]` and `[1, ∞)` -/

section ChebyshevBounds

theorem abs_sin_nat_mul_le (n : ℕ) (θ : ℝ) : |sin (n * θ)| ≤ (n : ℝ) * |sin θ| := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, sin_add]
    calc
      |sin (n * θ) * cos θ + cos (n * θ) * sin θ|
          ≤ |sin (n * θ) * cos θ| + |cos (n * θ) * sin θ| := abs_add_le _ _
      _ = |sin (n * θ)| * |cos θ| + |cos (n * θ)| * |sin θ| := by rw [abs_mul, abs_mul]
      _ ≤ |sin (n * θ)| * 1 + 1 * |sin θ| := by
            gcongr
            · exact abs_cos_le_one θ
            · exact abs_cos_le_one (n * θ)
      _ = |sin (n * θ)| + |sin θ| := by ring
      _ ≤ (n : ℝ) * |sin θ| + |sin θ| := by linarith
      _ = ((n : ℝ) + 1) * |sin θ| := by ring

theorem abs_T_eval_le_one (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(T ℝ n).eval x| ≤ 1 := by
  have hcos : cos (arccos x) = x := cos_arccos hx.1 hx.2
  rw [← hcos, T_real_cos]
  exact abs_cos_le_one _

theorem U_eval_neg_one : ∀ n : ℕ, (U ℝ n).eval (-1) = (-1 : ℝ) ^ n * ((n : ℝ) + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp; ring
    · have hrec := congr_arg (Polynomial.eval (-1 : ℝ)) (U_add_two ℝ (k : ℤ))
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hrec
      have h1 : ((k : ℤ) + 2 : ℤ) = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
      have h2 : ((k : ℤ) + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, h2] at hrec
      rw [hrec, ih (k + 1) (by omega), ih k (by omega)]
      push_cast
      ring

theorem abs_U_eval_le (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(U ℝ n).eval x| ≤ (n : ℝ) + 1 := by
  by_cases hx1 : x = 1
  · subst hx1
    rw [U_eval_one]
    have hnn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    simp [abs_of_nonneg hnn]
  by_cases hxm1 : x = -1
  · subst hxm1
    rw [U_eval_neg_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hnn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    rw [abs_of_nonneg hnn]
  · have hlt1 : x < 1 := lt_of_le_of_ne hx.2 hx1
    have hgt1 : -1 < x := lt_of_le_of_ne hx.1 (Ne.symm hxm1)
    set θ := arccos x
    have hcos : cos θ = x := cos_arccos hx.1 hx.2
    have hsin_pos : 0 < sin θ := by
      apply sin_pos_of_pos_of_lt_pi
      · exact arccos_pos.mpr hlt1
      · exact arccos_lt_pi.mpr hgt1
    have hU := U_real_cos θ (n : ℤ)
    rw [hcos] at hU
    have hcast : (((n : ℤ) + 1 : ℤ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ := by push_cast; ring
    have hU' : (U ℝ n).eval x * sin θ = sin (((n + 1 : ℕ) : ℝ) * θ) := by
      simpa [hcast] using hU
    have hmul : |(U ℝ n).eval x| * sin θ = |sin (((n + 1 : ℕ) : ℝ) * θ)| := by
      rw [← abs_of_pos hsin_pos, ← abs_mul, hU']
    have hle := abs_sin_nat_mul_le (n + 1) θ
    rw [abs_of_pos hsin_pos, ← hmul] at hle
    have hdiv := le_of_mul_le_mul_right hle hsin_pos
    simpa [Nat.cast_add, Nat.cast_one] using hdiv

/-- Simultaneous inductive lower bound on `U_k(1 + x)` and its first differences
    `U_k(1 + x) - U_{k-1}(1 + x)` for `x ≥ 0`. -/
private theorem U_one_add_diff_and_val {x : ℝ} (hx : 0 ≤ x) :
    ∀ k : ℕ,
      1 + (k : ℝ) * ((k : ℝ) + 1) * x ≤ (U ℝ k).eval (1 + x) - (U ℝ ((k : ℤ) - 1)).eval (1 + x) ∧
      ((k : ℝ) + 1) + ((k : ℝ) + 1) * (((k : ℝ) + 1) ^ 2 - 1) / 3 * x ≤ (U ℝ k).eval (1 + x) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨hdiff, hval⟩
    have hrec := congr_arg (Polynomial.eval (1 + x)) (U_add_two ℝ ((k : ℤ) - 1))
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hrec
    have ha : ((k : ℤ) - 1 + 2 : ℤ) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    have hb : ((k : ℤ) - 1 + 1 : ℤ) = (k : ℤ) := by ring
    rw [ha, hb] at hrec
    have hstep : (U ℝ (k + 1 : ℕ)).eval (1 + x) - (U ℝ k).eval (1 + x) =
        ((U ℝ k).eval (1 + x) - (U ℝ ((k : ℤ) - 1)).eval (1 + x)) +
          2 * x * (U ℝ k).eval (1 + x) := by
      rw [hrec]; ring
    have hval_ge : (k : ℝ) + 1 ≤ (U ℝ k).eval (1 + x) := by
      have hnonneg : 0 ≤ ((k : ℝ) + 1) * (((k : ℝ) + 1) ^ 2 - 1) / 3 * x := by
        have hk2 : 0 ≤ ((k : ℝ) + 1) ^ 2 - 1 := by nlinarith
        positivity
      linarith
    have hdiff_succ : 1 + ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) * x ≤
        (U ℝ (k + 1 : ℕ)).eval (1 + x) - (U ℝ (((k + 1 : ℕ) : ℤ) - 1)).eval (1 + x) := by
      have hsub : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by push_cast; ring
      rw [hsub, hstep]
      push_cast
      nlinarith
    refine ⟨hdiff_succ, ?_⟩
    have hsub : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by push_cast; ring
    rw [hsub] at hdiff_succ
    push_cast at hdiff_succ ⊢
    nlinarith

/-- Quantitative lower bound `U_{m-1}(1 + x) ≥ m + m(m² - 1) x / 3` for all `m ≥ 1` and `x ≥ 0`
    (serving both Problem 13 and Problem 14). -/
theorem U_eval_one_add_ge {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    (m : ℝ) + (m : ℝ) * ((m : ℝ) ^ 2 - 1) / 3 * x ≤ (U ℝ ((m - 1 : ℕ) : ℤ)).eval (1 + x) := by
  have h := (U_one_add_diff_and_val hx (m - 1)).2
  have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    have : m - 1 + 1 = m := Nat.sub_add_cancel hm
    exact_mod_cast this
  rwa [hm1] at h

/-- `U_n` is strictly increasing on `[1, ∞)` for every `n ≥ 1`. -/
theorem U_strictMonoOn_Ici_one {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (fun x : ℝ => (U ℝ n).eval x) (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx1 : 1 ≤ x := hx
  have hind : ∀ k : ℕ,
      (U ℝ k).eval x ≤ (U ℝ k).eval y ∧
      (1 ≤ k → (U ℝ k).eval x < (U ℝ k).eval y) ∧
      (U ℝ k).eval x - (U ℝ ((k : ℤ) - 1)).eval x ≤
        (U ℝ k).eval y - (U ℝ ((k : ℤ) - 1)).eval y := by
    intro k
    induction k with
    | zero =>
      have hm1 : U ℝ (-1) = 0 := U_neg_one ℝ
      simp [hm1]
    | succ k ih =>
      rcases ih with ⟨hle, _, hdiff⟩
      have hrec_x := congr_arg (Polynomial.eval x) (U_add_two ℝ ((k : ℤ) - 1))
      have hrec_y := congr_arg (Polynomial.eval y) (U_add_two ℝ ((k : ℤ) - 1))
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hrec_x hrec_y
      have ha : ((k : ℤ) - 1 + 2 : ℤ) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      have hb : ((k : ℤ) - 1 + 1 : ℤ) = (k : ℤ) := by ring
      rw [ha, hb] at hrec_x hrec_y
      have hpos_x : 0 < (U ℝ k).eval x := by
        have h := (U_one_add_diff_and_val (x := x - 1) (by linarith) k).2
        have heq : 1 + (x - 1) = x := by ring
        rw [heq] at h
        have hnn : 0 ≤ ((k : ℝ) + 1) * (((k : ℝ) + 1) ^ 2 - 1) / 3 * (x - 1) := by
          have hk2 : 0 ≤ ((k : ℝ) + 1) ^ 2 - 1 := by nlinarith
          have hc1 : 0 ≤ x - 1 := by linarith
          positivity
        linarith
      have hsub : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by push_cast; ring
      have hstep_x : (U ℝ (k + 1 : ℕ)).eval x - (U ℝ k).eval x =
          ((U ℝ k).eval x - (U ℝ ((k : ℤ) - 1)).eval x) +
            2 * (x - 1) * (U ℝ k).eval x := by rw [hrec_x]; ring
      have hstep_y : (U ℝ (k + 1 : ℕ)).eval y - (U ℝ k).eval y =
          ((U ℝ k).eval y - (U ℝ ((k : ℤ) - 1)).eval y) +
            2 * (y - 1) * (U ℝ k).eval y := by rw [hrec_y]; ring
      have hdiff_lt : (U ℝ (k + 1 : ℕ)).eval x - (U ℝ k).eval x <
          (U ℝ (k + 1 : ℕ)).eval y - (U ℝ k).eval y := by
        rw [hstep_x, hstep_y]
        have hc_lt : x - 1 < y - 1 := by linarith
        have hc_nn : 0 ≤ x - 1 := by linarith
        nlinarith
      refine ⟨by linarith, fun _ => by linarith, ?_⟩
      rw [hsub]; linarith
  exact (hind n).2.1 hn

end ChebyshevBounds

/-! ### Section 2: Unified Chebyshev Extremal Growth Outside `[-1, 1]` -/

section ChebyshevExtremal

theorem exists_cosh_eq_of_one_le {x : ℝ} (hx : 1 ≤ x) : ∃ u : ℝ, 0 ≤ u ∧ cosh u = x := by
  have hx2 : 0 ≤ x ^ 2 - 1 := by nlinarith
  set r := Real.sqrt (x ^ 2 - 1)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = x ^ 2 - 1 := Real.sq_sqrt hx2
  have hge1 : 1 ≤ x + r := by linarith
  have hpos : 0 < x + r := by linarith
  refine ⟨Real.log (x + r), Real.log_nonneg hge1, ?_⟩
  rw [cosh_eq, Real.exp_neg, Real.exp_log hpos]
  have hprod : (x + r) * (x - r) = 1 := by nlinarith
  have hinv : (x + r)⁻¹ = x - r := by
    apply inv_eq_of_mul_eq_one_right hprod
  rw [hinv]; ring

theorem cosh_ge_one_add_half_sq (u : ℝ) : 1 + u ^ 2 / 2 ≤ cosh u := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → 1 + t ^ 2 / 2 ≤ cosh t := by
    intro t ht
    have hsinh : ∀ s : ℝ, 0 ≤ s → s ≤ sinh s := by
      intro s hs
      have hmono : MonotoneOn (fun r : ℝ => sinh r - r) (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact (continuous_sinh.sub continuous_id).continuousOn
        · exact (differentiable_sinh.sub differentiable_id).differentiableOn
        · intro r _
          have hd : HasDerivAt (fun r : ℝ => sinh r - r) (cosh r - 1) r :=
            (hasDerivAt_sinh r).sub (hasDerivAt_id r)
          rw [hd.deriv]
          linarith [one_le_cosh r]
      have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
      simp only [sinh_zero, sub_zero] at h0
      linarith
    have hmono2 : MonotoneOn (fun r : ℝ => cosh r - (1 + r ^ 2 / 2)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_cosh.sub (continuous_const.add ((continuous_pow 2).div_const 2))).continuousOn
      · exact (differentiable_cosh.sub
          (differentiable_const _ |>.add ((differentiable_pow 2).div_const 2))).differentiableOn
      · intro r hr
        have hd : HasDerivAt (fun r : ℝ => cosh r - (1 + r ^ 2 / 2)) (sinh r - r) r := by
          have h1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2 / 2) r r := by
            have hp : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by
              simpa using (hasDerivAt_pow 2 r)
            have hd2 := (hasDerivAt_const r (1 : ℝ)).add (hp.div_const 2)
            convert hd2 using 1; ring
          exact (hasDerivAt_cosh r).sub h1
        rw [hd.deriv]
        have hr0 : 0 ≤ r := le_of_lt (by simpa using hr)
        linarith [hsinh r hr0]
    have h0 := hmono2 (Set.mem_Ici.mpr le_rfl) ht ht
    simp at h0
    linarith
  rcases le_total 0 u with hu | hu
  · exact hnonneg u hu
  · have := hnonneg (-u) (neg_nonneg.mpr hu)
    simpa [cosh_neg, neg_sq] using this

theorem T_monotoneOn_Ici_one (n : ℕ) :
    MonotoneOn (fun x : ℝ => (T ℝ n).eval x) (Set.Ici 1) := by
  intro x hx y hy hxy
  obtain ⟨u, hu, rfl⟩ := exists_cosh_eq_of_one_le hx
  obtain ⟨v, hv, rfl⟩ := exists_cosh_eq_of_one_le hy
  dsimp only
  rw [T_real_cosh, T_real_cosh]
  have huv : u ≤ v := by
    by_contra hlt
    push Not at hlt
    have hgt := Real.cosh_strictMonoOn (Set.mem_Ici.mpr hv) (Set.mem_Ici.mpr hu) hlt
    linarith
  have hmul : (n : ℝ) * u ≤ (n : ℝ) * v := mul_le_mul_of_nonneg_left huv (Nat.cast_nonneg n)
  rcases eq_or_lt_of_le hmul with heq | hlt
  · exact le_of_eq (congr_arg cosh heq)
  · exact le_of_lt (Real.cosh_strictMonoOn
      (Set.mem_Ici.mpr (mul_nonneg (Nat.cast_nonneg n) hu))
      (Set.mem_Ici.mpr (mul_nonneg (Nat.cast_nonneg n) hv)) hlt)

theorem T_eval_one_add_le_cosh (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (T ℝ n).eval (1 + δ) ≤ cosh ((n : ℝ) * Real.sqrt (2 * δ)) := by
  set u := Real.sqrt (2 * δ)
  have hle : 1 + δ ≤ cosh u := by
    have h := cosh_ge_one_add_half_sq u
    have hsq : u ^ 2 = 2 * δ := Real.sq_sqrt (by linarith)
    rw [hsq] at h
    linarith
  have hmono : (T ℝ n).eval (1 + δ) ≤ (T ℝ n).eval (cosh u) :=
    T_monotoneOn_Ici_one n (Set.mem_Ici.mpr (by linarith))
      (Set.mem_Ici.mpr (one_le_cosh u)) hle
  rwa [T_real_cosh] at hmono

/-- Chebyshev extremal growth outside `[-1, 1]` directly from Mathlib's
    `Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one` (`k = 0`). -/
theorem chebyshev_extremal_outside {D : ℕ} {p : ℝ[X]} {t : ℝ}
    (ht : 1 ≤ t) (hdeg : p.natDegree ≤ D)
    (hbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) :
    p.eval t ≤ (T ℝ D).eval t := by
  have hdeg' : p.degree ≤ D := le_trans degree_le_natDegree (Nat.cast_le.mpr hdeg)
  simpa using eval_iterate_derivative_le_of_forall_abs_le_one (n := D) (P := p) (k := 0)
    ht hdeg' hbnd

/-- Affine Chebyshev extremal growth on any interval `[a, b]` evaluated at `x₀ ≥ b`. -/
theorem chebyshev_extremal_affine {D : ℕ} {p : ℝ[X]} {a b x₀ : ℝ}
    (hab : a < b) (hx₀ : b ≤ x₀) (hdeg : p.natDegree ≤ D)
    (hbnd : ∀ x ∈ Set.Icc a b, |p.eval x| ≤ 1) :
    p.eval x₀ ≤ (T ℝ D).eval ((2 * x₀ - a - b) / (b - a)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set φ : ℝ[X] := C ((b - a) / 2) * X + C ((a + b) / 2)
  set q : ℝ[X] := p.comp φ
  have hφ_deg : φ.natDegree ≤ 1 := by
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by simp))
    exact le_trans (natDegree_C_mul_le _ _) (by simp)
  have hq_deg : q.natDegree ≤ D := by
    refine le_trans natDegree_comp_le ?_
    have := Nat.mul_le_mul hdeg hφ_deg
    simpa using this
  have hq_bnd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |q.eval t| ≤ 1 := by
    intro t ht
    rw [eval_comp]
    apply hbnd
    simp only [φ, eval_add, eval_mul, eval_C, eval_X]
    constructor <;> nlinarith [ht.1, ht.2]
  set t₀ : ℝ := (2 * x₀ - a - b) / (b - a)
  have ht₀ : 1 ≤ t₀ := by
    rw [le_div_iff₀ hba]; linarith
  have hφ_t₀ : φ.eval t₀ = x₀ := by
    simp only [φ, t₀, eval_add, eval_mul, eval_C, eval_X]
    field_simp; ring
  have h := chebyshev_extremal_outside ht₀ hq_deg hq_bnd
  rwa [eval_comp, hφ_t₀] at h

/-- Unified degree lower bound from Chebyshev extremal growth (serves BOTH `P14` and `P12`). -/
theorem degree_ge_of_chebyshev_growth {D : ℕ} {p : ℝ[X]} {a b x₀ δ c : ℝ}
    (hab : a < b) (hx₀ : b ≤ x₀) (hδ : 0 < δ) (hc : 0 ≤ c)
    (ht : (2 * x₀ - a - b) / (b - a) ≤ 1 + δ)
    (hdeg : p.natDegree ≤ D)
    (hbnd : ∀ x ∈ Set.Icc a b, |p.eval x| ≤ 1)
    (hval : cosh c < p.eval x₀) :
    c / Real.sqrt (2 * δ) < (D : ℝ) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have ht1 : 1 ≤ (2 * x₀ - a - b) / (b - a) := by rw [le_div_iff₀ hba]; linarith
  have h1 : p.eval x₀ ≤ (T ℝ D).eval ((2 * x₀ - a - b) / (b - a)) :=
    chebyshev_extremal_affine hab hx₀ hdeg hbnd
  have h2 : (T ℝ D).eval ((2 * x₀ - a - b) / (b - a)) ≤ (T ℝ D).eval (1 + δ) :=
    T_monotoneOn_Ici_one D (Set.mem_Ici.mpr ht1) (Set.mem_Ici.mpr (by linarith)) ht
  have h3 : (T ℝ D).eval (1 + δ) ≤ cosh ((D : ℝ) * Real.sqrt (2 * δ)) :=
    T_eval_one_add_le_cosh D (le_of_lt hδ)
  have hcosh_lt : cosh c < cosh ((D : ℝ) * Real.sqrt (2 * δ)) := lt_of_lt_of_le hval (le_trans h1 (le_trans h2 h3))
  have hmul_lt : c < (D : ℝ) * Real.sqrt (2 * δ) := by
    by_contra hle
    push Not at hle
    have hDnn : 0 ≤ (D : ℝ) * Real.sqrt (2 * δ) := by positivity
    have hmono : cosh ((D : ℝ) * Real.sqrt (2 * δ)) ≤ cosh c := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact le_of_eq (congr_arg cosh heq)
      · exact le_of_lt (Real.cosh_strictMonoOn (Set.mem_Ici.mpr hDnn) (Set.mem_Ici.mpr hc) hlt)
    linarith
  have hsq_pos : 0 < Real.sqrt (2 * δ) := Real.sqrt_pos.mpr (by linarith)
  rwa [div_lt_iff₀ hsq_pos]

/-- Numeric constant for Problem 14 (`cosh(2√2/3) < 5/3`). -/
theorem cosh_two_sqrt2_div_three_lt : cosh (2 * Real.sqrt 2 / 3) < 5 / 3 := by
  have he_lt : exp 1 < 2.72 := lt_trans exp_one_lt_d9 (by norm_num)
  have he_gt : 2.7 < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
  have hinv_lt : (exp 1)⁻¹ < 1 / 2.7 := by
    rw [one_div]; exact inv_strictAnti₀ (by norm_num) he_gt
  have hcosh1 : cosh 1 < 5 / 3 := by
    rw [cosh_eq, exp_neg]
    linarith
  have hlt1 : 2 * Real.sqrt 2 / 3 < 1 := by
    have hsq : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hnn : 0 ≤ 2 * Real.sqrt 2 / 3 := by positivity
  exact lt_trans (Real.cosh_strictMonoOn (Set.mem_Ici.mpr hnn) (Set.mem_Ici.mpr (by norm_num)) hlt1) hcosh1

/-- Numeric constant for Problem 12 (`cosh 2 < 43 / 11`). -/
theorem cosh_two_lt : cosh 2 < 43 / 11 := by
  have he_lt : exp 1 < 2.72 := lt_trans exp_one_lt_d9 (by norm_num)
  have he_gt : 2.7 < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
  have he2_eq : exp 2 = (exp 1) ^ 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
  have he2_lt : exp 2 < 7.4 := by
    rw [he2_eq]; nlinarith [exp_pos 1]
  have he2_gt : 7.29 < exp 2 := by
    rw [he2_eq]; nlinarith [exp_pos 1]
  have hinv_lt : (exp 2)⁻¹ < 1 / 7.29 := by
    rw [one_div]; exact inv_strictAnti₀ (by norm_num) he2_gt
  rw [cosh_eq, exp_neg]
  linarith

end ChebyshevExtremal

/-! ### Section 3: Analytic Trigonometry for `P14`, `P10`/`P11` (`u cot u`), and `P1`/`P2` (`tanh`) -/

section AnalyticTrig

theorem one_sub_cos_le_sin_sq {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (π / 2)) :
    1 - cos θ ≤ sin θ ^ 2 := by
  have hc0 : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hc1 : cos θ ≤ 1 := cos_le_one θ
  have hpyth : sin θ ^ 2 + cos θ ^ 2 = 1 := sin_sq_add_cos_sq θ
  nlinarith

theorem sin_ge_sub_cube {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ sin t := by
  have hcos : ∀ s : ℝ, 0 ≤ s → 1 - s ^ 2 / 2 ≤ cos s := by
    intro s hs
    have hmono : MonotoneOn (fun r : ℝ => cos r - (1 - r ^ 2 / 2)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
      · exact (differentiable_cos.sub
          (differentiable_const _ |>.sub ((differentiable_pow 2).div_const 2))).differentiableOn
      · intro r hr
        have hd : HasDerivAt (fun r : ℝ => cos r - (1 - r ^ 2 / 2)) (-sin r + r) r := by
          have h1 : HasDerivAt (fun r : ℝ => 1 - r ^ 2 / 2) (-r) r := by
            have hp : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by
              simpa using (hasDerivAt_pow 2 r)
            have hd2 := (hasDerivAt_const r (1 : ℝ)).sub (hp.div_const 2)
            convert hd2 using 1; ring
          have := (hasDerivAt_cos r).sub h1
          convert this using 1; ring
        rw [hd.deriv]
        have hr0 : 0 ≤ r := le_of_lt (by simpa using hr)
        linarith [sin_le hr0]
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) hs hs
    simp at h0
    linarith
  have hmono : MonotoneOn (fun r : ℝ => sin r - (r - r ^ 3 / 6)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_sin.sub (continuous_id.sub ((continuous_pow 3).div_const 6))).continuousOn
    · exact (differentiable_sin.sub
        (differentiable_id.sub ((differentiable_pow 3).div_const 6))).differentiableOn
    · intro r hr
      have hd : HasDerivAt (fun r : ℝ => sin r - (r - r ^ 3 / 6)) (cos r - (1 - r ^ 2 / 2)) r := by
        have h1 : HasDerivAt (fun r : ℝ => r - r ^ 3 / 6) (1 - r ^ 2 / 2) r := by
          have hp : HasDerivAt (fun r : ℝ => r ^ 3) (3 * r ^ 2) r := by
            simpa using (hasDerivAt_pow 3 r)
          have hd2 : HasDerivAt (fun r : ℝ => r - r ^ 3 / 6) (1 - 3 * r ^ 2 / 6) r :=
            (hasDerivAt_id' r).sub (hp.div_const 6)
          convert hd2 using 1; ring
        exact (hasDerivAt_sin r).sub h1
      rw [hd.deriv]
      have hr0 : 0 ≤ r := le_of_lt (by simpa using hr)
      linarith [hcos r hr0]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp at h0
  linarith

theorem sin_le_sub_cube_add_fifth {t : ℝ} (ht : 0 ≤ t) :
    sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  have hcos : ∀ s : ℝ, 0 ≤ s → cos s ≤ 1 - s ^ 2 / 2 + s ^ 4 / 24 := by
    intro s hs
    have hmono : MonotoneOn (fun r : ℝ => (1 - r ^ 2 / 2 + r ^ 4 / 24) - cos r) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (((continuous_const.sub ((continuous_pow 2).div_const 2)).add
          ((continuous_pow 4).div_const 24)).sub continuous_cos).continuousOn
      · exact (((differentiable_const _ |>.sub ((differentiable_pow 2).div_const 2)).add
          ((differentiable_pow 4).div_const 24)).sub differentiable_cos).differentiableOn
      · intro r hr
        have hd : HasDerivAt (fun r : ℝ => (1 - r ^ 2 / 2 + r ^ 4 / 24) - cos r)
            (sin r - (r - r ^ 3 / 6)) r := by
          have hp2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by
            simpa using (hasDerivAt_pow 2 r)
          have hp4 : HasDerivAt (fun r : ℝ => r ^ 4) (4 * r ^ 3) r := by
            simpa using (hasDerivAt_pow 4 r)
          have h1 := ((hasDerivAt_const r (1 : ℝ)).sub (hp2.div_const 2)).add (hp4.div_const 24)
          have h2 := h1.sub (hasDerivAt_cos r)
          convert h2 using 1; ring
        rw [hd.deriv]
        have hr0 : 0 ≤ r := le_of_lt (by simpa using hr)
        linarith [sin_ge_sub_cube hr0]
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) hs hs
    simp at h0
    linarith
  have hmono : MonotoneOn (fun r : ℝ => (r - r ^ 3 / 6 + r ^ 5 / 120) - sin r) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (((continuous_id.sub ((continuous_pow 3).div_const 6)).add
        ((continuous_pow 5).div_const 120)).sub continuous_sin).continuousOn
    · exact (((differentiable_id.sub ((differentiable_pow 3).div_const 6)).add
        ((differentiable_pow 5).div_const 120)).sub differentiable_sin).differentiableOn
    · intro r hr
      have hd : HasDerivAt (fun r : ℝ => (r - r ^ 3 / 6 + r ^ 5 / 120) - sin r)
          ((1 - r ^ 2 / 2 + r ^ 4 / 24) - cos r) r := by
        have hp3 : HasDerivAt (fun r : ℝ => r ^ 3) (3 * r ^ 2) r := by
          simpa using (hasDerivAt_pow 3 r)
        have hp5 : HasDerivAt (fun r : ℝ => r ^ 5) (5 * r ^ 4) r := by
          simpa using (hasDerivAt_pow 5 r)
        have h1 : HasDerivAt (fun r : ℝ => r - r ^ 3 / 6 + r ^ 5 / 120)
            (1 - 3 * r ^ 2 / 6 + 5 * r ^ 4 / 120) r :=
          ((hasDerivAt_id' r).sub (hp3.div_const 6)).add (hp5.div_const 120)
        have h2 : HasDerivAt (fun r : ℝ => r - r ^ 3 / 6 + r ^ 5 / 120 - sin r)
            (1 - 3 * r ^ 2 / 6 + 5 * r ^ 4 / 120 - cos r) r :=
          h1.sub (hasDerivAt_sin r)
        convert h2 using 1; ring
      rw [hd.deriv]
      have hr0 : 0 ≤ r := le_of_lt (by simpa using hr)
      linarith [hcos r hr0]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp at h0
  linarith

/-- Strict decrease of `u ↦ u * cos u / sin u` (`u cot u`) on `(0, π / 2)`
    (core monotonicity lemma for `[M1](a)` unified `k = 1` reduction of Motzkin & Robinson). -/
theorem strictAntiOn_mul_cot :
    StrictAntiOn (fun u : ℝ => u * cos u / sin u) (Set.Ioo 0 (π / 2)) := by
  have hsin_pos : ∀ u ∈ Set.Ioo (0 : ℝ) (π / 2), 0 < sin u := fun u hu =>
    sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, pi_pos])
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 (π / 2))
  · exact (continuous_id.mul continuous_cos).continuousOn.div continuous_sin.continuousOn
      fun u hu => ne_of_gt (hsin_pos u hu)
  · intro u hu
    rw [interior_Ioo] at hu
    have hsp : 0 < sin u := hsin_pos u hu
    have hnum : HasDerivAt (fun r : ℝ => r * cos r) (1 * cos u + u * (-sin u)) u :=
      (hasDerivAt_id' u).mul (hasDerivAt_cos u)
    have hquot : HasDerivAt (fun r : ℝ => r * cos r / sin r)
        (((1 * cos u + u * (-sin u)) * sin u - (u * cos u) * cos u) / sin u ^ 2) u :=
      hnum.div (hasDerivAt_sin u) (ne_of_gt hsp)
    have hd : deriv (fun r : ℝ => r * cos r / sin r) u =
        (sin u * cos u - u) / sin u ^ 2 := by
      rw [hquot.deriv]
      have hpyth : sin u ^ 2 + cos u ^ 2 = 1 := sin_sq_add_cos_sq u
      have hne : sin u ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hsp)
      field_simp
      linear_combination -u * hpyth
    rw [hd]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hsp)
    have h2 : sin (2 * u) < 2 * u := sin_lt (by linarith [hu.1])
    rw [sin_two_mul] at h2
    linarith

/-- Unified `[M1](a)` monotonicity of `α ↦ sin(y α) / sin α`:
    - for `0 < y ≤ 1`, increasing on `(0, π/2)`;
    - for `1 ≤ y`, decreasing on `(0, π / (2y))`. -/
theorem sin_div_sin_le_of_y_le_one {α₁ α₂ y : ℝ}
    (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂) (hα₂ : α₂ < π / 2) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    sin (y * α₁) / sin α₁ ≤ sin (y * α₂) / sin α₂ := by
  rcases eq_or_lt_of_le hy1 with rfl | hylt
  · have hs1 : sin α₁ ≠ 0 := ne_of_gt (sin_pos_of_pos_of_lt_pi hα₁ (by linarith [pi_pos]))
    have hs2 : sin α₂ ≠ 0 := ne_of_gt (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos]))
    simp [div_self hs1, div_self hs2]
  have hmono : MonotoneOn (fun α : ℝ => sin (y * α) / sin α) (Set.Icc α₁ α₂) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc α₁ α₂)
    · refine ((continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).div
        continuous_sin.continuousOn fun α hαm => ne_of_gt ?_
      exact sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hα₁ hαm.1)
        (lt_trans (lt_of_le_of_lt hαm.2 hα₂) (by linarith [pi_pos]))
    · refine ((differentiable_sin.comp (differentiable_const y |>.mul differentiable_id)).differentiableOn).div
        differentiable_sin.differentiableOn fun α hαm => ne_of_gt ?_
      rw [interior_Icc] at hαm
      exact sin_pos_of_pos_of_lt_pi (lt_trans hα₁ hαm.1)
        (lt_trans (lt_trans hαm.2 hα₂) (by linarith [pi_pos]))
    · intro α hαm
      rw [interior_Icc] at hαm
      have hα_pos : 0 < α := lt_trans hα₁ hαm.1
      have hα_lt : α < π / 2 := lt_trans hαm.2 hα₂
      have hyα_pos : 0 < y * α := mul_pos hy0 hα_pos
      have hyα_lt : y * α < α := by nlinarith
      have hyα_lt_pi2 : y * α < π / 2 := lt_trans hyα_lt hα_lt
      have hs1 : 0 < sin α := sin_pos_of_pos_of_lt_pi hα_pos (by linarith [pi_pos])
      have hs2 : 0 < sin (y * α) := sin_pos_of_pos_of_lt_pi hyα_pos (by linarith [pi_pos])
      have hnum : HasDerivAt (fun r : ℝ => sin (y * r)) (cos (y * α) * y) α := by
        have hlin : HasDerivAt (fun r : ℝ => y * r) y α := by
          simpa using (hasDerivAt_id' α).const_mul y
        exact (hasDerivAt_sin (y * α)).comp α hlin
      have hquot : HasDerivAt (fun r : ℝ => sin (y * r) / sin r)
          ((cos (y * α) * y * sin α - sin (y * α) * cos α) / sin α ^ 2) α :=
        hnum.div (hasDerivAt_sin α) (ne_of_gt hs1)
      rw [hquot.deriv]
      have hcot := strictAntiOn_mul_cot ⟨hyα_pos, hyα_lt_pi2⟩ ⟨hα_pos, hα_lt⟩ hyα_lt
      have hnum_pos : 0 < cos (y * α) * y * sin α - sin (y * α) * cos α := by
        have hmul : α * cos α / sin α < y * α * cos (y * α) / sin (y * α) := hcot
        rw [div_lt_div_iff₀ hs1 hs2] at hmul
        nlinarith
      exact le_of_lt (div_pos hnum_pos (sq_pos_of_pos hs1))
  exact hmono ⟨le_rfl, hα⟩ ⟨hα, le_rfl⟩ hα

theorem sin_div_sin_ge_of_one_le_y {α₁ α₂ y : ℝ}
    (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂) (hy1 : 1 ≤ y) (hyα₂ : y * α₂ < π / 2) :
    sin (y * α₂) / sin α₂ ≤ sin (y * α₁) / sin α₁ := by
  rcases eq_or_lt_of_le hy1 with rfl | hylt
  · have hs1 : sin α₁ ≠ 0 := ne_of_gt (sin_pos_of_pos_of_lt_pi hα₁ (by linarith [pi_pos]))
    have hs2 : sin α₂ ≠ 0 := ne_of_gt (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos]))
    simp [div_self hs1, div_self hs2]
  have hα₂_lt : α₂ < π / 2 := by nlinarith
  have hanti : AntitoneOn (fun α : ℝ => sin (y * α) / sin α) (Set.Icc α₁ α₂) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc α₁ α₂)
    · refine ((continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).div
        continuous_sin.continuousOn fun α hαm => ne_of_gt ?_
      exact sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hα₁ hαm.1)
        (lt_trans (lt_of_le_of_lt hαm.2 hα₂_lt) (by linarith [pi_pos]))
    · refine ((differentiable_sin.comp (differentiable_const y |>.mul differentiable_id)).differentiableOn).div
        differentiable_sin.differentiableOn fun α hαm => ne_of_gt ?_
      rw [interior_Icc] at hαm
      exact sin_pos_of_pos_of_lt_pi (lt_trans hα₁ hαm.1)
        (lt_trans (lt_trans hαm.2 hα₂_lt) (by linarith [pi_pos]))
    · intro α hαm
      rw [interior_Icc] at hαm
      have hα_pos : 0 < α := lt_trans hα₁ hαm.1
      have hα_lt : α < π / 2 := lt_trans hαm.2 hα₂_lt
      have hyα_pos : 0 < y * α := mul_pos (by linarith) hα_pos
      have hα_lt_yα : α < y * α := by nlinarith
      have hyα_lt_pi2 : y * α < π / 2 :=
        lt_trans (mul_lt_mul_of_pos_left hαm.2 (by linarith)) hyα₂
      have hs1 : 0 < sin α := sin_pos_of_pos_of_lt_pi hα_pos (by linarith [pi_pos])
      have hs2 : 0 < sin (y * α) := sin_pos_of_pos_of_lt_pi hyα_pos (by linarith [pi_pos])
      have hnum : HasDerivAt (fun r : ℝ => sin (y * r)) (cos (y * α) * y) α := by
        have hlin : HasDerivAt (fun r : ℝ => y * r) y α := by
          simpa using (hasDerivAt_id' α).const_mul y
        exact (hasDerivAt_sin (y * α)).comp α hlin
      have hquot : HasDerivAt (fun r : ℝ => sin (y * r) / sin r)
          ((cos (y * α) * y * sin α - sin (y * α) * cos α) / sin α ^ 2) α :=
        hnum.div (hasDerivAt_sin α) (ne_of_gt hs1)
      rw [hquot.deriv]
      have hcot := strictAntiOn_mul_cot ⟨hα_pos, hα_lt⟩ ⟨hyα_pos, hyα_lt_pi2⟩ hα_lt_yα
      have hnum_neg : cos (y * α) * y * sin α - sin (y * α) * cos α < 0 := by
        have hmul : y * α * cos (y * α) / sin (y * α) < α * cos α / sin α := hcot
        rw [div_lt_div_iff₀ hs2 hs1] at hmul
        nlinarith
      exact le_of_lt (div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos hs1))
  exact hanti ⟨le_rfl, hα⟩ ⟨hα, le_rfl⟩ hα

/-- Strict monotonicity of `Real.tanh` (serving the negative-root sign `[m1]` in `P1`/`P2`). -/
theorem tanh_strictMono : StrictMono Real.tanh := by
  apply strictMono_of_deriv_pos
  intro x
  have hcosh_pos : 0 < cosh x := cosh_pos x
  have hd : HasDerivAt Real.tanh (1 / cosh x ^ 2) x := by
    have hq : HasDerivAt (fun t : ℝ => sinh t / cosh t)
        ((cosh x * cosh x - sinh x * sinh x) / cosh x ^ 2) x :=
      (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (ne_of_gt hcosh_pos)
    have hfun : (fun t : ℝ => sinh t / cosh t) = Real.tanh := by
      ext t; exact (tanh_eq_sinh_div_cosh t).symm
    rw [hfun] at hq
    convert hq using 1
    have hid : cosh x ^ 2 - sinh x ^ 2 = 1 := cosh_sq_sub_sinh_sq x
    have hne : cosh x ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hcosh_pos)
    field_simp
    linarith [hid]
  rw [hd.deriv]
  exact div_pos one_pos (sq_pos_of_pos hcosh_pos)

end AnalyticTrig

end PutinarDegree

end
