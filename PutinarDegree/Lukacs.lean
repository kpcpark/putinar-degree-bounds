module

public import PutinarDegree.Base
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Putinar Degree Bounds — Module 2: Univariate SOS & Lukács Representations on `[a, b]`
(`PutinarDegree/Lukacs.lean`)

Provides:
1. Real univariate sum-of-squares theorem (`nonneg_on_real_is_two_squares`): every
   `p ∈ ℝ[X]` nonnegative on `ℝ` equals `a² + b²` with `2 * deg a ≤ deg p`, `2 * deg b ≤ deg p`.
2. Even-odd polynomial decomposition & homogeneous Möbius lifting (`homogEval`).
3. General even-degree and odd-degree Lukács representations on arbitrary compact
   intervals `[a, b]` (`a < b`) with exact degree preservation.
4. Direct bivariate `InTruncQM` lifts for:
   - `[-1, 1]` into `Q_{2N}(1 - x² - y²)` (serving Problem 14);
   - `[0, 1]` into `Q_{4N + 2k}(1 - x² - y²)` with `r = x² + y²` (serving Motzkin & Robinson);
   - `[0, √2]` into `Q_{2N + 2}(x, y, 1 - x² - y²)` via `√2 - (x + y)` (serving Problem 13).
-/

@[expose] public section

namespace PutinarDegree

open Finset Polynomial

/-! ### Section 1: Univariate Nonnegative Polynomials on `ℝ` as Two Squares -/

section RealSOS

private theorem nonneg_div_linear_sq {p q : ℝ[X]} {r : ℝ}
    (hp : ∀ x : ℝ, 0 ≤ p.eval x)
    (heq : p = (X - C r) * q) :
    q.eval r = 0 := by
  by_contra hne
  have hcont : Continuous (fun x : ℝ => q.eval x) := q.continuous
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev := hcont.continuousAt.eventually (gt_mem_nhds hlt)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ, hball⟩
    set x := r + δ / 2
    have hdist : dist x r < δ := by
      rw [Real.dist_eq]
      have : x - r = δ / 2 := by ring
      rw [this, abs_of_pos (half_pos hδ)]
      linarith
    have hqx : q.eval x < 0 := hball hdist
    have hpx : p.eval x = (x - r) * q.eval x := by rw [heq]; simp
    have hpos : 0 < x - r := by dsimp [x]; linarith
    have hneg : p.eval x < 0 := by rw [hpx]; exact mul_neg_of_pos_of_neg hpos hqx
    linarith [hp x]
  · have hev := hcont.continuousAt.eventually (lt_mem_nhds hgt)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ, hball⟩
    set x := r - δ / 2
    have hdist : dist x r < δ := by
      rw [Real.dist_eq]
      have : x - r = -(δ / 2) := by ring
      rw [this, abs_neg, abs_of_pos (half_pos hδ)]
      linarith
    have hqx : 0 < q.eval x := hball hdist
    have hpx : p.eval x = (x - r) * q.eval x := by rw [heq]; simp
    have hneg_lin : x - r < 0 := by dsimp [x]; linarith
    have hneg : p.eval x < 0 := by rw [hpx]; exact mul_neg_of_neg_of_pos hneg_lin hqx
    linarith [hp x]

private theorem nonneg_of_mul_sq_nonneg {h : ℝ[X]} {r : ℝ}
    (hp : ∀ x : ℝ, 0 ≤ ((X - C r) ^ 2 * h).eval x) :
    ∀ x : ℝ, 0 ≤ h.eval x := by
  intro x
  by_cases hxr : x = r
  · subst hxr
    by_contra hlt
    push Not at hlt
    have hcont : Continuous (fun t : ℝ => h.eval t) := h.continuous
    have hev := hcont.continuousAt.eventually (gt_mem_nhds hlt)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ, hball⟩
    set t := x + δ / 2
    have hdist : dist t x < δ := by
      rw [Real.dist_eq]
      have : t - x = δ / 2 := by ring
      rw [this, abs_of_pos (half_pos hδ)]
      linarith
    have hht : h.eval t < 0 := hball hdist
    have hpt := hp t
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hpt
    have hsq : 0 < (t - x) ^ 2 := sq_pos_of_ne_zero (by dsimp [t]; linarith)
    nlinarith
  · have hpt := hp x
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hpt
    have hsq : 0 < (x - r) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxr)
    nlinarith

private theorem quad_monic_and_deg (u v : ℝ) :
    ((X - C u) ^ 2 + C (v ^ 2) : ℝ[X]).Monic ∧
    ((X - C u) ^ 2 + C (v ^ 2) : ℝ[X]).natDegree = 2 := by
  have hm : ((X - C u : ℝ[X]) ^ 2).Monic := (monic_X_sub_C u).pow 2
  have hd : ((X - C u : ℝ[X]) ^ 2).natDegree = 2 := by
    rw [natDegree_pow, natDegree_X_sub_C]
  have hlt : (C (v ^ 2) : ℝ[X]).degree < ((X - C u : ℝ[X]) ^ 2).degree := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, hd]
    exact lt_of_le_of_lt degree_C_le (by decide)
  refine ⟨hm.add_of_left hlt, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt hlt, hd]

private theorem complex_quad_dvd_real {p : ℝ[X]} {z : ℂ}
    (hz_root : (p.map (algebraMap ℝ ℂ)).eval z = 0)
    (hz_im : z.im ≠ 0) :
    ∃ h : ℝ[X], p = ((X - C z.re) ^ 2 + C (z.im ^ 2)) * h := by
  set Q : ℝ[X] := (X - C z.re) ^ 2 + C (z.im ^ 2) with hQ_def
  obtain ⟨hQ_monic, hQ_deg⟩ := quad_monic_and_deg z.re z.im
  have hdiv : p %ₘ Q + Q * (p /ₘ Q) = p := Polynomial.modByMonic_add_div p Q
  set R := p %ₘ Q with hR_def
  set H := p /ₘ Q with hH_def
  have hR_deg : R.degree < Q.degree := Polynomial.degree_modByMonic_lt p hQ_monic
  have hR_nat : R.natDegree ≤ 1 := by
    by_cases hR0 : R = 0
    · simp [hR0]
    · rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hQ_monic.ne_zero,
        hQ_deg] at hR_deg
      norm_cast at hR_deg
      omega
  have hR_lin : R = C (R.coeff 1) * X + C (R.coeff 0) := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      have hne1 : (1 : ℕ) ≠ n + 2 := by omega
      have hne0 : n + 2 ≠ 0 := by omega
      simp only [hne1, hne0, ↓reduceIte, mul_zero, add_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hQz : (Q.map (algebraMap ℝ ℂ)).eval z = 0 := by
    rw [hQ_def]
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, eval_add, eval_pow, eval_sub, eval_X, eval_C]
    have halg : ∀ r : ℝ, (algebraMap ℝ ℂ) r = (r : ℂ) := fun _ => rfl
    simp only [halg]
    have hz_decomp : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hz_decomp, mul_pow, Complex.I_sq]
    push_cast
    ring
  have hRz : (R.map (algebraMap ℝ ℂ)).eval z = 0 := by
    have h1 := congr_arg (fun q : ℝ[X] => (q.map (algebraMap ℝ ℂ)).eval z) hdiv
    simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul] at h1
    rw [hQz, zero_mul, add_zero, hz_root] at h1
    exact h1
  rw [hR_lin] at hRz
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    eval_add, eval_mul, eval_C, eval_X] at hRz
  have halg : ∀ r : ℝ, (algebraMap ℝ ℂ) r = (r : ℂ) := fun _ => rfl
  simp only [halg] at hRz
  have him := congr_arg Complex.im hRz
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.zero_im] at him
  have hc1 : R.coeff 1 = 0 := (mul_eq_zero.mp him).resolve_right hz_im
  have hre := congr_arg Complex.re hRz
  simp only [hc1, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_re,
    Complex.zero_re] at hre
  have hR_zero : R = 0 := by rw [hR_lin, hc1, hre]; simp
  refine ⟨H, ?_⟩
  rw [hR_zero, zero_add] at hdiv
  exact hdiv.symm

/-- Every real univariate polynomial nonnegative on `ℝ` is a sum of two squares with exact
    degree bounds `2 * deg a ≤ deg p` and `2 * deg b ≤ deg p`. -/
theorem nonneg_on_real_is_two_squares :
    ∀ (n : ℕ) (p : ℝ[X]), p.natDegree ≤ n → (∀ x : ℝ, 0 ≤ p.eval x) →
      ∃ a b : ℝ[X], p = a ^ 2 + b ^ 2 ∧ 2 * a.natDegree ≤ p.natDegree ∧
        2 * b.natDegree ≤ p.natDegree := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hdeg hp
    by_cases hp0 : p = 0
    · exact ⟨0, 0, by simp [hp0], by simp [hp0], by simp [hp0]⟩
    by_cases hdeg0 : p.natDegree = 0
    · have hconst : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : 0 ≤ p.coeff 0 := by
        have h0 := hp 0
        rw [hconst, eval_C] at h0
        exact h0
      refine ⟨C (Real.sqrt (p.coeff 0)), 0, ?_, by simp, by simp⟩
      conv_lhs => rw [hconst]
      rw [zero_pow two_ne_zero, add_zero, ← map_pow, Real.sq_sqrt hc0]
    · have hpos_deg : 0 < p.natDegree := Nat.pos_of_ne_zero hdeg0
      have hmap_deg : (p.map (algebraMap ℝ ℂ)).natDegree = p.natDegree :=
        Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective p
      have hmap_ne : p.map (algebraMap ℝ ℂ) ≠ 0 := by
        intro h0
        rw [h0, natDegree_zero] at hmap_deg
        omega
      have hdeg_pos_c : 0 < (p.map (algebraMap ℝ ℂ)).degree := by
        rw [Polynomial.degree_eq_natDegree hmap_ne, hmap_deg]
        exact_mod_cast hpos_deg
      obtain ⟨z, hz⟩ := Complex.exists_root hdeg_pos_c
      rw [Polynomial.IsRoot] at hz
      by_cases him : z.im = 0
      · have hz_eq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
        have hr_root : p.eval z.re = 0 := by
          have hhom : (p.map (algebraMap ℝ ℂ)).eval ((algebraMap ℝ ℂ) z.re) =
              (algebraMap ℝ ℂ) (p.eval z.re) := Polynomial.eval_map_apply (algebraMap ℝ ℂ) z.re
          have hzr : (z.re : ℂ) = (algebraMap ℝ ℂ) z.re := rfl
          rw [hz_eq, hzr, hhom] at hz
          exact Complex.ofReal_eq_zero.mp hz
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr_root
        have hqr : q.eval z.re = 0 := nonneg_div_linear_sq hp hq
        obtain ⟨h, hh⟩ := Polynomial.dvd_iff_isRoot.mpr hqr
        have hpeq : p = (X - C z.re) ^ 2 * h := by
          rw [hq, hh]; ring
        have hh_ne : h ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hpeq; exact hp0 hpeq
        have hlin_ne : (X - C z.re : ℝ[X]) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero z.re)
        have hlin_deg : ((X - C z.re : ℝ[X]) ^ 2).natDegree = 2 := by
          rw [natDegree_pow, natDegree_X_sub_C]
        have hp_deg_eq : p.natDegree = 2 + h.natDegree := by
          rw [hpeq, natDegree_mul hlin_ne hh_ne, hlin_deg]
        have hh_nonneg : ∀ x : ℝ, 0 ≤ h.eval x :=
          nonneg_of_mul_sq_nonneg (by rwa [← hpeq])
        have hh_lt : h.natDegree < n := by omega
        obtain ⟨a, b, hab, ha_deg, hb_deg⟩ := ih h.natDegree hh_lt h le_rfl hh_nonneg
        refine ⟨(X - C z.re) * a, (X - C z.re) * b, ?_, ?_, ?_⟩
        · rw [hpeq, hab]; ring
        · have h1 : ((X - C z.re) * a).natDegree ≤ 1 + a.natDegree :=
            le_trans natDegree_mul_le (by rw [natDegree_X_sub_C])
          omega
        · have h1 : ((X - C z.re) * b).natDegree ≤ 1 + b.natDegree :=
            le_trans natDegree_mul_le (by rw [natDegree_X_sub_C])
          omega
      · obtain ⟨h, hpeq⟩ := complex_quad_dvd_real hz him
        set Q : ℝ[X] := (X - C z.re) ^ 2 + C (z.im ^ 2) with hQ_def
        have hQ_pos : ∀ x : ℝ, 0 < Q.eval x := by
          intro x
          rw [hQ_def]
          simp only [eval_add, eval_pow, eval_sub, eval_X, eval_C]
          have h1 : 0 ≤ (x - z.re) ^ 2 := sq_nonneg _
          have h2 : 0 < z.im ^ 2 := sq_pos_of_ne_zero him
          linarith
        have hQ_ne : Q ≠ 0 := fun h0 => by have := hQ_pos 0; rw [h0, eval_zero] at this; linarith
        have hh_ne : h ≠ 0 := fun h0 => by rw [h0, mul_zero] at hpeq; exact hp0 hpeq
        have hQ_deg : Q.natDegree = 2 := (quad_monic_and_deg z.re z.im).2
        have hp_deg_eq : p.natDegree = 2 + h.natDegree := by
          rw [hpeq, natDegree_mul hQ_ne hh_ne, hQ_deg]
        have hh_nonneg : ∀ x : ℝ, 0 ≤ h.eval x := by
          intro x
          have hpx := hp x
          rw [hpeq, eval_mul] at hpx
          have hQx := hQ_pos x
          nlinarith
        have hh_lt : h.natDegree < n := by omega
        obtain ⟨a, b, hab, ha_deg, hb_deg⟩ := ih h.natDegree hh_lt h le_rfl hh_nonneg
        refine ⟨(X - C z.re) * a - C z.im * b, (X - C z.re) * b + C z.im * a, ?_, ?_, ?_⟩
        · rw [hpeq, hab, hQ_def]
          simp only [map_pow]
          ring
        · have h1 : ((X - C z.re) * a).natDegree ≤ 1 + a.natDegree :=
            le_trans natDegree_mul_le (by rw [natDegree_X_sub_C])
          have h2 : (C z.im * b).natDegree ≤ b.natDegree :=
            le_trans natDegree_mul_le (by simp)
          have h3 := natDegree_sub_le ((X - C z.re) * a) (C z.im * b)
          omega
        · have h1 : ((X - C z.re) * b).natDegree ≤ 1 + b.natDegree :=
            le_trans natDegree_mul_le (by rw [natDegree_X_sub_C])
          have h2 : (C z.im * a).natDegree ≤ a.natDegree :=
            le_trans natDegree_mul_le (by simp)
          have h3 := natDegree_add_le ((X - C z.re) * b) (C z.im * a)
          omega

theorem nonneg_on_real_isSOS1 {p : ℝ[X]} (hp : ∀ x : ℝ, 0 ≤ p.eval x) : IsSOS1 p := by
  obtain ⟨a, b, hab, _, _⟩ := nonneg_on_real_is_two_squares p.natDegree p le_rfl hp
  exact ⟨[a, b], by simp [hab]⟩

end RealSOS

/-! ### Section 2: Even-Odd Decomposition & Homogeneous Möbius Lifting -/

section EvenOddAndHomog

/-- Even-index polynomial `U_e` such that `U(t) = U_e(t²) + t * U_o(t²)`. -/
noncomputable def evenPart (u : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (u.natDegree / 2 + 1), C (u.coeff (2 * j)) * X ^ j

/-- Odd-index polynomial `U_o` such that `U(t) = U_e(t²) + t * U_o(t²)`. -/
noncomputable def oddPart (u : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (u.natDegree / 2 + 1), C (u.coeff (2 * j + 1)) * X ^ j

theorem evenPart_natDegree_le (u : ℝ[X]) : (evenPart u).natDegree ≤ u.natDegree / 2 := by
  unfold evenPart
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le fun j hj => ?_)
  dsimp only [Function.comp_def]
  refine le_trans (natDegree_C_mul_le _ _) ?_
  rw [natDegree_X_pow]
  have := Finset.mem_range.mp hj
  omega

private theorem coeff_sum_eq {ι : Type*} (S : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ S, f i).coeff k = ∑ i ∈ S, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℝ k) f S

theorem oddPart_natDegree_le (u : ℝ[X]) {m : ℕ} (hm : u.natDegree ≤ 2 * m) :
    (oddPart u).natDegree ≤ m - 1 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  unfold oddPart
  rw [coeff_sum_eq]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coeff_C_mul_X_pow]
  split_ifs with hkj
  · subst hkj
    have hlt : u.natDegree < 2 * k + 1 := by omega
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  · rfl

theorem oddPart_natDegree_le_of_odd (u : ℝ[X]) {m : ℕ} (hm : u.natDegree ≤ 2 * m + 1) :
    (oddPart u).natDegree ≤ m := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  unfold oddPart
  rw [coeff_sum_eq]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coeff_C_mul_X_pow]
  split_ifs with hkj
  · subst hkj
    have hlt : u.natDegree < 2 * k + 1 := by omega
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  · rfl

private theorem eval_sum_eq {ι : Type*} (S : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ S, f i).eval x = ∑ i ∈ S, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f S

theorem eval_eq_evenPart_add_oddPart (u : ℝ[X]) (t : ℝ) :
    u.eval t = (evenPart u).eval (t ^ 2) + t * (oddPart u).eval (t ^ 2) := by
  rw [Polynomial.eval_eq_sum_range' (n := 2 * (u.natDegree / 2 + 1)) (by omega)]
  unfold evenPart oddPart
  simp only [eval_sum_eq, eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  have hsplit : ∀ (M : ℕ) (f : ℕ → ℝ),
      (∑ i ∈ Finset.range (2 * M), f i) = ∑ j ∈ Finset.range M, (f (2 * j) + f (2 * j + 1)) := by
    intro M f
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]
  rw [hsplit]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_mul, pow_succ]
  ring

/-- Degree-`m` homogenization `∑_{j=0}^m q_j u^j v^{m - j}` of `q ∈ ℝ[X]` at `(u, v)`. -/
noncomputable def homogEval (q : ℝ[X]) (m : ℕ) (u v : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (m + 1), C (q.coeff j) * u ^ j * v ^ (m - j)

theorem homogEval_natDegree_le (q : ℝ[X]) (m : ℕ) {u v : ℝ[X]}
    (hu : u.natDegree ≤ 1) (hv : v.natDegree ≤ 1) :
    (homogEval q m u v).natDegree ≤ m := by
  unfold homogEval
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le fun j hj => ?_)
  dsimp only [Function.comp_def]
  have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : (C (q.coeff j) * u ^ j).natDegree ≤ j := by
    refine le_trans (natDegree_C_mul_le _ _) (le_trans natDegree_pow_le ?_)
    simpa using Nat.mul_le_mul_left j hu
  have h2 : (v ^ (m - j)).natDegree ≤ m - j := by
    refine le_trans natDegree_pow_le ?_
    simpa using Nat.mul_le_mul_left (m - j) hv
  have h3 := natDegree_mul_le (p := C (q.coeff j) * u ^ j) (q := v ^ (m - j))
  omega

theorem eval_homogEval (q : ℝ[X]) (m : ℕ) (hq : q.natDegree ≤ m) (u v : ℝ[X])
    {x : ℝ} (hvx : v.eval x ≠ 0) :
    (homogEval q m u v).eval x = (v.eval x) ^ m * q.eval (u.eval x / v.eval x) := by
  unfold homogEval
  rw [eval_sum_eq, Polynomial.eval_eq_sum_range' (n := m + 1) (Nat.lt_succ_of_le hq),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [eval_mul, eval_C, eval_pow]
  rw [div_pow]
  have hpow : (v.eval x) ^ m = (v.eval x) ^ j * (v.eval x) ^ (m - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjle]
  rw [hpow]
  field_simp

end EvenOddAndHomog

/-! ### Section 3: General Even-Degree & Odd-Degree Lukács Theorems on `[a, b]` -/

section LukacsInterval

/-- Möbius lift `P(t) = (1 + t²)^d * p((a + b t²)/(1 + t²))` of degree `≤ 2 d`. -/
private noncomputable def mobiusLift (p : ℝ[X]) (d : ℕ) (a b : ℝ) : ℝ[X] :=
  homogEval p d (C a + C b * X ^ 2) (1 + X ^ 2)

private theorem mobiusLift_natDegree_le (p : ℝ[X]) (d : ℕ) (a b : ℝ) :
    (mobiusLift p d a b).natDegree ≤ 2 * d := by
  unfold mobiusLift homogEval
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le fun j hj => ?_)
  dsimp only [Function.comp_def]
  have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hu : (C a + C b * X ^ 2 : ℝ[X]).natDegree ≤ 2 := by
    refine le_trans (natDegree_add_le _ _) (max_le (by simp) ?_)
    exact le_trans (natDegree_C_mul_le _ _) (by simp)
  have hv : (1 + X ^ 2 : ℝ[X]).natDegree ≤ 2 := by
    refine le_trans (natDegree_add_le _ _) (max_le (by simp) (by simp))
  have h1 : (C (p.coeff j) * (C a + C b * X ^ 2) ^ j).natDegree ≤ 2 * j := by
    refine le_trans (natDegree_C_mul_le _ _) (le_trans natDegree_pow_le ?_)
    have := Nat.mul_le_mul_left j hu; omega
  have h2 : ((1 + X ^ 2 : ℝ[X]) ^ (d - j)).natDegree ≤ 2 * (d - j) := by
    refine le_trans natDegree_pow_le ?_
    have := Nat.mul_le_mul_left (d - j) hv; omega
  have h3 := natDegree_mul_le
    (p := C (p.coeff j) * (C a + C b * X ^ 2) ^ j) (q := (1 + X ^ 2 : ℝ[X]) ^ (d - j))
  omega

private theorem eval_mobiusLift (p : ℝ[X]) (d : ℕ) (hp : p.natDegree ≤ d) (a b t : ℝ) :
    (mobiusLift p d a b).eval t = (1 + t ^ 2) ^ d * p.eval ((a + b * t ^ 2) / (1 + t ^ 2)) := by
  have hden : ((1 + X ^ 2 : ℝ[X]).eval t) ≠ 0 := by
    simp only [eval_add, eval_one, eval_pow, eval_X]
    nlinarith [sq_nonneg t]
  have h := eval_homogEval p d hp (C a + C b * X ^ 2) (1 + X ^ 2) hden
  simpa [mobiusLift] using h

private theorem poly_eq_of_eq_on_Ioo {p q : ℝ[X]} {a b : ℝ} (hab : a < b)
    (heq : ∀ x ∈ Set.Ioo a b, p.eval x = q.eval x) : p = q := by
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_infinite_isRoot (p - q)
  refine (Set.Ioo_infinite hab).mono ?_
  intro x hx
  simp [Polynomial.IsRoot, heq x hx]

/-- **Even-degree Lukács Theorem on `[a, b]`:**
    Every `p ∈ ℝ[X]` of degree `≤ 2N` nonnegative on `[a, b]` (`a < b`) satisfies
    `p = A + (X - a)(b - X) B` with `A, B ∈ Σ²`, `deg A ≤ 2N`, and `deg((X - a)(b - X) B) ≤ 2N`. -/
theorem lukacs_even {p : ℝ[X]} {N : ℕ} {a b : ℝ} (hab : a < b)
    (hdeg : p.natDegree ≤ 2 * N) (hpos : ∀ x ∈ Set.Icc a b, 0 ≤ p.eval x) :
    ∃ A B : ℝ[X], IsSOS1 A ∧ IsSOS1 B ∧
      A.natDegree ≤ 2 * N ∧
      ((X - C a) * (C b - X) * B).natDegree ≤ 2 * N ∧
      p = A + (X - C a) * (C b - X) * B := by
  set P := mobiusLift p (2 * N) a b with hP_def
  have hP_deg : P.natDegree ≤ 4 * N := by
    rw [hP_def]
    have := mobiusLift_natDegree_le p (2 * N) a b; omega
  have hP_nonneg : ∀ t : ℝ, 0 ≤ P.eval t := by
    intro t
    rw [hP_def, eval_mobiusLift p (2 * N) hdeg a b t]
    have hden : 0 < 1 + t ^ 2 := by nlinarith [sq_nonneg t]
    have hmem : (a + b * t ^ 2) / (1 + t ^ 2) ∈ Set.Icc a b := by
      constructor
      · rw [le_div_iff₀ hden]; nlinarith [sq_nonneg t]
      · rw [div_le_iff₀ hden]; nlinarith [sq_nonneg t]
    exact mul_nonneg (pow_nonneg (le_of_lt hden) _) (hpos _ hmem)
  obtain ⟨U, V, hPeq, hU_deg, hV_deg⟩ :=
    nonneg_on_real_is_two_squares (4 * N) P hP_deg hP_nonneg
  have hU_le : U.natDegree ≤ 2 * N := by omega
  have hV_le : V.natDegree ≤ 2 * N := by omega
  have hlin_u : (X - C a : ℝ[X]).natDegree ≤ 1 := by simp
  have hlin_v : (C b - X : ℝ[X]).natDegree ≤ 1 := by
    refine le_trans (natDegree_sub_le _ _) (max_le (by simp) (by simp))
  set Ue := evenPart U
  set Uo := oddPart U
  set Ve := evenPart V
  set Vo := oddPart V
  have hUe_deg : Ue.natDegree ≤ N := le_trans (evenPart_natDegree_le U) (by omega)
  have hVe_deg : Ve.natDegree ≤ N := le_trans (evenPart_natDegree_le V) (by omega)
  have hUo_deg : Uo.natDegree ≤ N - 1 := oddPart_natDegree_le U hU_le
  have hVo_deg : Vo.natDegree ≤ N - 1 := oddPart_natDegree_le V hV_le
  set s : ℝ := ((b - a) ^ (2 * N))⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (pow_pos (sub_pos.mpr hab) _)
  set A₁ := homogEval Ue N (X - C a) (C b - X)
  set A₂ := homogEval Ve N (X - C a) (C b - X)
  set A : ℝ[X] := C s * (A₁ ^ 2 + A₂ ^ 2)
  have hA_sos : IsSOS1 A := isSOS1_mul (isSOS1_C_nonneg (le_of_lt hs_pos))
    (isSOS1_add (isSOS1_sq A₁) (isSOS1_sq A₂))
  have hA₁_deg : A₁.natDegree ≤ N := homogEval_natDegree_le Ue N hlin_u hlin_v
  have hA₂_deg : A₂.natDegree ≤ N := homogEval_natDegree_le Ve N hlin_u hlin_v
  have hA_deg : A.natDegree ≤ 2 * N := by
    refine le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_add_le _ _) (max_le ?_ ?_))
    · exact le_trans natDegree_pow_le (by omega)
    · exact le_trans natDegree_pow_le (by omega)
  by_cases hN0 : N = 0
  · subst hN0
    have hU0 : U.natDegree = 0 := by omega
    have hV0 : V.natDegree = 0 := by omega
    have hUo0 : Uo = 0 := by
      ext k; unfold Uo oddPart
      rw [coeff_sum_eq]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [coeff_C_mul_X_pow]
      split_ifs with hkj
      · subst hkj; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · rfl
    have hVo0 : Vo = 0 := by
      ext k; unfold Vo oddPart
      rw [coeff_sum_eq]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [coeff_C_mul_X_pow]
      split_ifs with hkj
      · subst hkj; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · rfl
    refine ⟨A, 0, hA_sos, isSOS1_zero, hA_deg, by simp, ?_⟩
    rw [mul_zero, add_zero]
    apply poly_eq_of_eq_on_Ioo hab
    intro x hx
    have hbx : 0 < b - x := sub_pos.mpr hx.2
    have hax : 0 < x - a := sub_pos.mpr hx.1
    set t := Real.sqrt ((x - a) / (b - x))
    have ht2 : t ^ 2 = (x - a) / (b - x) := Real.sq_sqrt (le_of_lt (div_pos hax hbx))
    have h1t2 : 1 + t ^ 2 = (b - a) / (b - x) := by rw [ht2]; field_simp; ring
    have hx_eq : (a + b * t ^ 2) / (1 + t ^ 2) = x := by rw [h1t2, ht2]; field_simp; ring
    have hP_eval := congr_arg (fun q : ℝ[X] => q.eval t) hPeq
    rw [hP_def, eval_mobiusLift p 0 hdeg a b t, hx_eq] at hP_eval
    rw [eval_add, eval_pow, eval_pow, eval_eq_evenPart_add_oddPart U,
      eval_eq_evenPart_add_oddPart V] at hP_eval
    simp only [show evenPart U = Ue from rfl, show oddPart U = Uo from rfl,
      show evenPart V = Ve from rfl, show oddPart V = Vo from rfl,
      hUo0, hVo0, eval_zero, mul_zero, add_zero, pow_zero, one_mul] at hP_eval
    have hA₁e : A₁.eval x = Ue.eval (t ^ 2) := by
      have h := eval_homogEval Ue 0 hUe_deg (X - C a) (C b - X) (x := x) (by simp [ne_of_gt hbx])
      simpa [A₁, ht2] using h
    have hA₂e : A₂.eval x = Ve.eval (t ^ 2) := by
      have h := eval_homogEval Ve 0 hVe_deg (X - C a) (C b - X) (x := x) (by simp [ne_of_gt hbx])
      simpa [A₂, ht2] using h
    simp [A, s, hA₁e, hA₂e, hP_eval]
  · set B₁ := homogEval Uo (N - 1) (X - C a) (C b - X)
    set B₂ := homogEval Vo (N - 1) (X - C a) (C b - X)
    set B : ℝ[X] := C s * (B₁ ^ 2 + B₂ ^ 2)
    have hB_sos : IsSOS1 B := isSOS1_mul (isSOS1_C_nonneg (le_of_lt hs_pos))
      (isSOS1_add (isSOS1_sq B₁) (isSOS1_sq B₂))
    have hB₁_deg : B₁.natDegree ≤ N - 1 := homogEval_natDegree_le Uo (N - 1) hlin_u hlin_v
    have hB₂_deg : B₂.natDegree ≤ N - 1 := homogEval_natDegree_le Vo (N - 1) hlin_u hlin_v
    have hB_deg : B.natDegree ≤ 2 * (N - 1) := by
      refine le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_add_le _ _) (max_le ?_ ?_))
      · exact le_trans natDegree_pow_le (by omega)
      · exact le_trans natDegree_pow_le (by omega)
    have hmul_deg : ((X - C a) * (C b - X) * B).natDegree ≤ 2 * N := by
      have h1 : ((X - C a) * (C b - X) : ℝ[X]).natDegree ≤ 2 :=
        le_trans natDegree_mul_le (by omega)
      have h2 := natDegree_mul_le (p := (X - C a) * (C b - X)) (q := B)
      omega
    refine ⟨A, B, hA_sos, hB_sos, hA_deg, hmul_deg, ?_⟩
    apply poly_eq_of_eq_on_Ioo hab
    intro x hx
    have hbx : 0 < b - x := sub_pos.mpr hx.2
    have hax : 0 < x - a := sub_pos.mpr hx.1
    have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
    set t := Real.sqrt ((x - a) / (b - x))
    have ht2 : t ^ 2 = (x - a) / (b - x) := Real.sq_sqrt (le_of_lt (div_pos hax hbx))
    have h1t2 : 1 + t ^ 2 = (b - a) / (b - x) := by rw [ht2]; field_simp; ring
    have hx_eq : (a + b * t ^ 2) / (1 + t ^ 2) = x := by rw [h1t2, ht2]; field_simp; ring
    have hP_pos := congr_arg (fun q : ℝ[X] => q.eval t) hPeq
    have hP_neg := congr_arg (fun q : ℝ[X] => q.eval (-t)) hPeq
    have hP_sym : P.eval (-t) = P.eval t := by
      rw [hP_def, eval_mobiusLift p (2 * N) hdeg a b (-t),
        eval_mobiusLift p (2 * N) hdeg a b t, neg_sq]
    rw [hP_sym] at hP_neg
    rw [eval_add, eval_pow, eval_pow, eval_eq_evenPart_add_oddPart U,
      eval_eq_evenPart_add_oddPart V] at hP_pos hP_neg
    rw [neg_sq] at hP_neg
    have hP_avg : P.eval t = Ue.eval (t ^ 2) ^ 2 + Ve.eval (t ^ 2) ^ 2 +
        t ^ 2 * (Uo.eval (t ^ 2) ^ 2 + Vo.eval (t ^ 2) ^ 2) := by
      change P.eval t = (evenPart U).eval (t ^ 2) ^ 2 + (evenPart V).eval (t ^ 2) ^ 2 +
        t ^ 2 * ((oddPart U).eval (t ^ 2) ^ 2 + (oddPart V).eval (t ^ 2) ^ 2)
      linarith
    rw [hP_def, eval_mobiusLift p (2 * N) hdeg a b t, hx_eq, h1t2] at hP_avg
    have hA₁e : A₁.eval x = (b - x) ^ N * Ue.eval (t ^ 2) := by
      have h := eval_homogEval Ue N hUe_deg (X - C a) (C b - X) (x := x) (by simp [ne_of_gt hbx])
      simpa [A₁, ht2] using h
    have hA₂e : A₂.eval x = (b - x) ^ N * Ve.eval (t ^ 2) := by
      have h := eval_homogEval Ve N hVe_deg (X - C a) (C b - X) (x := x) (by simp [ne_of_gt hbx])
      simpa [A₂, ht2] using h
    have hB₁e : B₁.eval x = (b - x) ^ (N - 1) * Uo.eval (t ^ 2) := by
      have h := eval_homogEval Uo (N - 1) hUo_deg (X - C a) (C b - X) (x := x) (by simp [ne_of_gt hbx])
      simpa [B₁, ht2] using h
    have hB₂e : B₂.eval x = (b - x) ^ (N - 1) * Vo.eval (t ^ 2) := by
      have h := eval_homogEval Vo (N - 1) hVo_deg (X - C a) (C b - X) (x := x) (by simp [ne_of_gt hbx])
      simpa [B₂, ht2] using h
    have hpow2 : (b - x) ^ (2 * N) = ((b - x) ^ N) ^ 2 := by rw [← pow_mul]; ring_nf
    have hpow2m : (b - x) ^ (2 * N - 1) = (b - x) * ((b - x) ^ (N - 1)) ^ 2 := by
      rw [← pow_mul, ← pow_succ']
      congr 1; omega
    have hba_eq : (b - a) ^ (2 * N) * p.eval x =
        A₁.eval x ^ 2 + A₂.eval x ^ 2 + (x - a) * (b - x) * (B₁.eval x ^ 2 + B₂.eval x ^ 2) := by
      have hmul := congr_arg ((b - x) ^ (2 * N) * ·) hP_avg
      rw [div_pow, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ (ne_of_gt hbx))] at hmul
      rw [hmul, hA₁e, hA₂e, hB₁e, hB₂e, ht2]
      have hbx_ne : b - x ≠ 0 := ne_of_gt hbx
      have h2N : 2 * N = (2 * N - 1) + 1 := by omega
      have hsplit1 : (b - x) ^ (2 * N) * ((x - a) / (b - x)) =
          (x - a) * (b - x) * ((b - x) ^ (N - 1)) ^ 2 := by
        rw [h2N, pow_succ, hpow2m]
        field_simp
      rw [mul_add, mul_add, ← mul_assoc, hsplit1, hpow2]
      ring
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_pow, A, B, s]
    have hba_pow_ne : (b - a) ^ (2 * N) ≠ 0 := pow_ne_zero _ hba
    calc
      p.eval x = ((b - a) ^ (2 * N))⁻¹ * ((b - a) ^ (2 * N) * p.eval x) := by
        rw [inv_mul_cancel_left₀ hba_pow_ne]
      _ = ((b - a) ^ (2 * N))⁻¹ * (A₁.eval x ^ 2 + A₂.eval x ^ 2) +
          (x - a) * (b - x) * (((b - a) ^ (2 * N))⁻¹ * (B₁.eval x ^ 2 + B₂.eval x ^ 2)) := by
        rw [hba_eq]; ring

/-- **Odd-degree Lukács Theorem on `[a, b]`:**
    Every `p ∈ ℝ[X]` of degree `≤ 2N + 1` nonnegative on `[a, b]` (`a < b`) satisfies
    `p = (X - a) A + (b - X) B` with `A, B ∈ Σ²`, `deg A ≤ 2N`, and `deg B ≤ 2N`. -/
theorem lukacs_odd {p : ℝ[X]} {N : ℕ} {a b : ℝ} (hab : a < b)
    (hdeg : p.natDegree ≤ 2 * N + 1) (hpos : ∀ x ∈ Set.Icc a b, 0 ≤ p.eval x) :
    ∃ A B : ℝ[X], IsSOS1 A ∧ IsSOS1 B ∧
      A.natDegree ≤ 2 * N ∧ B.natDegree ≤ 2 * N ∧
      p = (X - C a) * A + (C b - X) * B := by
  set P := mobiusLift p (2 * N + 1) a b with hP_def
  have hP_deg : P.natDegree ≤ 4 * N + 2 := by
    rw [hP_def]
    have := mobiusLift_natDegree_le p (2 * N + 1) a b; omega
  have hP_nonneg : ∀ t : ℝ, 0 ≤ P.eval t := by
    intro t
    rw [hP_def, eval_mobiusLift p (2 * N + 1) hdeg a b t]
    have hden : 0 < 1 + t ^ 2 := by nlinarith [sq_nonneg t]
    have hmem : (a + b * t ^ 2) / (1 + t ^ 2) ∈ Set.Icc a b := by
      constructor
      · rw [le_div_iff₀ hden]; nlinarith [sq_nonneg t]
      · rw [div_le_iff₀ hden]; nlinarith [sq_nonneg t]
    exact mul_nonneg (pow_nonneg (le_of_lt hden) _) (hpos _ hmem)
  obtain ⟨U, V, hPeq, hU_deg, hV_deg⟩ :=
    nonneg_on_real_is_two_squares (4 * N + 2) P hP_deg hP_nonneg
  have hU_le : U.natDegree ≤ 2 * N + 1 := by omega
  have hV_le : V.natDegree ≤ 2 * N + 1 := by omega
  have hlin_u : (X - C a : ℝ[X]).natDegree ≤ 1 := by simp
  have hlin_v : (C b - X : ℝ[X]).natDegree ≤ 1 := by
    refine le_trans (natDegree_sub_le _ _) (max_le (by simp) (by simp))
  set Ue := evenPart U
  set Uo := oddPart U
  set Ve := evenPart V
  set Vo := oddPart V
  have hUe_deg : Ue.natDegree ≤ N := le_trans (evenPart_natDegree_le U) (by omega)
  have hVe_deg : Ve.natDegree ≤ N := le_trans (evenPart_natDegree_le V) (by omega)
  have hUo_deg : Uo.natDegree ≤ N := oddPart_natDegree_le_of_odd U hU_le
  have hVo_deg : Vo.natDegree ≤ N := oddPart_natDegree_le_of_odd V hV_le
  set s : ℝ := ((b - a) ^ (2 * N + 1))⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (pow_pos (sub_pos.mpr hab) _)
  set B₁ := homogEval Ue N (X - C a) (C b - X)
  set B₂ := homogEval Ve N (X - C a) (C b - X)
  set A₁ := homogEval Uo N (X - C a) (C b - X)
  set A₂ := homogEval Vo N (X - C a) (C b - X)
  set A : ℝ[X] := C s * (A₁ ^ 2 + A₂ ^ 2)
  set B : ℝ[X] := C s * (B₁ ^ 2 + B₂ ^ 2)
  have hA_sos : IsSOS1 A := isSOS1_mul (isSOS1_C_nonneg (le_of_lt hs_pos))
    (isSOS1_add (isSOS1_sq A₁) (isSOS1_sq A₂))
  have hB_sos : IsSOS1 B := isSOS1_mul (isSOS1_C_nonneg (le_of_lt hs_pos))
    (isSOS1_add (isSOS1_sq B₁) (isSOS1_sq B₂))
  have hA₁_deg : A₁.natDegree ≤ N := homogEval_natDegree_le Uo N hlin_u hlin_v
  have hA₂_deg : A₂.natDegree ≤ N := homogEval_natDegree_le Vo N hlin_u hlin_v
  have hB₁_deg : B₁.natDegree ≤ N := homogEval_natDegree_le Ue N hlin_u hlin_v
  have hB₂_deg : B₂.natDegree ≤ N := homogEval_natDegree_le Ve N hlin_u hlin_v
  have hA_deg : A.natDegree ≤ 2 * N := by
    refine le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_add_le _ _) (max_le ?_ ?_))
    · exact le_trans natDegree_pow_le (by omega)
    · exact le_trans natDegree_pow_le (by omega)
  have hB_deg : B.natDegree ≤ 2 * N := by
    refine le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_add_le _ _) (max_le ?_ ?_))
    · exact le_trans natDegree_pow_le (by omega)
    · exact le_trans natDegree_pow_le (by omega)
  refine ⟨A, B, hA_sos, hB_sos, hA_deg, hB_deg, ?_⟩
  apply poly_eq_of_eq_on_Ioo hab
  intro x hx
  have hbx : 0 < b - x := sub_pos.mpr hx.2
  have hax : 0 < x - a := sub_pos.mpr hx.1
  have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  set t := Real.sqrt ((x - a) / (b - x))
  have ht2 : t ^ 2 = (x - a) / (b - x) := Real.sq_sqrt (le_of_lt (div_pos hax hbx))
  have h1t2 : 1 + t ^ 2 = (b - a) / (b - x) := by rw [ht2]; field_simp; ring
  have hx_eq : (a + b * t ^ 2) / (1 + t ^ 2) = x := by rw [h1t2, ht2]; field_simp; ring
  have hP_pos := congr_arg (fun q : ℝ[X] => q.eval t) hPeq
  have hP_neg := congr_arg (fun q : ℝ[X] => q.eval (-t)) hPeq
  have hP_sym : P.eval (-t) = P.eval t := by
    rw [hP_def, eval_mobiusLift p (2 * N + 1) hdeg a b (-t),
      eval_mobiusLift p (2 * N + 1) hdeg a b t, neg_sq]
  rw [hP_sym] at hP_neg
  rw [eval_add, eval_pow, eval_pow, eval_eq_evenPart_add_oddPart U,
    eval_eq_evenPart_add_oddPart V] at hP_pos hP_neg
  rw [neg_sq] at hP_neg
  have hP_avg : P.eval t = Ue.eval (t ^ 2) ^ 2 + Ve.eval (t ^ 2) ^ 2 +
      t ^ 2 * (Uo.eval (t ^ 2) ^ 2 + Vo.eval (t ^ 2) ^ 2) := by
    change P.eval t = (evenPart U).eval (t ^ 2) ^ 2 + (evenPart V).eval (t ^ 2) ^ 2 +
      t ^ 2 * ((oddPart U).eval (t ^ 2) ^ 2 + (oddPart V).eval (t ^ 2) ^ 2)
    linarith
  rw [hP_def, eval_mobiusLift p (2 * N + 1) hdeg a b t, hx_eq, h1t2] at hP_avg
  have hB₁e : B₁.eval x = (b - x) ^ N * Ue.eval (t ^ 2) := by
    have h := eval_homogEval Ue N hUe_deg (X - C a) (C b - X) (x := x) (by simp [ne_of_gt hbx])
    simpa [B₁, ht2] using h
  have hB₂e : B₂.eval x = (b - x) ^ N * Ve.eval (t ^ 2) := by
    have h := eval_homogEval Ve N hVe_deg (X - C a) (C b - X) (x := x) (by simp [ne_of_gt hbx])
    simpa [B₂, ht2] using h
  have hA₁e : A₁.eval x = (b - x) ^ N * Uo.eval (t ^ 2) := by
    have h := eval_homogEval Uo N hUo_deg (X - C a) (C b - X) (x := x) (by simp [ne_of_gt hbx])
    simpa [A₁, ht2] using h
  have hA₂e : A₂.eval x = (b - x) ^ N * Vo.eval (t ^ 2) := by
    have h := eval_homogEval Vo N hVo_deg (X - C a) (C b - X) (x := x) (by simp [ne_of_gt hbx])
    simpa [A₂, ht2] using h
  have hpow2 : (b - x) ^ (2 * N) = ((b - x) ^ N) ^ 2 := by rw [← pow_mul]; ring_nf
  have hba_eq : (b - a) ^ (2 * N + 1) * p.eval x =
      (x - a) * (A₁.eval x ^ 2 + A₂.eval x ^ 2) + (b - x) * (B₁.eval x ^ 2 + B₂.eval x ^ 2) := by
    have hmul := congr_arg ((b - x) ^ (2 * N + 1) * ·) hP_avg
    rw [div_pow, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ (ne_of_gt hbx))] at hmul
    rw [hmul, hA₁e, hA₂e, hB₁e, hB₂e, ht2]
    have hbx_ne : b - x ≠ 0 := ne_of_gt hbx
    have hsplit1 : (b - x) ^ (2 * N + 1) * ((x - a) / (b - x)) =
        (x - a) * ((b - x) ^ N) ^ 2 := by
      rw [pow_succ, hpow2]; field_simp
    have hsplit2 : (b - x) ^ (2 * N + 1) = (b - x) * ((b - x) ^ N) ^ 2 := by
      rw [pow_succ, hpow2]; ring
    rw [mul_add, mul_add, ← mul_assoc, hsplit1, hsplit2]
    ring
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_pow, A, B, s]
  have hba_pow_ne : (b - a) ^ (2 * N + 1) ≠ 0 := pow_ne_zero _ hba
  calc
    p.eval x = ((b - a) ^ (2 * N + 1))⁻¹ * ((b - a) ^ (2 * N + 1) * p.eval x) := by
      rw [inv_mul_cancel_left₀ hba_pow_ne]
    _ = (x - a) * (((b - a) ^ (2 * N + 1))⁻¹ * (A₁.eval x ^ 2 + A₂.eval x ^ 2)) +
        (b - x) * (((b - a) ^ (2 * N + 1))⁻¹ * (B₁.eval x ^ 2 + B₂.eval x ^ 2)) := by
      rw [hba_eq]; ring

end LukacsInterval

/-! ### Section 4: Bivariate `InTruncQM` Lifts (`[-1, 1]`, `[0, 1]`, `[0, √2]`) -/

section BivariateLifts

/-- Univariate Lukács on `[-1, 1]` with generator `1 - X²` (handles both even and odd `deg ≤ 2N`). -/
theorem lukacs_Icc_neg_one_one {p : ℝ[X]} {N : ℕ}
    (hdeg : p.natDegree ≤ 2 * N) (hpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ p.eval x) :
    ∃ A B : ℝ[X], IsSOS1 A ∧ IsSOS1 B ∧
      A.natDegree ≤ 2 * N ∧
      ((1 - X ^ 2) * B).natDegree ≤ 2 * N ∧
      p = A + (1 - X ^ 2) * B := by
  obtain ⟨A, B, hA, hB, hAd, hBd, heq⟩ := lukacs_even (by norm_num : (-1 : ℝ) < 1) hdeg hpos
  have hfac : (X - C (-1 : ℝ)) * (C 1 - X) = 1 - X ^ 2 := by simp; ring
  rw [hfac] at hBd heq
  exact ⟨A, B, hA, hB, hAd, hBd, heq⟩

/-- Bivariate lift of Lukács on `[-1, 1]` into `Q_{2N}(1 - x² - y²)` (used in Problem 14). -/
theorem lukacs_Icc_neg_one_one_inTruncQM_disk {p : ℝ[X]} {N : ℕ}
    (hdeg : p.natDegree ≤ 2 * N) (hpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ p.eval x) :
    InTruncQM (2 * N) gDisk (embedPoly X₀ p) := by
  obtain ⟨A, B, hA, hB, hAd, hBd, rfl⟩ := lukacs_Icc_neg_one_one hdeg hpos
  have h1 : embedPoly X₀ (A + (1 - X ^ 2) * B) =
      (embedPoly X₀ A + X₁ ^ 2 * embedPoly X₀ B) +
        embedPoly X₀ B * (1 - X₀ ^ 2 - X₁ ^ 2) := by
    simp only [embedPoly, map_add, map_mul, map_sub, map_one, map_pow, Polynomial.aeval_X]
    ring
  rw [h1]
  have hAd2 : (embedPoly X₀ A).totalDegree ≤ 2 * N := by
    have := totalDegree_embedPoly_le X₀ A
    have hX : X₀.totalDegree = 1 := by simp [X₀]
    rw [hX, mul_one] at this; omega
  have hBd2 : (X₁ ^ 2 * embedPoly X₀ B).totalDegree ≤ 2 * N ∧
      (embedPoly X₀ B * (1 - X₀ ^ 2 - X₁ ^ 2)).totalDegree ≤ 2 * N := by
    by_cases hB0 : B = 0
    · simp [hB0, embedPoly]
    · have hfac_ne : (1 - X ^ 2 : ℝ[X]) ≠ 0 := by
        intro h0; have := congr_arg (Polynomial.eval 0) h0; norm_num at this
      have hfac_deg : (1 - X ^ 2 : ℝ[X]).natDegree = 2 := by
        have h : (1 - X ^ 2 : ℝ[X]) = -(X ^ 2) + 1 := by ring
        rw [h, natDegree_add_eq_left_of_natDegree_lt] <;> simp
      rw [natDegree_mul hfac_ne hB0, hfac_deg] at hBd
      have hB2 : (embedPoly X₀ B).totalDegree ≤ 2 * N - 2 := by
        have := totalDegree_embedPoly_le X₀ B
        have hX : X₀.totalDegree = 1 := by simp [X₀]
        rw [hX, mul_one] at this; omega
      have hX1 : (X₁ ^ 2 : Poly2).totalDegree ≤ 2 := by
        refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_; simp [X₁]
      have hdisk : (1 - X₀ ^ 2 - X₁ ^ 2 : Poly2).totalDegree ≤ 2 := by
        refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
        · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) ?_)
          exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₀])
        · exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₁])
      constructor
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
  refine inTruncQM_add
    (inTruncQM_of_isSOS (isSOS_add (isSOS_embedPoly X₀ hA) (isSOS_mul (isSOS_sq X₁) (isSOS_embedPoly X₀ hB)))
      (le_trans (MvPolynomial.totalDegree_add _ _) (max_le hAd2 hBd2.1)))
    (inTruncQM_gen_mul (gs := gDisk) ⟨0, by simp [gDisk]⟩ (isSOS_embedPoly X₀ hB) hBd2.2)

/-- Bivariate radial lift of Lukács on `[0, 1]` with `r = x² + y²` multiplied by `q²`
    into `Q_{4N + 2 deg q}(1 - x² - y²)` (used in Motzkin `P10` & Robinson `P11`). -/
theorem lukacs_Icc_zero_one_radial_inTruncQM_disk {p : ℝ[X]} {N : ℕ} (q : Poly2)
    (hdeg : p.natDegree ≤ 2 * N) (hpos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval r) :
    InTruncQM (4 * N + 2 * q.totalDegree) gDisk (q ^ 2 * embedPoly (X₀ ^ 2 + X₁ ^ 2) p) := by
  obtain ⟨A, B, hA, hB, hAd, hBd, rfl⟩ := lukacs_even (by norm_num : (0 : ℝ) < 1) hdeg hpos
  set r : Poly2 := X₀ ^ 2 + X₁ ^ 2 with hr_def
  have hr_deg : r.totalDegree ≤ 2 := by
    rw [hr_def]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₀])
    · exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₁])
  have hr_sos : IsSOS r := isSOS_add (isSOS_sq X₀) (isSOS_sq X₁)
  have h1 : q ^ 2 * embedPoly r (A + (X - C 0) * (C 1 - X) * B) =
      q ^ 2 * embedPoly r A + (q ^ 2 * r * embedPoly r B) * (1 - X₀ ^ 2 - X₁ ^ 2) := by
    simp only [embedPoly, map_add, map_mul, map_sub, map_zero, map_one, Polynomial.aeval_X,
      hr_def]
    ring
  rw [h1]
  have hq2_deg : (q ^ 2).totalDegree = 2 * q.totalDegree := totalDegree_sq q
  have hAd2 : (q ^ 2 * embedPoly r A).totalDegree ≤ 4 * N + 2 * q.totalDegree := by
    have hAe : (embedPoly r A).totalDegree ≤ 4 * N := by
      have := totalDegree_embedPoly_le r A
      have hmul : A.natDegree * r.totalDegree ≤ (2 * N) * 2 := Nat.mul_le_mul hAd hr_deg
      omega
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
  have hBd2 : ((q ^ 2 * r * embedPoly r B) * (1 - X₀ ^ 2 - X₁ ^ 2)).totalDegree ≤
      4 * N + 2 * q.totalDegree := by
    by_cases hB0 : B = 0
    · simp [hB0, embedPoly]
    · have hfac_ne : ((X - C 0) * (C 1 - X) : ℝ[X]) ≠ 0 := by
        intro h0; have := congr_arg (Polynomial.eval (1 / 2)) h0; norm_num at this
      have hfac_deg : ((X - C 0) * (C 1 - X) : ℝ[X]).natDegree = 2 := by
        have h : ((X - C 0) * (C 1 - X) : ℝ[X]) = -(X ^ 2) + X := by simp; ring
        rw [h, natDegree_add_eq_left_of_natDegree_lt] <;> simp
      rw [natDegree_mul hfac_ne hB0, hfac_deg] at hBd
      have hBe : (embedPoly r B).totalDegree ≤ 4 * N - 4 := by
        have := totalDegree_embedPoly_le r B
        have hmul : B.natDegree * r.totalDegree ≤ (2 * N - 2) * 2 :=
          Nat.mul_le_mul (by omega) hr_deg
        omega
      have hdisk : (1 - X₀ ^ 2 - X₁ ^ 2 : Poly2).totalDegree ≤ 2 := by
        refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
        · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) ?_)
          exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₀])
        · exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₁])
      have h1d := MvPolynomial.totalDegree_mul (q ^ 2 * r * embedPoly r B) (1 - X₀ ^ 2 - X₁ ^ 2)
      have h2d := MvPolynomial.totalDegree_mul (q ^ 2 * r) (embedPoly r B)
      have h3d := MvPolynomial.totalDegree_mul (q ^ 2) r
      omega
  refine inTruncQM_add
    (inTruncQM_of_isSOS (isSOS_mul (isSOS_sq q) (isSOS_embedPoly r hA)) hAd2)
    (inTruncQM_gen_mul (gs := gDisk) ⟨0, by simp [gDisk]⟩
      (isSOS_mul (isSOS_mul (isSOS_sq q) hr_sos) (isSOS_embedPoly r hB)) hBd2)

/-- Bivariate odd-degree Lukács lift on `[0, √2]` with `u = x + y` into
    `Q_{2N + 2}(x, y, 1 - x² - y²)` (used in Problem 13). -/
theorem lukacs_Icc_zero_sqrt2_inTruncQM_quarterDisk {p : ℝ[X]} {N : ℕ}
    (hdeg : p.natDegree ≤ 2 * N + 1) (hpos : ∀ u ∈ Set.Icc (0 : ℝ) (Real.sqrt 2), 0 ≤ p.eval u) :
    InTruncQM (2 * N + 2) gP13 (embedPoly (X₀ + X₁) p) := by
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨A, B, hA, hB, hAd, hBd, rfl⟩ := lukacs_odd hs2_pos hdeg hpos
  set u : Poly2 := X₀ + X₁ with hu_def
  have hu_deg : u.totalDegree ≤ 1 := by
    rw [hu_def]
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp [X₀]) (by simp [X₁]))
  have hAe_deg : (embedPoly u A).totalDegree ≤ 2 * N := by
    have := totalDegree_embedPoly_le u A
    have hmul : A.natDegree * u.totalDegree ≤ (2 * N) * 1 := Nat.mul_le_mul hAd hu_deg
    omega
  have hBe_deg : (embedPoly u B).totalDegree ≤ 2 * N := by
    have := totalDegree_embedPoly_le u B
    have hmul : B.natDegree * u.totalDegree ≤ (2 * N) * 1 := Nat.mul_le_mul hBd hu_deg
    omega
  set c : ℝ := (2 * Real.sqrt 2)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by positivity)
  have hsqrt_id : MvPolynomial.C (Real.sqrt 2) - u =
      MvPolynomial.C c * ((X₀ - X₁) ^ 2 + (MvPolynomial.C (Real.sqrt 2) - X₀ - X₁) ^ 2) +
        MvPolynomial.C (2 * c) * (1 - X₀ ^ 2 - X₁ ^ 2) := by
    apply MvPolynomial.funext
    intro z
    simp only [hu_def, map_add, map_sub, map_mul, map_pow, map_one, MvPolynomial.eval_C,
      MvPolynomial.eval_X, X₀, X₁, c]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : (2 * Real.sqrt 2) ≠ 0 := by positivity
    field_simp
    nlinarith [hsq2]
  have hdecomp : embedPoly u ((X - C 0) * A + (C (Real.sqrt 2) - X) * B) =
      (MvPolynomial.C c * ((X₀ - X₁) ^ 2 + (MvPolynomial.C (Real.sqrt 2) - X₀ - X₁) ^ 2) *
        embedPoly u B) +
      (embedPoly u A * X₀ + embedPoly u A * X₁ +
        (MvPolynomial.C (2 * c) * embedPoly u B) * (1 - X₀ ^ 2 - X₁ ^ 2)) := by
    have h0 : embedPoly u ((X - C 0) * A + (C (Real.sqrt 2) - X) * B) =
        u * embedPoly u A + (MvPolynomial.C (Real.sqrt 2) - u) * embedPoly u B := by
      simp [embedPoly]
    rw [h0, hsqrt_id, hu_def]
    ring
  rw [hdecomp]
  have hquad_deg : ((X₀ - X₁) ^ 2 + (MvPolynomial.C (Real.sqrt 2) - X₀ - X₁) ^ 2 : Poly2).totalDegree ≤ 2 := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
      have h1 : (X₀ - X₁ : Poly2).totalDegree ≤ 1 :=
        le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp [X₀]) (by simp [X₁]))
      omega
    · refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
      have h1 : (MvPolynomial.C (Real.sqrt 2) - X₀ - X₁ : Poly2).totalDegree ≤ 1 := by
        refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ (by simp [X₁]))
        exact le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) (by simp [X₀]))
      omega
  have hdisk_deg : (1 - X₀ ^ 2 - X₁ ^ 2 : Poly2).totalDegree ≤ 2 := by
    refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) ?_)
      exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₀])
    · exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₁])
  have hT0 : InTruncQM (2 * N + 2) gP13
      (MvPolynomial.C c * ((X₀ - X₁) ^ 2 + (MvPolynomial.C (Real.sqrt 2) - X₀ - X₁) ^ 2) *
        embedPoly u B) := by
    refine inTruncQM_of_isSOS
      (isSOS_mul (isSOS_smul_nonneg (le_of_lt hc_pos) (isSOS_add (isSOS_sq _) (isSOS_sq _)))
        (isSOS_embedPoly u hB)) ?_
    have h1 := MvPolynomial.totalDegree_mul
      (MvPolynomial.C c * ((X₀ - X₁) ^ 2 + (MvPolynomial.C (Real.sqrt 2) - X₀ - X₁) ^ 2))
      (embedPoly u B)
    have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.C c)
      ((X₀ - X₁) ^ 2 + (MvPolynomial.C (Real.sqrt 2) - X₀ - X₁) ^ 2)
    have h3 : (MvPolynomial.C c : Poly2).totalDegree = 0 := by simp
    omega
  have hT1 : InTruncQM (2 * N + 2) gP13 (embedPoly u A * X₀) :=
    inTruncQM_gen_mul (gs := gP13) ⟨0, by simp [gP13]⟩ (isSOS_embedPoly u hA) (by
      have := MvPolynomial.totalDegree_mul (embedPoly u A) X₀
      have hX : X₀.totalDegree = 1 := by simp [X₀]
      simp only [gP13, List.get_eq_getElem, List.getElem_cons_zero]
      omega)
  have hT2 : InTruncQM (2 * N + 2) gP13 (embedPoly u A * X₁) :=
    inTruncQM_gen_mul (gs := gP13) ⟨1, by simp [gP13]⟩ (isSOS_embedPoly u hA) (by
      have := MvPolynomial.totalDegree_mul (embedPoly u A) X₁
      have hX : X₁.totalDegree = 1 := by simp [X₁]
      simp only [gP13, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero]
      omega)
  have hT3 : InTruncQM (2 * N + 2) gP13
      ((MvPolynomial.C (2 * c) * embedPoly u B) * (1 - X₀ ^ 2 - X₁ ^ 2)) :=
    inTruncQM_gen_mul (gs := gP13) ⟨2, by simp [gP13]⟩
      (isSOS_smul_nonneg (by positivity) (isSOS_embedPoly u hB)) (by
        have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (2 * c) * embedPoly u B)
          (1 - X₀ ^ 2 - X₁ ^ 2)
        have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.C (2 * c)) (embedPoly u B)
        have h3 : (MvPolynomial.C (2 * c) : Poly2).totalDegree = 0 := MvPolynomial.totalDegree_C (2 * c)
        simp only [gP13, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero]
        omega)
  exact inTruncQM_add hT0 (inTruncQM_add (inTruncQM_add hT1 hT2) hT3)

end BivariateLifts

end PutinarDegree

end
