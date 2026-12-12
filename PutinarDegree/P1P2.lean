module

public import PutinarDegree.Chebyshev
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Putinar Degree Bounds — Module 4: Exact Resolution of Problems 1 & 2 (`Eq. (7)`)
(`PutinarDegree/P1P2.lean`)

Proves **Main Theorem 1** (`MainTheorem1Spec`) for `arXiv:2612.07255v1` (Baldi–Kočvara):
for every integer `ω ≥ 2`, both `(P1)` and `(P2)` have zero duality gap and exact closed-form
moment-SOS relaxation value
$$f_{\mathrm{sos},\omega}^{(P1)} = f_{\mathrm{mom},\omega}^{(P1)}
  = f_{\mathrm{sos},\omega}^{(P2)} = f_{\mathrm{mom},\omega}^{(P2)}
  = -\frac{1}{(2\omega - 3)(2\omega - 1)}.$$

### Architecture
1. **Section 1 (Primal SOS, all `ω ≥ 2`):** Construct `Q_ω` (`deg = ω - 2`) and `P_ω`
   (`deg = ω - 1`) from Chebyshev `T_{2ω-1}, T_{2ω-3}` and `U_{2ω-2}, U_{2ω-4}`, prove the
   exact 1D identity `X³ Q_ω² + (1 - X) P_ω² = (2ω - 3)(2ω - 1) X + 1`, and lift to
   `InTruncQM (2*ω) gP2` and `InTruncQM (2*ω) gP1`.
2. **Section 2 (Root Isolation & Universal Sign Negativity):** Isolate all `ω` distinct roots
   `r_0 ∈ (-1, 0)`, `r_1, …, r_{ω-2} ∈ (0, 1)`, `r_{ω-1} = 1` of `A_ω(x) = (1 - x) P_ω(x)`,
   and prove `r_j³ Q_ω(r_j) A_ω'(r_j) < 0` for every `j : Fin ω`.
3. **Section 3 (Lagrange Orthogonality & Positive Dual Measure):** Prove Lagrange orthogonality
   for `deg ≤ ω - 2`, construct the strictly positive probability measure `μ_ω` on `[-1, 1] × {0}`,
   verify `DualCone (2*ω)` via the rank-1 shift `q̃ = q - (q(r_0)/Q_ω(r_0)) Q_ω`, and assemble
   `mainTheorem1_proved : MainTheorem1Spec`.
-/

@[expose] public section

namespace PutinarDegree

open Finset Polynomial Polynomial.Chebyshev Real

/-! ### Section 1: Primal Chebyshev-Trigonometric SOS Construction (`∀ ω ≥ 2`) -/

section PrimalP1P2

/-- Helper polynomial `R_ω(c) = ((2ω - 3)/2) T_{2ω - 1}(c) + ((2ω - 1)/2) T_{2ω - 3}(c)`. -/
noncomputable def p1RPoly (ω : ℕ) : ℝ[X] :=
  C (((2 * (ω : ℝ) - 3) / 2)) * T ℝ (2 * ω - 1 : ℕ) +
    C (((2 * (ω : ℝ) - 1) / 2)) * T ℝ (2 * ω - 3 : ℕ)

/-- Helper polynomial `I_ω(c) = ((2ω - 3)/2) U_{2ω - 2}(c) + ((2ω - 1)/2) U_{2ω - 4}(c)`. -/
noncomputable def p1IPoly (ω : ℕ) : ℝ[X] :=
  C (((2 * (ω : ℝ) - 3) / 2)) * U ℝ (2 * ω - 2 : ℕ) +
    C (((2 * (ω : ℝ) - 1) / 2)) * U ℝ (2 * ω - 4 : ℕ)

/-- Primal factor `P_ω(x)` of degree `ω - 1` satisfying `P_ω(c²) = I_ω(c)`. -/
noncomputable def p1PPoly (ω : ℕ) : ℝ[X] :=
  evenPart (p1IPoly ω)

/-- Primal factor `Q_ω(x)` of degree `ω - 2` satisfying `c³ Q_ω(c²) = R_ω(c)`. -/
noncomputable def p1QPoly (ω : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (ω - 1), C ((p1RPoly ω).coeff (2 * j + 3)) * X ^ j

/-- Nodal polynomial `A_ω(x) = (1 - x) P_ω(x)` of degree `ω`. -/
noncomputable def p1APoly (ω : ℕ) : ℝ[X] :=
  (1 - X) * p1PPoly ω

private theorem p1_poly_eq_of_eq_on_Ioo {p q : ℝ[X]} {a b : ℝ} (hab : a < b)
    (heq : ∀ x ∈ Set.Ioo a b, p.eval x = q.eval x) : p = q := by
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_infinite_isRoot (p - q)
  refine (Set.Ioo_infinite hab).mono ?_
  intro x hx
  simp [Polynomial.IsRoot, heq x hx]

theorem T_natDegree_and_leadingCoeff :
    ∀ n : ℕ, (T ℝ n).natDegree = n ∧ (1 ≤ n → (T ℝ n).leadingCoeff = 2 ^ (n - 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp
    · have hrec := T_add_two ℝ (k : ℤ)
      have ha : ((k : ℤ) + 2 : ℤ) = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
      have hb : ((k : ℤ) + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [ha, hb] at hrec
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have hlc1 : (T ℝ (k + 1 : ℕ)).leadingCoeff = 2 ^ k := ih1.2 (by omega)
      have hne1 : (T ℝ (k + 1 : ℕ)) ≠ 0 := by
        intro h0
        rw [h0, leadingCoeff_zero] at hlc1
        have : (0 : ℝ) < 2 ^ k := by positivity
        linarith
      have h2C : (2 : ℝ[X]) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
      have h2X_deg : (2 * X * T ℝ (k + 1 : ℕ) : ℝ[X]).natDegree = k + 2 := by
        have h2X : (2 * X : ℝ[X]) ≠ 0 := by
          intro h0; have := congr_arg (Polynomial.eval 1) h0; norm_num at this
        have h2Xd : (2 * X : ℝ[X]).natDegree = 1 := by
          rw [h2C, natDegree_C_mul (by norm_num), natDegree_X]
        rw [natDegree_mul h2X hne1, h2Xd, ih1.1]; omega
      have h2X_lc : (2 * X * T ℝ (k + 1 : ℕ) : ℝ[X]).leadingCoeff = 2 ^ (k + 1) := by
        rw [leadingCoeff_mul, hlc1, h2C, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X,
          mul_one, pow_succ']
      have hlt : (T ℝ k).natDegree < (2 * X * T ℝ (k + 1 : ℕ) : ℝ[X]).natDegree := by
        rw [ih0.1, h2X_deg]; omega
      rw [hrec]
      refine ⟨by rw [natDegree_sub_eq_left_of_natDegree_lt hlt, h2X_deg], fun _ => ?_⟩
      rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt), h2X_lc]
      simp

theorem U_natDegree_and_leadingCoeff :
    ∀ n : ℕ, (U ℝ n).natDegree = n ∧ (U ℝ n).leadingCoeff = 2 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · have h2C : (2 : ℝ[X]) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
      have h1 : U ℝ ((0 + 1 : ℕ) : ℤ) = Polynomial.C 2 * X := by
        change U ℝ 1 = Polynomial.C 2 * X
        rw [U_one, h2C]
      rw [h1]
      exact ⟨by rw [natDegree_C_mul (by norm_num), natDegree_X], by
        rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X]; norm_num⟩
    · have hrec := U_add_two ℝ (k : ℤ)
      have ha : ((k : ℤ) + 2 : ℤ) = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
      have hb : ((k : ℤ) + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [ha, hb] at hrec
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have hne1 : (U ℝ (k + 1 : ℕ)) ≠ 0 := by
        intro h0
        have hlc := ih1.2
        rw [h0, leadingCoeff_zero] at hlc
        have : (0 : ℝ) < 2 ^ (k + 1) := by positivity
        linarith
      have h2C : (2 : ℝ[X]) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
      have h2X_deg : (2 * X * U ℝ (k + 1 : ℕ) : ℝ[X]).natDegree = k + 2 := by
        have h2X : (2 * X : ℝ[X]) ≠ 0 := by
          intro h0; have := congr_arg (Polynomial.eval 1) h0; norm_num at this
        have h2Xd : (2 * X : ℝ[X]).natDegree = 1 := by
          rw [h2C, natDegree_C_mul (by norm_num), natDegree_X]
        rw [natDegree_mul h2X hne1, h2Xd, ih1.1]; omega
      have h2X_lc : (2 * X * U ℝ (k + 1 : ℕ) : ℝ[X]).leadingCoeff = 2 ^ (k + 2) := by
        rw [leadingCoeff_mul, ih1.2, h2C, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X,
          mul_one, pow_succ']
        ring
      have hlt : (U ℝ k).natDegree < (2 * X * U ℝ (k + 1 : ℕ) : ℝ[X]).natDegree := by
        rw [ih0.1, h2X_deg]; omega
      rw [hrec]
      exact ⟨by rw [natDegree_sub_eq_left_of_natDegree_lt hlt, h2X_deg], by
        rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt), h2X_lc]⟩

theorem p1RPoly_eval_cos {ω : ℕ} (hω : 2 ≤ ω) (t : ℝ) :
    (p1RPoly ω).eval (cos t) =
      (2 * (ω : ℝ) - 2) * cos ((2 * (ω : ℝ) - 2) * t) * cos t +
        sin ((2 * (ω : ℝ) - 2) * t) * sin t := by
  unfold p1RPoly
  simp only [eval_add, eval_mul, eval_C, T_real_cos, Int.cast_natCast]
  have h1 : ((2 * ω - 1 : ℕ) : ℝ) * t = (2 * (ω : ℝ) - 2) * t + t := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * ω)]; push_cast; ring
  have h2 : ((2 * ω - 3 : ℕ) : ℝ) * t = (2 * (ω : ℝ) - 2) * t - t := by
    rw [Nat.cast_sub (by omega : 3 ≤ 2 * ω)]; push_cast; ring
  rw [h1, h2, cos_add, cos_sub]
  ring

theorem p1IPoly_eval_cos_mul_sin {ω : ℕ} (hω : 2 ≤ ω) (t : ℝ) :
    (p1IPoly ω).eval (cos t) * sin t =
      (2 * (ω : ℝ) - 2) * sin ((2 * (ω : ℝ) - 2) * t) * cos t -
        cos ((2 * (ω : ℝ) - 2) * t) * sin t := by
  unfold p1IPoly
  simp only [eval_add, eval_mul, eval_C]
  have hU1 := U_real_cos t ((2 * ω - 2 : ℕ) : ℤ)
  have hU2 := U_real_cos t ((2 * ω - 4 : ℕ) : ℤ)
  simp only [Int.cast_natCast] at hU1 hU2
  have hc1 : (((2 * ω - 2 : ℕ) : ℝ) + 1) * t = (2 * (ω : ℝ) - 2) * t + t := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * ω)]; push_cast; ring
  have hc2 : (((2 * ω - 4 : ℕ) : ℝ) + 1) * t = (2 * (ω : ℝ) - 2) * t - t := by
    rw [Nat.cast_sub (by omega : 4 ≤ 2 * ω)]; push_cast; ring
  rw [hc1] at hU1
  rw [hc2] at hU2
  have hcalc : ((2 * (ω : ℝ) - 3) / 2 * (U ℝ (2 * ω - 2 : ℕ)).eval (cos t) +
      (2 * (ω : ℝ) - 1) / 2 * (U ℝ (2 * ω - 4 : ℕ)).eval (cos t)) * sin t =
      (2 * (ω : ℝ) - 3) / 2 * ((U ℝ (2 * ω - 2 : ℕ)).eval (cos t) * sin t) +
      (2 * (ω : ℝ) - 1) / 2 * ((U ℝ (2 * ω - 4 : ℕ)).eval (cos t) * sin t) := by ring
  rw [hcalc, hU1, hU2, sin_add, sin_sub]
  ring

theorem p1RPoly_odd {ω : ℕ} (hω : 2 ≤ ω) (c : ℝ) :
    (p1RPoly ω).eval (-c) = -(p1RPoly ω).eval c := by
  have heq : (p1RPoly ω).comp (-X) = -(p1RPoly ω) := by
    apply p1_poly_eq_of_eq_on_Ioo (by norm_num : (-1 : ℝ) < 1)
    intro x hx
    set t := arccos x
    have hcos : cos t = x := cos_arccos (le_of_lt hx.1) (le_of_lt hx.2)
    have hneg : cos (π - t) = -x := by rw [cos_pi_sub, hcos]
    rw [eval_comp, eval_neg, eval_X, eval_neg, ← hneg, ← hcos,
      p1RPoly_eval_cos hω (π - t), p1RPoly_eval_cos hω t, cos_pi_sub, sin_pi_sub]
    have hm_pi : (2 * (ω : ℝ) - 2) * (π - t) = ((ω - 1 : ℕ) : ℝ) * (2 * π) - (2 * (ω : ℝ) - 2) * t := by
      rw [Nat.cast_sub (by omega : 1 ≤ ω)]; push_cast; ring
    rw [hm_pi, cos_sub, sin_sub]
    have hcos_p : cos (((ω - 1 : ℕ) : ℝ) * (2 * π)) = 1 := by simp
    have hsin_p : sin (((ω - 1 : ℕ) : ℝ) * (2 * π)) = 0 := by
      rw [show ((ω - 1 : ℕ) : ℝ) * (2 * π) = ((2 * (ω - 1) : ℕ) : ℝ) * π by push_cast; ring]
      exact Real.sin_nat_mul_pi (2 * (ω - 1))
    rw [hcos_p, hsin_p]
    ring
  have h := congr_arg (Polynomial.eval c) heq
  simpa [eval_comp] using h

theorem p1IPoly_even {ω : ℕ} (hω : 2 ≤ ω) (c : ℝ) :
    (p1IPoly ω).eval (-c) = (p1IPoly ω).eval c := by
  have heq : (p1IPoly ω).comp (-X) = p1IPoly ω := by
    apply p1_poly_eq_of_eq_on_Ioo (by norm_num : (-1 : ℝ) < 1)
    intro x hx
    set t := arccos x
    have hcos : cos t = x := cos_arccos (le_of_lt hx.1) (le_of_lt hx.2)
    have hneg : cos (π - t) = -x := by rw [cos_pi_sub, hcos]
    have hsin_pos : 0 < sin t := sin_pos_of_pos_of_lt_pi (arccos_pos.mpr hx.2) (arccos_lt_pi.mpr hx.1)
    rw [eval_comp, eval_neg, eval_X]
    apply mul_right_cancel₀ (ne_of_gt hsin_pos)
    have h1 := p1IPoly_eval_cos_mul_sin hω (π - t)
    have h2 := p1IPoly_eval_cos_mul_sin hω t
    rw [hneg, sin_pi_sub] at h1
    rw [hcos] at h2
    rw [h1, h2]
    have hm_pi : (2 * (ω : ℝ) - 2) * (π - t) = ((ω - 1 : ℕ) : ℝ) * (2 * π) - (2 * (ω : ℝ) - 2) * t := by
      rw [Nat.cast_sub (by omega : 1 ≤ ω)]; push_cast; ring
    rw [hm_pi, cos_sub, sin_sub]
    have hcos_p : cos (((ω - 1 : ℕ) : ℝ) * (2 * π)) = 1 := by simp
    have hsin_p : sin (((ω - 1 : ℕ) : ℝ) * (2 * π)) = 0 := by
      rw [show ((ω - 1 : ℕ) : ℝ) * (2 * π) = ((2 * (ω - 1) : ℕ) : ℝ) * π by push_cast; ring]
      exact Real.sin_nat_mul_pi (2 * (ω - 1))
    rw [hcos_p, hsin_p]
    ring
  have h := congr_arg (Polynomial.eval c) heq
  simpa [eval_comp] using h

theorem p1RPoly_natDegree_and_lc {ω : ℕ} (hω : 2 ≤ ω) :
    (p1RPoly ω).natDegree = 2 * ω - 1 ∧
    (p1RPoly ω).leadingCoeff = (2 * (ω : ℝ) - 3) * 2 ^ (2 * ω - 3) := by
  unfold p1RPoly
  have hc1 : (2 * (ω : ℝ) - 3) / 2 ≠ 0 := by
    have : (2 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω
    linarith
  have hT1 := T_natDegree_and_leadingCoeff (2 * ω - 1)
  have hT2 := T_natDegree_and_leadingCoeff (2 * ω - 3)
  have hd1 : (C ((2 * (ω : ℝ) - 3) / 2) * T ℝ (2 * ω - 1 : ℕ)).natDegree = 2 * ω - 1 := by
    rw [natDegree_C_mul hc1, hT1.1]
  have hd2 : (C ((2 * (ω : ℝ) - 1) / 2) * T ℝ (2 * ω - 3 : ℕ)).natDegree ≤ 2 * ω - 3 :=
    le_trans (natDegree_C_mul_le _ _) (le_of_eq hT2.1)
  have hlt : (C ((2 * (ω : ℝ) - 1) / 2) * T ℝ (2 * ω - 3 : ℕ)).natDegree <
      (C ((2 * (ω : ℝ) - 3) / 2) * T ℝ (2 * ω - 1 : ℕ)).natDegree := by omega
  refine ⟨by rw [natDegree_add_eq_left_of_natDegree_lt hlt, hd1], ?_⟩
  rw [add_comm, leadingCoeff_add_of_degree_lt (degree_lt_degree hlt),
    leadingCoeff_mul, leadingCoeff_C, hT1.2 (by omega)]
  have hpow : (2 : ℝ) ^ (2 * ω - 1 - 1) = 2 * 2 ^ (2 * ω - 3) := by
    rw [← pow_succ']; congr 1; omega
  rw [hpow]; ring

theorem p1IPoly_natDegree_and_lc {ω : ℕ} (hω : 2 ≤ ω) :
    (p1IPoly ω).natDegree = 2 * ω - 2 ∧
    (p1IPoly ω).leadingCoeff = (2 * (ω : ℝ) - 3) * 2 ^ (2 * ω - 3) := by
  unfold p1IPoly
  have hc1 : (2 * (ω : ℝ) - 3) / 2 ≠ 0 := by
    have : (2 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω
    linarith
  have hU1 := U_natDegree_and_leadingCoeff (2 * ω - 2)
  have hU2 := U_natDegree_and_leadingCoeff (2 * ω - 4)
  have hd1 : (C ((2 * (ω : ℝ) - 3) / 2) * U ℝ (2 * ω - 2 : ℕ)).natDegree = 2 * ω - 2 := by
    rw [natDegree_C_mul hc1, hU1.1]
  have hd2 : (C ((2 * (ω : ℝ) - 1) / 2) * U ℝ (2 * ω - 4 : ℕ)).natDegree ≤ 2 * ω - 4 :=
    le_trans (natDegree_C_mul_le _ _) (le_of_eq hU2.1)
  have hlt : (C ((2 * (ω : ℝ) - 1) / 2) * U ℝ (2 * ω - 4 : ℕ)).natDegree <
      (C ((2 * (ω : ℝ) - 3) / 2) * U ℝ (2 * ω - 2 : ℕ)).natDegree := by omega
  refine ⟨by rw [natDegree_add_eq_left_of_natDegree_lt hlt, hd1], ?_⟩
  rw [add_comm, leadingCoeff_add_of_degree_lt (degree_lt_degree hlt),
    leadingCoeff_mul, leadingCoeff_C, hU1.2]
  have hpow : (2 : ℝ) ^ (2 * ω - 2) = 2 * 2 ^ (2 * ω - 3) := by
    rw [← pow_succ']; congr 1; omega
  rw [hpow]; ring

theorem p1PPoly_eval_sq {ω : ℕ} (hω : 2 ≤ ω) (c : ℝ) :
    (p1PPoly ω).eval (c ^ 2) = (p1IPoly ω).eval c := by
  have h1 := eval_eq_evenPart_add_oddPart (p1IPoly ω) c
  have h2 := eval_eq_evenPart_add_oddPart (p1IPoly ω) (-c)
  rw [neg_sq, p1IPoly_even hω c] at h2
  unfold p1PPoly
  linarith

theorem p1RPoly_coeff_one_eq_zero {ω : ℕ} (hω : 2 ≤ ω) :
    (p1RPoly ω).coeff 1 = 0 := by
  set m : ℝ := 2 * (ω : ℝ) - 2
  have hfun : (fun t : ℝ => (p1RPoly ω).eval (cos t)) =
      (fun t : ℝ => m * cos (m * t) * cos t + sin (m * t) * sin t) := by
    ext t; exact p1RPoly_eval_cos hω t
  have hd1 : HasDerivAt (fun t : ℝ => (p1RPoly ω).eval (cos t))
      ((Polynomial.derivative (p1RPoly ω)).eval (cos (π / 2)) * (-sin (π / 2))) (π / 2) :=
    (Polynomial.hasDerivAt (p1RPoly ω) (cos (π / 2))).comp (π / 2) (hasDerivAt_cos (π / 2))
  have hd2 : HasDerivAt (fun t : ℝ => m * cos (m * t) * cos t + sin (m * t) * sin t)
      (-(m ^ 2 - 1) * sin (m * (π / 2)) * cos (π / 2)) (π / 2) := by
    have hlin : HasDerivAt (fun t : ℝ => m * t) m (π / 2) := by
      simpa using (hasDerivAt_id' (π / 2)).const_mul m
    have hc : HasDerivAt (fun t : ℝ => cos (m * t)) (-sin (m * (π / 2)) * m) (π / 2) :=
      (hasDerivAt_cos (m * (π / 2))).comp (π / 2) hlin
    have hs : HasDerivAt (fun t : ℝ => sin (m * t)) (cos (m * (π / 2)) * m) (π / 2) :=
      (hasDerivAt_sin (m * (π / 2))).comp (π / 2) hlin
    have ha := (hc.const_mul m).mul (hasDerivAt_cos (π / 2))
    have hb := hs.mul (hasDerivAt_sin (π / 2))
    convert ha.add hb using 1; ring
  rw [← hfun] at hd2
  have heq := hd1.unique hd2
  simp only [cos_pi_div_two, sin_pi_div_two, mul_zero, mul_neg, mul_one, neg_eq_zero] at heq
  have hcoef : (Polynomial.derivative (p1RPoly ω)).eval 0 = (p1RPoly ω).coeff 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_derivative]; simp
  linarith

theorem p1QPoly_eval_sq {ω : ℕ} (hω : 2 ≤ ω) (c : ℝ) :
    c ^ 3 * (p1QPoly ω).eval (c ^ 2) = (p1RPoly ω).eval c := by
  have h1 := eval_eq_evenPart_add_oddPart (p1RPoly ω) c
  have h2 := eval_eq_evenPart_add_oddPart (p1RPoly ω) (-c)
  rw [neg_sq, p1RPoly_odd hω c] at h2
  have hodd : (p1RPoly ω).eval c = c * (oddPart (p1RPoly ω)).eval (c ^ 2) := by linarith
  rw [hodd]
  have hdeg : (p1RPoly ω).natDegree = 2 * ω - 1 := (p1RPoly_natDegree_and_lc hω).1
  have hdiv : (p1RPoly ω).natDegree / 2 + 1 = (ω - 1) + 1 := by omega
  unfold oddPart p1QPoly
  rw [hdiv]
  have heval_sum : ∀ (S : Finset ℕ) (f : ℕ → ℝ[X]) (x : ℝ),
      (∑ i ∈ S, f i).eval x = ∑ i ∈ S, (f i).eval x :=
    fun S f x => map_sum (Polynomial.evalRingHom x) f S
  rw [heval_sum, heval_sum, Finset.sum_range_succ']
  simp only [eval_mul, eval_C, eval_pow, eval_X, mul_zero, zero_add,
    p1RPoly_coeff_one_eq_zero hω, zero_mul, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hidx : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
  rw [hidx, pow_succ]
  ring

theorem p1PPoly_natDegree_le {ω : ℕ} (hω : 2 ≤ ω) :
    (p1PPoly ω).natDegree ≤ ω - 1 := by
  unfold p1PPoly
  have hdeg := (p1IPoly_natDegree_and_lc hω).1
  have := evenPart_natDegree_le (p1IPoly ω)
  omega

theorem p1QPoly_natDegree_le {ω : ℕ} (hω : 2 ≤ ω) :
    (p1QPoly ω).natDegree ≤ ω - 2 := by
  unfold p1QPoly
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le fun j hj => ?_)
  dsimp only [Function.comp_def]
  refine le_trans (natDegree_C_mul_le _ _) ?_
  rw [natDegree_X_pow]
  have := Finset.mem_range.mp hj
  omega

/-- Exact 1D primal SOS identity for Problems 1 & 2 (`∀ ω ≥ 2`):
    `X³ Q_ω(X)² + (1 - X) P_ω(X)² = (2ω - 3)(2ω - 1) X + 1`. -/
theorem p1_primal_1d_identity {ω : ℕ} (hω : 2 ≤ ω) :
    X ^ 3 * (p1QPoly ω) ^ 2 + (1 - X) * (p1PPoly ω) ^ 2 =
      C ((2 * (ω : ℝ) - 3) * (2 * (ω : ℝ) - 1)) * X + 1 := by
  apply p1_poly_eq_of_eq_on_Ioo (by norm_num : (0 : ℝ) < 1)
  intro x hx
  set c := Real.sqrt x
  have hc2 : c ^ 2 = x := Real.sq_sqrt (le_of_lt hx.1)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hx.1
  have hc_lt1 : c < 1 := by
    have : Real.sqrt x < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt hx.1) hx.2
    simpa [c] using this
  set t := arccos c
  have hcos : cos t = c := cos_arccos (by linarith) (le_of_lt hc_lt1)
  have hsin2 : sin t ^ 2 = 1 - x := by
    have hpyth := sin_sq_add_cos_sq t
    rw [hcos, hc2] at hpyth
    linarith
  simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_C]
  have hQ : x ^ 3 * ((p1QPoly ω).eval x) ^ 2 = ((p1RPoly ω).eval (cos t)) ^ 2 := by
    rw [hcos, ← p1QPoly_eval_sq hω c, hc2]
    calc
      x ^ 3 * (p1QPoly ω).eval x ^ 2 = (c ^ 2) ^ 3 * (p1QPoly ω).eval x ^ 2 := by rw [hc2]
      _ = (c ^ 3 * (p1QPoly ω).eval x) ^ 2 := by ring
  have hP : (1 - x) * ((p1PPoly ω).eval x) ^ 2 = ((p1IPoly ω).eval (cos t) * sin t) ^ 2 := by
    rw [hcos, ← p1PPoly_eval_sq hω c, hc2, ← hsin2]
    ring
  rw [hQ, hP, p1RPoly_eval_cos hω t, p1IPoly_eval_cos_mul_sin hω t]
  have hpyth1 := sin_sq_add_cos_sq ((2 * (ω : ℝ) - 2) * t)
  have hpyth2 := sin_sq_add_cos_sq t
  have hc2' : cos t ^ 2 = x := by rw [hcos, hc2]
  linear_combination ((2 * (ω : ℝ) - 2) ^ 2 * cos t ^ 2 + sin t ^ 2) * hpyth1 +
    hpyth2 + ((2 * (ω : ℝ) - 2) ^ 2 - 1) * hc2'

/-- Primal `InTruncQM (2*ω)` attainment for both `(P1)` and `(P2)` (`∀ ω ≥ 2`). -/
theorem p1_p2_primal_inTruncQM {ω : ℕ} (hω : 2 ≤ ω) :
    InTruncQM (2 * ω) gP1 (fP1 - MvPolynomial.C (p1ExactVal ω)) ∧
    InTruncQM (2 * ω) gP2 (fP2 - MvPolynomial.C (p1ExactVal ω)) := by
  set K : ℝ := (2 * (ω : ℝ) - 3) * (2 * (ω : ℝ) - 1)
  have hωR : (2 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω
  have hK_pos : 0 < K := by dsimp [K]; nlinarith
  have hK_ne : K ≠ 0 := ne_of_gt hK_pos
  set Q2 : Poly2 := embedPoly X₀ (p1QPoly ω)
  set P2 : Poly2 := embedPoly X₀ (p1PPoly ω)
  have hQ_deg : Q2.totalDegree ≤ ω - 2 := by
    have := totalDegree_embedPoly_le X₀ (p1QPoly ω)
    have hX : X₀.totalDegree = 1 := by simp [X₀]
    rw [hX, mul_one] at this
    exact le_trans this (p1QPoly_natDegree_le hω)
  have hP_deg : P2.totalDegree ≤ ω - 1 := by
    have := totalDegree_embedPoly_le X₀ (p1PPoly ω)
    have hX : X₀.totalDegree = 1 := by simp [X₀]
    rw [hX, mul_one] at this
    exact le_trans this (p1PPoly_natDegree_le hω)
  have hid2 : X₀ ^ 3 * Q2 ^ 2 + (1 - X₀) * P2 ^ 2 = MvPolynomial.C K * X₀ + 1 := by
    have h := congr_arg (embedPoly X₀) (p1_primal_1d_identity hω)
    simpa [embedPoly, Q2, P2, K] using h
  have htarget : fP1 - MvPolynomial.C (p1ExactVal ω) =
      MvPolynomial.C K⁻¹ * (X₀ ^ 3 * Q2 ^ 2 + (1 - X₀) * P2 ^ 2) := by
    rw [hid2]
    unfold fP1 p1ExactVal
    apply MvPolynomial.funext
    intro z
    simp only [map_sub, map_mul, map_add, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X, X₀]
    change z 0 - -(1 : ℝ) / K = K⁻¹ * (K * z 0 + 1)
    field_simp [hK_ne]
    ring
  have hX0_deg : X₀.totalDegree = 1 := by simp [X₀]
  have hX1_deg : X₁.totalDegree = 1 := by simp [X₁]
  have hcusp_deg : (X₀ ^ 3 - X₁ ^ 2 : Poly2).totalDegree ≤ 3 :=
    le_trans (MvPolynomial.totalDegree_sub _ _)
      (max_le (le_trans (MvPolynomial.totalDegree_pow _ _) (by omega))
        (le_trans (MvPolynomial.totalDegree_pow _ _) (by omega)))
  have hdisk_deg : (1 - X₀ ^ 2 - X₁ ^ 2 : Poly2).totalDegree ≤ 2 :=
    le_trans (MvPolynomial.totalDegree_sub _ _)
      (max_le (le_trans (MvPolynomial.totalDegree_sub _ _)
        (max_le (by simp) (le_trans (MvPolynomial.totalDegree_pow _ _) (by omega))))
        (le_trans (MvPolynomial.totalDegree_pow _ _) (by omega)))
  have h1mx_deg : (1 - X₀ : Poly2).totalDegree ≤ 1 :=
    le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) (by omega))
  have hCmul_le : ∀ (c : ℝ) (p : Poly2), (MvPolynomial.C c * p).totalDegree ≤ p.totalDegree :=
    fun c p => le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C, zero_add])
  have hterm_cusp_deg : (MvPolynomial.C K⁻¹ * Q2 ^ 2 * (X₀ ^ 3 - X₁ ^ 2)).totalDegree ≤ 2 * ω := by
    have := MvPolynomial.totalDegree_mul (MvPolynomial.C K⁻¹ * Q2 ^ 2) (X₀ ^ 3 - X₁ ^ 2)
    have := hCmul_le K⁻¹ (Q2 ^ 2); have := totalDegree_sq Q2; omega
  have hterm_yQ_deg : (MvPolynomial.C K⁻¹ * (X₁ * Q2) ^ 2).totalDegree ≤ 2 * ω := by
    have := hCmul_le K⁻¹ ((X₁ * Q2) ^ 2); have := totalDegree_sq (X₁ * Q2)
    have := MvPolynomial.totalDegree_mul X₁ Q2; omega
  constructor
  · have hdecomp1 : fP1 - MvPolynomial.C (p1ExactVal ω) =
        (MvPolynomial.C K⁻¹ * (X₁ * Q2) ^ 2 +
          MvPolynomial.C (2 * K)⁻¹ * ((1 - X₀) * P2) ^ 2 +
          MvPolynomial.C (2 * K)⁻¹ * (X₁ * P2) ^ 2) +
        (MvPolynomial.C K⁻¹ * Q2 ^ 2) * (X₀ ^ 3 - X₁ ^ 2) +
        (MvPolynomial.C (2 * K)⁻¹ * P2 ^ 2) * (1 - X₀ ^ 2 - X₁ ^ 2) := by
      rw [htarget]; apply MvPolynomial.funext; intro z
      simp only [map_add, map_sub, map_mul, map_pow, map_one, MvPolynomial.eval_C,
        MvPolynomial.eval_X, X₀, X₁]; field_simp; ring
    rw [hdecomp1]
    have hd_a : (MvPolynomial.C (2 * K)⁻¹ * ((1 - X₀) * P2) ^ 2).totalDegree ≤ 2 * ω := by
      have := hCmul_le (2 * K)⁻¹ (((1 - X₀) * P2) ^ 2); have := totalDegree_sq ((1 - X₀) * P2)
      have := MvPolynomial.totalDegree_mul (1 - X₀) P2; omega
    have hd_b : (MvPolynomial.C (2 * K)⁻¹ * (X₁ * P2) ^ 2).totalDegree ≤ 2 * ω := by
      have := hCmul_le (2 * K)⁻¹ ((X₁ * P2) ^ 2); have := totalDegree_sq (X₁ * P2)
      have := MvPolynomial.totalDegree_mul X₁ P2; omega
    have hd_disk : ((MvPolynomial.C (2 * K)⁻¹ * P2 ^ 2) * (1 - X₀ ^ 2 - X₁ ^ 2)).totalDegree ≤ 2 * ω := by
      have := MvPolynomial.totalDegree_mul (MvPolynomial.C (2 * K)⁻¹ * P2 ^ 2) (1 - X₀ ^ 2 - X₁ ^ 2)
      have := hCmul_le (2 * K)⁻¹ (P2 ^ 2); have := totalDegree_sq P2; omega
    refine inTruncQM_add (inTruncQM_add ?_ ?_) ?_
    · refine inTruncQM_add (inTruncQM_add ?_ ?_) ?_
      · exact inTruncQM_of_isSOS (isSOS_smul_nonneg (by positivity) (isSOS_sq _)) hterm_yQ_deg
      · exact inTruncQM_of_isSOS (isSOS_smul_nonneg (by positivity) (isSOS_sq _)) hd_a
      · exact inTruncQM_of_isSOS (isSOS_smul_nonneg (by positivity) (isSOS_sq _)) hd_b
    · exact inTruncQM_gen_mul (gs := gP1) ⟨0, by simp [gP1]⟩
        (isSOS_smul_nonneg (by positivity) (isSOS_sq _)) (by simpa [gP1] using hterm_cusp_deg)
    · exact inTruncQM_gen_mul (gs := gP1) ⟨1, by simp [gP1]⟩
        (isSOS_smul_nonneg (by positivity) (isSOS_sq _)) (by simpa [gP1] using hd_disk)
  · have hdecomp2 : fP2 - MvPolynomial.C (p1ExactVal ω) =
        MvPolynomial.C K⁻¹ * (X₁ * Q2) ^ 2 +
        (MvPolynomial.C K⁻¹ * Q2 ^ 2) * (X₀ ^ 3 - X₁ ^ 2) +
        (MvPolynomial.C K⁻¹ * P2 ^ 2) * (1 - X₀) := by
      change fP1 - MvPolynomial.C (p1ExactVal ω) = _; rw [htarget]; ring
    rw [hdecomp2]
    have hd_lin : ((MvPolynomial.C K⁻¹ * P2 ^ 2) * (1 - X₀)).totalDegree ≤ 2 * ω := by
      have := MvPolynomial.totalDegree_mul (MvPolynomial.C K⁻¹ * P2 ^ 2) (1 - X₀)
      have := hCmul_le K⁻¹ (P2 ^ 2); have := totalDegree_sq P2; omega
    refine inTruncQM_add (inTruncQM_add ?_ ?_) ?_
    · exact inTruncQM_of_isSOS (isSOS_smul_nonneg (by positivity) (isSOS_sq _)) hterm_yQ_deg
    · exact inTruncQM_gen_mul (gs := gP2) ⟨0, by simp [gP2]⟩
        (isSOS_smul_nonneg (by positivity) (isSOS_sq _)) (by simpa [gP2] using hterm_cusp_deg)
    · exact inTruncQM_gen_mul (gs := gP2) ⟨1, by simp [gP2]⟩
        (isSOS_smul_nonneg (by positivity) (isSOS_sq _)) (by simpa [gP2] using hd_lin)

end PrimalP1P2

/-! ### Section 2: Hyperbolic Identities, Root Isolation & Universal Sign Negativity -/

section RootIsolation

private theorem T_aeval_I_sinh (u : ℝ) :
    ∀ k : ℕ,
      Polynomial.aeval ((Real.sinh u : ℂ) * Complex.I) (T ℝ (2 * k : ℕ)) =
        (-1 : ℂ) ^ k * (Real.cosh ((2 * k : ℕ) * u) : ℂ) ∧
      Polynomial.aeval ((Real.sinh u : ℂ) * Complex.I) (T ℝ (2 * k + 1 : ℕ)) =
        (-1 : ℂ) ^ k * (Real.sinh ((2 * k + 1 : ℕ) * u) : ℂ) * Complex.I := by
  intro k
  induction k with
  | zero =>
    constructor
    · simp
    · simp
  | succ k ih =>
    rcases ih with ⟨h0, h1⟩
    set z : ℂ := (Real.sinh u : ℂ) * Complex.I
    have hrec_e := congr_arg (Polynomial.aeval z) (T_add_two ℝ ((2 * k : ℕ) : ℤ))
    have hrec_o := congr_arg (Polynomial.aeval z) (T_add_two ℝ ((2 * k + 1 : ℕ) : ℤ))
    have ha1 : (((2 * k : ℕ) : ℤ) + 2 : ℤ) = ((2 * (k + 1) : ℕ) : ℤ) := by push_cast; ring
    have hb1 : (((2 * k : ℕ) : ℤ) + 1 : ℤ) = ((2 * k + 1 : ℕ) : ℤ) := by push_cast; ring
    have ha2 : (((2 * k + 1 : ℕ) : ℤ) + 2 : ℤ) = ((2 * (k + 1) + 1 : ℕ) : ℤ) := by push_cast; ring
    have hb2 : (((2 * k + 1 : ℕ) : ℤ) + 1 : ℤ) = ((2 * (k + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [ha1, hb1] at hrec_e
    rw [ha2, hb2] at hrec_o
    simp only [map_sub, map_mul, map_ofNat, Polynomial.aeval_X] at hrec_e hrec_o
    have hcosh_step : Real.cosh ((2 * (k + 1) : ℕ) * u) =
        2 * Real.sinh u * Real.sinh ((2 * k + 1 : ℕ) * u) + Real.cosh ((2 * k : ℕ) * u) := by
      have ha : ((2 * (k + 1) : ℕ) : ℝ) * u = ((2 * k + 1 : ℕ) : ℝ) * u + u := by push_cast; ring
      have hb : ((2 * k : ℕ) : ℝ) * u = ((2 * k + 1 : ℕ) : ℝ) * u - u := by push_cast; ring
      rw [ha, hb, Real.cosh_add, Real.cosh_sub]; ring
    have heven : Polynomial.aeval z (T ℝ (2 * (k + 1) : ℕ)) =
        (-1 : ℂ) ^ (k + 1) * (Real.cosh ((2 * (k + 1) : ℕ) * u) : ℂ) := by
      rw [hrec_e, h0, h1, hcosh_step]
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
      dsimp only [z]
      linear_combination (-1 : ℂ) ^ k * 2 * (Real.sinh u : ℂ) *
        (Real.sinh ((2 * k + 1 : ℕ) * u) : ℂ) * Complex.I_sq
    refine ⟨heven, ?_⟩
    have hsinh_step : Real.sinh ((2 * (k + 1) + 1 : ℕ) * u) =
        2 * Real.sinh u * Real.cosh ((2 * (k + 1) : ℕ) * u) + Real.sinh ((2 * k + 1 : ℕ) * u) := by
      have ha : ((2 * (k + 1) + 1 : ℕ) : ℝ) * u = ((2 * (k + 1) : ℕ) : ℝ) * u + u := by push_cast; ring
      have hb : ((2 * k + 1 : ℕ) : ℝ) * u = ((2 * (k + 1) : ℕ) : ℝ) * u - u := by push_cast; ring
      rw [ha, hb, Real.sinh_add, Real.sinh_sub]; ring
    rw [hrec_o, heven, h1, hsinh_step]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    dsimp only [z]
    ring

private theorem U_aeval_I_sinh (u : ℝ) :
    ∀ k : ℕ,
      (Real.cosh u : ℂ) * Polynomial.aeval ((Real.sinh u : ℂ) * Complex.I) (U ℝ (2 * k : ℕ)) =
        (-1 : ℂ) ^ k * (Real.cosh ((2 * k + 1 : ℕ) * u) : ℂ) ∧
      (Real.cosh u : ℂ) * Polynomial.aeval ((Real.sinh u : ℂ) * Complex.I) (U ℝ (2 * k + 1 : ℕ)) =
        (-1 : ℂ) ^ k * (Real.sinh ((2 * k + 2 : ℕ) * u) : ℂ) * Complex.I := by
  intro k
  induction k with
  | zero =>
    constructor
    · simp
    · simp only [mul_zero, zero_add, Nat.cast_one, U_one, map_mul, map_ofNat, Polynomial.aeval_X,
        pow_zero, one_mul, Nat.cast_ofNat]
      rw [Real.sinh_two_mul]
      push_cast; ring
  | succ k ih =>
    rcases ih with ⟨h0, h1⟩
    set z : ℂ := (Real.sinh u : ℂ) * Complex.I
    have hrec_e := congr_arg (fun q => (Real.cosh u : ℂ) * Polynomial.aeval z q)
      (U_add_two ℝ ((2 * k : ℕ) : ℤ))
    have hrec_o := congr_arg (fun q => (Real.cosh u : ℂ) * Polynomial.aeval z q)
      (U_add_two ℝ ((2 * k + 1 : ℕ) : ℤ))
    have ha1 : (((2 * k : ℕ) : ℤ) + 2 : ℤ) = ((2 * (k + 1) : ℕ) : ℤ) := by push_cast; ring
    have hb1 : (((2 * k : ℕ) : ℤ) + 1 : ℤ) = ((2 * k + 1 : ℕ) : ℤ) := by push_cast; ring
    have ha2 : (((2 * k + 1 : ℕ) : ℤ) + 2 : ℤ) = ((2 * (k + 1) + 1 : ℕ) : ℤ) := by push_cast; ring
    have hb2 : (((2 * k + 1 : ℕ) : ℤ) + 1 : ℤ) = ((2 * (k + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [ha1, hb1] at hrec_e
    rw [ha2, hb2] at hrec_o
    simp only [map_sub, map_mul, map_ofNat, Polynomial.aeval_X] at hrec_e hrec_o
    have hre1 : (Real.cosh u : ℂ) * (2 * z * Polynomial.aeval z (U ℝ (2 * k + 1 : ℕ)) -
        Polynomial.aeval z (U ℝ (2 * k : ℕ))) =
        2 * z * ((Real.cosh u : ℂ) * Polynomial.aeval z (U ℝ (2 * k + 1 : ℕ))) -
        (Real.cosh u : ℂ) * Polynomial.aeval z (U ℝ (2 * k : ℕ)) := by ring
    rw [hre1, h0, h1] at hrec_e
    have hcosh_step : Real.cosh ((2 * (k + 1) + 1 : ℕ) * u) =
        2 * Real.sinh u * Real.sinh ((2 * k + 2 : ℕ) * u) + Real.cosh ((2 * k + 1 : ℕ) * u) := by
      have ha : ((2 * (k + 1) + 1 : ℕ) : ℝ) * u = ((2 * k + 2 : ℕ) : ℝ) * u + u := by push_cast; ring
      have hb : ((2 * k + 1 : ℕ) : ℝ) * u = ((2 * k + 2 : ℕ) : ℝ) * u - u := by push_cast; ring
      rw [ha, hb, Real.cosh_add, Real.cosh_sub]; ring
    have heven : (Real.cosh u : ℂ) * Polynomial.aeval z (U ℝ (2 * (k + 1) : ℕ)) =
        (-1 : ℂ) ^ (k + 1) * (Real.cosh ((2 * (k + 1) + 1 : ℕ) * u) : ℂ) := by
      rw [hrec_e, hcosh_step]
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
      dsimp only [z]
      linear_combination (-1 : ℂ) ^ k * 2 * (Real.sinh u : ℂ) *
        (Real.sinh ((2 * k + 2 : ℕ) * u) : ℂ) * Complex.I_sq
    refine ⟨heven, ?_⟩
    have hre2 : (Real.cosh u : ℂ) * (2 * z * Polynomial.aeval z (U ℝ (2 * (k + 1) : ℕ)) -
        Polynomial.aeval z (U ℝ (2 * k + 1 : ℕ))) =
        2 * z * ((Real.cosh u : ℂ) * Polynomial.aeval z (U ℝ (2 * (k + 1) : ℕ))) -
        (Real.cosh u : ℂ) * Polynomial.aeval z (U ℝ (2 * k + 1 : ℕ)) := by ring
    rw [hre2, heven, h1] at hrec_o
    have hsinh_step : Real.sinh ((2 * (k + 1) + 2 : ℕ) * u) =
        2 * Real.sinh u * Real.cosh ((2 * (k + 1) + 1 : ℕ) * u) + Real.sinh ((2 * k + 2 : ℕ) * u) := by
      have ha : ((2 * (k + 1) + 2 : ℕ) : ℝ) * u = ((2 * (k + 1) + 1 : ℕ) : ℝ) * u + u := by push_cast; ring
      have hb : ((2 * k + 2 : ℕ) : ℝ) * u = ((2 * (k + 1) + 1 : ℕ) : ℝ) * u - u := by push_cast; ring
      rw [ha, hb, Real.sinh_add, Real.sinh_sub]; ring
    rw [hrec_o, hsinh_step]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    dsimp only [z]
    ring

theorem p1PPoly_eval_neg_sinh_sq {ω : ℕ} (hω : 2 ≤ ω) (u : ℝ) :
    (-1 : ℝ) ^ (ω - 1) * cosh u * (p1PPoly ω).eval (-(sinh u ^ 2)) =
      (2 * (ω : ℝ) - 2) * sinh ((2 * (ω : ℝ) - 2) * u) * sinh u -
        cosh ((2 * (ω : ℝ) - 2) * u) * cosh u := by
  have hcomp : (p1PPoly ω).comp (X ^ 2) = p1IPoly ω := by
    apply p1_poly_eq_of_eq_on_Ioo (by norm_num : (0 : ℝ) < 1)
    intro c _
    rw [eval_comp, eval_pow, eval_X, p1PPoly_eval_sq hω c]
  set z : ℂ := (sinh u : ℂ) * Complex.I
  have hz2 : z ^ 2 = (algebraMap ℝ ℂ) (-(sinh u ^ 2)) := by
    dsimp only [z]
    simp only [Complex.coe_algebraMap, Complex.ofReal_neg, Complex.ofReal_pow]
    linear_combination (sinh u : ℂ) ^ 2 * Complex.I_sq
  have h1 := congr_arg (fun q => (cosh u : ℂ) * Polynomial.aeval z q) hcomp
  rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, hz2,
    Polynomial.aeval_algebraMap_apply] at h1
  unfold p1IPoly at h1
  simp only [map_add, map_mul, Polynomial.aeval_C] at h1
  have hU1 := (U_aeval_I_sinh u (ω - 1)).1
  have hU2 := (U_aeval_I_sinh u (ω - 2)).1
  have he1 : 2 * (ω - 1) = 2 * ω - 2 := by omega
  have he2 : 2 * (ω - 2) = 2 * ω - 4 := by omega
  rw [he1] at hU1
  rw [he2] at hU2
  have hdist : (cosh u : ℂ) * ((algebraMap ℝ ℂ ((2 * (ω : ℝ) - 3) / 2)) *
        Polynomial.aeval z (U ℝ (2 * ω - 2 : ℕ)) +
      (algebraMap ℝ ℂ ((2 * (ω : ℝ) - 1) / 2)) *
        Polynomial.aeval z (U ℝ (2 * ω - 4 : ℕ))) =
      (algebraMap ℝ ℂ ((2 * (ω : ℝ) - 3) / 2)) * ((cosh u : ℂ) * Polynomial.aeval z (U ℝ (2 * ω - 2 : ℕ))) +
      (algebraMap ℝ ℂ ((2 * (ω : ℝ) - 1) / 2)) * ((cosh u : ℂ) * Polynomial.aeval z (U ℝ (2 * ω - 4 : ℕ))) := by
    ring
  rw [hdist, hU1, hU2] at h1
  have hpowC : ∀ n : ℕ, ((-1 : ℂ) ^ n) = (((-1 : ℝ) ^ n : ℝ) : ℂ) := fun n => by simp
  have haev_real : Polynomial.aeval (-(sinh u ^ 2)) (p1PPoly ω) = (p1PPoly ω).eval (-(sinh u ^ 2)) := by
    rw [Polynomial.aeval_def]
    exact Polynomial.eval₂_id
  rw [haev_real, hpowC, hpowC] at h1
  have hre := congr_arg Complex.re h1
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.ofReal_re] at hre
  have hsign : (-1 : ℝ) ^ (ω - 1) * (-1 : ℝ) ^ (ω - 1) = 1 := by
    rw [← mul_pow]; norm_num
  have hsign2 : (-1 : ℝ) ^ (ω - 1) * (-1 : ℝ) ^ (ω - 2) = -1 := by
    have hsucc : ω - 1 = (ω - 2) + 1 := by omega
    rw [hsucc, pow_succ]
    have hsq : (-1 : ℝ) ^ (ω - 2) * (-1 : ℝ) ^ (ω - 2) = 1 := by rw [← mul_pow]; norm_num
    nlinarith
  have ha : ((2 * ω - 2 + 1 : ℕ) : ℝ) * u = (2 * (ω : ℝ) - 2) * u + u := by
    push_cast; rw [Nat.cast_sub (by omega : 2 ≤ 2 * ω)]; push_cast; ring
  have hb : ((2 * ω - 4 + 1 : ℕ) : ℝ) * u = (2 * (ω : ℝ) - 2) * u - u := by
    push_cast; rw [Nat.cast_sub (by omega : 4 ≤ 2 * ω)]; push_cast; ring
  have hmul := congr_arg ((-1 : ℝ) ^ (ω - 1) * ·) hre
  rw [ha, hb, Real.cosh_add, Real.cosh_sub] at hmul
  linear_combination hmul +
    (2 * (ω : ℝ) - 3) / 2 * (cosh ((2 * (ω : ℝ) - 2) * u) * cosh u +
      sinh ((2 * (ω : ℝ) - 2) * u) * sinh u) * hsign +
    (2 * (ω : ℝ) - 1) / 2 * (cosh ((2 * (ω : ℝ) - 2) * u) * cosh u -
      sinh ((2 * (ω : ℝ) - 2) * u) * sinh u) * hsign2

theorem p1QPoly_eval_neg_sinh_sq {ω : ℕ} (hω : 2 ≤ ω) (u : ℝ) :
    sinh u ^ 3 * (p1QPoly ω).eval (-(sinh u ^ 2)) =
      (-1 : ℝ) ^ ω * ((2 * (ω : ℝ) - 2) * cosh ((2 * (ω : ℝ) - 2) * u) * sinh u -
        sinh ((2 * (ω : ℝ) - 2) * u) * cosh u) := by
  have hcomp : X ^ 3 * (p1QPoly ω).comp (X ^ 2) = p1RPoly ω := by
    apply p1_poly_eq_of_eq_on_Ioo (by norm_num : (0 : ℝ) < 1)
    intro c _
    rw [eval_mul, eval_pow, eval_X, eval_comp, eval_pow, eval_X, p1QPoly_eval_sq hω c]
  set z : ℂ := (sinh u : ℂ) * Complex.I
  have hz2 : z ^ 2 = (algebraMap ℝ ℂ) (-(sinh u ^ 2)) := by
    dsimp only [z]
    simp only [Complex.coe_algebraMap, Complex.ofReal_neg, Complex.ofReal_pow]
    linear_combination (sinh u : ℂ) ^ 2 * Complex.I_sq
  have hz3 : z ^ 3 = (-(sinh u ^ 3) : ℂ) * Complex.I := by
    dsimp only [z]
    linear_combination (sinh u : ℂ) ^ 3 * Complex.I * Complex.I_sq
  have h1 := congr_arg (Polynomial.aeval z) hcomp
  rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_comp, map_pow, Polynomial.aeval_X,
    hz2, hz3, Polynomial.aeval_algebraMap_apply] at h1
  unfold p1RPoly at h1
  simp only [map_add, map_mul, Polynomial.aeval_C] at h1
  have hT1 := (T_aeval_I_sinh u (ω - 1)).2
  have hT2 := (T_aeval_I_sinh u (ω - 2)).2
  have he1 : 2 * (ω - 1) + 1 = 2 * ω - 1 := by omega
  have he2 : 2 * (ω - 2) + 1 = 2 * ω - 3 := by omega
  rw [he1] at hT1
  rw [he2] at hT2
  rw [hT1, hT2] at h1
  have hpowC : ∀ n : ℕ, ((-1 : ℂ) ^ n) = (((-1 : ℝ) ^ n : ℝ) : ℂ) := fun n => by simp
  have haev_real : Polynomial.aeval (-(sinh u ^ 2)) (p1QPoly ω) = (p1QPoly ω).eval (-(sinh u ^ 2)) := by
    rw [Polynomial.aeval_def]
    exact Polynomial.eval₂_id
  rw [haev_real, hpowC, hpowC] at h1
  have h1' : (((-(sinh u ^ 3 * (p1QPoly ω).eval (-(sinh u ^ 2))) : ℝ) : ℂ) * Complex.I) =
      (((2 * (ω : ℝ) - 3) / 2 * ((-1 : ℝ) ^ (ω - 1) * sinh ((2 * ω - 1 : ℕ) * u)) +
        (2 * (ω : ℝ) - 1) / 2 * ((-1 : ℝ) ^ (ω - 2) * sinh ((2 * ω - 3 : ℕ) * u)) : ℝ) : ℂ) * Complex.I := by
    calc
      (((-(sinh u ^ 3 * (p1QPoly ω).eval (-(sinh u ^ 2))) : ℝ) : ℂ) * Complex.I)
          = (-(sinh u : ℂ) ^ 3 * Complex.I) * (algebraMap ℝ ℂ ((p1QPoly ω).eval (-(sinh u ^ 2)))) := by
            simp only [Complex.coe_algebraMap, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow]
            ring
      _ = (algebraMap ℝ ℂ ((2 * (ω : ℝ) - 3) / 2)) *
            ((((-1 : ℝ) ^ (ω - 1) : ℝ) : ℂ) * (sinh ((2 * ω - 1 : ℕ) * u) : ℂ) * Complex.I) +
          (algebraMap ℝ ℂ ((2 * (ω : ℝ) - 1) / 2)) *
            ((((-1 : ℝ) ^ (ω - 2) : ℝ) : ℂ) * (sinh ((2 * ω - 3 : ℕ) * u) : ℂ) * Complex.I) := h1
      _ = (((2 * (ω : ℝ) - 3) / 2 * ((-1 : ℝ) ^ (ω - 1) * sinh ((2 * ω - 1 : ℕ) * u)) +
            (2 * (ω : ℝ) - 1) / 2 * ((-1 : ℝ) ^ (ω - 2) * sinh ((2 * ω - 3 : ℕ) * u)) : ℝ) : ℂ) * Complex.I := by
            simp only [Complex.coe_algebraMap, Complex.ofReal_add, Complex.ofReal_mul]
            ring
  have him := congr_arg Complex.im h1'
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero] at him
  have hs1 : (-1 : ℝ) ^ (ω - 1) = -((-1 : ℝ) ^ ω) := by
    have hsucc : ω = (ω - 1) + 1 := by omega
    conv_rhs => rw [hsucc, pow_succ]
    ring
  have hs2 : (-1 : ℝ) ^ (ω - 2) = (-1 : ℝ) ^ ω := by
    have hsucc : ω = (ω - 2) + 2 := by omega
    conv_rhs => rw [hsucc, pow_add]
    ring
  have ha : ((2 * ω - 1 : ℕ) : ℝ) * u = (2 * (ω : ℝ) - 2) * u + u := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * ω)]; push_cast; ring
  have hb : ((2 * ω - 3 : ℕ) : ℝ) * u = (2 * (ω : ℝ) - 2) * u - u := by
    rw [Nat.cast_sub (by omega : 3 ≤ 2 * ω)]; push_cast; ring
  rw [hs1, hs2, ha, hb, Real.sinh_add, Real.sinh_sub] at him
  linarith

private theorem hasDerivAt_poly_comp {p : ℝ[X]} {g : ℝ → ℝ} {g' x : ℝ}
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => p.eval (g t)) ((Polynomial.derivative p).eval (g x) * g') x :=
  ((Polynomial.hasDerivAt p (g x)).comp x hg).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => rfl)

private theorem exists_p1_neg_root {ω : ℕ} (hω : 2 ≤ ω) :
    ∃ r₀ : ℝ, r₀ ∈ Set.Ioo (-1 : ℝ) 0 ∧
      (p1PPoly ω).eval r₀ = 0 ∧
      r₀ ^ 3 * (p1QPoly ω).eval r₀ * (Polynomial.derivative (p1APoly ω)).eval r₀ < 0 := by
  set m : ℝ := 2 * (ω : ℝ) - 2
  have hωR : (2 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω
  have hm_ge2 : 2 ≤ m := by dsimp [m]; linarith
  have hm_pos : 0 < m := by linarith
  set u₁ : ℝ := Real.log (1 + Real.sqrt 2)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1s2_gt1 : 1 < 1 + Real.sqrt 2 := by linarith
  have hu₁_pos : 0 < u₁ := Real.log_pos h1s2_gt1
  have hexp_u1 : Real.exp u₁ = 1 + Real.sqrt 2 := Real.exp_log (by linarith)
  have hexp_neg_u1 : Real.exp (-u₁) = Real.sqrt 2 - 1 := by
    rw [Real.exp_neg, hexp_u1]
    apply inv_eq_of_mul_eq_one_right
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsinh_u1 : sinh u₁ = 1 := by rw [sinh_eq, hexp_u1, hexp_neg_u1]; ring
  have hcosh_u1 : cosh u₁ = Real.sqrt 2 := by rw [cosh_eq, hexp_u1, hexp_neg_u1]; ring
  set h : ℝ → ℝ := fun u => m * sinh (m * u) * sinh u - cosh (m * u) * cosh u
  have hh0 : h 0 = -1 := by dsimp [h]; simp
  have hh1 : 0 < h u₁ := by
    dsimp [h]
    rw [hsinh_u1, hcosh_u1, mul_one]
    have h2le : 2 * u₁ ≤ m * u₁ := by nlinarith
    have htanh_le : tanh (2 * u₁) ≤ tanh (m * u₁) := tanh_strictMono.monotone h2le
    have hsinh2 : sinh (2 * u₁) = 2 * Real.sqrt 2 := by
      rw [sinh_two_mul, hsinh_u1, hcosh_u1]; ring
    have hcosh2 : cosh (2 * u₁) = 3 := by
      rw [cosh_two_mul, hcosh_u1, hsinh_u1, Real.sq_sqrt (by norm_num)]; norm_num
    have htanh2 : tanh (2 * u₁) = 2 * Real.sqrt 2 / 3 := by
      rw [tanh_eq_sinh_div_cosh, hsinh2, hcosh2]
    rw [htanh2, tanh_eq_sinh_div_cosh, le_div_iff₀ (cosh_pos (m * u₁))] at htanh_le
    have hcm_pos : 0 < cosh (m * u₁) := cosh_pos _
    have hsinh_pos_m : 0 < sinh (m * u₁) := by nlinarith
    have hms_ge : 2 * sinh (m * u₁) ≤ m * sinh (m * u₁) := by nlinarith
    nlinarith
  have hcont : ContinuousOn h (Set.Icc 0 u₁) := by
    refine (((continuous_const.mul (continuous_sinh.comp (continuous_const.mul continuous_id))).mul
      continuous_sinh).sub ((continuous_cosh.comp (continuous_const.mul continuous_id)).mul
      continuous_cosh)).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (h 0) (h u₁) := ⟨by linarith, le_of_lt hh1⟩
  obtain ⟨u₀, hu₀_icc, hu₀_eq⟩ := intermediate_value_Icc (le_of_lt hu₁_pos) hcont hmem
  have hu₀_pos : 0 < u₀ := lt_of_le_of_ne hu₀_icc.1 (fun h0 => by rw [← h0, hh0] at hu₀_eq; linarith)
  have hu₀_lt : u₀ < u₁ := lt_of_le_of_ne hu₀_icc.2 (fun h1 => by rw [h1] at hu₀_eq; linarith)
  have hsinh_pos : 0 < sinh u₀ := by
    have := sinh_strictMono hu₀_pos; simpa using this
  have hsinh_lt1 : sinh u₀ < 1 := by
    rw [← hsinh_u1]; exact sinh_strictMono hu₀_lt
  set r₀ : ℝ := -(sinh u₀ ^ 2)
  have hr₀_mem : r₀ ∈ Set.Ioo (-1 : ℝ) 0 := by
    constructor <;> nlinarith
  have hP0 : (p1PPoly ω).eval r₀ = 0 := by
    have hrel := p1PPoly_eval_neg_sinh_sq hω u₀
    have h0' : (-1 : ℝ) ^ (ω - 1) * cosh u₀ * (p1PPoly ω).eval r₀ = 0 := by
      rw [hrel]; exact hu₀_eq
    have hc_ne : (-1 : ℝ) ^ (ω - 1) * cosh u₀ ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_gt (cosh_pos u₀))
    exact (mul_eq_zero.mp h0').resolve_left hc_ne
  have hd_lhs : HasDerivAt (fun u => (-1 : ℝ) ^ (ω - 1) * cosh u * (p1PPoly ω).eval (-(sinh u ^ 2)))
      ((-1 : ℝ) ^ (ω - 1) * cosh u₀ *
        ((Polynomial.derivative (p1PPoly ω)).eval r₀ * (-(2 * sinh u₀ * cosh u₀)))) u₀ := by
    have hsq : HasDerivAt (fun u => -(sinh u ^ 2)) (-(2 * sinh u₀ * cosh u₀)) u₀ := by
      have hp : HasDerivAt (fun u => sinh u ^ 2) (2 * sinh u₀ ^ (2 - 1) * cosh u₀) u₀ :=
        (hasDerivAt_sinh u₀).pow 2
      have hneg := hp.neg
      have hval : -(2 * sinh u₀ ^ (2 - 1) * cosh u₀) = -(2 * sinh u₀ * cosh u₀) := by ring
      rwa [hval] at hneg
    have hcomp : HasDerivAt (fun u => (p1PPoly ω).eval (-(sinh u ^ 2)))
        ((Polynomial.derivative (p1PPoly ω)).eval r₀ * (-(2 * sinh u₀ * cosh u₀))) u₀ :=
      hasDerivAt_poly_comp hsq
    have hmul := ((hasDerivAt_cosh u₀).const_mul ((-1 : ℝ) ^ (ω - 1))).mul hcomp
    have hval : (-1 : ℝ) ^ (ω - 1) * sinh u₀ * (p1PPoly ω).eval r₀ +
        (-1 : ℝ) ^ (ω - 1) * cosh u₀ *
          ((Polynomial.derivative (p1PPoly ω)).eval r₀ * (-(2 * sinh u₀ * cosh u₀))) =
        (-1 : ℝ) ^ (ω - 1) * cosh u₀ *
          ((Polynomial.derivative (p1PPoly ω)).eval r₀ * (-(2 * sinh u₀ * cosh u₀))) := by
      rw [hP0]; ring
    exact hmul.congr_deriv hval
  have hd_rhs : HasDerivAt h ((m ^ 2 - 1) * cosh (m * u₀) * sinh u₀) u₀ := by
    have hlin : HasDerivAt (fun u => m * u) m u₀ := by
      simpa using (hasDerivAt_id' u₀).const_mul m
    have hs : HasDerivAt (fun u => sinh (m * u)) (cosh (m * u₀) * m) u₀ :=
      (hasDerivAt_sinh (m * u₀)).comp u₀ hlin
    have hc : HasDerivAt (fun u => cosh (m * u)) (sinh (m * u₀) * m) u₀ :=
      (hasDerivAt_cosh (m * u₀)).comp u₀ hlin
    have ha := (hs.const_mul m).mul (hasDerivAt_sinh u₀)
    have hb := hc.mul (hasDerivAt_cosh u₀)
    have hsub := ha.sub hb
    have hval : m * (cosh (m * u₀) * m) * sinh u₀ + m * sinh (m * u₀) * cosh u₀ -
        (sinh (m * u₀) * m * cosh u₀ + cosh (m * u₀) * sinh u₀) =
        (m ^ 2 - 1) * cosh (m * u₀) * sinh u₀ := by ring
    exact hsub.congr_deriv hval
  have hfun_eq : (fun u => (-1 : ℝ) ^ (ω - 1) * cosh u * (p1PPoly ω).eval (-(sinh u ^ 2))) = h := by
    ext u; exact p1PPoly_eval_neg_sinh_sq hω u
  rw [hfun_eq] at hd_lhs
  have hder_eq := hd_lhs.unique hd_rhs
  have hAder : (Polynomial.derivative (p1APoly ω)).eval r₀ =
      (1 - r₀) * (Polynomial.derivative (p1PPoly ω)).eval r₀ := by
    unfold p1APoly
    rw [Polynomial.derivative_mul, eval_add, eval_mul, eval_mul, hP0, mul_zero, zero_add]
    simp
  have h1mr : 1 - r₀ = cosh u₀ ^ 2 := by
    dsimp only [r₀]
    linarith [cosh_sq_sub_sinh_sq u₀]
  have hAder_val : (Polynomial.derivative (p1APoly ω)).eval r₀ =
      (-1 : ℝ) ^ ω * ((m ^ 2 - 1) / 2 * cosh (m * u₀)) := by
    have hsign_w : (-1 : ℝ) ^ (ω - 1) = -((-1 : ℝ) ^ ω) := by
      have hsucc : ω = (ω - 1) + 1 := by omega
      conv_rhs => rw [hsucc, pow_succ]
      ring
    have hsign_sq : (-1 : ℝ) ^ ω * (-1 : ℝ) ^ ω = 1 := by rw [← mul_pow]; norm_num
    rw [hAder, h1mr]
    have h2s : 2 * sinh u₀ ≠ 0 := by positivity
    apply mul_left_cancel₀ h2s
    have hmul : 2 * sinh u₀ * (cosh u₀ ^ 2 * (Polynomial.derivative (p1PPoly ω)).eval r₀) =
        (-1 : ℝ) ^ ω * ((m ^ 2 - 1) * cosh (m * u₀) * sinh u₀) := by
      rw [hsign_w] at hder_eq
      have hstep := congr_arg ((-1 : ℝ) ^ ω * ·) hder_eq
      linear_combination hstep -
        2 * sinh u₀ * cosh u₀ ^ 2 * (Polynomial.derivative (p1PPoly ω)).eval r₀ * hsign_sq
    linarith
  have hQ_eq := p1QPoly_eval_neg_sinh_sq hω u₀
  have hsinh_lt_cosh : sinh (m * u₀) < cosh (m * u₀) := by
    rw [sinh_eq, cosh_eq]; linarith [Real.exp_pos (-(m * u₀))]
  have hmsinh_gt : cosh u₀ < m * sinh u₀ := by
    have hcm_pos : 0 < cosh (m * u₀) := cosh_pos _
    have h1 : cosh (m * u₀) * cosh u₀ = m * sinh (m * u₀) * sinh u₀ := by linarith [hu₀_eq]
    have h2 : m * sinh (m * u₀) * sinh u₀ < m * cosh (m * u₀) * sinh u₀ :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsinh_lt_cosh hm_pos) hsinh_pos
    have h3 : cosh (m * u₀) * cosh u₀ < cosh (m * u₀) * (m * sinh u₀) := by linarith
    exact lt_of_mul_lt_mul_left h3 (le_of_lt hcm_pos)
  have hgap_pos : 0 < m ^ 2 * sinh u₀ ^ 2 - cosh u₀ ^ 2 := by
    have hc_pos : 0 < cosh u₀ := cosh_pos u₀
    have hmul_lt : cosh u₀ * cosh u₀ < (m * sinh u₀) * (m * sinh u₀) :=
      mul_lt_mul'' hmsinh_gt hmsinh_gt (le_of_lt hc_pos) (le_of_lt hc_pos)
    linarith [show (m * sinh u₀) * (m * sinh u₀) = m ^ 2 * sinh u₀ ^ 2 by ring,
      show cosh u₀ * cosh u₀ = cosh u₀ ^ 2 by ring]
  have hQ_simp : m * sinh u₀ * (sinh u₀ ^ 3 * (p1QPoly ω).eval r₀) =
      (-1 : ℝ) ^ ω * (cosh (m * u₀) * (m ^ 2 * sinh u₀ ^ 2 - cosh u₀ ^ 2)) := by
    have hrel : m * sinh (m * u₀) * sinh u₀ = cosh (m * u₀) * cosh u₀ := by linarith [hu₀_eq]
    linear_combination m * sinh u₀ * hQ_eq - (-1 : ℝ) ^ ω * cosh u₀ * hrel
  have hr3Q : m * sinh u₀ * (r₀ ^ 3 * (p1QPoly ω).eval r₀) =
      -((-1 : ℝ) ^ ω) * (sinh u₀ ^ 3 * cosh (m * u₀) * (m ^ 2 * sinh u₀ ^ 2 - cosh u₀ ^ 2)) := by
    have hr3 : r₀ ^ 3 = -(sinh u₀ ^ 3) * sinh u₀ ^ 3 := by dsimp only [r₀]; ring
    rw [hr3]
    linear_combination -(sinh u₀ ^ 3) * hQ_simp
  refine ⟨r₀, hr₀_mem, hP0, ?_⟩
  have hms_pos : 0 < m * sinh u₀ := mul_pos hm_pos hsinh_pos
  have hprod_neg : m * sinh u₀ * (r₀ ^ 3 * (p1QPoly ω).eval r₀ *
      (Polynomial.derivative (p1APoly ω)).eval r₀) < 0 := by
    have hsign_sq : (-1 : ℝ) ^ ω * (-1 : ℝ) ^ ω = 1 := by rw [← mul_pow]; norm_num
    have hfac : m * sinh u₀ * (r₀ ^ 3 * (p1QPoly ω).eval r₀ *
        (Polynomial.derivative (p1APoly ω)).eval r₀) =
        -((m ^ 2 - 1) / 2 * sinh u₀ ^ 3 * cosh (m * u₀) ^ 2 *
          (m ^ 2 * sinh u₀ ^ 2 - cosh u₀ ^ 2)) := by
      rw [hAder_val]
      linear_combination (-1 : ℝ) ^ ω * ((m ^ 2 - 1) / 2 * cosh (m * u₀)) * hr3Q -
        ((m ^ 2 - 1) / 2 * sinh u₀ ^ 3 * cosh (m * u₀) ^ 2 *
          (m ^ 2 * sinh u₀ ^ 2 - cosh u₀ ^ 2)) * hsign_sq
    rw [hfac]
    have hcm_pos : 0 < cosh (m * u₀) := cosh_pos _
    have hm2_pos : 0 < (m ^ 2 - 1) / 2 := by nlinarith
    have hpos : 0 < (m ^ 2 - 1) / 2 * sinh u₀ ^ 3 * cosh (m * u₀) ^ 2 *
        (m ^ 2 * sinh u₀ ^ 2 - cosh u₀ ^ 2) := by positivity
    linarith
  have hmul0 : m * sinh u₀ * (r₀ ^ 3 * (p1QPoly ω).eval r₀ *
      (Polynomial.derivative (p1APoly ω)).eval r₀) < m * sinh u₀ * 0 := by
    simpa using hprod_neg
  exact lt_of_mul_lt_mul_left hmul0 (le_of_lt hms_pos)

private theorem p1_pos_root_prod_neg {ω : ℕ} (hω : 2 ≤ ω) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo 0 (π / 2))
    (hg : (2 * (ω : ℝ) - 2) * sin ((2 * (ω : ℝ) - 2) * τ) * cos τ -
      cos ((2 * (ω : ℝ) - 2) * τ) * sin τ = 0) :
    (p1PPoly ω).eval (cos τ ^ 2) = 0 ∧
    (cos τ ^ 2) ^ 3 * (p1QPoly ω).eval (cos τ ^ 2) *
      (Polynomial.derivative (p1APoly ω)).eval (cos τ ^ 2) < 0 := by
  set m : ℝ := 2 * (ω : ℝ) - 2
  have hωR : (2 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω
  have hm_ge2 : 2 ≤ m := by dsimp [m]; linarith
  have hm_pos : 0 < m := by linarith
  have hsin_pos : 0 < sin τ := sin_pos_of_pos_of_lt_pi hτ.1 (by linarith [hτ.2, pi_pos])
  have hcos_pos : 0 < cos τ := cos_pos_of_mem_Ioo ⟨by linarith [hτ.1, pi_pos], hτ.2⟩
  have hP0 : (p1PPoly ω).eval (cos τ ^ 2) = 0 := by
    have h1 := p1IPoly_eval_cos_mul_sin hω τ
    rw [← p1PPoly_eval_sq hω (cos τ)] at h1
    have h0 : (p1PPoly ω).eval (cos τ ^ 2) * sin τ = 0 := by rw [h1]; exact hg
    exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt hsin_pos)
  set g : ℝ → ℝ := fun t => m * sin (m * t) * cos t - cos (m * t) * sin t
  have hfun : (fun t => (p1PPoly ω).eval (cos t ^ 2) * sin t) = g := by
    ext t
    rw [p1PPoly_eval_sq hω (cos t), p1IPoly_eval_cos_mul_sin hω t]
  have hd_lhs : HasDerivAt (fun t => (p1PPoly ω).eval (cos t ^ 2) * sin t)
      ((Polynomial.derivative (p1PPoly ω)).eval (cos τ ^ 2) * (-(2 * cos τ * sin τ)) * sin τ) τ := by
    have hsq : HasDerivAt (fun t => cos t ^ 2) (-(2 * cos τ * sin τ)) τ := by
      have hp := (hasDerivAt_cos τ).pow 2
      have hval : 2 * cos τ ^ (2 - 1) * (-sin τ) = -(2 * cos τ * sin τ) := by ring
      exact hp.congr_deriv hval
    have hcomp : HasDerivAt (fun t => (p1PPoly ω).eval (cos t ^ 2))
        ((Polynomial.derivative (p1PPoly ω)).eval (cos τ ^ 2) * (-(2 * cos τ * sin τ))) τ :=
      hasDerivAt_poly_comp hsq
    have hmul := hcomp.mul (hasDerivAt_sin τ)
    have hval : (Polynomial.derivative (p1PPoly ω)).eval (cos τ ^ 2) * (-(2 * cos τ * sin τ)) * sin τ +
        (p1PPoly ω).eval (cos τ ^ 2) * cos τ =
        (Polynomial.derivative (p1PPoly ω)).eval (cos τ ^ 2) * (-(2 * cos τ * sin τ)) * sin τ := by
      rw [hP0]; ring
    exact hmul.congr_deriv hval
  have hd_rhs : HasDerivAt g ((m ^ 2 - 1) * cos (m * τ) * cos τ) τ := by
    have hlin : HasDerivAt (fun t => m * t) m τ := by
      simpa using (hasDerivAt_id' τ).const_mul m
    have hs : HasDerivAt (fun t => sin (m * t)) (cos (m * τ) * m) τ :=
      (hasDerivAt_sin (m * τ)).comp τ hlin
    have hc : HasDerivAt (fun t => cos (m * t)) (-sin (m * τ) * m) τ :=
      (hasDerivAt_cos (m * τ)).comp τ hlin
    have ha := (hs.const_mul m).mul (hasDerivAt_cos τ)
    have hb := hc.mul (hasDerivAt_sin τ)
    have hsub := ha.sub hb
    have hval : m * (cos (m * τ) * m) * cos τ + m * sin (m * τ) * (-sin τ) -
        (-sin (m * τ) * m * sin τ + cos (m * τ) * cos τ) =
        (m ^ 2 - 1) * cos (m * τ) * cos τ := by ring
    exact hsub.congr_deriv hval
  rw [hfun] at hd_lhs
  have hder_eq := hd_lhs.unique hd_rhs
  have hAder : (Polynomial.derivative (p1APoly ω)).eval (cos τ ^ 2) =
      sin τ ^ 2 * (Polynomial.derivative (p1PPoly ω)).eval (cos τ ^ 2) := by
    unfold p1APoly
    rw [Polynomial.derivative_mul, eval_add, eval_mul, eval_mul, hP0, mul_zero, zero_add]
    have h1mc : 1 - cos τ ^ 2 = sin τ ^ 2 := by linarith [sin_sq_add_cos_sq τ]
    simp [h1mc]
  have hAder_val : (Polynomial.derivative (p1APoly ω)).eval (cos τ ^ 2) =
      -((m ^ 2 - 1) / 2 * cos (m * τ)) := by
    rw [hAder]
    have h2c : 2 * cos τ ≠ 0 := by positivity
    apply mul_left_cancel₀ h2c
    linarith
  have hQ_rel : m * cos τ * ((cos τ ^ 2) ^ 3 * (p1QPoly ω).eval (cos τ ^ 2)) =
      cos (m * τ) * (cos τ ^ 3 * (m ^ 2 * cos τ ^ 2 + sin τ ^ 2)) := by
    have hR := p1RPoly_eval_cos hω τ
    rw [← p1QPoly_eval_sq hω (cos τ)] at hR
    have hmc : m * sin (m * τ) * cos τ = cos (m * τ) * sin τ := by linarith [hg]
    have hstep : m * cos τ * (cos τ ^ 3 * (p1QPoly ω).eval (cos τ ^ 2)) =
        cos (m * τ) * (m ^ 2 * cos τ ^ 2 + sin τ ^ 2) := by
      linear_combination m * cos τ * hR + sin τ * hmc
    linear_combination cos τ ^ 3 * hstep
  have hcm_ne : cos (m * τ) ≠ 0 := by
    intro hc0
    rw [hc0, zero_mul, sub_zero] at hg
    have hs0 : sin (m * τ) = 0 := by
      have hne : m * cos τ ≠ 0 := by positivity
      have h0 : m * cos τ * sin (m * τ) = 0 := by linarith
      exact (mul_eq_zero.mp h0).resolve_left hne
    have hpyth := sin_sq_add_cos_sq (m * τ)
    rw [hc0, hs0] at hpyth
    norm_num at hpyth
  refine ⟨hP0, ?_⟩
  have hmc_pos : 0 < m * cos τ := mul_pos hm_pos hcos_pos
  have hprod_neg : m * cos τ * ((cos τ ^ 2) ^ 3 * (p1QPoly ω).eval (cos τ ^ 2) *
      (Polynomial.derivative (p1APoly ω)).eval (cos τ ^ 2)) < 0 := by
    have hfac : m * cos τ * ((cos τ ^ 2) ^ 3 * (p1QPoly ω).eval (cos τ ^ 2) *
        (Polynomial.derivative (p1APoly ω)).eval (cos τ ^ 2)) =
        -((m ^ 2 - 1) / 2 * cos (m * τ) ^ 2 * cos τ ^ 3 *
          (m ^ 2 * cos τ ^ 2 + sin τ ^ 2)) := by
      rw [hAder_val]
      linear_combination -((m ^ 2 - 1) / 2 * cos (m * τ)) * hQ_rel
    rw [hfac]
    have hcm2 : 0 < cos (m * τ) ^ 2 := sq_pos_of_ne_zero hcm_ne
    have hm2_pos : 0 < (m ^ 2 - 1) / 2 := by nlinarith
    have hquad_pos : 0 < m ^ 2 * cos τ ^ 2 + sin τ ^ 2 := by positivity
    have hpos : 0 < (m ^ 2 - 1) / 2 * cos (m * τ) ^ 2 * cos τ ^ 3 *
        (m ^ 2 * cos τ ^ 2 + sin τ ^ 2) := by positivity
    linarith
  nlinarith

/-- Existence of all `ω` distinct nodes `r : Fin ω → ℝ` of `A_ω(x) = (1 - x) P_ω(x)` in `(-1, 1]`,
    with `r 0 ∈ (-1, 0)`, `r j ∈ (0, 1]` for `j ≠ 0`, and `r_j³ Q_ω(r_j) A_ω'(r_j) < 0` for all `j`. -/
theorem exists_p1_nodes {ω : ℕ} (hω : 2 ≤ ω) :
    ∃ r : Fin ω → ℝ,
      Function.Injective r ∧
      (∀ j, r j ∈ Set.Ioc (-1 : ℝ) 1) ∧
      r ⟨0, by omega⟩ < 0 ∧
      (∀ j : Fin ω, j.1 ≠ 0 → 0 < r j) ∧
      (∀ j, (p1APoly ω).eval (r j) = 0) ∧
      (∀ j, r j ^ 3 * (p1QPoly ω).eval (r j) *
        (Polynomial.derivative (p1APoly ω)).eval (r j) < 0) := by
  classical
  set m : ℝ := 2 * (ω : ℝ) - 2
  have hωR : (2 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω
  have hm_pos : 0 < m := by dsimp [m]; linarith
  obtain ⟨r₀, hr₀_mem, hP_r₀, hprod_r₀⟩ := exists_p1_neg_root hω
  set g : ℝ → ℝ := fun t => m * sin (m * t) * cos t - cos (m * t) * sin t
  have hpos_slot : ∀ k : Fin (ω - 2),
      ∃ τ : ℝ,
        τ ∈ Set.Ioo (((2 * (k.1 : ℝ) + 1) * π) / (2 * m))
          (((2 * (k.1 : ℝ) + 3) * π) / (2 * m)) ∧
        g τ = 0 := by
    intro k
    set a : ℝ := ((2 * (k.1 : ℝ) + 1) * π) / (2 * m)
    set b : ℝ := ((2 * (k.1 : ℝ) + 3) * π) / (2 * m)
    have hk_lt : (k.1 : ℝ) + 3 ≤ (ω : ℝ) := by
      have : k.1 + 3 ≤ ω := by omega
      exact_mod_cast this
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hab : a < b := by
      dsimp [a, b]
      rw [div_lt_div_iff_of_pos_right (by positivity)]
      nlinarith [pi_pos]
    have hb_lt : b < π / 2 := by
      dsimp [b, m]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [pi_pos]
    have hma : m * a = (k.1 : ℝ) * π + π / 2 := by
      dsimp [a]; field_simp [ne_of_gt hm_pos]
    have hmb : m * b = ((k.1 + 1 : ℕ) : ℝ) * π + π / 2 := by
      dsimp [b]; push_cast; field_simp [ne_of_gt hm_pos]; ring
    have hcos_a : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], lt_trans hab hb_lt⟩
    have hcos_b : 0 < cos b := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hb_lt⟩
    have hga : (-1 : ℝ) ^ k.1 * g a = m * cos a := by
      dsimp [g]
      rw [hma, sin_add_pi_div_two, cos_add_pi_div_two, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
      have hsq : (-1 : ℝ) ^ k.1 * (-1 : ℝ) ^ k.1 = 1 := by rw [← mul_pow]; norm_num
      linear_combination m * cos a * hsq
    have hgb : (-1 : ℝ) ^ k.1 * g b = -(m * cos b) := by
      dsimp [g]; rw [hmb, sin_add_pi_div_two, cos_add_pi_div_two, Real.cos_nat_mul_pi,
        Real.sin_nat_mul_pi, pow_succ]
      have hsq : (-1 : ℝ) ^ k.1 * (-1 : ℝ) ^ k.1 = 1 := by rw [← mul_pow]; norm_num
      linear_combination -(m * cos b) * hsq
    set f : ℝ → ℝ := fun t => (-1 : ℝ) ^ k.1 * g t
    have hf_cont : ContinuousOn f (Set.Icc a b) :=
      (continuous_const.mul (((continuous_const.mul (continuous_sin.comp (continuous_const.mul continuous_id))).mul
        continuous_cos).sub ((continuous_cos.comp (continuous_const.mul continuous_id)).mul continuous_sin))).continuousOn
    have hfa_pos : 0 < f a := by dsimp [f]; rw [hga]; positivity
    have hfb_neg : f b < 0 := by dsimp [f]; rw [hgb]; nlinarith
    obtain ⟨τ, hτ_icc, hτ_eq⟩ := intermediate_value_Icc' (le_of_lt hab) hf_cont ⟨le_of_lt hfb_neg, le_of_lt hfa_pos⟩
    exact ⟨τ, ⟨lt_of_le_of_ne hτ_icc.1 (fun h => by rw [← h] at hτ_eq; linarith),
      lt_of_le_of_ne hτ_icc.2 (fun h => by rw [h] at hτ_eq; linarith)⟩,
      (mul_eq_zero.mp hτ_eq).resolve_left (pow_ne_zero _ (by norm_num))⟩
  choose τ hτ_mem hτ_g using hpos_slot
  have hτ_ioo : ∀ k : Fin (ω - 2), τ k ∈ Set.Ioo 0 (π / 2) := fun k => by
    have hk_lt : (k.1 : ℝ) + 3 ≤ (ω : ℝ) := by exact_mod_cast (show k.1 + 3 ≤ ω by omega)
    have ha_pos : 0 < ((2 * (k.1 : ℝ) + 1) * π) / (2 * m) := by positivity
    have hb_lt : ((2 * (k.1 : ℝ) + 3) * π) / (2 * m) < π / 2 := by
      dsimp [m]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [pi_pos]
    exact ⟨lt_trans ha_pos (hτ_mem k).1, lt_trans (hτ_mem k).2 hb_lt⟩
  have hcos_τ_pos : ∀ k : Fin (ω - 2), 0 < cos (τ k) := fun k =>
    cos_pos_of_mem_Ioo ⟨by linarith [(hτ_ioo k).1, pi_pos], (hτ_ioo k).2⟩
  have hcos_τ_lt1 : ∀ k : Fin (ω - 2), cos (τ k) < 1 := fun k => by
    have := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, le_of_lt pi_pos⟩)
      (Set.mem_Icc.mpr ⟨le_of_lt (hτ_ioo k).1, by linarith [(hτ_ioo k).2, pi_pos]⟩)
      (hτ_ioo k).1
    simpa using this
  have hwm1 : ω - 1 ≠ 0 := by omega
  let r : Fin ω → ℝ := fun j =>
    if h0 : j.1 = 0 then r₀
    else if hlast : j.1 = ω - 1 then 1
    else cos (τ ⟨j.1 - 1, by omega⟩) ^ 2
  have hr_one_prod : (1 : ℝ) ^ 3 * (p1QPoly ω).eval 1 *
      (Polynomial.derivative (p1APoly ω)).eval 1 < 0 := by
    have h1 : (p1QPoly ω).eval 1 = m := by
      have h := p1QPoly_eval_sq hω 1; have hR1 := p1RPoly_eval_cos hω 0
      simp only [cos_zero, sin_zero, mul_zero, mul_one, add_zero] at hR1
      simp only [one_pow, one_mul] at h; rw [h, hR1]
    have hP1 : (p1PPoly ω).eval 1 = m ^ 2 - 1 := by
      have h := p1PPoly_eval_sq hω 1; simp only [one_pow] at h; rw [h]; unfold p1IPoly
      simp only [eval_add, eval_mul, eval_C, U_eval_one, Int.cast_natCast]
      have hc1 : ((2 * ω - 2 : ℕ) : ℝ) + 1 = m + 1 := by
        rw [Nat.cast_sub (by omega : 2 ≤ 2 * ω)]; push_cast; dsimp [m]
      have hc2 : ((2 * ω - 4 : ℕ) : ℝ) + 1 = m - 1 := by
        rw [Nat.cast_sub (by omega : 4 ≤ 2 * ω)]; push_cast; dsimp [m]; ring
      rw [hc1, hc2]; dsimp [m]; ring
    have hA1 : (Polynomial.derivative (p1APoly ω)).eval 1 = -(m ^ 2 - 1) := by
      unfold p1APoly; rw [Polynomial.derivative_mul]; simp [hP1]
    rw [h1, hA1]
    have hm2 : 1 < m ^ 2 := by nlinarith
    nlinarith
  have hr_pos_aux : ∀ j : Fin ω, j.1 ≠ 0 → 0 < r j := fun j hj0 => by
    dsimp [r]; split_ifs with h0 hlast
    · exact absurd h0 hj0
    · norm_num
    · exact sq_pos_of_pos (hcos_τ_pos ⟨j.1 - 1, by omega⟩)
  have hr_lt1_aux : ∀ j : Fin ω, j.1 ≠ 0 → j.1 ≠ ω - 1 → r j < 1 := fun j hj0 hjl => by
    dsimp [r]; simp only [hj0, hjl, ↓reduceDIte]
    have h1 := hcos_τ_lt1 ⟨j.1 - 1, by omega⟩
    have h2 := hcos_τ_pos ⟨j.1 - 1, by omega⟩
    nlinarith
  refine ⟨r, ?_, ?_, by simp [r, hr₀_mem.2], hr_pos_aux, ?_, ?_⟩
  · intro i j hij
    by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · exact Fin.ext (by omega)
    · exfalso; have h1 : r i = r₀ := by simp [r, hi0]
      linarith [hr₀_mem.2, hr_pos_aux j hj0]
    · exfalso; have h1 : r j = r₀ := by simp [r, hj0]
      linarith [hr₀_mem.2, hr_pos_aux i hi0]
    · by_cases hil : i.1 = ω - 1 <;> by_cases hjl : j.1 = ω - 1
      · exact Fin.ext (by omega)
      · exfalso; have h1 : r i = 1 := by simp [r, hil, hwm1]
        linarith [hr_lt1_aux j hj0 hjl]
      · exfalso; have h1 : r j = 1 := by simp [r, hjl, hwm1]
        linarith [hr_lt1_aux i hi0 hil]
      · simp only [r, hi0, hj0, hil, hjl, ↓reduceDIte] at hij
        set ki : Fin (ω - 2) := ⟨i.1 - 1, by omega⟩
        set kj : Fin (ω - 2) := ⟨j.1 - 1, by omega⟩
        have hceq : cos (τ ki) = cos (τ kj) := by nlinarith [hcos_τ_pos ki, hcos_τ_pos kj]
        have hlt_cos : ∀ a b : Fin (ω - 2), a.1 < b.1 → cos (τ b) < cos (τ a) := fun a b hab => by
          have hle : ((2 * (a.1 : ℝ) + 3) * π) / (2 * m) ≤ ((2 * (b.1 : ℝ) + 1) * π) / (2 * m) := by
            rw [div_le_div_iff_of_pos_right (by positivity)]
            have hk : (a.1 : ℝ) + 1 ≤ (b.1 : ℝ) := by exact_mod_cast hab
            nlinarith [pi_pos]
          have hτlt : τ a < τ b := lt_of_lt_of_le (hτ_mem a).2 (le_trans hle (le_of_lt (hτ_mem b).1))
          exact Real.strictAntiOn_cos
            (Set.mem_Icc.mpr ⟨le_of_lt (hτ_ioo a).1, by linarith [(hτ_ioo a).2, pi_pos]⟩)
            (Set.mem_Icc.mpr ⟨le_of_lt (hτ_ioo b).1, by linarith [(hτ_ioo b).2, pi_pos]⟩) hτlt
        have hkeq : ki.1 = kj.1 := by
          rcases lt_trichotomy ki.1 kj.1 with hlt | heq | hgt
          · exfalso; linarith [hlt_cos ki kj hlt]
          · exact heq
          · exfalso; linarith [hlt_cos kj ki hgt]
        exact Fin.ext (by dsimp [ki, kj] at hkeq; omega)
  · intro j
    dsimp [r]; split_ifs with h0 hlast
    · exact ⟨hr₀_mem.1, by linarith [hr₀_mem.2]⟩
    · exact ⟨by norm_num, le_rfl⟩
    · have hc0 := hcos_τ_pos ⟨j.1 - 1, by omega⟩
      have hc1 : cos (τ ⟨j.1 - 1, by omega⟩) ≤ 1 := cos_le_one _
      exact ⟨by nlinarith, by nlinarith⟩
  · intro j
    dsimp [r]
    split_ifs with h0 hlast
    · unfold p1APoly; simp [hP_r₀]
    · unfold p1APoly; simp
    · unfold p1APoly
      have hP := (p1_pos_root_prod_neg hω (hτ_ioo ⟨j.1 - 1, by omega⟩) (hτ_g _)).1
      simp [hP]
  · intro j
    dsimp [r]
    split_ifs with h0 hlast
    · exact hprod_r₀
    · exact hr_one_prod
    · exact (p1_pos_root_prod_neg hω (hτ_ioo ⟨j.1 - 1, by omega⟩) (hτ_g _)).2

end RootIsolation

/-! ### Section 3: Lagrange Orthogonality, Positive Dual Measure & Main Theorem 1 -/

section DualMeasureAndMain1

private theorem p1APoly_natDegree {ω : ℕ} (hω : 2 ≤ ω) :
    (p1APoly ω).natDegree = ω := by
  have hcomp : (p1PPoly ω).comp (X ^ 2) = p1IPoly ω := by
    apply p1_poly_eq_of_eq_on_Ioo (by norm_num : (0 : ℝ) < 1)
    intro c _
    rw [eval_comp, eval_pow, eval_X, p1PPoly_eval_sq hω c]
  have hIdeg := (p1IPoly_natDegree_and_lc hω).1
  have hP_le := p1PPoly_natDegree_le hω
  have hcomp_le : (p1IPoly ω).natDegree ≤ (p1PPoly ω).natDegree * 2 := by
    rw [← hcomp]
    refine le_trans natDegree_comp_le ?_
    simp
  have hP_deg : (p1PPoly ω).natDegree = ω - 1 := by omega
  have hP_ne : p1PPoly ω ≠ 0 := by
    intro h0
    have hIlc := (p1IPoly_natDegree_and_lc hω).2
    rw [h0, zero_comp] at hcomp
    rw [← hcomp, leadingCoeff_zero] at hIlc
    have hωR : (2 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω
    have h1 : (0 : ℝ) < 2 * (ω : ℝ) - 3 := by linarith
    have hpos : (0 : ℝ) < (2 * (ω : ℝ) - 3) * 2 ^ (2 * ω - 3) := by positivity
    linarith
  have h1mX_ne : (1 - X : ℝ[X]) ≠ 0 := by
    intro h0; have := congr_arg (Polynomial.eval 0) h0; norm_num at this
  have h1mX_deg : (1 - X : ℝ[X]).natDegree = 1 := by
    rw [show (1 - X : ℝ[X]) = -X + 1 by ring, natDegree_add_eq_left_of_natDegree_lt] <;> simp
  unfold p1APoly
  rw [natDegree_mul h1mX_ne hP_ne, h1mX_deg, hP_deg]
  omega

private theorem prod_X_sub_C_dvd_of_roots {ω : ℕ} {r : Fin ω → ℝ} (hr : Function.Injective r) :
    ∀ (S : Finset (Fin ω)) (p : ℝ[X]),
      (∀ j ∈ S, p.eval (r j) = 0) → (∏ j ∈ S, (X - Polynomial.C (r j))) ∣ p := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => intro p _; simp
  | insert a s ha ih =>
    intro p hp
    obtain ⟨q, hq⟩ := ih p fun j hj => hp j (Finset.mem_insert_of_mem hj)
    have hpa := hp a (Finset.mem_insert_self a s)
    rw [hq, eval_mul, eval_prod] at hpa
    have hprod_ne : (∏ j ∈ s, (X - Polynomial.C (r j)).eval (r a)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      simp only [eval_sub, eval_X, eval_C]
      exact sub_ne_zero.mpr fun heq => ha (hr heq ▸ hj)
    have hqa : q.eval (r a) = 0 := (mul_eq_zero.mp hpa).resolve_left hprod_ne
    obtain ⟨u, hu⟩ := Polynomial.dvd_iff_isRoot.mpr hqa
    refine ⟨u, ?_⟩
    rw [Finset.prod_insert ha, hq, hu]
    ring

private theorem lagrange_orthogonality {ω : ℕ} (hω : 2 ≤ ω) {A : ℝ[X]} (hA_deg : A.natDegree = ω)
    {r : Fin ω → ℝ} (hr : Function.Injective r) (hA_roots : ∀ j, A.eval (r j) = 0)
    {p : ℝ[X]} (hp_deg : p.natDegree ≤ ω - 2) :
    ∑ j : Fin ω, p.eval (r j) / (Polynomial.derivative A).eval (r j) = 0 := by
  classical
  set N : ℝ[X] := ∏ j : Fin ω, (X - Polynomial.C (r j))
  have hN_monic : N.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (r j)
  have hN_deg : N.natDegree = ω := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (r j)]
    simp
  have hA_ne : A ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hA_deg; omega
  obtain ⟨q, hAq⟩ := prod_X_sub_C_dvd_of_roots hr Finset.univ A (fun j _ => hA_roots j)
  have hq_ne : q ≠ 0 := fun h0 => hA_ne (by rw [hAq, h0, mul_zero])
  have hq_deg : q.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hN_monic.ne_zero hq_ne
    rw [← hAq, hA_deg, hN_deg] at hmul
    omega
  set c : ℝ := q.coeff 0
  have hq_C : q = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
  have hc_ne : c ≠ 0 := fun h0 => hq_ne (by rw [hq_C, h0, map_zero])
  have hA_fac : A = Polynomial.C c * N := by rw [hAq, hq_C, mul_comm]
  let L : Fin ω → ℝ[X] := fun j => ∏ k ∈ Finset.univ.erase j, (X - Polynomial.C (r k))
  have hL_monic : ∀ j, (L j).Monic := fun j =>
    Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C (r k)
  have hL_deg : ∀ j, (L j).natDegree = ω - 1 := fun j => by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C (r k)]
    simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  have hL_self_ne : ∀ j, (L j).eval (r j) ≠ 0 := fun j => by
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro k hk
    simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr fun heq => (Finset.ne_of_mem_erase hk) (hr heq).symm
  have hL_other : ∀ j k, k ≠ j → (L j).eval (r k) = 0 := fun j k hkj => by
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩) (by simp)
  have hAder : ∀ j, (Polynomial.derivative A).eval (r j) = c * (L j).eval (r j) := fun j => by
    have hNj : N = (X - Polynomial.C (r j)) * L j :=
      (Finset.mul_prod_erase Finset.univ (fun k => X - Polynomial.C (r k)) (Finset.mem_univ j)).symm
    have hAj : A = Polynomial.C c * ((X - Polynomial.C (r j)) * L j) := by rw [hA_fac, hNj]
    rw [hAj, Polynomial.derivative_C_mul, Polynomial.derivative_mul]
    simp
  set D : ℝ[X] := p - ∑ j : Fin ω,
    Polynomial.C (p.eval (r j) / (Polynomial.derivative A).eval (r j)) * (Polynomial.C c * L j)
  have heval_sum : ∀ (S : Finset (Fin ω)) (f : Fin ω → ℝ[X]) (x : ℝ),
      (∑ j ∈ S, f j).eval x = ∑ j ∈ S, (f j).eval x :=
    fun S f x => map_sum (Polynomial.evalRingHom x) f S
  have hcoeff_sum : ∀ (S : Finset (Fin ω)) (f : Fin ω → ℝ[X]) (n : ℕ),
      (∑ j ∈ S, f j).coeff n = ∑ j ∈ S, (f j).coeff n :=
    fun S f n => map_sum (Polynomial.lcoeff ℝ n) f S
  have hD_roots : ∀ k : Fin ω, D.eval (r k) = 0 := by
    intro k; dsimp only [D]; rw [eval_sub, heval_sum]
    have hsum : (∑ j : Fin ω, (Polynomial.C (p.eval (r j) / (Polynomial.derivative A).eval (r j)) *
        (Polynomial.C c * L j)).eval (r k)) = p.eval (r k) := by
      rw [Finset.sum_eq_single k]
      · simp only [eval_mul, eval_C, hAder k]
        have hne : c * (L k).eval (r k) ≠ 0 := mul_ne_zero hc_ne (hL_self_ne k)
        exact div_mul_cancel₀ _ hne
      · intro j _ hjk; simp only [eval_mul, eval_C, hL_other j k hjk.symm, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hsum, sub_self]
  have hD_deg : D.natDegree ≤ ω - 1 := by
    refine le_trans (natDegree_sub_le _ _) (max_le (by omega) ?_)
    refine le_trans (natDegree_sum_le _ _) (Finset.sup_le fun j _ => ?_)
    dsimp only [Function.comp_def]
    exact le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_C_mul_le _ _) (le_of_eq (hL_deg j)))
  have hD_zero : D = 0 := by
    by_contra hD_ne
    obtain ⟨u, hu⟩ := prod_X_sub_C_dvd_of_roots hr Finset.univ D (fun j _ => hD_roots j)
    have hu_ne : u ≠ 0 := fun h0 => hD_ne (by rw [hu, h0, mul_zero])
    have hmul := Polynomial.natDegree_mul hN_monic.ne_zero hu_ne
    rw [← hu, hN_deg] at hmul; omega
  have hcoeff := congr_arg (fun f : ℝ[X] => f.coeff (ω - 1)) hD_zero
  dsimp only [D] at hcoeff
  rw [coeff_sub, coeff_zero, hcoeff_sum] at hcoeff
  have hp_c : p.coeff (ω - 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hterm_c : ∀ j : Fin ω,
      (Polynomial.C (p.eval (r j) / (Polynomial.derivative A).eval (r j)) *
        (Polynomial.C c * L j)).coeff (ω - 1) =
      c * (p.eval (r j) / (Polynomial.derivative A).eval (r j)) := fun j => by
    rw [coeff_C_mul, coeff_C_mul, ← hL_deg j, ← Polynomial.leadingCoeff, (hL_monic j).leadingCoeff]
    ring
  simp only [hp_c, hterm_c, zero_sub, neg_eq_zero, ← Finset.mul_sum] at hcoeff
  exact (mul_eq_zero.mp hcoeff).resolve_left hc_ne

/-- Exact positive Lagrange dual moment functional for both `(P1)` and `(P2)` (`∀ ω ≥ 2`). -/
theorem p1_p2_dual_functional {ω : ℕ} (hω : 2 ≤ ω) :
    ∃ L : Poly2 →ₗ[ℝ] ℝ,
      DualCone (2 * ω) gP1 L ∧ DualCone (2 * ω) gP2 L ∧ L 1 = 1 ∧ L fP1 = p1ExactVal ω := by
  obtain ⟨r, hr_inj, hr_ioc, hr0_neg, hr_pos, hA_roots, hprod_neg⟩ := exists_p1_nodes hω
  let j₀ : Fin ω := ⟨0, by omega⟩
  let wt : Fin ω → ℝ := fun j =>
    (-(r j ^ 3 * (p1QPoly ω).eval (r j) * (Polynomial.derivative (p1APoly ω)).eval (r j)))⁻¹
  have hwt_pos : ∀ j, 0 < wt j := fun j => inv_pos.mpr (by linarith [hprod_neg j])
  set W : ℝ := ∑ j : Fin ω, wt j
  have hW_pos : 0 < W := Finset.sum_pos (fun j _ => hwt_pos j) ⟨j₀, Finset.mem_univ j₀⟩
  let w : Fin ω → ℝ := fun j => wt j / W
  have hw_pos : ∀ j, 0 < w j := fun j => div_pos (hwt_pos j) hW_pos
  have hw_sum : ∑ j : Fin ω, w j = 1 := by
    dsimp only [w]; rw [← Finset.sum_div, div_self (ne_of_gt hW_pos)]
  let L : Poly2 →ₗ[ℝ] ℝ :=
    ∑ j : Fin ω, w j • (MvPolynomial.aeval ![r j, 0] : Poly2 →ₐ[ℝ] ℝ).toLinearMap
  have hL_apply : ∀ f : Poly2, L f = ∑ j : Fin ω, w j * eval2 ![r j, 0] f := fun f => by
    simp [L, eval2]
  have hL1 : L 1 = 1 := by rw [hL_apply]; simp [hw_sum]
  have hwt_r3Q : ∀ j, wt j * r j ^ 3 * (p1QPoly ω).eval (r j) =
      -((Polynomial.derivative (p1APoly ω)).eval (r j))⁻¹ := fun j => by
    have hne_all : r j ^ 3 * (p1QPoly ω).eval (r j) * (Polynomial.derivative (p1APoly ω)).eval (r j) ≠ 0 :=
      ne_of_lt (hprod_neg j)
    have hne1 : r j ^ 3 * (p1QPoly ω).eval (r j) ≠ 0 := left_ne_zero_of_mul hne_all
    have hrne : r j ≠ 0 := fun h0 => hne1 (by simp [h0])
    have hqne : (p1QPoly ω).eval (r j) ≠ 0 := right_ne_zero_of_mul hne1
    have hne2 : (Polynomial.derivative (p1APoly ω)).eval (r j) ≠ 0 := right_ne_zero_of_mul hne_all
    dsimp only [wt]; field_simp [hrne, hqne, hne2]
  have hLf : L fP1 = p1ExactVal ω := by
    set K : ℝ := (2 * (ω : ℝ) - 3) * (2 * (ω : ℝ) - 1)
    have hωR : (2 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω
    have hK_ne : K ≠ 0 := by dsimp [K]; nlinarith
    have hsum_zero : ∑ j : Fin ω, wt j * (K * r j + 1) = 0 := by
      have hterm : ∀ j : Fin ω, wt j * (K * r j + 1) =
          -((p1QPoly ω).eval (r j) / (Polynomial.derivative (p1APoly ω)).eval (r j)) := by
        intro j
        have hid := congr_arg (Polynomial.eval (r j)) (p1_primal_1d_identity hω)
        have hAj : (1 - r j) * (p1PPoly ω).eval (r j) = 0 := by
          simpa [p1APoly] using hA_roots j
        simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_C] at hid
        have hKr : K * r j + 1 = r j ^ 3 * (p1QPoly ω).eval (r j) ^ 2 := by
          dsimp [K]
          linear_combination -hid + (p1PPoly ω).eval (r j) * hAj
        rw [hKr, div_eq_mul_inv]
        linear_combination (p1QPoly ω).eval (r j) * hwt_r3Q j
      simp_rw [hterm, Finset.sum_neg_distrib, neg_eq_zero]
      exact lagrange_orthogonality hω (p1APoly_natDegree hω) hr_inj hA_roots (p1QPoly_natDegree_le hω)
    rw [hL_apply]
    simp only [fP1, eval2_X₀, Matrix.cons_val_zero]
    dsimp only [w, p1ExactVal]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    have hlin : K * (∑ j : Fin ω, wt j * r j) + W = 0 := by
      rw [Finset.mul_sum]
      have hsplit : ∑ j : Fin ω, K * (wt j * r j) + ∑ j : Fin ω, wt j =
          ∑ j : Fin ω, wt j * (K * r j + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    change (∑ j : Fin ω, wt j * r j) / W = -1 / K
    have hW_ne : W ≠ 0 := ne_of_gt hW_pos
    rw [div_eq_div_iff hW_ne hK_ne]
    linarith
  have hcusp_nn : ∀ p : Poly2, (p ^ 2 * (X₀ ^ 3 - X₁ ^ 2)).totalDegree ≤ 2 * ω →
      0 ≤ L (p ^ 2 * (X₀ ^ 3 - X₁ ^ 2)) := by
    intro p hp_deg
    by_cases hp0 : p = 0
    · simp [hp0]
    have hcusp_ne : (X₀ ^ 3 - X₁ ^ 2 : Poly2) ≠ 0 := by
      intro h0; have := congr_arg (eval2 ![1, 0]) h0; norm_num at this
    have hcusp_deg : (X₀ ^ 3 - X₁ ^ 2 : Poly2).totalDegree = 3 := by
      apply le_antisymm
      · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
        · exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₀])
        · exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [X₁])
      · have h := restrictY0_natDegree_le (X₀ ^ 3 - X₁ ^ 2)
        simp only [map_sub, map_pow, restrictY0_X₀, restrictY0_X₁, zero_pow two_ne_zero, sub_zero,
          natDegree_X_pow] at h
        exact h
    rw [totalDegree_mul_eq (pow_ne_zero 2 hp0) hcusp_ne, totalDegree_sq, hcusp_deg] at hp_deg
    set q : ℝ[X] := restrictY0 p
    have hq_deg : q.natDegree ≤ ω - 2 := le_trans (restrictY0_natDegree_le p) (by omega)
    have hQr0_ne : (p1QPoly ω).eval (r j₀) ≠ 0 := by
      have hne := ne_of_lt (hprod_neg j₀)
      exact right_ne_zero_of_mul (left_ne_zero_of_mul hne)
    set α : ℝ := q.eval (r j₀) / (p1QPoly ω).eval (r j₀)
    set qt : ℝ[X] := q - Polynomial.C α * p1QPoly ω
    have hqt_deg : qt.natDegree ≤ ω - 2 :=
      le_trans (natDegree_sub_le _ _) (max_le hq_deg
        (le_trans (natDegree_C_mul_le _ _) (p1QPoly_natDegree_le hω)))
    have hqt0 : qt.eval (r j₀) = 0 := by
      dsimp only [qt, α]; simp [div_mul_cancel₀ _ hQr0_ne]
    have horth1 : ∑ j : Fin ω, wt j * r j ^ 3 * qt.eval (r j) * (p1QPoly ω).eval (r j) = 0 := by
      have ht : ∀ j : Fin ω, wt j * r j ^ 3 * qt.eval (r j) * (p1QPoly ω).eval (r j) =
          -(qt.eval (r j) / (Polynomial.derivative (p1APoly ω)).eval (r j)) := fun j => by
        rw [div_eq_mul_inv]; linear_combination qt.eval (r j) * hwt_r3Q j
      simp_rw [ht, Finset.sum_neg_distrib, neg_eq_zero]
      exact lagrange_orthogonality hω (p1APoly_natDegree hω) hr_inj hA_roots hqt_deg
    have horth2 : ∑ j : Fin ω, wt j * r j ^ 3 * (p1QPoly ω).eval (r j) ^ 2 = 0 := by
      have ht : ∀ j : Fin ω, wt j * r j ^ 3 * (p1QPoly ω).eval (r j) ^ 2 =
          -((p1QPoly ω).eval (r j) / (Polynomial.derivative (p1APoly ω)).eval (r j)) := fun j => by
        rw [div_eq_mul_inv]; linear_combination (p1QPoly ω).eval (r j) * hwt_r3Q j
      simp_rw [ht, Finset.sum_neg_distrib, neg_eq_zero]
      exact lagrange_orthogonality hω (p1APoly_natDegree hω) hr_inj hA_roots (p1QPoly_natDegree_le hω)
    have hsum_nn : 0 ≤ ∑ j : Fin ω, wt j * r j ^ 3 * q.eval (r j) ^ 2 := by
      have hdecomp : ∑ j : Fin ω, wt j * r j ^ 3 * q.eval (r j) ^ 2 =
          (∑ j : Fin ω, wt j * r j ^ 3 * qt.eval (r j) ^ 2) +
          2 * α * (∑ j : Fin ω, wt j * r j ^ 3 * qt.eval (r j) * (p1QPoly ω).eval (r j)) +
          α ^ 2 * (∑ j : Fin ω, wt j * r j ^ 3 * (p1QPoly ω).eval (r j) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hqj : q.eval (r j) = qt.eval (r j) + α * (p1QPoly ω).eval (r j) := by
          dsimp only [qt]; simp
        rw [hqj]; ring
      rw [hdecomp, horth1, horth2, mul_zero, mul_zero, add_zero, add_zero]
      refine Finset.sum_nonneg fun j _ => ?_
      by_cases hj : j.1 = 0
      · have hjeq : j = j₀ := Fin.ext hj
        rw [hjeq, hqt0]; simp
      · have hrp : 0 < r j := hr_pos j hj
        have hwp : 0 < wt j := hwt_pos j
        positivity
    rw [hL_apply]
    have hrewrite : (∑ j : Fin ω, w j * eval2 ![r j, 0] (p ^ 2 * (X₀ ^ 3 - X₁ ^ 2))) =
        (∑ j : Fin ω, wt j * r j ^ 3 * q.eval (r j) ^ 2) / W := by
      dsimp only [w]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hev : eval2 ![r j, 0] p = q.eval (r j) := (eval_restrictY0 p (r j)).symm
      simp only [eval2_mul, eval2_pow, eval2_sub, eval2_X₀, eval2_X₁, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, hev]
      ring
    rw [hrewrite]
    exact div_nonneg hsum_nn (le_of_lt hW_pos)
  have hsq_nn : ∀ p : Poly2, 2 * p.totalDegree ≤ 2 * ω → 0 ≤ L (p ^ 2) := fun p _ => by
    rw [hL_apply]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (le_of_lt (hw_pos j)) (by simp [sq_nonneg])
  have hD1 : DualCone (2 * ω) gP1 L := by
    refine dualCone_of_sq_nonneg hsq_nn fun i p hp_deg => ?_
    fin_cases i
    · simpa [gP1] using hcusp_nn p hp_deg
    · rw [hL_apply]
      refine Finset.sum_nonneg fun j _ => mul_nonneg (le_of_lt (hw_pos j)) ?_
      simp only [gP1, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero,
        eval2_mul, eval2_pow, eval2_sub, eval2_one, eval2_X₀, eval2_X₁, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hrj := hr_ioc j
      have h1mr2 : 0 ≤ 1 - r j ^ 2 - 0 ^ 2 := by nlinarith [hrj.1, hrj.2]
      exact mul_nonneg (sq_nonneg _) h1mr2
  have hD2 : DualCone (2 * ω) gP2 L := by
    refine dualCone_of_sq_nonneg hsq_nn fun i p hp_deg => ?_
    fin_cases i
    · simpa [gP2] using hcusp_nn p hp_deg
    · rw [hL_apply]
      refine Finset.sum_nonneg fun j _ => mul_nonneg (le_of_lt (hw_pos j)) ?_
      simp only [gP2, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero,
        eval2_mul, eval2_pow, eval2_sub, eval2_one, eval2_X₀, Matrix.cons_val_zero]
      have h1mr : 0 ≤ 1 - r j := by linarith [(hr_ioc j).2]
      exact mul_nonneg (sq_nonneg _) h1mr
  exact ⟨L, hD1, hD2, hL1, hLf⟩

/-- **Main Theorem 1 (`MainTheorem1Spec`):** Exact closed-form resolution of Problems 1 & 2
    (`arXiv:2612.07255v1`, Eq. (7)) for every integer `ω ≥ 2`. -/
theorem mainTheorem1_proved : MainTheorem1Spec := by
  intro ω hω
  obtain ⟨hp1, hp2⟩ := p1_p2_primal_inTruncQM hω
  obtain ⟨L, hD1, hD2, hL1, hLf⟩ := p1_p2_dual_functional hω
  exact ⟨exactRelaxationValue_of_primal_dual hp1 ⟨L, hD1, hL1, hLf⟩,
    exactRelaxationValue_of_primal_dual hp2 ⟨L, hD2, hL1, hLf⟩⟩

/-- Concrete Table 1 evaluations (`NV2`): `P1` at `ω = 2` (`-1/3`) and `P2` at `ω = 3` (`-1/15`). -/
theorem nv2_p1_p2_proved :
    fSos gP1 fP1 2 = -(1 / 3 : ℝ) ∧ fMom gP1 fP1 2 = -(1 / 3 : ℝ) ∧
    fSos gP2 fP2 3 = -(1 / 15 : ℝ) ∧ fMom gP2 fP2 3 = -(1 / 15 : ℝ) := by
  have h2 := (mainTheorem1_proved 2 (by omega)).1
  have h3 := (mainTheorem1_proved 3 (by omega)).2
  have hv2 : p1ExactVal 2 = -(1 / 3 : ℝ) := by unfold p1ExactVal; norm_num
  have hv3 : p1ExactVal 3 = -(1 / 15 : ℝ) := by unfold p1ExactVal; norm_num
  exact ⟨h2.2.2.2.2.2.2.1.trans hv2, h2.2.2.2.2.2.2.2.trans hv2,
    h3.2.2.2.2.2.2.1.trans hv3, h3.2.2.2.2.2.2.2.trans hv3⟩

end DualMeasureAndMain1

end PutinarDegree

end
