module

public import PutinarDegree.Chebyshev

/-!
# Putinar Degree Bounds — Module 8: Zero-Logarithm SC Bound for Problem 13
(`PutinarDegree/P13.lean`)

Proves **Main Theorem 3B** (`MainTheorem3BSpec`) and the Problem 13 non-vacuity witness
(`NV4`, P13 part) for `arXiv:2612.07255v1` (Baldi–Kočvara):
1. **Section 1 (Zero-Logarithm Upper Bound on All `ε ∈ (0, 1]`):**
   - Exact polynomial decomposition with `a = 16ε`, `m = max 3 ⌈3 / (4 √ε)⌉`,
     `W(u) = U_{m-1}(1 - u/2)⁴ / (a · U_{m-1}(1 + a/2)⁴)`, `S(u) = (1 + u W(u)) / (a + u)`,
     and `H(u) = u² (ε + 4ε u + u²/4 - (4ε + u/2)² W(u)) / (a + u)`.
   - Global nonnegativity `S(u) ≥ 0` on `ℝ` (`⇒ IsSOS1 S`) via `U_strictMonoOn_Ici_one`,
     uniform nonnegativity `H(u) ≥ 0` on `[0, √2]` (`194/2401 < 1`), and odd-degree Lukács
     `lukacs_Icc_zero_sqrt2_inTruncQM_quarterDisk` yield `InTruncQM (4 * m) gP13 (fP13 ε)`.
2. **Section 2 (First-Principles BHC Conditioning, Main Theorem 3B & `NV4` P13):**
   - Computes `zeroSet = {0}`, `polyL1Norm (fP13 ε) = 3 + 2ε`, unique admissible `(J₀, λ₀)`,
     `β_LICQ = 1`, `β_SC = ε / (3 + 2ε)`, `β_SOSC = ⊤`, `β_slack = 1`, giving
     `bhcMargin = ε / (3 + 2ε)`, `bhcCond = (3 + 2ε) / ε`, `mainTheorem3B_proved`, and
     `nv4_p13_proved`.
-/

@[expose] public section

namespace PutinarDegree

open Finset Polynomial Polynomial.Chebyshev Real

/-! ### Section 1: Zero-Logarithm Effective Putinar Upper Bound for Problem 13 -/

section P13UpperBound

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

private theorem p13_U_lower {ε : ℝ} {m : ℕ} (hε0 : 0 < ε) (hm3 : 3 ≤ m)
    (hm2ε : 9 / 16 ≤ (m : ℝ) ^ 2 * ε) :
    (7 / 3 : ℝ) * (m : ℝ) ≤ (U ℝ ((m - 1 : ℕ) : ℤ)).eval (1 + 8 * ε) := by
  have hm1 : 1 ≤ m := by omega
  have hU := U_eval_one_add_ge hm1 (x := 8 * ε) (by positivity)
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm2_sub : (8 / 9 : ℝ) * (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 - 1 := by nlinarith
  have hterm : (4 / 3 : ℝ) * (m : ℝ) ≤ (m : ℝ) * ((m : ℝ) ^ 2 - 1) / 3 * (8 * ε) := by
    have h1 : (m : ℝ) * ((8 / 9 : ℝ) * (m : ℝ) ^ 2) / 3 * (8 * ε) ≤
        (m : ℝ) * ((m : ℝ) ^ 2 - 1) / 3 * (8 * ε) := by
      gcongr
    have h2 : (m : ℝ) * ((8 / 9 : ℝ) * (m : ℝ) ^ 2) / 3 * (8 * ε) =
        (64 / 27 : ℝ) * (m : ℝ) * ((m : ℝ) ^ 2 * ε) := by ring
    nlinarith
  linarith

private theorem p13_S_nonneg {a : ℝ} {m : ℕ} (ha : 0 < a) (hm3 : 3 ≤ m)
    {P W S : ℝ[X]}
    (hP : P = (U ℝ ((m - 1 : ℕ) : ℤ)).comp (Polynomial.C 1 - Polynomial.C (1 / 2) * X))
    (hW : W = Polynomial.C (1 / (a * P.eval (-a) ^ 4)) * P ^ 4)
    (hP_pos : 0 < P.eval (-a))
    (hS : 1 + X * W = (X + Polynomial.C a) * S) :
    ∀ u : ℝ, 0 ≤ S.eval u := by
  have hm_sub : 1 ≤ m - 1 := by omega
  have hP_eval : ∀ u : ℝ, P.eval u = (U ℝ ((m - 1 : ℕ) : ℤ)).eval (1 - u / 2) := fun u => by
    rw [hP, eval_comp]; simp; ring_nf
  have hPa_eq : P.eval (-a) = (U ℝ ((m - 1 : ℕ) : ℤ)).eval (1 + a / 2) := by
    rw [hP_eval]; congr 1; ring
  have hD_pos : 0 < a * P.eval (-a) ^ 4 := by positivity
  have hW_eval : ∀ u : ℝ, W.eval u = P.eval u ^ 4 / (a * P.eval (-a) ^ 4) := fun u => by
    rw [hW]; simp [div_eq_mul_inv]; ring
  have hW_nn : ∀ u : ℝ, 0 ≤ W.eval u := fun u => by rw [hW_eval]; positivity
  have hne : ∀ u : ℝ, u ≠ -a → 0 < S.eval u := by
    intro u hu
    have hSev := congr_arg (Polynomial.eval u) hS
    simp only [eval_add, eval_one, eval_mul, eval_X, eval_C] at hSev
    have hU_pos_at : ∀ z : ℝ, 1 ≤ z → 0 < (U ℝ ((m - 1 : ℕ) : ℤ)).eval z := fun z hz => by
      have h := U_eval_one_add_ge (m := m) (by omega) (x := z - 1) (by linarith)
      have hz' : 1 + (z - 1) = z := by ring
      rw [hz'] at h
      have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      have hnn : 0 ≤ (m : ℝ) * ((m : ℝ) ^ 2 - 1) / 3 * (z - 1) := by
        have : 0 ≤ (m : ℝ) ^ 2 - 1 := by nlinarith
        have : 0 ≤ z - 1 := by linarith
        positivity
      linarith
    rcases le_or_gt 0 u with hu0 | hu0
    · have hnum : 0 < 1 + u * W.eval u := by nlinarith [hW_nn u]
      have hden : 0 < u + a := by linarith
      nlinarith
    · rcases lt_or_gt_of_ne hu with hlt | hgt
      · have hden : u + a < 0 := by linarith
        have hz1 : (1 : ℝ) ≤ 1 + a / 2 := by linarith
        have hz2 : 1 + a / 2 < 1 - u / 2 := by linarith
        have hP_gt : P.eval (-a) < P.eval u := by
          rw [hPa_eq, hP_eval]
          exact U_strictMonoOn_Ici_one hm_sub (Set.mem_Ici.mpr hz1) (Set.mem_Ici.mpr (by linarith)) hz2
        have hP4_gt : P.eval (-a) ^ 4 < P.eval u ^ 4 := by
          gcongr
        have hW_gt : 1 / a < W.eval u := by
          rw [hW_eval, div_lt_div_iff₀ ha hD_pos]
          nlinarith
        have hnum : 1 + u * W.eval u < 0 := by
          have : 1 < (-u) * W.eval u := by
            have h1 : a * (1 / a) = 1 := mul_one_div_cancel (ne_of_gt ha)
            have h2 : a < -u := by linarith
            nlinarith [div_pos one_pos ha]
          linarith
        nlinarith
      · have hden : 0 < u + a := by linarith
        have hz1 : (1 : ℝ) ≤ 1 - u / 2 := by linarith
        have hz2 : 1 - u / 2 < 1 + a / 2 := by linarith
        have hPu_pos : 0 < P.eval u := by rw [hP_eval]; exact hU_pos_at _ hz1
        have hP_lt : P.eval u < P.eval (-a) := by
          rw [hPa_eq, hP_eval]
          exact U_strictMonoOn_Ici_one hm_sub (Set.mem_Ici.mpr hz1) (Set.mem_Ici.mpr (by linarith)) hz2
        have hP4_lt : P.eval u ^ 4 < P.eval (-a) ^ 4 := by
          gcongr
        have hW_lt : W.eval u < 1 / a := by
          rw [hW_eval, div_lt_div_iff₀ hD_pos ha]
          nlinarith
        have hnum : 0 < 1 + u * W.eval u := by
          have : (-u) * W.eval u < 1 := by
            have h1 : a * (1 / a) = 1 := mul_one_div_cancel (ne_of_gt ha)
            have h2 : -u < a := by linarith
            have h3 : 0 < -u := by linarith
            nlinarith [hW_nn u]
          linarith
        nlinarith
  intro u
  by_cases hu : u = -a
  · subst hu
    by_contra hneg
    push Not at hneg
    have hcont : Continuous (fun t : ℝ => S.eval t) := S.continuous
    have hev := hcont.continuousAt.eventually (gt_mem_nhds hneg)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ, hball⟩
    set t := -a + δ / 2
    have hdist : dist t (-a) < δ := by
      rw [Real.dist_eq, show t - (-a) = δ / 2 by ring, abs_of_pos (half_pos hδ)]; linarith
    have ht_neg : S.eval t < 0 := hball hdist
    have ht_pos : 0 < S.eval t := hne t (by dsimp [t]; linarith)
    linarith
  · exact le_of_lt (hne u hu)

private theorem p13_Qbracket_nonneg {ε : ℝ} {m : ℕ} (hε0 : 0 < ε) (hm3 : 3 ≤ m)
    (hm2ε : 9 / 16 ≤ (m : ℝ) ^ 2 * ε)
    {P W : ℝ[X]}
    (hP : P = (U ℝ ((m - 1 : ℕ) : ℤ)).comp (Polynomial.C 1 - Polynomial.C (1 / 2) * X))
    (hW : W = Polynomial.C (1 / (16 * ε * P.eval (-(16 * ε)) ^ 4)) * P ^ 4) :
    ∀ u ∈ Set.Icc (0 : ℝ) (Real.sqrt 2),
      0 ≤ ε + 4 * ε * u + u ^ 2 / 4 - (4 * ε + u / 2) ^ 2 * W.eval u := by
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hPa_ge : (7 / 3 : ℝ) * (m : ℝ) ≤ P.eval (-(16 * ε)) := by
    rw [hP, eval_comp]
    have h1 : (Polynomial.C 1 - Polynomial.C (1 / 2) * X : ℝ[X]).eval (-(16 * ε)) = 1 + 8 * ε := by
      simp; ring
    rw [h1]
    exact p13_U_lower hε0 hm3 hm2ε
  have hPa_pos : 0 < P.eval (-(16 * ε)) := by linarith
  have hPa4_ge : (2401 / 81 : ℝ) * (m : ℝ) ^ 4 ≤ P.eval (-(16 * ε)) ^ 4 := by
    have hpow : ((7 / 3 : ℝ) * (m : ℝ)) ^ 4 ≤ P.eval (-(16 * ε)) ^ 4 := by gcongr
    linarith [show ((7 / 3 : ℝ) * (m : ℝ)) ^ 4 = (2401 / 81 : ℝ) * (m : ℝ) ^ 4 by ring]
  have hden_pos : 0 < 16 * ε * P.eval (-(16 * ε)) ^ 4 := by positivity
  have hW_eval : ∀ u : ℝ, W.eval u = P.eval u ^ 4 / (16 * ε * P.eval (-(16 * ε)) ^ 4) := fun u => by
    rw [hW]; simp [div_eq_mul_inv]; ring
  intro u hu
  have hW_nn : 0 ≤ W.eval u := by rw [hW_eval]; positivity
  have hs2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hxu_mem : 1 - u / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hPu_eq : P.eval u = (U ℝ ((m - 1 : ℕ) : ℤ)).eval (1 - u / 2) := by
    rw [hP, eval_comp]; simp; ring_nf
  -- Bound 1: 16 * ε^2 * W(u) ≤ (81 / 2401) * ε
  have hb1 : 16 * ε ^ 2 * W.eval u ≤ (81 / 2401 : ℝ) * ε := by
    have hUabs : |P.eval u| ≤ (m : ℝ) := by
      rw [hPu_eq]
      have h := abs_U_eval_le (m - 1) hxu_mem
      have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
        exact_mod_cast this
      rwa [hm1] at h
    have hPu4 : P.eval u ^ 4 ≤ (m : ℝ) ^ 4 := by
      have h1 : |P.eval u| ^ 4 ≤ (m : ℝ) ^ 4 := by gcongr
      simpa [show |P.eval u| ^ 4 = P.eval u ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]] using h1
    rw [hW_eval]
    have hsimp : 16 * ε ^ 2 * (P.eval u ^ 4 / (16 * ε * P.eval (-(16 * ε)) ^ 4)) =
        ε * P.eval u ^ 4 / P.eval (-(16 * ε)) ^ 4 := by
      field_simp [ne_of_gt hε0, ne_of_gt hPa_pos]
    rw [hsimp, div_le_iff₀ (pow_pos hPa_pos 4)]
    have h2 : ε * P.eval u ^ 4 ≤ ε * (m : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hPu4 (le_of_lt hε0)
    nlinarith
  -- Bound 2: (u^2 / 4) * W(u) ≤ (16 / 2401) * ε
  have hb2 : u ^ 2 / 4 * W.eval u ≤ (16 / 2401 : ℝ) * ε := by
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · norm_num; positivity
    · have hxu_lt1 : 1 - u / 2 < 1 := by linarith
      have hxu_gt : -1 < 1 - u / 2 := by linarith [hu.2]
      set θ := arccos (1 - u / 2)
      have hcos : cos θ = 1 - u / 2 := cos_arccos hxu_mem.1 hxu_mem.2
      have hsin_pos : 0 < sin θ :=
        sin_pos_of_pos_of_lt_pi (arccos_pos.mpr hxu_lt1) (arccos_lt_pi.mpr hxu_gt)
      have hUtrig : P.eval u * sin θ = sin ((m : ℝ) * θ) := by
        rw [hPu_eq, ← hcos]
        have hU := U_real_cos θ ((m - 1 : ℕ) : ℤ)
        have hcast : ((((m - 1 : ℕ) : ℤ) : ℝ) + 1) * θ = (m : ℝ) * θ := by
          have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
          have h1 : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by exact_mod_cast this
          simp [h1]
        rw [hU]
        congr 1
      have hPsin4 : P.eval u ^ 4 * sin θ ^ 4 ≤ 1 := by
        have h1 : (P.eval u * sin θ) ^ 4 = sin ((m : ℝ) * θ) ^ 4 := congr_arg (· ^ 4) hUtrig
        have h2 : |sin ((m : ℝ) * θ)| ≤ 1 := abs_sin_le_one _
        have h3 : sin ((m : ℝ) * θ) ^ 4 ≤ 1 := by
          have := pow_le_pow_left₀ (abs_nonneg _) h2 4
          simpa [show |sin ((m : ℝ) * θ)| ^ 4 = sin ((m : ℝ) * θ) ^ 4 by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]] using this
        linarith [show (P.eval u * sin θ) ^ 4 = P.eval u ^ 4 * sin θ ^ 4 by ring]
      have hsin2_ge : u / 2 ≤ sin θ ^ 2 := by
        have hpyth : sin θ ^ 2 = 1 - cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
        rw [hpyth, hcos]
        nlinarith [hu.2]
      have hsin4_ge : u ^ 2 / 4 ≤ sin θ ^ 4 := by
        have h := mul_le_mul hsin2_ge hsin2_ge (by positivity) (by positivity)
        linarith [show (u / 2) * (u / 2) = u ^ 2 / 4 by ring,
          show sin θ ^ 2 * sin θ ^ 2 = sin θ ^ 4 by ring]
      have hu2P4 : u ^ 2 / 4 * P.eval u ^ 4 ≤ 1 := by
        have : u ^ 2 / 4 * P.eval u ^ 4 ≤ sin θ ^ 4 * P.eval u ^ 4 :=
          mul_le_mul_of_nonneg_right hsin4_ge (by positivity)
        linarith
      rw [hW_eval]
      have hsimp : u ^ 2 / 4 * (P.eval u ^ 4 / (16 * ε * P.eval (-(16 * ε)) ^ 4)) =
          (u ^ 2 / 4 * P.eval u ^ 4) / (16 * ε * P.eval (-(16 * ε)) ^ 4) := by ring
      rw [hsimp, div_le_iff₀ hden_pos]
      have hm4e2 : (81 / 256 : ℝ) ≤ (m : ℝ) ^ 4 * ε ^ 2 := by
        have := mul_le_mul hm2ε hm2ε (by norm_num) (by positivity)
        linarith [show ((m : ℝ) ^ 2 * ε) * ((m : ℝ) ^ 2 * ε) = (m : ℝ) ^ 4 * ε ^ 2 by ring]
      have hden_lb : 1 ≤ (16 / 2401 : ℝ) * ε * (16 * ε * P.eval (-(16 * ε)) ^ 4) := by
        have h1 : (16 / 2401 : ℝ) * ε * (16 * ε * ((2401 / 81 : ℝ) * (m : ℝ) ^ 4)) ≤
            (16 / 2401 : ℝ) * ε * (16 * ε * P.eval (-(16 * ε)) ^ 4) := by
          gcongr
        have h2 : (16 / 2401 : ℝ) * ε * (16 * ε * ((2401 / 81 : ℝ) * (m : ℝ) ^ 4)) =
            (256 / 81 : ℝ) * ((m : ℝ) ^ 4 * ε ^ 2) := by ring
        nlinarith
      linarith
  have hsq_split : (4 * ε + u / 2) ^ 2 ≤ 2 * (16 * ε ^ 2 + u ^ 2 / 4) := by
    nlinarith [sq_nonneg (4 * ε - u / 2)]
  have hprod_ub : (4 * ε + u / 2) ^ 2 * W.eval u ≤ (194 / 2401 : ℝ) * ε := by
    have h1 := mul_le_mul_of_nonneg_right hsq_split hW_nn
    linarith
  have hu_nn : 0 ≤ u := hu.1
  nlinarith [sq_nonneg u]

/-- Zero-logarithm effective Putinar upper bound for Problem 13 on all `ε ∈ (0, 1]`. -/
theorem p13_upper_bound {ε : ℝ} (hε0 : 0 < ε) :
    let m : ℕ := max 3 (Nat.ceil (3 / (4 * Real.sqrt ε)))
    InTruncQM (4 * m) gP13 (fP13 ε) ∧
    sosdeg gP13 (fP13 ε) ≤ 4 * m ∧
    (4 * m : ℝ) ≤ 3 / Real.sqrt ε + 12 := by
  intro m
  have hm3 : 3 ≤ m := le_max_left 3 _
  have hceil_le : Nat.ceil (3 / (4 * Real.sqrt ε)) ≤ m := le_max_right 3 _
  have hsqε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hm_ge : 3 / (4 * Real.sqrt ε) ≤ (m : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hceil_le)
  have hm2ε : 9 / 16 ≤ (m : ℝ) ^ 2 * ε := by
    have h1 : (3 / (4 * Real.sqrt ε)) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
    rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hε0)] at h1
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  set a : ℝ := 16 * ε with ha_def
  have ha_pos : 0 < a := by positivity
  set P : ℝ[X] := (U ℝ ((m - 1 : ℕ) : ℤ)).comp (Polynomial.C 1 - Polynomial.C (1 / 2) * X) with hP_def
  have hP_deg : P.natDegree ≤ m - 1 := by
    rw [hP_def]
    refine le_trans natDegree_comp_le ?_
    have hlin : (Polynomial.C 1 - Polynomial.C (1 / 2) * X : ℝ[X]).natDegree ≤ 1 := by
      refine le_trans (natDegree_sub_le _ _) (max_le (by simp) ?_)
      exact le_trans (natDegree_C_mul_le _ _) (by simp)
    have hU := natDegree_U_le (m - 1)
    have := Nat.mul_le_mul hU hlin
    simpa using this
  have hPa_ge : (7 / 3 : ℝ) * (m : ℝ) ≤ P.eval (-a) := by
    rw [hP_def, eval_comp]
    have h1 : (Polynomial.C 1 - Polynomial.C (1 / 2) * X : ℝ[X]).eval (-a) = 1 + 8 * ε := by
      simp [ha_def]; ring
    rw [h1]
    exact p13_U_lower hε0 hm3 hm2ε
  have hPa_pos : 0 < P.eval (-a) := by
    have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    linarith
  have hD_pos : 0 < a * P.eval (-a) ^ 4 := by positivity
  set W : ℝ[X] := Polynomial.C (1 / (a * P.eval (-a) ^ 4)) * P ^ 4 with hW_def
  have hW_deg : W.natDegree ≤ 4 * m - 4 := by
    rw [hW_def]
    refine le_trans (natDegree_C_mul_le _ _) (le_trans natDegree_pow_le ?_)
    omega
  have hW_sos : IsSOS1 W := by
    rw [hW_def, show P ^ 4 = (P ^ 2) ^ 2 by ring]
    exact isSOS1_mul (isSOS1_C_nonneg (by positivity)) (isSOS1_sq (P ^ 2))
  have hWa : W.eval (-a) = 1 / a := by
    rw [hW_def]; simp only [eval_mul, eval_C, eval_pow]
    field_simp [ne_of_gt ha_pos, ne_of_gt hPa_pos]
  have h1XW_root : (1 + X * W).IsRoot (-a) := by
    rw [Polynomial.IsRoot.def]; simp only [eval_add, eval_one, eval_mul, eval_X, hWa]
    field_simp [ne_of_gt ha_pos]; ring
  obtain ⟨S, hS_eq⟩ := Polynomial.dvd_iff_isRoot.mpr h1XW_root
  have hXa_eq : X - Polynomial.C (-a) = X + Polynomial.C a := by simp
  rw [hXa_eq] at hS_eq
  have hXa_monic : (X + Polynomial.C a : ℝ[X]).Monic := by
    rw [← hXa_eq]; exact monic_X_sub_C (-a)
  have hXa_deg : (X + Polynomial.C a : ℝ[X]).natDegree = 1 := by
    rw [← hXa_eq]; exact natDegree_X_sub_C (-a)
  have hS_deg : S.natDegree ≤ 4 * m - 4 := by
    by_cases hS0 : S = 0
    · simp [hS0]
    · have h1 : (1 + X * W).natDegree ≤ 4 * m - 3 := by
        refine le_trans (natDegree_add_le _ _) (max_le (by simp) ?_)
        refine le_trans natDegree_mul_le ?_; simp; omega
      have h2 : (1 + X * W).natDegree = 1 + S.natDegree := by
        rw [hS_eq, Polynomial.natDegree_mul hXa_monic.ne_zero hS0, hXa_deg]
      omega
  have hS_sos : IsSOS1 S :=
    nonneg_on_real_isSOS1 (p13_S_nonneg ha_pos hm3 hP_def hW_def hPa_pos hS_eq)
  set Qbr : ℝ[X] := Polynomial.C ε + Polynomial.C (4 * ε) * X + Polynomial.C (1 / 4) * X ^ 2 -
      (Polynomial.C (4 * ε) + Polynomial.C (1 / 2) * X) ^ 2 * W with hQbr_def
  have hQbr_root : Qbr.IsRoot (-a) := by
    rw [Polynomial.IsRoot.def, hQbr_def]
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    rw [hWa, ha_def]
    field_simp [ne_of_gt hε0]; ring
  obtain ⟨H₀, hH₀_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hQbr_root
  rw [hXa_eq] at hH₀_eq
  have hQbr_deg : Qbr.natDegree ≤ 4 * m - 2 := by
    rw [hQbr_def]
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (natDegree_add_le _ _) (max_le (by simp) ?_)
        exact le_trans (natDegree_C_mul_le _ _) (by simp; omega)
      · exact le_trans (natDegree_C_mul_le _ _) (by simp; omega)
    · refine le_trans natDegree_mul_le ?_
      have hlin : (Polynomial.C (4 * ε) + Polynomial.C (1 / 2) * X : ℝ[X]).natDegree ≤ 1 :=
        le_trans (natDegree_add_le _ _) (max_le (by rw [Polynomial.natDegree_C]; omega)
          (le_trans (natDegree_C_mul_le _ _) (by simp)))
      have hsq : ((Polynomial.C (4 * ε) + Polynomial.C (1 / 2) * X : ℝ[X]) ^ 2).natDegree ≤ 2 :=
        le_trans natDegree_pow_le (by omega)
      omega
  have hH₀_deg : H₀.natDegree ≤ 4 * m - 3 := by
    by_cases h0 : H₀ = 0
    · simp [h0]
    · have h2 : Qbr.natDegree = 1 + H₀.natDegree := by
        rw [hH₀_eq, Polynomial.natDegree_mul hXa_monic.ne_zero h0, hXa_deg]
      omega
  set H : ℝ[X] := X ^ 2 * H₀ with hH_def
  have hH_deg : H.natDegree ≤ 2 * (2 * m - 1) + 1 := by
    rw [hH_def]
    have h1 := natDegree_mul_le (p := (X ^ 2 : ℝ[X])) (q := H₀)
    have h2 : (X ^ 2 : ℝ[X]).natDegree = 2 := by simp
    omega
  have hH_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) (Real.sqrt 2), 0 ≤ H.eval u := by
    intro u hu
    have hQnn := p13_Qbracket_nonneg hε0 hm3 hm2ε hP_def hW_def u hu
    have hQev := congr_arg (Polynomial.eval u) hH₀_eq
    simp only [hQbr_def, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hQev
    have hden : 0 < u + a := by linarith [hu.1]
    have hH₀_nn : 0 ≤ H₀.eval u := by nlinarith
    rw [hH_def, eval_mul, eval_pow, eval_X]
    exact mul_nonneg (sq_nonneg u) hH₀_nn
  -- Assemble bivariate decomposition in Poly2
  set u2 : Poly2 := X₀ + X₁ with hu2_def
  have hu2_deg : u2.totalDegree ≤ 1 :=
    le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp [X₀]) (by simp [X₁]))
  have hCau_ne : (MvPolynomial.C a + u2 : Poly2) ≠ 0 := by
    intro h0
    have := congr_arg (eval2 (0 : Fin 2 → ℝ)) h0
    simp [hu2_def] at this; linarith
  have hSe_eq : (MvPolynomial.C a + u2) * embedPoly u2 S = 1 + u2 * embedPoly u2 W := by
    have h := congr_arg (embedPoly u2) hS_eq
    simp only [embedPoly, map_add, map_one, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      MvPolynomial.algebraMap_eq] at h
    rw [embedPoly, embedPoly]
    linear_combination -h
  have hHe_eq : (MvPolynomial.C a + u2) * embedPoly u2 H = u2 ^ 2 * embedPoly u2 Qbr := by
    have h := congr_arg (embedPoly u2) hH₀_eq
    simp only [embedPoly, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      MvPolynomial.algebraMap_eq] at h
    rw [hH_def]
    simp only [embedPoly, map_mul, map_pow, Polynomial.aeval_X]
    linear_combination -u2 ^ 2 * h
  have hQbre_eq : embedPoly u2 Qbr =
      MvPolynomial.C ε + MvPolynomial.C (4 * ε) * u2 + MvPolynomial.C (1 / 4) * u2 ^ 2 -
        (MvPolynomial.C (4 * ε) + MvPolynomial.C (1 / 2) * u2) ^ 2 * embedPoly u2 W := by
    rw [hQbr_def]
    simp [embedPoly, MvPolynomial.algebraMap_eq]
  have hf_decomp : fP13 ε =
      (embedPoly u2 S * (X₁ + MvPolynomial.C (4 * ε)) ^ 2) * X₀ +
      (embedPoly u2 S * (X₀ + MvPolynomial.C (4 * ε)) ^ 2) * X₁ +
      (MvPolynomial.C (1 / 4) * (X₀ - X₁) ^ 2 * (3 + embedPoly u2 W)) * X₀ +
      (MvPolynomial.C (1 / 4) * (X₀ - X₁) ^ 2 * (3 + embedPoly u2 W)) * X₁ +
      embedPoly u2 H := by
    apply mul_left_cancel₀ hCau_ne
    have h1 : (MvPolynomial.C a + u2) *
        ((embedPoly u2 S * (X₁ + MvPolynomial.C (4 * ε)) ^ 2) * X₀ +
         (embedPoly u2 S * (X₀ + MvPolynomial.C (4 * ε)) ^ 2) * X₁ +
         (MvPolynomial.C (1 / 4) * (X₀ - X₁) ^ 2 * (3 + embedPoly u2 W)) * X₀ +
         (MvPolynomial.C (1 / 4) * (X₀ - X₁) ^ 2 * (3 + embedPoly u2 W)) * X₁ +
         embedPoly u2 H) =
        ((MvPolynomial.C a + u2) * embedPoly u2 S) *
          (X₀ * (X₁ + MvPolynomial.C (4 * ε)) ^ 2 + X₁ * (X₀ + MvPolynomial.C (4 * ε)) ^ 2) +
        (MvPolynomial.C a + u2) *
          (MvPolynomial.C (1 / 4) * (X₀ - X₁) ^ 2 * u2 * (3 + embedPoly u2 W)) +
        (MvPolynomial.C a + u2) * embedPoly u2 H := by
      rw [hu2_def]; ring
    rw [h1, hSe_eq, hHe_eq, hQbre_eq, fP13, ha_def, hu2_def]
    apply MvPolynomial.funext; intro z
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, MvPolynomial.eval_C,
      MvPolynomial.eval_X, X₀, X₁]
    ring
  -- Show each of the 5 summands lies in InTruncQM (4 * m) gP13
  have hSe_deg : (embedPoly u2 S).totalDegree ≤ 4 * m - 4 := by
    have := totalDegree_embedPoly_le u2 S
    have := Nat.mul_le_mul hS_deg hu2_deg
    omega
  have hWe_deg : (embedPoly u2 W).totalDegree ≤ 4 * m - 4 := by
    have := totalDegree_embedPoly_le u2 W
    have := Nat.mul_le_mul hW_deg hu2_deg
    omega
  have hlin_y : ((X₁ + MvPolynomial.C (4 * ε)) ^ 2 : Poly2).totalDegree ≤ 2 :=
    le_trans (MvPolynomial.totalDegree_pow _ _) (by
      have h1 : (X₁ + MvPolynomial.C (4 * ε) : Poly2).totalDegree ≤ 1 :=
        le_trans (MvPolynomial.totalDegree_add _ _)
          (max_le (by simp [X₁]) (by rw [MvPolynomial.totalDegree_C]; omega))
      omega)
  have hlin_x : ((X₀ + MvPolynomial.C (4 * ε)) ^ 2 : Poly2).totalDegree ≤ 2 :=
    le_trans (MvPolynomial.totalDegree_pow _ _) (by
      have h1 : (X₀ + MvPolynomial.C (4 * ε) : Poly2).totalDegree ≤ 1 :=
        le_trans (MvPolynomial.totalDegree_add _ _)
          (max_le (by simp [X₀]) (by rw [MvPolynomial.totalDegree_C]; omega))
      omega)
  have hdiff_sq : ((X₀ - X₁) ^ 2 : Poly2).totalDegree ≤ 2 :=
    le_trans (MvPolynomial.totalDegree_pow _ _) (by
      have h1 : (X₀ - X₁ : Poly2).totalDegree ≤ 1 :=
        le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp [X₀]) (by simp [X₁]))
      omega)
  have h3W_sos : IsSOS (3 + embedPoly u2 W) := by
    rw [show (3 : Poly2) = MvPolynomial.C 3 by rw [map_ofNat]]
    exact isSOS_add (isSOS_C_nonneg (by norm_num)) (isSOS_embedPoly u2 hW_sos)
  have h3W_deg : (3 + embedPoly u2 W).totalDegree ≤ 4 * m - 4 :=
    le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (by rw [show (3 : Poly2) = MvPolynomial.C 3 by rw [map_ofNat], MvPolynomial.totalDegree_C]; omega) hWe_deg)
  have hT1 : InTruncQM (4 * m) gP13 ((embedPoly u2 S * (X₁ + MvPolynomial.C (4 * ε)) ^ 2) * X₀) :=
    inTruncQM_gen_mul (gs := gP13) ⟨0, by simp [gP13]⟩
      (isSOS_mul (isSOS_embedPoly u2 hS_sos) (isSOS_sq _)) (by
        simp only [gP13, List.get_eq_getElem, List.getElem_cons_zero]
        have h1 := MvPolynomial.totalDegree_mul (embedPoly u2 S * (X₁ + MvPolynomial.C (4 * ε)) ^ 2) X₀
        have h2 := MvPolynomial.totalDegree_mul (embedPoly u2 S) ((X₁ + MvPolynomial.C (4 * ε)) ^ 2)
        have hX : X₀.totalDegree = 1 := by simp [X₀]
        omega)
  have hT2 : InTruncQM (4 * m) gP13 ((embedPoly u2 S * (X₀ + MvPolynomial.C (4 * ε)) ^ 2) * X₁) :=
    inTruncQM_gen_mul (gs := gP13) ⟨1, by simp [gP13]⟩
      (isSOS_mul (isSOS_embedPoly u2 hS_sos) (isSOS_sq _)) (by
        simp only [gP13, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero]
        have h1 := MvPolynomial.totalDegree_mul (embedPoly u2 S * (X₀ + MvPolynomial.C (4 * ε)) ^ 2) X₁
        have h2 := MvPolynomial.totalDegree_mul (embedPoly u2 S) ((X₀ + MvPolynomial.C (4 * ε)) ^ 2)
        have hX : X₁.totalDegree = 1 := by simp [X₁]
        omega)
  have hmid_sos : IsSOS (MvPolynomial.C (1 / 4) * (X₀ - X₁) ^ 2 * (3 + embedPoly u2 W)) :=
    isSOS_mul (isSOS_smul_nonneg (by norm_num) (isSOS_sq _)) h3W_sos
  have hmid_deg : (MvPolynomial.C (1 / 4) * (X₀ - X₁) ^ 2 * (3 + embedPoly u2 W)).totalDegree ≤ 4 * m - 2 := by
    have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (1 / 4) * (X₀ - X₁) ^ 2) (3 + embedPoly u2 W)
    have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.C (1 / 4 : ℝ)) ((X₀ - X₁) ^ 2)
    have h3 : (MvPolynomial.C (1 / 4 : ℝ) : Poly2).totalDegree = 0 := MvPolynomial.totalDegree_C _
    omega
  have hT3 : InTruncQM (4 * m) gP13 ((MvPolynomial.C (1 / 4) * (X₀ - X₁) ^ 2 * (3 + embedPoly u2 W)) * X₀) :=
    inTruncQM_gen_mul (gs := gP13) ⟨0, by simp [gP13]⟩ hmid_sos (by
      simp only [gP13, List.get_eq_getElem, List.getElem_cons_zero]
      have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (1 / 4) * (X₀ - X₁) ^ 2 * (3 + embedPoly u2 W)) X₀
      have hX : X₀.totalDegree = 1 := by simp [X₀]
      omega)
  have hT4 : InTruncQM (4 * m) gP13 ((MvPolynomial.C (1 / 4) * (X₀ - X₁) ^ 2 * (3 + embedPoly u2 W)) * X₁) :=
    inTruncQM_gen_mul (gs := gP13) ⟨1, by simp [gP13]⟩ hmid_sos (by
      simp only [gP13, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero]
      have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (1 / 4) * (X₀ - X₁) ^ 2 * (3 + embedPoly u2 W)) X₁
      have hX : X₁.totalDegree = 1 := by simp [X₁]
      omega)
  have hT5 : InTruncQM (4 * m) gP13 (embedPoly u2 H) := by
    have h := lukacs_Icc_zero_sqrt2_inTruncQM_quarterDisk (p := H) (N := 2 * m - 1) hH_deg hH_nonneg
    have hdeg_eq : 2 * (2 * m - 1) + 2 = 4 * m := by omega
    rwa [hdeg_eq] at h
  have hmem : InTruncQM (4 * m) gP13 (fP13 ε) := by
    rw [hf_decomp]
    exact inTruncQM_add (inTruncQM_add (inTruncQM_add (inTruncQM_add hT1 hT2) hT3) hT4) hT5
  have h4m_ub : (4 * m : ℝ) ≤ 3 / Real.sqrt ε + 12 := by
    rcases max_cases 3 (Nat.ceil (3 / (4 * Real.sqrt ε))) with ⟨hm_eq, _⟩ | ⟨hm_eq, _⟩
    · have hmR : (m : ℝ) = 3 := by exact_mod_cast hm_eq
      rw [hmR]; have : 0 < 3 / Real.sqrt ε := by positivity
      linarith
    · have hceil_lt : (Nat.ceil (3 / (4 * Real.sqrt ε)) : ℝ) < 3 / (4 * Real.sqrt ε) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hmR : (m : ℝ) = (Nat.ceil (3 / (4 * Real.sqrt ε)) : ℝ) := by exact_mod_cast hm_eq
      have h4eq : 4 * (3 / (4 * Real.sqrt ε)) = 3 / Real.sqrt ε := by
        field_simp [ne_of_gt hsqε_pos]
      rw [hmR]; linarith
  exact ⟨hmem, sosdeg_le_of_inTruncQM hmem, h4m_ub⟩

end P13UpperBound

/-! ### Section 2: First-Principles BHC Conditioning, Main Theorem 3B & `NV4` (P13) -/

section P13BHCAndMain3B

private theorem p13_zeroSet_eq_singleton {ε : ℝ} (hε0 : 0 < ε) :
    zeroSet (fP13 ε) gP13 = {(0 : Fin 2 → ℝ)} := by
  ext z
  simp only [zeroSet, semialgSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hfeas, hf0⟩
    have hg0 : 0 ≤ eval2 z X₀ := hfeas _ (by simp [gP13])
    have hg1 : 0 ≤ eval2 z X₁ := hfeas _ (by simp [gP13])
    simp only [eval2_X₀, eval2_X₁] at hg0 hg1
    simp only [fP13, eval2_add, eval2_mul, eval2_pow, eval2_C, eval2_X₀, eval2_X₁] at hf0
    have hxy : 0 ≤ z 0 * z 1 := mul_nonneg hg0 hg1
    have hx3 : 0 ≤ z 0 ^ 3 := pow_nonneg hg0 3
    have hy3 : 0 ≤ z 1 ^ 3 := pow_nonneg hg1 3
    have hsum : z 0 + z 1 ≤ 0 := by nlinarith
    have hz0 : z 0 = 0 := by linarith
    have hz1 : z 1 = 0 := by linarith
    ext k; fin_cases k <;> simp [hz0, hz1]
  · rintro rfl
    refine ⟨fun g hg => ?_, by simp [fP13]⟩
    simp only [gP13, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> norm_num [eval2, X₀, X₁]

private theorem p13_polyL1Norm {ε : ℝ} (hε0 : 0 < ε) :
    polyL1Norm (fP13 ε) = 3 + 2 * ε := by
  set α11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  set α30 : Fin 2 →₀ ℕ := Finsupp.single 0 3
  set α03 : Fin 2 →₀ ℕ := Finsupp.single 1 3
  set α10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  set α01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hf_eq : fP13 ε =
      MvPolynomial.monomial α11 1 + MvPolynomial.monomial α30 1 +
      MvPolynomial.monomial α03 1 + MvPolynomial.monomial α10 ε +
      MvPolynomial.monomial α01 ε := by
    apply MvPolynomial.funext; intro z
    simp only [fP13, map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      MvPolynomial.eval_monomial, X₀, X₁]
    repeat rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]
    simp only [Fin.prod_univ_two, α11, α30, α03, α10, α01, Finsupp.add_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    ring
  have hne : α11 ≠ α30 ∧ α11 ≠ α03 ∧ α11 ≠ α10 ∧ α11 ≠ α01 ∧
      α30 ≠ α03 ∧ α30 ≠ α10 ∧ α30 ≠ α01 ∧
      α03 ≠ α10 ∧ α03 ≠ α01 ∧ α10 ≠ α01 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · intro h
      have h0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h
      have h1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) h
      simp [α11, α30, α03, α10, α01] at h0 h1
  set S : Finset (Fin 2 →₀ ℕ) := {α11, α30, α03, α10, α01}
  have hcoeff : ∀ m : Fin 2 →₀ ℕ, (fP13 ε).coeff m =
      (if α11 = m then 1 else 0) + (if α30 = m then 1 else 0) +
      (if α03 = m then 1 else 0) + (if α10 = m then ε else 0) +
      (if α01 = m then ε else 0) := fun m => by
    rw [hf_eq]
    simp [MvPolynomial.coeff_monomial]
  have hsub : (fP13 ε).support ⊆ S := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, hcoeff] at hm
    by_contra hnot
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rcases hnot with ⟨h1, h2, h3, h4, h5⟩
    have e1 : α11 ≠ m := Ne.symm h1
    have e2 : α30 ≠ m := Ne.symm h2
    have e3 : α03 ≠ m := Ne.symm h3
    have e4 : α10 ≠ m := Ne.symm h4
    have e5 : α01 ≠ m := Ne.symm h5
    simp [e1, e2, e3, e4, e5] at hm
  unfold polyL1Norm
  rw [Finset.sum_subset hsub (fun m _ hm => by
    rw [MvPolynomial.notMem_support_iff.mp hm, abs_zero])]
  simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
    Finset.sum_singleton, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1,
    hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1,
    hne.2.2.2.2.2.2.2.2.2, not_false_eq_true, and_self]
  rw [hcoeff α11, hcoeff α30, hcoeff α03, hcoeff α10, hcoeff α01]
  simp only [↓reduceIte, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1,
    hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1,
    hne.2.2.2.2.2.2.2.2.2, hne.1.symm, hne.2.1.symm, hne.2.2.1.symm, hne.2.2.2.1.symm,
    hne.2.2.2.2.1.symm, hne.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.1.symm,
    hne.2.2.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.2.symm,
    add_zero, zero_add, abs_one, abs_of_pos hε0]
  ring

private theorem p13_grads (ε : ℝ) :
    grad2 (fP13 ε) 0 = ![ε, ε] ∧
    grad2 (gP13.get ⟨0, by simp [gP13]⟩) 0 = ![1, 0] ∧
    grad2 (gP13.get ⟨1, by simp [gP13]⟩) 0 = ![0, 1] ∧
    eval2 0 (gP13.get ⟨0, by simp [gP13]⟩) = 0 ∧
    eval2 0 (gP13.get ⟨1, by simp [gP13]⟩) = 0 ∧
    eval2 0 (gP13.get ⟨2, by simp [gP13]⟩) = 1 := by
  have hpd_X : ∀ (k j : Fin 2), MvPolynomial.pderiv k (MvPolynomial.X j : Poly2) =
      if j = k then 1 else 0 := fun k j => by
    rw [MvPolynomial.pderiv_X, Pi.single_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext k; fin_cases k <;>
      simp [grad2, fP13, X₀, X₁, hpd_X, eval2]
  · ext k; fin_cases k <;> simp [grad2, gP13, X₀, hpd_X, eval2]
  · ext k; fin_cases k <;> simp [grad2, gP13, X₁, hpd_X, eval2]
  · simp [gP13, X₀, eval2]
  · simp [gP13, X₁, eval2]
  · simp [gP13, X₀, X₁, eval2]

/-- Exact first-principles BHC margin and conditioning for Problem 13 on all `ε > 0`. -/
theorem p13_bhc_exact {ε : ℝ} (hε0 : 0 < ε) :
    bhcMargin (fP13 ε) gP13 = ε / (3 + 2 * ε) ∧
    bhcCond (fP13 ε) gP13 = (3 + 2 * ε) / ε := by
  set i0 : Fin gP13.length := ⟨0, by simp [gP13]⟩
  set i1 : Fin gP13.length := ⟨1, by simp [gP13]⟩
  set i2 : Fin gP13.length := ⟨2, by simp [gP13]⟩
  have hne01 : i0 ≠ i1 := by decide
  have hne02 : i0 ≠ i2 := by decide
  have hne12 : i1 ≠ i2 := by decide
  obtain ⟨hgf, hgg0, hgg1, he0, he1, he2⟩ := p13_grads ε
  change grad2 (gP13.get i0) 0 = ![1, 0] at hgg0
  change grad2 (gP13.get i1) 0 = ![0, 1] at hgg1
  change eval2 0 (gP13.get i0) = 0 at he0
  change eval2 0 (gP13.get i1) = 0 at he1
  change eval2 0 (gP13.get i2) = 1 at he2
  set J₀ : Finset (Fin gP13.length) := {i0, i1}
  let lam₀ : Fin gP13.length → ℝ := fun j => if j = i0 ∨ j = i1 then ε else 0
  have hadm_iff : ∀ J lam, IsAdmissibleWith (fP13 ε) gP13 0 J lam ↔ J = J₀ ∧ lam = lam₀ := by
    intro J lam
    constructor
    · rintro ⟨hact, _, hpos, hout, hgrad⟩
      have hi2_not : i2 ∉ J := fun h => by linarith [hact i2 h]
      have hsub : J ⊆ {i0, i1} := fun j hj => by
        fin_cases j
        · exact Finset.mem_insert_self i0 _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self i1)
        · exact absurd hj hi2_not
      have hsum_all : ∀ k : Fin 2, ∑ j ∈ J, lam j * grad2 (gP13.get j) 0 k =
          lam i0 * grad2 (gP13.get i0) 0 k + lam i1 * grad2 (gP13.get i1) 0 k := fun k => by
        rw [Finset.sum_subset hsub (fun j _ hj => by rw [hout j hj, zero_mul])]
        rw [Finset.sum_pair hne01]
      have h0 := hgrad 0; rw [hsum_all 0, hgf, hgg0, hgg1] at h0
      have h1 := hgrad 1; rw [hsum_all 1, hgf, hgg0, hgg1] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_one, mul_zero, add_zero, zero_add] at h0 h1
      have hi0_mem : i0 ∈ J := by
        by_contra hnot; rw [hout i0 hnot] at h0; linarith
      have hi1_mem : i1 ∈ J := by
        by_contra hnot; rw [hout i1 hnot] at h1; linarith
      have hJeq : J = J₀ := by
        ext j; simp only [J₀, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hj; exact Finset.mem_insert.mp (hsub hj) |>.imp id Finset.mem_singleton.mp
        · rintro (rfl | rfl) <;> assumption
      have hlam_eq : lam = lam₀ := by
        funext j; fin_cases j
        · simp [lam₀, ← h0, i0]
        · simp [lam₀, ← h1, i1]
        · simp [lam₀, hout i2 hi2_not, i2, hne02.symm, hne12.symm]
      exact ⟨hJeq, hlam_eq⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro j hj; simp [J₀] at hj; rcases hj with rfl | rfl <;> assumption
      · intro u hu j hj
        have h0 := hu 0; have h1 := hu 1
        simp only [J₀, Finset.sum_pair hne01, hgg0, hgg1, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero,
          zero_add] at h0 h1
        simp [J₀] at hj; rcases hj with rfl | rfl <;> assumption
      · intro j hj; simp [J₀] at hj; rcases hj with rfl | rfl <;> simp [lam₀, hε0]
      · intro j hj; simp [J₀] at hj; simp [lam₀, hj.1, hj.2]
      · intro k
        simp only [J₀, Finset.sum_pair hne01, hgf, hgg0, hgg1, lam₀, true_or, or_true, ↓reduceIte]
        fin_cases k <;> simp
  have hslack : betaSlack gP13 0 = (1 : EReal) := by
    unfold betaSlack
    refine sInf_ereal_eq_coe ⟨i2, by linarith, by rw [he2]⟩ ?_
    rintro r ⟨i, hi_ne, rfl⟩
    fin_cases i
    · exact absurd he0 hi_ne
    · exact absurd he1 hi_ne
    · rw [he2]
  have hSC : betaSC (fP13 ε) gP13 J₀ lam₀ = ((ε / (3 + 2 * ε) : ℝ) : EReal) := by
    unfold betaSC
    refine sInf_ereal_eq_coe ⟨i0, by simp [J₀], by simp [lam₀, p13_polyL1Norm hε0]⟩ ?_
    rintro r ⟨j, hj, rfl⟩
    simp [J₀] at hj
    rcases hj with rfl | rfl <;> simp [lam₀, p13_polyL1Norm hε0]
  have hSOSC : betaSOSC (fP13 ε) gP13 0 J₀ lam₀ = ⊤ := by
    unfold betaSOSC
    have hemp : { r : EReal | ∃ w : Fin 2 → ℝ, norm2Sq w = 1 ∧
        (∀ j ∈ J₀, dot2 (grad2 (gP13.get j) 0) w = 0) ∧
        r = ((hessQuad (lagrangian (fP13 ε) gP13 J₀ lam₀) 0 w / polyL1Norm (fP13 ε) : ℝ) : EReal) } = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨w, hw1, horth, _⟩
      have h0 := horth i0 (by simp [J₀])
      have h1 := horth i1 (by simp [J₀])
      simp only [dot2, hgg0, hgg1, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero, zero_add] at h0 h1
      simp only [norm2Sq, h0, h1, zero_pow two_ne_zero, add_zero] at hw1
      norm_num at hw1
    rw [hemp, _root_.sInf_empty]
  have hLICQ : betaLICQ gP13 0 J₀ = (1 : EReal) := by
    unfold betaLICQ
    refine sInf_ereal_eq_coe ?_ ?_
    · refine ⟨fun j => if j = i0 then 1 else 0, ?_, ?_⟩
      · simp [J₀, Finset.sum_pair hne01, hne01.symm]
      · simp only [norm2Sq, J₀, Finset.sum_pair hne01, hgg0, hgg1, ↓reduceIte, hne01.symm,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          one_mul, zero_mul, add_zero]
        norm_num
    · rintro r ⟨u, hu1, rfl⟩
      simp only [J₀, Finset.sum_pair hne01] at hu1
      have hnorm : (norm2Sq fun k => ∑ j ∈ J₀, u j * grad2 (gP13.get j) 0 k) = 1 := by
        simp only [norm2Sq, J₀, Finset.sum_pair hne01, hgg0, hgg1, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, zero_add]
        exact hu1
      rw [hnorm, Real.sqrt_one]
  have hval_le1 : ε / (3 + 2 * ε) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hval_le1E : ((ε / (3 + 2 * ε) : ℝ) : EReal) ≤ (1 : EReal) :=
    EReal.coe_le_coe_iff.mpr hval_le1
  have hbetaPair : betaPair (fP13 ε) gP13 0 J₀ lam₀ = ((ε / (3 + 2 * ε) : ℝ) : EReal) := by
    unfold betaPair
    rw [hLICQ, hSC, hSOSC, hslack, min_top_left, min_eq_left hval_le1E, min_eq_right hval_le1E]
  have hpoint : bhcPointMargin (fP13 ε) gP13 0 = ((ε / (3 + 2 * ε) : ℝ) : EReal) := by
    unfold bhcPointMargin
    have hex : ∃ J lam, IsAdmissibleWith (fP13 ε) gP13 0 J lam :=
      ⟨J₀, lam₀, (hadm_iff J₀ lam₀).mpr ⟨rfl, rfl⟩⟩
    simp only [hex, ↓reduceIte]
    have hset : { r : EReal | ∃ J lam, IsAdmissibleWith (fP13 ε) gP13 0 J lam ∧
        r = betaPair (fP13 ε) gP13 0 J lam } = {((ε / (3 + 2 * ε) : ℝ) : EReal)} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨J, lam, hadm, rfl⟩
        rcases (hadm_iff J lam).mp hadm with ⟨rfl, rfl⟩
        exact hbetaPair
      · rintro rfl; exact ⟨J₀, lam₀, (hadm_iff J₀ lam₀).mpr ⟨rfl, rfl⟩, hbetaPair.symm⟩
    rw [hset, csSup_singleton]
  have hmarginER : bhcMarginEReal (fP13 ε) gP13 = ((ε / (3 + 2 * ε) : ℝ) : EReal) := by
    unfold bhcMarginEReal
    have hset : { r : EReal | ∃ z ∈ zeroSet (fP13 ε) gP13, r = bhcPointMargin (fP13 ε) gP13 z } =
        {((ε / (3 + 2 * ε) : ℝ) : EReal)} := by
      rw [p13_zeroSet_eq_singleton hε0]
      ext r; simp [hpoint]
    rw [hset, csInf_singleton]
    exact min_eq_right (EReal.coe_le_coe_iff.mpr hval_le1)
  have hmargin : bhcMargin (fP13 ε) gP13 = ε / (3 + 2 * ε) := by
    unfold bhcMargin; rw [hmarginER, EReal.toReal_coe]
  have hcond : bhcCond (fP13 ε) gP13 = (3 + 2 * ε) / ε := by
    unfold bhcCond; rw [hmargin, inv_div]
  exact ⟨hmargin, hcond⟩

/-- **Main Theorem 3B (`MainTheorem3BSpec`):** Zero-logarithm `O(κ_BHC^{1/2})` Putinar degree
    bound and exact first-principles `κ_BHC = (3 + 2ε) / ε` for Problem 13 on all `ε ∈ (0, 1]`. -/
theorem mainTheorem3B_proved : MainTheorem3BSpec := by
  intro ε hε0 _
  obtain ⟨hmem, hsos, h4m⟩ := p13_upper_bound hε0
  obtain ⟨hmarg, hcond⟩ := p13_bhc_exact hε0
  have hκ_ub : 3 / Real.sqrt ε ≤ 2 * Real.sqrt (bhcCond (fP13 ε) gP13) := by
    rw [hcond]
    have hsq : (3 / Real.sqrt ε) ^ 2 ≤ (2 * Real.sqrt ((3 + 2 * ε) / ε)) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hε0), Real.sq_sqrt (by positivity)]
      rw [show (2 : ℝ) ^ 2 * ((3 + 2 * ε) / ε) = (12 + 8 * ε) / ε by ring]
      rw [div_le_div_iff_of_pos_right hε0]
      linarith
    have hnn1 : 0 ≤ 3 / Real.sqrt ε := by positivity
    have hnn2 : 0 ≤ 2 * Real.sqrt ((3 + 2 * ε) / ε) := by positivity
    nlinarith
  exact ⟨hmem, hsos, h4m, hmarg, hcond, by linarith⟩

/-- Non-vacuity witness (`NV4`, Problem 13 part): `InTruncQM 12 gP13 (fP13 (1/2))` and
    `bhcCond (fP13 (1/2)) gP13 = 8`. -/
theorem nv4_p13_proved :
    InTruncQM 12 gP13 (fP13 (1 / 2)) ∧ bhcCond (fP13 (1 / 2)) gP13 = 8 := by
  have h := mainTheorem3B_proved (1 / 2) (by norm_num) (by norm_num)
  dsimp only at h
  have hmax : max 3 (Nat.ceil (3 / (4 * Real.sqrt (1 / 2 : ℝ)))) = 3 := by
    apply max_eq_left
    rw [Nat.ceil_le]
    have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hval : 3 / (4 * Real.sqrt (1 / 2 : ℝ)) = 3 * Real.sqrt 2 / 4 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
      have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [hs2_ne]
    rw [hval]; norm_num; linarith
  have h12 := h.1
  rw [hmax] at h12
  exact ⟨h12, by rw [h.2.2.2.2.1]; norm_num⟩

end P13BHCAndMain3B

end PutinarDegree

end
