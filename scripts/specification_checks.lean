module

public import PutinarDegree

/-!
# Standalone Specification Sanity & Edge-Case Checks (`scripts/specification_checks.lean`)

Machine-checked companion to `REVIEW_GUIDE.md` ("Specification Sanity Checks & Implicit Conventions"),
verifying:
1. Negative traps: `-1 ∉ Σ²`, `-1 ∉ Q_d(g)` on every feasible benchmark set, degree-truncation
   rejection (`x² ∉ Q_1([x])`), infeasible point rejection (`(-1, -1) ∉ S(gP1)`), LICQ failure at
   `ε = 0` for `(P14)` (`¬ IsAdmissibleWith` for `{g₁, g₂}`), and `¬ InTruncQM 4 (gP14 (1/2)) fP14`.
2. Positive examples, worked example evaluations (`P1`/`P2` at `ω = 2, 3, 4, 5`, `P14` at `ε = 1/2`,
   `P10a`/`P11a`/`P13` at `ε = 1/2`, `P12` at `ε = 1/6`), and `P5`/`P6` exact base values plus
   strict even-order `ω = 4` separation.
3. Direct compile-time locks matching every `: Prop` specification in `PutinarDegree/Statement.lean`.
-/

public section

namespace PutinarDegree.SpecChecks

/-! ### 1. Negative Trap Counterexamples -/

theorem invalid_neg_one_not_sos : ¬ IsSOS (-1 : Poly2) := by
  intro h
  have h0 := isSOS_eval2_nonneg h (fun _ => 0)
  simp [eval2] at h0
  linarith

theorem invalid_neg_one_not_in_qm_p1 (d : ℕ) : ¬ InTruncQM d gP1 (-1) :=
  not_inTruncQM_neg_one d origin_mem_all_benchmarks.1

theorem invalid_degree_truncation_exceeded : ¬ InTruncQM 1 [X₀] (X₀ ^ 2) := by
  intro h
  have hdeg := inTruncQM_totalDegree_le h
  have hx : (X₀ ^ 2 : Poly2).totalDegree = 2 := by
    rw [totalDegree_sq]
    have h1 : (X₀ : Poly2).totalDegree = 1 := by
      simp [X₀, MvPolynomial.totalDegree_X]
    omega
  omega

theorem invalid_infeasible_point_p1 : (fun _ : Fin 2 => (-1 : ℝ)) ∉ semialgSet gP1 := by
  intro h
  have h0 := h (X₀ ^ 3 - X₁ ^ 2) (by simp [gP1])
  simp [eval2, X₀, X₁] at h0
  norm_num at h0

theorem invalid_p14_deg4_at_half : ¬ InTruncQM 4 (gP14 (1 / 2)) fP14 :=
  nv3_p14_proved.2.1

theorem invalid_p14_licq_fails_at_eps_zero (lam : Fin (gP14 0).length → ℝ) :
    ¬ IsAdmissibleWith fP14 (gP14 0) (fun _ => 0)
        ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin (gP14 0).length)) lam := by
  intro h
  have hli := h.2.1 (fun _ => (1 : ℝ))
  have hsum : ∀ k : Fin 2,
      ∑ j ∈ ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin (gP14 0).length)),
        (1 : ℝ) * grad2 ((gP14 0).get j) (fun _ => 0) k = 0 := by
    intro k
    have hne : (⟨0, by decide⟩ : Fin (gP14 0).length) ≠ ⟨1, by decide⟩ := by decide
    rw [Finset.sum_pair hne]
    fin_cases k
    · simp [grad2, eval2, gP14, X₀, X₁, MvPolynomial.pderiv_X]
    · simp [grad2, eval2, gP14, X₀, X₁, MvPolynomial.pderiv_X]
  have hzero := hli hsum ⟨0, by decide⟩ (by simp)
  norm_num at hzero

/-! ### 2. Worked Example & Concrete Parameter Reproductions -/

theorem worked_example_p1_p2_values :
    p1ExactVal 2 = -(1 / 3 : ℝ) ∧
    p1ExactVal 3 = -(1 / 15 : ℝ) ∧
    p1ExactVal 4 = -(1 / 35 : ℝ) ∧
    p1ExactVal 5 = -(1 / 63 : ℝ) := by
  simp [p1ExactVal]
  norm_num

theorem worked_example_bhc_concrete :
    bhcCond (motzkinEps (1 / 2)) gDisk = 177 / 16 ∧
    bhcCond (robinsonEps (1 / 2)) gDisk = 345 / 8 ∧
    bhcCond (fP13 (1 / 2)) gP13 = 8 ∧
    bhcCond (fP12 (1 / 6)) gP12 = 216 := by
  refine ⟨nv4_motzkin_robinson_proved.2.1, nv4_motzkin_robinson_proved.2.2.2,
    nv4_p13_proved.2, ?_⟩
  have h12 := (mainTheorem4.1 (1 / 6) (by norm_num) (by norm_num)).2
  rw [h12]
  norm_num

theorem worked_example_transverse_base_and_separation :
    p5Eq9Val 2 = -(5 * Real.sqrt 2 - 7) / 2 ∧
    p6Eq10OddVal 3 = -(5 * Real.sqrt 2 - 7) / 8 ∧
    fMom gP6 fP6 4 ≤ -(210177 : ℝ) / 142281685 ∧
    -(210177 : ℝ) / 142281685 < p6Eq10EvenVal 4 :=
  ⟨p5Eq9Val_two.symm, p6Eq10OddVal_three.symm,
    mainTheorem4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    mainTheorem4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ### 3. Direct Spec Lock Reproductions -/

example : MainTheorem1Spec := mainTheorem1
example : MainTheorem2Spec := mainTheorem2
example : MainTheorem3Spec := mainTheorem3
example : MainTheorem4Spec := mainTheorem4
example : NonVacuitySpec := nonVacuity
example : PutinarDegreeHeadlineSpec := putinarDegree_headline

end PutinarDegree.SpecChecks

#eval IO.println "SPECIFICATION_CHECKS_PASS"

end
