module

public import PutinarDegree.Statement
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Putinar Degree Bounds — Module 1: Cone Algebra, Degree Theory, Weak Duality & Lifts
(`PutinarDegree/Base.lean`)

Foundational algebra for `MvPolynomial (Fin 2) ℝ`:
1. `eval2` simplification, ray evaluation `rayPoly`, `totalDegree` multiplicativity over `ℝ`,
   and real SOS non-cancellation (`IsSOS s → Even s.totalDegree` and `2 * deg(p) ≤ deg(∑ pᵢ²)`).
2. `InTruncQM` cone closure, monotonicity, generator inclusion, `sosdeg` bridges,
   weak duality (`fSos ≤ fMom`), `ExactRelaxationValue` constructor, and `NV1` (`-1 ∉ Q_d`).
3. Univariate embedding `embedPoly`, `y = 0` restriction `restrictY0`, linear/quadratic
   substitution lifts, and first-principles BHC helper lemmas (`polyL1Norm`, `bhcCond` scale
   invariance, `EReal` `sInf`/`sSup` characterizations).
-/

@[expose] public section

namespace PutinarDegree

open Finset MvPolynomial

/-! ### Section 1: `eval2`, `rayPoly`, `totalDegree` Multiplicativity & `IsSOS` Algebra -/

section EvalAndRay

@[simp] theorem eval2_X₀ (z : Fin 2 → ℝ) : eval2 z X₀ = z 0 := by
  simp [eval2, X₀]

@[simp] theorem eval2_X₁ (z : Fin 2 → ℝ) : eval2 z X₁ = z 1 := by
  simp [eval2, X₁]

@[simp] theorem eval2_C (z : Fin 2 → ℝ) (c : ℝ) : eval2 z (C c) = c := by
  simp [eval2]

@[simp] theorem eval2_zero (z : Fin 2 → ℝ) : eval2 z 0 = 0 := by
  simp [eval2]

@[simp] theorem eval2_one (z : Fin 2 → ℝ) : eval2 z 1 = 1 := by
  simp [eval2]

@[simp] theorem eval2_add (z : Fin 2 → ℝ) (p q : Poly2) :
    eval2 z (p + q) = eval2 z p + eval2 z q := by
  simp [eval2]

@[simp] theorem eval2_sub (z : Fin 2 → ℝ) (p q : Poly2) :
    eval2 z (p - q) = eval2 z p - eval2 z q := by
  simp [eval2]

@[simp] theorem eval2_neg (z : Fin 2 → ℝ) (p : Poly2) :
    eval2 z (-p) = -eval2 z p := by
  simp [eval2]

@[simp] theorem eval2_mul (z : Fin 2 → ℝ) (p q : Poly2) :
    eval2 z (p * q) = eval2 z p * eval2 z q := by
  simp [eval2]

@[simp] theorem eval2_pow (z : Fin 2 → ℝ) (p : Poly2) (n : ℕ) :
    eval2 z (p ^ n) = (eval2 z p) ^ n := by
  simp [eval2]

theorem eval2_finset_sum {ι : Type*} (z : Fin 2 → ℝ) (s : Finset ι) (f : ι → Poly2) :
    eval2 z (∑ i ∈ s, f i) = ∑ i ∈ s, eval2 z (f i) := by
  simp [eval2, map_sum]

theorem eval2_list_sum (z : Fin 2 → ℝ) (ps : List Poly2) :
    eval2 z ps.sum = (ps.map (eval2 z)).sum := by
  simp only [eval2, map_list_sum]
  rfl

/-- Restriction of a bivariate polynomial `p(x, y)` to the ray `t ↦ p(t v₀, t v₁)` as a
    univariate polynomial in `ℝ[X]`. -/
noncomputable def rayPoly (v : Fin 2 → ℝ) : Poly2 →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval (fun i : Fin 2 => Polynomial.C (v i) * Polynomial.X)

theorem rayPoly_monomial (v : Fin 2 → ℝ) (s : Fin 2 →₀ ℕ) (c : ℝ) :
    rayPoly v (monomial s c) =
      Polynomial.C (c * (v 0 ^ s 0 * v 1 ^ s 1)) * Polynomial.X ^ (s 0 + s 1) := by
  rw [rayPoly, aeval_monomial, Polynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ => by simp)]
  simp only [Fin.prod_univ_two, mul_pow, ← Polynomial.C_pow, Polynomial.C_mul, pow_add]
  ring

private theorem homogeneousComponent_monomial_eq (k : ℕ) (s : Fin 2 →₀ ℕ) (c : ℝ) :
    homogeneousComponent k (monomial s c) = if s.degree = k then monomial s c else 0 := by
  ext d
  rw [coeff_homogeneousComponent]
  split_ifs with h1 h2 h3
  · rfl
  · simp [MvPolynomial.coeff_monomial, show s ≠ d by rintro rfl; exact h2 h1]
  · simp [MvPolynomial.coeff_monomial, show s ≠ d by rintro rfl; exact h1 h3]
  · simp

theorem coeff_rayPoly (v : Fin 2 → ℝ) (p : Poly2) (k : ℕ) :
    (rayPoly v p).coeff k = eval2 v (homogeneousComponent k p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [rayPoly_monomial, Polynomial.coeff_C_mul_X_pow, homogeneousComponent_monomial_eq]
    have hdeg : s.degree = s 0 + s 1 := by
      change ∑ i ∈ s.support, s i = s 0 + s 1
      rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
        Fin.sum_univ_two]
    rw [hdeg]
    split_ifs with h1 h2
    · simp only [eval2, eval_monomial]
      rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
    · omega
    · omega
    · simp [eval2]
  | add p q ihp ihq =>
    rw [map_add, Polynomial.coeff_add, map_add, eval2_add, ihp, ihq]

theorem rayPoly_natDegree_le (v : Fin 2 → ℝ) (p : Poly2) :
    (rayPoly v p).natDegree ≤ p.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_rayPoly, homogeneousComponent_eq_zero k p hk, eval2_zero]

theorem homogeneousComponent_totalDegree_ne_zero {p : Poly2} (hp : p ≠ 0) :
    homogeneousComponent p.totalDegree p ≠ 0 := by
  have hsup : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup p.support hsup (fun m => m.sum fun _ e => e)
  intro hzero
  have hcoeff : (homogeneousComponent p.totalDegree p).coeff s = (0 : Poly2).coeff s :=
    congr_arg (fun q : Poly2 => q.coeff s) hzero
  have hsdeg : s.degree = p.totalDegree := by
    rw [MvPolynomial.totalDegree, hmax]
    rfl
  simp only [coeff_homogeneousComponent, hsdeg, ↓reduceIte] at hcoeff
  have hz : (0 : Poly2).coeff s = 0 := by simp
  rw [hz] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hs) hcoeff

theorem totalDegree_mul_eq {p q : Poly2} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  apply le_antisymm (totalDegree_mul p q)
  have h1 : homogeneousComponent p.totalDegree p ≠ 0 := homogeneousComponent_totalDegree_ne_zero hp
  have h2 : homogeneousComponent q.totalDegree q ≠ 0 := homogeneousComponent_totalDegree_ne_zero hq
  have hprod : homogeneousComponent p.totalDegree p * homogeneousComponent q.totalDegree q ≠ 0 :=
    mul_ne_zero h1 h2
  have hex : ∃ v : Fin 2 → ℝ, eval2 v (homogeneousComponent p.totalDegree p *
      homogeneousComponent q.totalDegree q) ≠ 0 := by
    by_contra h
    push Not at h
    exact hprod (MvPolynomial.funext fun v => by simpa [eval2] using h v)
  obtain ⟨v, hv⟩ := hex
  rw [eval2_mul] at hv
  have hvp : (rayPoly v p).coeff p.totalDegree ≠ 0 := by
    rw [coeff_rayPoly]; exact left_ne_zero_of_mul hv
  have hvq : (rayPoly v q).coeff q.totalDegree ≠ 0 := by
    rw [coeff_rayPoly]; exact right_ne_zero_of_mul hv
  have hdegp : (rayPoly v p).natDegree = p.totalDegree :=
    le_antisymm (rayPoly_natDegree_le v p) (Polynomial.le_natDegree_of_ne_zero hvp)
  have hdegq : (rayPoly v q).natDegree = q.totalDegree :=
    le_antisymm (rayPoly_natDegree_le v q) (Polynomial.le_natDegree_of_ne_zero hvq)
  have hpv : rayPoly v p ≠ 0 := fun h0 => hvp (by simp [h0])
  have hqv : rayPoly v q ≠ 0 := fun h0 => hvq (by simp [h0])
  calc
    p.totalDegree + q.totalDegree = (rayPoly v p).natDegree + (rayPoly v q).natDegree := by
      rw [hdegp, hdegq]
    _ = (rayPoly v p * rayPoly v q).natDegree := (Polynomial.natDegree_mul hpv hqv).symm
    _ = (rayPoly v (p * q)).natDegree := by rw [map_mul]
    _ ≤ (p * q).totalDegree := rayPoly_natDegree_le v (p * q)

theorem totalDegree_sq (p : Poly2) : (p ^ 2).totalDegree = 2 * p.totalDegree := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [sq, totalDegree_mul_eq hp hp, two_mul]

end EvalAndRay

/-! ### Section 2: `IsSOS` Closure & Real SOS Non-Cancellation -/

section SOSAlgebra

theorem isSOS_zero : IsSOS 0 := ⟨[], by simp⟩

theorem isSOS_one : IsSOS 1 := ⟨[1], by simp⟩

theorem isSOS_sq (p : Poly2) : IsSOS (p ^ 2) := ⟨[p], by simp⟩

theorem isSOS_C_nonneg {c : ℝ} (hc : 0 ≤ c) : IsSOS (C c) := by
  refine ⟨[C (Real.sqrt c)], ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [← map_pow, Real.sq_sqrt hc]

theorem isSOS_add {s₁ s₂ : Poly2} (h₁ : IsSOS s₁) (h₂ : IsSOS s₂) : IsSOS (s₁ + s₂) := by
  rcases h₁ with ⟨ps₁, rfl⟩
  rcases h₂ with ⟨ps₂, rfl⟩
  exact ⟨ps₁ ++ ps₂, by simp [List.map_append, List.sum_append]⟩

theorem isSOS_list_sum {ls : List Poly2} (h : ∀ s ∈ ls, IsSOS s) : IsSOS ls.sum := by
  induction ls with
  | nil => simpa using isSOS_zero
  | cons a t ih =>
    simp only [List.sum_cons]
    exact isSOS_add (h a (List.mem_cons_self ..)) (ih fun s hs => h s (List.mem_cons_of_mem _ hs))

theorem isSOS_finset_sum {ι : Type*} (S : Finset ι) {f : ι → Poly2} (h : ∀ i ∈ S, IsSOS (f i)) :
    IsSOS (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isSOS_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isSOS_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isSOS_mul {s₁ s₂ : Poly2} (h₁ : IsSOS s₁) (h₂ : IsSOS s₂) : IsSOS (s₁ * s₂) := by
  rcases h₁ with ⟨ps₁, rfl⟩
  rcases h₂ with ⟨ps₂, rfl⟩
  induction ps₁ with
  | nil => simp [isSOS_zero]
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    refine isSOS_add ?_ ih
    clear ih
    induction ps₂ with
    | nil => simp [isSOS_zero]
    | cons q qs ih₂ =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      refine isSOS_add ?_ ih₂
      rw [← mul_pow]
      exact isSOS_sq (p * q)

theorem isSOS_smul_nonneg {c : ℝ} (hc : 0 ≤ c) {s : Poly2} (hs : IsSOS s) :
    IsSOS (C c * s) :=
  isSOS_mul (isSOS_C_nonneg hc) hs

theorem isSOS_eval2_nonneg {s : Poly2} (hs : IsSOS s) (z : Fin 2 → ℝ) : 0 ≤ eval2 z s := by
  rcases hs with ⟨ps, rfl⟩
  rw [eval2_list_sum]
  induction ps with
  | nil => simp
  | cons p t ih =>
    simp only [List.map_cons, List.sum_cons, eval2_pow]
    exact add_nonneg (sq_nonneg _) ih

theorem isSOS_aeval (φ : Fin 2 → Poly2) {s : Poly2} (hs : IsSOS s) :
    IsSOS (MvPolynomial.aeval φ s) := by
  rcases hs with ⟨ps, rfl⟩
  refine ⟨ps.map (MvPolynomial.aeval φ), ?_⟩
  simp [map_list_sum, List.map_map, Function.comp_def]

private theorem list_sum_sq_totalDegree_le (L : List Poly2) (k : ℕ)
    (h : ∀ p ∈ L, p.totalDegree ≤ k) :
    ((L.map fun p => p ^ 2).sum).totalDegree ≤ 2 * k := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    refine le_trans (totalDegree_add _ _) (max_le ?_ (ih fun q hq => h q (List.mem_cons_of_mem _ hq)))
    rw [totalDegree_sq]
    exact Nat.mul_le_mul_left 2 (h a (List.mem_cons_self ..))

private theorem list_exists_max_totalDegree : ∀ (L : List Poly2), L ≠ [] →
    ∃ p₀ ∈ L, ∀ p ∈ L, p.totalDegree ≤ p₀.totalDegree
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_cons_self .., fun p hp => by rw [List.mem_singleton.mp hp]⟩
  | a :: b :: t, _ => by
    obtain ⟨q, hq, hqmax⟩ := list_exists_max_totalDegree (b :: t) (List.cons_ne_nil b t)
    by_cases hle : a.totalDegree ≤ q.totalDegree
    · refine ⟨q, List.mem_cons_of_mem _ hq, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hle
      · exact hqmax p hp'
    · refine ⟨a, List.mem_cons_self .., fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact le_rfl
      · exact le_trans (hqmax p hp') (le_of_not_ge hle)

private theorem list_map_sq_sum_nonneg (f : Poly2 → ℝ) :
    ∀ L : List Poly2, 0 ≤ (L.map fun p => (f p) ^ 2).sum
  | [] => by simp
  | a :: t => by
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (sq_nonneg _) (list_map_sq_sum_nonneg f t)

private theorem list_mem_le_map_sq_sum (f : Poly2 → ℝ) :
    ∀ (L : List Poly2) (q : Poly2), q ∈ L → (f q) ^ 2 ≤ (L.map fun p => (f p) ^ 2).sum
  | [], _, hq => by cases hq
  | a :: t, q, hq => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hq with rfl | hqt
    · linarith [list_map_sq_sum_nonneg f t]
    · linarith [list_mem_le_map_sq_sum f t q hqt, sq_nonneg (f a)]

private theorem coeff_rayPoly_list_sq_sum (v : Fin 2 → ℝ) (k : ℕ) :
    ∀ (L : List Poly2), (∀ p ∈ L, p.totalDegree ≤ k) →
      (rayPoly v ((L.map fun p => p ^ 2).sum)).coeff (2 * k) =
        (L.map fun p => ((rayPoly v p).coeff k) ^ 2).sum
  | [], _ => by simp
  | a :: t, hmax => by
    simp only [List.map_cons, List.sum_cons, map_add, map_pow, Polynomial.coeff_add]
    have ha : ((rayPoly v a) ^ 2).coeff (2 * k) = ((rayPoly v a).coeff k) ^ 2 := by
      rw [sq, Polynomial.coeff_mul]
      have hdeg : (rayPoly v a).natDegree ≤ k :=
        le_trans (rayPoly_natDegree_le v a) (hmax a (List.mem_cons_self ..))
      rw [Finset.sum_eq_single (k, k)]
      · ring
      · rintro ⟨x, y⟩ hxy hne_kk
        rw [Finset.mem_antidiagonal] at hxy
        have hlt : k < x ∨ k < y := by
          by_contra h
          push Not at h
          apply hne_kk
          ext <;> dsimp <;> omega
        rcases hlt with hx | hy
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hx), zero_mul]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hy), mul_zero]
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_antidiagonal]
        omega
    rw [ha, coeff_rayPoly_list_sq_sum v k t fun p hp => hmax p (List.mem_cons_of_mem _ hp)]

/-- Key real SOS non-cancellation theorem: in `ℝ[x, y]`, leading homogeneous parts of squares
    cannot cancel, so every summand `p` in `s = ∑ pᵢ²` satisfies `2 * deg(p) ≤ deg(s)` and
    `deg(s)` is even. -/
theorem isSOS_totalDegree_bounds {ps : List Poly2} :
    (∀ p ∈ ps, 2 * p.totalDegree ≤ ((ps.map fun p => p ^ 2).sum).totalDegree) ∧
    Even ((ps.map fun p => p ^ 2).sum).totalDegree := by
  set s := (ps.map fun p => p ^ 2).sum with hs_def
  by_cases hall : ∀ p ∈ ps, p.totalDegree = 0
  · have hs0 : s.totalDegree = 0 := by
      have hle := list_sum_sq_totalDegree_le ps 0 (fun p hp => le_of_eq (hall p hp))
      rw [← hs_def] at hle
      omega
    refine ⟨fun p hp => by rw [hall p hp, hs0], by rw [hs0]; exact ⟨0, rfl⟩⟩
  · push Not at hall
    have hne : ps ≠ [] := by
      rcases hall with ⟨p, hp, _⟩
      exact List.ne_nil_of_mem hp
    obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := list_exists_max_totalDegree ps hne
    set k := p₀.totalDegree with hk_def
    have hp₀_ne : p₀ ≠ 0 := by
      intro h0
      rcases hall with ⟨q, hq, hq0⟩
      have hle := hp₀_max q hq
      rw [hk_def, h0, totalDegree_zero] at hle
      exact hq0 (Nat.eq_zero_of_le_zero hle)
    have hhom : homogeneousComponent k p₀ ≠ 0 :=
      homogeneousComponent_totalDegree_ne_zero hp₀_ne
    have hexv : ∃ v : Fin 2 → ℝ, eval2 v (homogeneousComponent k p₀) ≠ 0 := by
      by_contra h
      push Not at h
      exact hhom (MvPolynomial.funext fun v => by simpa [eval2] using h v)
    obtain ⟨v, hv⟩ := hexv
    have hray_sum : (rayPoly v s).coeff (2 * k) =
        (ps.map fun p => ((rayPoly v p).coeff k) ^ 2).sum := by
      rw [hs_def]
      exact coeff_rayPoly_list_sq_sum v k ps hp₀_max
    have hpos : 0 < (rayPoly v s).coeff (2 * k) := by
      rw [hray_sum]
      have hterm_pos : 0 < ((rayPoly v p₀).coeff k) ^ 2 := by
        rw [coeff_rayPoly]; exact sq_pos_of_ne_zero hv
      exact lt_of_lt_of_le hterm_pos
        (list_mem_le_map_sq_sum (fun p => (rayPoly v p).coeff k) ps p₀ hp₀_mem)
    have hge : 2 * k ≤ s.totalDegree :=
      le_trans (Polynomial.le_natDegree_of_ne_zero (ne_of_gt hpos)) (rayPoly_natDegree_le v s)
    have hle : s.totalDegree ≤ 2 * k := by
      rw [hs_def]
      exact list_sum_sq_totalDegree_le ps k hp₀_max
    have heq : s.totalDegree = 2 * k := le_antisymm hle hge
    refine ⟨fun p hp => ?_, by rw [heq]; exact even_two_mul k⟩
    rw [heq]
    exact Nat.mul_le_mul_left 2 (hp₀_max p hp)

theorem isSOS_even_totalDegree {s : Poly2} (hs : IsSOS s) : Even s.totalDegree := by
  rcases hs with ⟨ps, rfl⟩
  exact isSOS_totalDegree_bounds.2

end SOSAlgebra

/-! ### Section 3: Truncated Quadratic Module Algebra, Weak Duality & `NV1` Non-Vacuity -/

section TruncQMAlgebra

theorem inTruncQM_mono {d₁ d₂ : ℕ} {gs : List Poly2} {f : Poly2}
    (hd : d₁ ≤ d₂) (hf : InTruncQM d₁ gs f) : InTruncQM d₂ gs f := by
  rcases hf with ⟨σ₀, σs, hσ₀, hd₀, hσs, hfeq⟩
  exact ⟨σ₀, σs, hσ₀, le_trans hd₀ hd,
    fun i => ⟨(hσs i).1, le_trans (hσs i).2 hd⟩, hfeq⟩

theorem inTruncQM_of_isSOS {d : ℕ} {gs : List Poly2} {s : Poly2}
    (hs : IsSOS s) (hdeg : s.totalDegree ≤ d) : InTruncQM d gs s := by
  refine ⟨s, fun _ => 0, hs, hdeg, fun i => ⟨isSOS_zero, by simp⟩, ?_⟩
  simp

theorem inTruncQM_zero (d : ℕ) (gs : List Poly2) : InTruncQM d gs 0 :=
  inTruncQM_of_isSOS isSOS_zero (by simp)

theorem inTruncQM_C_nonneg (d : ℕ) (gs : List Poly2) {c : ℝ} (hc : 0 ≤ c) :
    InTruncQM d gs (C c) :=
  inTruncQM_of_isSOS (isSOS_C_nonneg hc) (by simp)

theorem inTruncQM_gen_mul {d : ℕ} {gs : List Poly2} (i : Fin gs.length) {s : Poly2}
    (hs : IsSOS s) (hdeg : (s * gs.get i).totalDegree ≤ d) :
    InTruncQM d gs (s * gs.get i) := by
  classical
  refine ⟨0, fun j => if j = i then s else 0, isSOS_zero, by simp, ?_, ?_⟩
  · intro j
    dsimp only
    split_ifs with hji
    · subst hji; exact ⟨hs, hdeg⟩
    · exact ⟨isSOS_zero, by simp⟩
  · simp [Finset.sum_ite_eq']

theorem inTruncQM_add {d : ℕ} {gs : List Poly2} {f₁ f₂ : Poly2}
    (h₁ : InTruncQM d gs f₁) (h₂ : InTruncQM d gs f₂) : InTruncQM d gs (f₁ + f₂) := by
  rcases h₁ with ⟨σ₀, σs, hσ₀, hd₀, hσs, hf₁⟩
  rcases h₂ with ⟨τ₀, τs, hτ₀, hdt₀, hτs, hf₂⟩
  refine ⟨σ₀ + τ₀, fun i => σs i + τs i, isSOS_add hσ₀ hτ₀,
    le_trans (totalDegree_add _ _) (max_le hd₀ hdt₀), ?_, ?_⟩
  · intro i
    refine ⟨isSOS_add (hσs i).1 (hτs i).1, ?_⟩
    rw [add_mul]
    exact le_trans (totalDegree_add _ _) (max_le (hσs i).2 (hτs i).2)
  · rw [hf₁, hf₂]
    simp only [add_mul, Finset.sum_add_distrib]
    abel

theorem inTruncQM_smul_nonneg {d : ℕ} {gs : List Poly2} {c : ℝ} (hc : 0 ≤ c) {f : Poly2}
    (hf : InTruncQM d gs f) : InTruncQM d gs (C c * f) := by
  rcases hf with ⟨σ₀, σs, hσ₀, hd₀, hσs, hfeq⟩
  refine ⟨C c * σ₀, fun i => C c * σs i, isSOS_smul_nonneg hc hσ₀,
    le_trans (totalDegree_mul _ _) (by simpa using hd₀), ?_, ?_⟩
  · intro i
    refine ⟨isSOS_smul_nonneg hc (hσs i).1, ?_⟩
    rw [mul_assoc]
    exact le_trans (totalDegree_mul _ _) (by simpa using (hσs i).2)
  · rw [hfeq, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc]

theorem inTruncQM_of_noSig0 {d : ℕ} {gs : List Poly2} {f : Poly2}
    (hf : InTruncQMNoSig0 d gs f) : InTruncQM d gs f := by
  rcases hf with ⟨σs, hσs, hfeq⟩
  exact ⟨0, σs, isSOS_zero, by simp, hσs, by simp [hfeq]⟩

theorem inTruncQM_append_right {d : ℕ} {gs hs : List Poly2} {f : Poly2}
    (hf : InTruncQM d gs f) : InTruncQM d (gs ++ hs) f := by
  rcases hf with ⟨σ₀, σs, hσ₀, hd₀, hσs, hfeq⟩
  refine ⟨σ₀, fun i : Fin (gs ++ hs).length =>
    if h : i.1 < gs.length then σs ⟨i.1, h⟩ else 0, hσ₀, hd₀, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with h
    · simpa [List.get_eq_getElem, List.getElem_append_left h] using hσs ⟨i.1, h⟩
    · exact ⟨isSOS_zero, by simp⟩
  · rw [hfeq]
    congr 1
    have hcast : ∀ (n m : ℕ) (h : n + m = (gs ++ hs).length) (F : Fin (gs ++ hs).length → Poly2),
        (∑ i : Fin (gs ++ hs).length, F i) =
          ∑ i : Fin (n + m), F (Fin.cast h i) := fun _ _ h F =>
      (Fintype.sum_equiv (finCongr h) (fun i => F (Fin.cast h i)) F fun _ => rfl).symm
    rw [hcast gs.length hs.length (List.length_append ..).symm]
    rw [Fin.sum_univ_add]
    have h1 : (∑ x : Fin gs.length,
        (if h : (Fin.cast (List.length_append ..).symm (Fin.castAdd hs.length x)).1 < gs.length
          then σs ⟨(Fin.cast (List.length_append ..).symm (Fin.castAdd hs.length x)).1, h⟩
          else 0) *
        (gs ++ hs).get (Fin.cast (List.length_append ..).symm (Fin.castAdd hs.length x))) =
        ∑ x : Fin gs.length, σs x * gs.get x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [List.get_eq_getElem, List.getElem_append_left x.2]
    have h2 : (∑ x : Fin hs.length,
        (if h : (Fin.cast (List.length_append ..).symm (Fin.natAdd gs.length x)).1 < gs.length
          then σs ⟨(Fin.cast (List.length_append ..).symm (Fin.natAdd gs.length x)).1, h⟩
          else 0) *
        (gs ++ hs).get (Fin.cast (List.length_append ..).symm (Fin.natAdd gs.length x))) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hnot : ¬ (gs.length + x.1 < gs.length) := by omega
      simp [Fin.natAdd, hnot]
    rw [h1, h2, add_zero]

theorem totalDegree_finset_sum_le {ι : Type*} (S : Finset ι) (f : ι → Poly2) (d : ℕ)
    (h : ∀ i ∈ S, (f i).totalDegree ≤ d) : (∑ i ∈ S, f i).totalDegree ≤ d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (totalDegree_add _ _)
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem inTruncQM_totalDegree_le {d : ℕ} {gs : List Poly2} {f : Poly2}
    (hf : InTruncQM d gs f) : f.totalDegree ≤ d := by
  rcases hf with ⟨σ₀, σs, _, hd₀, hσs, rfl⟩
  refine le_trans (totalDegree_add _ _) (max_le hd₀ ?_)
  exact totalDegree_finset_sum_le Finset.univ _ d fun i _ => (hσs i).2

theorem inTruncQM_eval2_nonneg {d : ℕ} {gs : List Poly2} {f : Poly2}
    (hf : InTruncQM d gs f) {z : Fin 2 → ℝ} (hz : z ∈ semialgSet gs) : 0 ≤ eval2 z f := by
  rcases hf with ⟨σ₀, σs, hσ₀, _, hσs, rfl⟩
  rw [eval2_add, eval2_finset_sum]
  refine add_nonneg (isSOS_eval2_nonneg hσ₀ z) (Finset.sum_nonneg fun i _ => ?_)
  rw [eval2_mul]
  exact mul_nonneg (isSOS_eval2_nonneg (hσs i).1 z) (hz (gs.get i) (List.get_mem gs i))

theorem sosdeg_le_of_inTruncQM {d : ℕ} {gs : List Poly2} {f : Poly2}
    (hf : InTruncQM d gs f) : sosdeg gs f ≤ d :=
  Nat.sInf_le hf

theorem le_sosdeg_of_forall_inTruncQM {gs : List Poly2} {f : Poly2} {L : ℝ}
    (hex : ∃ d : ℕ, InTruncQM d gs f)
    (hlb : ∀ d : ℕ, InTruncQM d gs f → L ≤ (d : ℝ)) :
    L ≤ (sosdeg gs f : ℝ) :=
  hlb (sosdeg gs f) (Nat.sInf_mem (show { d : ℕ | InTruncQM d gs f }.Nonempty from hex))

/-- Universal `-1 ∉ Q_d` non-vacuity (`NV1`): whenever `S(g)` is nonempty, `-1 ∉ Q_d(g)`. -/
theorem not_inTruncQM_neg_one {gs : List Poly2} (d : ℕ) (hne : (semialgSet gs).Nonempty) :
    ¬ InTruncQM d gs (-1) := by
  intro hmem
  rcases hne with ⟨z, hz⟩
  have h0 := inTruncQM_eval2_nonneg hmem hz
  simp only [eval2_neg, eval2_one] at h0
  linarith

/-- Convenient criterion for `DualCone d gs L`: by real SOS non-cancellation, it suffices
    to check `0 ≤ L (p^2)` for `2 deg p ≤ d` and `0 ≤ L (p^2 * g_i)` for `(p^2 * g_i).totalDegree ≤ d`. -/
theorem dualCone_of_sq_nonneg {d : ℕ} {gs : List Poly2} {L : Poly2 →ₗ[ℝ] ℝ}
    (h0 : ∀ p : Poly2, 2 * p.totalDegree ≤ d → 0 ≤ L (p ^ 2))
    (hg : ∀ (i : Fin gs.length) (p : Poly2),
      (p ^ 2 * gs.get i).totalDegree ≤ d → 0 ≤ L (p ^ 2 * gs.get i)) :
    DualCone d gs L := by
  intro q hq
  rcases hq with ⟨σ₀, σs, ⟨ps₀, rfl⟩, hd₀, hσs, rfl⟩
  rw [map_add, map_sum]
  refine add_nonneg ?_ (Finset.sum_nonneg fun i _ => ?_)
  · have hdeg := isSOS_totalDegree_bounds (ps := ps₀)
    rw [map_list_sum]
    have hlist : ∀ (A : List Poly2), (∀ p ∈ A, 0 ≤ L (p ^ 2)) →
        0 ≤ (A.map (fun p => L (p ^ 2))).sum := by
      intro A hA
      induction A with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_nonneg (hA a (List.mem_cons_self ..)) (ih fun p hp => hA p (List.mem_cons_of_mem _ hp))
    have hmap : (List.map (fun p => p ^ 2) ps₀).map L = ps₀.map (fun p => L (p ^ 2)) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    exact hlist ps₀ fun p hp => h0 p (le_trans (hdeg.1 p hp) hd₀)
  · rcases (hσs i).1 with ⟨ps, hps⟩
    have hd_i := (hσs i).2
    rw [hps] at hd_i ⊢
    have hdeg := isSOS_totalDegree_bounds (ps := ps)
    have hdist : (ps.map fun p => p ^ 2).sum * gs.get i =
        (ps.map fun p => p ^ 2 * gs.get i).sum := by
      clear hps hd_i hdeg
      induction ps with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]
    rw [hdist, map_list_sum]
    have hmap : (ps.map fun p => p ^ 2 * gs.get i).map L =
        ps.map fun p => L (p ^ 2 * gs.get i) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    have hlist : ∀ (A : List Poly2), (∀ p ∈ A, 0 ≤ L (p ^ 2 * gs.get i)) →
        0 ≤ (A.map fun p => L (p ^ 2 * gs.get i)).sum := by
      intro A hA
      induction A with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_nonneg (hA a (List.mem_cons_self ..)) (ih fun p hp => hA p (List.mem_cons_of_mem _ hp))
    refine hlist ps fun p hp => hg i p ?_
    by_cases hgi : gs.get i = 0
    · rw [hgi, mul_zero, totalDegree_zero]; exact Nat.zero_le _
    · by_cases hp0 : p = 0
      · simp [hp0]
      · have hsum_ne : (ps.map fun q => q ^ 2).sum ≠ 0 := by
          intro hzero
          have h1 := hdeg.1 p hp
          rw [hzero, totalDegree_zero] at h1
          have h0_deg : p.totalDegree = 0 := by omega
          have hconst : p = C (eval2 0 p) := by
            rw [totalDegree_eq_zero_iff_eq_C.mp h0_deg]
            simp [eval2]
          have hsqpos : 0 < eval2 0 (p ^ 2) := by
            rw [eval2_pow]
            apply sq_pos_of_ne_zero
            intro hc
            apply hp0
            rw [hconst, hc, map_zero]
          have hsum_eval : eval2 0 ((ps.map fun q => q ^ 2).sum) = 0 := by rw [hzero]; simp
          rw [eval2_list_sum] at hsum_eval
          have hle := list_mem_le_map_sq_sum (eval2 0) ps p hp
          have hmap_sq : (List.map (fun q => q ^ 2) ps).map (eval2 0) =
              ps.map fun q => (eval2 0 q) ^ 2 := by
            simp [List.map_map, Function.comp_def, eval2_pow]
          rw [hmap_sq] at hsum_eval
          rw [eval2_pow] at hsqpos
          linarith
        have h1 := hdeg.1 p hp
        rw [totalDegree_mul_eq (pow_ne_zero 2 hp0) hgi, totalDegree_sq]
        rw [totalDegree_mul_eq hsum_ne hgi] at hd_i
        omega

/-- Weak duality pointwise: every primal SOS bound `ϑ` is at most every dual objective `L f`. -/
theorem weak_duality_le {gs : List Poly2} {f : Poly2} {ω : ℕ} {ϑ : ℝ} {L : Poly2 →ₗ[ℝ] ℝ}
    (hp : InTruncQM (2 * ω) gs (f - C ϑ))
    (hd : DualCone (2 * ω) gs L) (h1 : L 1 = 1) : ϑ ≤ L f := by
  have hnn : 0 ≤ L (f - C ϑ) := hd _ hp
  have hC : C ϑ = ϑ • (1 : Poly2) := by
    rw [Algebra.smul_def, mul_one, algebraMap_eq]
  rw [map_sub, hC, map_smul, h1, smul_eq_mul, mul_one] at hnn
  linarith

/-- Weak duality between `fSos` and `fMom` whenever both primal and dual sets are nonempty. -/
theorem fSos_le_fMom {gs : List Poly2} {f : Poly2} {ω : ℕ}
    (hpne : ({ ϑ : ℝ | InTruncQM (2 * ω) gs (f - C ϑ) }).Nonempty)
    (hdne : ({ r : ℝ | ∃ L : Poly2 →ₗ[ℝ] ℝ, DualCone (2 * ω) gs L ∧ L 1 = 1 ∧ L f = r }).Nonempty) :
    BddAbove { ϑ : ℝ | InTruncQM (2 * ω) gs (f - C ϑ) } ∧
    BddBelow { r : ℝ | ∃ L : Poly2 →ₗ[ℝ] ℝ, DualCone (2 * ω) gs L ∧ L 1 = 1 ∧ L f = r } ∧
    fSos gs f ω ≤ fMom gs f ω := by
  rcases hpne with ⟨ϑ₀, hϑ₀⟩
  rcases hdne with ⟨r₀, L₀, hL₀, hL₀1, hL₀f⟩
  have hba : BddAbove { ϑ : ℝ | InTruncQM (2 * ω) gs (f - C ϑ) } := by
    refine ⟨r₀, fun ϑ hϑ => ?_⟩
    rw [← hL₀f]
    exact weak_duality_le hϑ hL₀ hL₀1
  have hbb : BddBelow { r : ℝ | ∃ L : Poly2 →ₗ[ℝ] ℝ, DualCone (2 * ω) gs L ∧ L 1 = 1 ∧ L f = r } := by
    refine ⟨ϑ₀, ?_⟩
    rintro r ⟨L, hL, hL1, rfl⟩
    exact weak_duality_le hϑ₀ hL hL1
  refine ⟨hba, hbb, ?_⟩
  unfold fSos fMom
  refine le_csInf ⟨r₀, L₀, hL₀, hL₀1, hL₀f⟩ ?_
  rintro r ⟨L, hL, hL1, rfl⟩
  exact csSup_le ⟨ϑ₀, hϑ₀⟩ fun ϑ hϑ => weak_duality_le hϑ hL hL1

/-- Exact primal-dual certificate builder: matching primal `InTruncQM (2*ω)` and dual `DualCone`
    values immediately discharge all 8 conjuncts of `ExactRelaxationValue`. -/
theorem exactRelaxationValue_of_primal_dual {gs : List Poly2} {f : Poly2} {ω : ℕ} {v : ℝ}
    (hp : InTruncQM (2 * ω) gs (f - C v))
    (hd : ∃ L : Poly2 →ₗ[ℝ] ℝ, DualCone (2 * ω) gs L ∧ L 1 = 1 ∧ L f = v) :
    ExactRelaxationValue gs f ω v := by
  have hpne : ({ ϑ : ℝ | InTruncQM (2 * ω) gs (f - C ϑ) }).Nonempty := ⟨v, hp⟩
  have hdne : ({ r : ℝ | ∃ L : Poly2 →ₗ[ℝ] ℝ, DualCone (2 * ω) gs L ∧ L 1 = 1 ∧ L f = r }).Nonempty :=
    ⟨v, hd⟩
  obtain ⟨hba, hbb, hle⟩ := fSos_le_fMom hpne hdne
  have hv_le_sos : v ≤ fSos gs f ω := le_csSup hba hp
  have hmom_le_v : fMom gs f ω ≤ v := csInf_le hbb hd
  refine ⟨hp, hd, hba, hpne, hbb, hdne, by linarith, by linarith⟩

end TruncQMAlgebra

/-! ### Section 4: Univariate Embeddings, `y = 0` Restriction, Lifts, `NV1` & BHC Helpers -/

section EmbeddingsAndLifts

/-- Univariate sum-of-squares predicate in `ℝ[X]`. -/
def IsSOS1 (p : Polynomial ℝ) : Prop :=
  ∃ ps : List (Polynomial ℝ), p = (ps.map fun q => q ^ 2).sum

theorem isSOS1_zero : IsSOS1 0 := ⟨[], by simp⟩

theorem isSOS1_sq (q : Polynomial ℝ) : IsSOS1 (q ^ 2) := ⟨[q], by simp⟩

theorem isSOS1_add {p₁ p₂ : Polynomial ℝ} (h₁ : IsSOS1 p₁) (h₂ : IsSOS1 p₂) :
    IsSOS1 (p₁ + p₂) := by
  rcases h₁ with ⟨l₁, rfl⟩
  rcases h₂ with ⟨l₂, rfl⟩
  exact ⟨l₁ ++ l₂, by simp [List.map_append, List.sum_append]⟩

theorem isSOS1_mul {p₁ p₂ : Polynomial ℝ} (h₁ : IsSOS1 p₁) (h₂ : IsSOS1 p₂) :
    IsSOS1 (p₁ * p₂) := by
  rcases h₁ with ⟨l₁, rfl⟩
  rcases h₂ with ⟨l₂, rfl⟩
  induction l₁ with
  | nil => simp [isSOS1_zero]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    refine isSOS1_add ?_ ih
    clear ih
    induction l₂ with
    | nil => simp [isSOS1_zero]
    | cons b u ih₂ =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      refine isSOS1_add ?_ ih₂
      rw [← mul_pow]
      exact isSOS1_sq (a * b)

theorem isSOS1_C_nonneg {c : ℝ} (hc : 0 ≤ c) : IsSOS1 (Polynomial.C c) := by
  refine ⟨[Polynomial.C (Real.sqrt c)], ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [← map_pow, Real.sq_sqrt hc]

theorem isSOS1_eval_nonneg {p : Polynomial ℝ} (hp : IsSOS1 p) (x : ℝ) : 0 ≤ p.eval x := by
  rcases hp with ⟨ps, rfl⟩
  induction ps with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Polynomial.eval_add, Polynomial.eval_pow]
    exact add_nonneg (sq_nonneg _) ih

/-- Embedding a univariate polynomial `p ∈ ℝ[X]` into `Poly2` via substitution `X ↦ q`. -/
noncomputable def embedPoly (q : Poly2) (p : Polynomial ℝ) : Poly2 :=
  Polynomial.aeval q p

theorem isSOS_embedPoly (q : Poly2) {p : Polynomial ℝ} (hp : IsSOS1 p) :
    IsSOS (embedPoly q p) := by
  rcases hp with ⟨ps, rfl⟩
  refine ⟨ps.map (embedPoly q), ?_⟩
  simp [embedPoly, map_list_sum, List.map_map, Function.comp_def]

theorem totalDegree_embedPoly_le (q : Poly2) (p : Polynomial ℝ) :
    (embedPoly q p).totalDegree ≤ p.natDegree * q.totalDegree := by
  rw [embedPoly, Polynomial.aeval_eq_sum_range]
  refine totalDegree_finset_sum_le _ _ _ fun i hi => ?_
  rw [Algebra.smul_def, algebraMap_eq]
  refine le_trans (totalDegree_mul _ _) ?_
  rw [totalDegree_C, zero_add]
  refine le_trans (totalDegree_pow _ _) ?_
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact Nat.mul_le_mul_right _ hi'

/-- Restriction `p(x, y) ↦ p(x, 0)` from `Poly2` to `ℝ[X]`. -/
noncomputable def restrictY0 : Poly2 →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then Polynomial.X else 0)

@[simp] theorem restrictY0_X₀ : restrictY0 X₀ = Polynomial.X := by
  simp [restrictY0, X₀]

@[simp] theorem restrictY0_X₁ : restrictY0 X₁ = 0 := by
  simp [restrictY0, X₁]

@[simp] theorem restrictY0_C (c : ℝ) : restrictY0 (C c) = Polynomial.C c := by
  simp [restrictY0, Polynomial.algebraMap_eq]

theorem eval_restrictY0 (p : Poly2) (x : ℝ) :
    (restrictY0 p).eval x = eval2 ![x, 0] p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [eval2]
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ih =>
    rw [map_mul, Polynomial.eval_mul, eval2_mul, ih]
    fin_cases i <;> simp [restrictY0, eval2]

theorem isSOS1_restrictY0 {s : Poly2} (hs : IsSOS s) : IsSOS1 (restrictY0 s) := by
  rcases hs with ⟨ps, rfl⟩
  refine ⟨ps.map restrictY0, ?_⟩
  simp [map_list_sum, List.map_map, Function.comp_def]

theorem restrictY0_eq_rayPoly (p : Poly2) : restrictY0 p = rayPoly ![1, 0] p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [restrictY0, rayPoly]
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ih =>
    rw [map_mul, map_mul, ih]
    fin_cases i <;> simp [restrictY0, rayPoly]

theorem restrictY0_natDegree_le (p : Poly2) : (restrictY0 p).natDegree ≤ p.totalDegree := by
  rw [restrictY0_eq_rayPoly]
  exact rayPoly_natDegree_le ![1, 0] p

theorem restrictY0_embedPoly_X₀ (p : Polynomial ℝ) : restrictY0 (embedPoly X₀ p) = p := by
  induction p using Polynomial.induction_on' with
  | add a b iha ihb =>
    rw [embedPoly, map_add, map_add]
    exact congrArg₂ (· + ·) iha ihb
  | monomial n a =>
    rw [embedPoly, Polynomial.aeval_monomial, map_mul, map_pow, restrictY0_X₀,
      algebraMap_eq, restrictY0_C, Polynomial.C_mul_X_pow_eq_monomial]

theorem isSOS1_even_natDegree {p : Polynomial ℝ} (hp : IsSOS1 p) : Even p.natDegree := by
  have hs : IsSOS (embedPoly X₀ p) := isSOS_embedPoly X₀ hp
  have hev := isSOS_even_totalDegree hs
  have hdeg : (embedPoly X₀ p).totalDegree = p.natDegree := by
    apply le_antisymm
    · simpa [X₀] using totalDegree_embedPoly_le X₀ p
    · have hle := restrictY0_natDegree_le (embedPoly X₀ p)
      rwa [restrictY0_embedPoly_X₀] at hle
  rwa [hdeg] at hev

/-- General degree bound for polynomial substitution `MvPolynomial.aeval φ p`. -/
theorem totalDegree_aeval_le {φ : Fin 2 → Poly2} {k : ℕ}
    (hφ : ∀ i : Fin 2, (φ i).totalDegree ≤ k) (p : Poly2) :
    (MvPolynomial.aeval φ p).totalDegree ≤ k * p.totalDegree := by
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  refine totalDegree_finset_sum_le _ _ _ fun s hs => ?_
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
  refine le_trans (totalDegree_mul _ _) ?_
  rw [totalDegree_C, zero_add]
  refine le_trans (totalDegree_mul _ _) ?_
  refine le_trans (add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _)) ?_
  have h0 := Nat.mul_le_mul_left (s 0) (hφ 0)
  have h1 := Nat.mul_le_mul_left (s 1) (hφ 1)
  have hs_le : s 0 + s 1 ≤ p.totalDegree := by
    have hmem : s.sum (fun _ e => e) ≤ p.totalDegree :=
      Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m.sum fun _ e => e) hs
    have hsum : s.sum (fun _ e => e) = s 0 + s 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    omega
  calc
    s 0 * (φ 0).totalDegree + s 1 * (φ 1).totalDegree ≤ s 0 * k + s 1 * k := add_le_add h0 h1
    _ = k * (s 0 + s 1) := by ring
    _ ≤ k * p.totalDegree := Nat.mul_le_mul_left k hs_le

/-- Concrete feasible-point non-emptiness for all 10 benchmark problem families (`NV1`). -/
theorem origin_mem_all_benchmarks :
    (semialgSet gP1).Nonempty ∧ (semialgSet gP2).Nonempty ∧
    (semialgSet gP5).Nonempty ∧ (semialgSet gP6).Nonempty ∧
    (semialgSet gDisk).Nonempty ∧ (semialgSet gSquare).Nonempty ∧
    (semialgSet gSquareProd).Nonempty ∧ (semialgSet gP12).Nonempty ∧
    (semialgSet gP13).Nonempty ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → (semialgSet (gP14 ε)).Nonempty) := by
  have h0 : ∀ g ∈ gP1, 0 ≤ eval2 (0 : Fin 2 → ℝ) g := by
    intro g hg; simp [gP1] at hg; rcases hg with rfl | rfl <;> norm_num [eval2, X₀, X₁]
  refine ⟨⟨0, h0⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, ?_⟩
  · intro g hg; simp [gP2] at hg; rcases hg with rfl | rfl <;> norm_num [eval2, X₀, X₁]
  · intro g hg; simp [gP5] at hg; rcases hg with rfl | rfl | rfl | rfl <;> norm_num [eval2, X₀, X₁]
  · intro g hg; simp [gP6] at hg; rcases hg with rfl | rfl <;> norm_num [eval2, X₀, X₁]
  · intro g hg; simp [gDisk] at hg; subst hg; norm_num [eval2, X₀, X₁]
  · intro g hg; simp [gSquare] at hg; rcases hg with rfl | rfl <;> norm_num [eval2, X₀, X₁]
  · intro g hg; simp [gSquareProd] at hg; rcases hg with rfl | rfl | rfl <;> norm_num [eval2, X₀, X₁]
  · intro g hg; simp [gP12] at hg; rcases hg with rfl | rfl | rfl | rfl <;> norm_num [eval2, X₀, X₁]
  · intro g hg; simp [gP13] at hg; rcases hg with rfl | rfl | rfl <;> norm_num [eval2, X₀, X₁]
  · intro ε _ _
    refine ⟨0, fun g hg => ?_⟩
    simp [gP14] at hg
    rcases hg with rfl | rfl | rfl <;> norm_num [eval2, X₀, X₁]

end EmbeddingsAndLifts

/-! ### Section 5: First-Principles BHC Conditioning Helpers -/

section BHCHelpers

theorem polyL1Norm_C_mul {c : ℝ} (hc : 0 < c) (f : Poly2) :
    polyL1Norm (C c * f) = c * polyL1Norm f := by
  unfold polyL1Norm
  have hsupp : (C c * f).support = f.support := by
    ext α
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul]
    exact mul_ne_zero_iff_left (ne_of_gt hc)
  rw [hsupp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MvPolynomial.coeff_C_mul, abs_mul, abs_of_pos hc]

theorem zeroSet_C_mul {c : ℝ} (hc : 0 < c) (f : Poly2) (gs : List Poly2) :
    zeroSet (C c * f) gs = zeroSet f gs := by
  ext z
  simp only [zeroSet, Set.mem_ofPred_eq, eval2_mul, eval2_C]
  exact and_congr_right fun _ => mul_eq_zero.trans (by simp [ne_of_gt hc])

theorem grad2_C_mul (c : ℝ) (f : Poly2) (z : Fin 2 → ℝ) (k : Fin 2) :
    grad2 (C c * f) z k = c * grad2 f z k := by
  simp [grad2]

theorem hess2_C_mul (c : ℝ) (f : Poly2) (z : Fin 2 → ℝ) (i j : Fin 2) :
    hess2 (C c * f) z i j = c * hess2 f z i j := by
  simp [hess2]

private theorem isAdmissibleWith_C_mul_iff {c : ℝ} (hc : 0 < c) (f : Poly2) (gs : List Poly2)
    (z : Fin 2 → ℝ) (J : Finset (Fin gs.length)) (lam : Fin gs.length → ℝ) :
    IsAdmissibleWith (C c * f) gs z J lam ↔
      IsAdmissibleWith f gs z J (fun j => c⁻¹ * lam j) := by
  have hcne : c ≠ 0 := ne_of_gt hc
  simp only [IsAdmissibleWith, grad2_C_mul]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hpos, hout, hgrad⟩
    refine ⟨fun j hj => mul_pos (inv_pos.mpr hc) (hpos j hj),
      fun j hj => by simp [hout j hj], fun k => ?_⟩
    have hk := hgrad k
    calc
      grad2 f z k = c⁻¹ * (c * grad2 f z k) := by rw [inv_mul_cancel_left₀ hcne]
      _ = c⁻¹ * ∑ j ∈ J, lam j * grad2 (gs.get j) z k := by rw [hk]
      _ = ∑ j ∈ J, c⁻¹ * lam j * grad2 (gs.get j) z k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  · rintro ⟨hpos, hout, hgrad⟩
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun k => ?_⟩
    · have h := mul_pos hc (hpos j hj)
      rwa [mul_inv_cancel_left₀ hcne] at h
    · have h := congr_arg (c * ·) (hout j hj)
      simpa [mul_inv_cancel_left₀ hcne] using h
    · rw [hgrad k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hcne, one_mul]

private theorem betaSC_C_mul {c : ℝ} (hc : 0 < c) (f : Poly2) (gs : List Poly2)
    (J : Finset (Fin gs.length)) (lam : Fin gs.length → ℝ) :
    betaSC (C c * f) gs J lam = betaSC f gs J (fun j => c⁻¹ * lam j) := by
  unfold betaSC
  congr 1; ext r
  simp only [Set.mem_ofPred_eq, polyL1Norm_C_mul hc]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  have hdiv : lam j / (c * polyL1Norm f) = c⁻¹ * lam j / polyL1Norm f := by
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hdiv]

private theorem lagrangian_C_mul {c : ℝ} (hc : 0 < c) (f : Poly2) (gs : List Poly2)
    (J : Finset (Fin gs.length)) (lam : Fin gs.length → ℝ) :
    lagrangian (C c * f) gs J lam =
      C c * lagrangian f gs J (fun j => c⁻¹ * lam j) := by
  have hcne : c ≠ 0 := ne_of_gt hc
  unfold lagrangian
  rw [mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← C_mul, mul_inv_cancel_left₀ hcne]

private theorem hessQuad_C_mul (c : ℝ) (p : Poly2) (z w : Fin 2 → ℝ) :
    hessQuad (C c * p) z w = c * hessQuad p z w := by
  unfold hessQuad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hess2_C_mul]; ring

private theorem betaSOSC_C_mul {c : ℝ} (hc : 0 < c) (f : Poly2) (gs : List Poly2)
    (z : Fin 2 → ℝ) (J : Finset (Fin gs.length)) (lam : Fin gs.length → ℝ) :
    betaSOSC (C c * f) gs z J lam = betaSOSC f gs z J (fun j => c⁻¹ * lam j) := by
  have hcne : c ≠ 0 := ne_of_gt hc
  have hnorm : polyL1Norm (C c * f) = c * polyL1Norm f := polyL1Norm_C_mul hc f
  have hlag : lagrangian (C c * f) gs J lam =
      C c * lagrangian f gs J (fun j => c⁻¹ * lam j) :=
    lagrangian_C_mul hc f gs J lam
  unfold betaSOSC
  apply congr_arg sInf
  ext r
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun w => and_congr_right fun _ => and_congr_right fun _ => ?_
  have hdiv : hessQuad (lagrangian (C c * f) gs J lam) z w / polyL1Norm (C c * f) =
      hessQuad (lagrangian f gs J (fun j => c⁻¹ * lam j)) z w / polyL1Norm f := by
    rw [hlag, hessQuad_C_mul, hnorm, mul_div_mul_left _ _ hcne]
  rw [hdiv]

theorem bhcMarginEReal_C_mul {c : ℝ} (hc : 0 < c) (f : Poly2) (gs : List Poly2) :
    bhcMarginEReal (C c * f) gs = bhcMarginEReal f gs := by
  have hcne : c ≠ 0 := ne_of_gt hc
  have hpair : ∀ z J lam, betaPair (C c * f) gs z J lam =
      betaPair f gs z J (fun j => c⁻¹ * lam j) := fun z J lam => by
    unfold betaPair
    rw [betaSC_C_mul hc, betaSOSC_C_mul hc]
  have hpoint : ∀ z, bhcPointMargin (C c * f) gs z = bhcPointMargin f gs z := by
    intro z
    unfold bhcPointMargin
    have hex : (∃ J lam, IsAdmissibleWith (C c * f) gs z J lam) ↔
        (∃ J lam, IsAdmissibleWith f gs z J lam) := by
      constructor
      · rintro ⟨J, lam, h⟩
        exact ⟨J, fun j => c⁻¹ * lam j, (isAdmissibleWith_C_mul_iff hc f gs z J lam).mp h⟩
      · rintro ⟨J, lam, h⟩
        refine ⟨J, fun j => c * lam j, (isAdmissibleWith_C_mul_iff hc f gs z J _).mpr ?_⟩
        have hfun : (fun j => c⁻¹ * (c * lam j)) = lam := by
          ext j; exact inv_mul_cancel_left₀ hcne _
        rwa [hfun]
    by_cases hE : ∃ J lam, IsAdmissibleWith f gs z J lam
    · simp only [hex.mpr hE, hE, ↓reduceIte]
      congr 1; ext r; simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨J, lam, h, rfl⟩
        exact ⟨J, fun j => c⁻¹ * lam j, (isAdmissibleWith_C_mul_iff hc f gs z J lam).mp h,
          hpair z J lam⟩
      · rintro ⟨J, lam, h, rfl⟩
        have hfun : (fun j => c⁻¹ * (c * lam j)) = lam := by
          ext j; exact inv_mul_cancel_left₀ hcne _
        refine ⟨J, fun j => c * lam j,
          (isAdmissibleWith_C_mul_iff hc f gs z J _).mpr (by rwa [hfun]), ?_⟩
        rw [hpair, hfun]
    · have hE' : ¬ (∃ J lam, IsAdmissibleWith (C c * f) gs z J lam) := fun h => hE (hex.mp h)
      simp only [hE', hE, ↓reduceIte]
  unfold bhcMarginEReal
  congr 1; congr 1; ext r
  simp only [Set.mem_ofPred_eq, zeroSet_C_mul hc]
  exact exists_congr fun z => and_congr_right fun _ => by rw [hpoint z]

theorem bhcCond_C_mul {c : ℝ} (hc : 0 < c) (f : Poly2) (gs : List Poly2) :
    bhcCond (C c * f) gs = bhcCond f gs := by
  simp only [bhcCond, bhcMargin, bhcMarginEReal_C_mul hc]

theorem betaLICQ_empty (gs : List Poly2) (z : Fin 2 → ℝ) :
    betaLICQ gs z ∅ = ⊤ := by
  unfold betaLICQ
  have hemp : { r : EReal | ∃ u : Fin gs.length → ℝ,
      (∑ j ∈ (∅ : Finset (Fin gs.length)), u j ^ 2 = 1) ∧
      r = (Real.sqrt (norm2Sq fun k => ∑ j ∈ (∅ : Finset (Fin gs.length)),
        u j * grad2 (gs.get j) z k) : EReal) } = ∅ := by
    ext r; simp
  rw [hemp, sInf_empty]

theorem betaSC_empty (f : Poly2) (gs : List Poly2) (lam : Fin gs.length → ℝ) :
    betaSC f gs ∅ lam = ⊤ := by
  unfold betaSC
  have hemp : { r : EReal | ∃ j ∈ (∅ : Finset (Fin gs.length)),
      r = ((lam j / polyL1Norm f : ℝ) : EReal) } = ∅ := by
    ext r; simp
  rw [hemp, sInf_empty]

theorem sInf_ereal_eq_coe {S : Set EReal} {b : ℝ}
    (hmem : (b : EReal) ∈ S) (hlb : ∀ r ∈ S, (b : EReal) ≤ r) :
    sInf S = (b : EReal) :=
  le_antisymm (sInf_le hmem) (le_sInf hlb)

end BHCHelpers

end PutinarDegree

end
