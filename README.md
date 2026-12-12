# Quantitative Degree Bounds and Exact Moment-SOS Relaxations in Putinar's Positivstellensatz

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean-toolchain)
[![Mathlib4 v4.36.0](https://img.shields.io/badge/Mathlib4-v4.36.0-informational)](lake-manifest.json)
[![Kernel: 0 sorry | standard axioms](https://img.shields.io/badge/Kernel-0%20sorry%20%7C%20standard%20axioms-brightgreen)](scripts/check_axioms.lean)
[![Palomar Challenge: 225 lines (Mathlib-only)](https://img.shields.io/badge/Palomar%20Challenge-225%20lines%20(Mathlib--only)-blueviolet)](Challenge.lean)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25052676.svg)](https://doi.org/10.5281/zenodo.25052676)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

> **Quantitative Degree Bounds and Exact Moment-SOS Relaxations in Putinar's Positivstellensatz**
> Yoon-Jong Lee (2026) — Resolving core open conjectures and moment-SOS benchmarks of Lorenzo Baldi and Michal Kočvara, *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*, [`arXiv:2612.07255v1`](https://arxiv.org/abs/2612.07255) (`[math.OC]`, cross `math.AG`, `math.NA`, 4 Dec 2026).

- **Palomar Entry Surface (`palomar` branch):** [`Challenge.lean`](Challenge.lean) (`225` lines, `5` explicit Mathlib-only imports, `4` selected universal compared theorems) · [`Solution.lean`](Solution.lean) · [`comparator.json`](comparator.json) · [`formalization.yaml`](formalization.yaml)
- **Full Repository Development:** `12` acyclic Lean 4.36.0 `module` files in [`PutinarDegree/`](PutinarDegree/) (`11,142` lines + `25`-line zero-declaration thin root barrel `PutinarDegree.lean` = `11,167` lines; `287` source / `300` kernel theorems; `0` `sorry`, `0` custom axioms, `0` `native_decide`, `0` `maxHeartbeats`), fail-closed audit scripts (`scripts/check_axioms.lean`, `scripts/specification_checks.lean`), pure-stdlib exact Python verifier (`verify/`), and full manuscript ([`paper/Main.tex`](paper/Main.tex) / [`paper/Main.pdf`](paper/Main.pdf)).
- **Archival Release (`main` / `v1.0.0`, preserved immutable):** Zenodo Concept DOI [`10.5281/zenodo.25052676`](https://doi.org/10.5281/zenodo.25052676) · Version DOI `v1.0.0` [`10.5281/zenodo.25052677`](https://doi.org/10.5281/zenodo.25052677).

---

## 1. Research Motivation, Literature Context & Audience

Understanding the quantitative rate of convergence of the **Lasserre moment-SOS hierarchy** and the **Putinar sum-of-squares degree** $\operatorname{sosdeg}_{\mathbf{g}}(f)$ under boundary degeneracy is a central problem in real algebraic geometry and polynomial optimization (Marshall 2006; Nie–Schweighofer 2007; Baldi–Mourrain 2023; Henrion–Le Franc–Magron 2025; Blomenhofer et al. `arXiv:2610.24638`). In *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming* (`arXiv:2612.07255v1`), Lorenzo Baldi and Michal Kočvara used high-precision SDP to formulate quantitative conjectures for singular cusp minimizers (`P1`–`P2`, Eq. (7); Stengle `P3` was separately resolved by Henrion 2026, `arXiv:2512.19141`, and is explicitly excluded here) and introduced the **Boundary Hessian Condition (BHC)** number $\kappa_{\mathrm{BHC}}$ (Definition 1) governing how $\operatorname{sosdeg}$ scales as LICQ, SOSC, or strict complementarity (SC) degenerates (`Conjecture 3`, Problems `P10`–`P14`).

These results are directly relevant to researchers in **polynomial optimization and semidefinite programming (`math.OC`, `90C22`, `90C23`)**, **real algebraic geometry (`math.AG`, `14P10`, `13J30`)**, **symbolic computation (`cs.SC`)**, and **formal verification**.

---

## 2. Palomar Compared Theorems (`Challenge.lean` & `comparator.json`)

To keep the trusted human-audit surface concise (`225` lines, `15,310` bytes, `5` explicit Mathlib-only imports), [`Challenge.lean`](Challenge.lean) and [`comparator.json`](comparator.json) expose **4 selected universal headline theorems** developed in the accompanying work across two focused result groups, proved verbatim by [`Solution.lean`](Solution.lean):

| # | Compared Declaration (`PutinarDegree.*`) | Exact Statement & Proof Mechanism | Proving Module |
| :-: | :--- | :--- | :--- |
| 1 | `mainTheorem1` | **Singular Minimizers `(P1)` & `(P2)`, Eq. (7) (`∀ ω ≥ 2`):** Exact zero-gap moment-SOS value `f_{sos,ω} = f_{mom,ω} = -1 / ((2ω - 3)(2ω - 1))` (`ExactRelaxationValue`), proved via complex trigonometric primal SOS polynomials `Q_ω, P_ω` and a positive Lagrange-orthogonal dual measure supported on the `ω` real roots of `(1 - x) P_ω(x)` | `PutinarDegree.Master` (`P1P2`) |
| 2 | `mainTheorem2` | **LICQ Degeneration `(P14)`, Two-Sided Conjecture 3 Bounds (`∀ ε ∈ (0, 1/2]`):** Explicit upper bound `InTruncQM (4m)` (`m = ⌈2/√ε⌉`, `4m ≤ 8/√ε + 4`, `4m ≤ 10 κ_BHC^{1/4} + 4`) via Lukács/Chebyshev SOS, paired with the separate universal even-and-odd lower bound `∀ d, InTruncQM d → 1/(3√ε) + 4 ≤ d ∧ (1/3) κ_BHC^{1/4} + 4 ≤ d` via Chebyshev extremal growth on `y = 0` — yielding two-sided bounds on the minimum degree `1/(3√ε) + 4 ≤ sosdeg ≤ 4m ≤ 8/√ε + 4` and `(1/3) κ_BHC^{1/4} + 4 ≤ sosdeg ≤ 4m ≤ 10 κ_BHC^{1/4} + 4`; exact first-principles margin `bhcMargin = √((2 + 9ε⁴ - √(4 + 81ε⁸)) / 2)` (`≤ 1`) and condition number `bhcCond = √((2 + 9ε⁴ + √(4 + 81ε⁸)) / (18ε⁴)) ∈ [√2/(3ε²), 2/(3ε²)]` | `PutinarDegree.Master` (`P14`) |
| 3 | `mainTheorem3A_proved` | **All 6 Motzkin/Robinson SOSC Families `(P10a-c)` & `(P11a-c)` (`∀ ε ∈ (0, 1/2]`):** Unified `k = 1` worst-case SOS, 1-line Robinson-to-Motzkin reduction, and disk-to-square lift prove zero-log `O(ε⁻¹) = O(κ_BHC^{1/4})` upper bounds for both scaled (`f^{(ε)}`) and unnormalized (`M^{(ε)}`, `R^{(ε)}`) families, exact first-principles `κ_M` / `κ_R`, and rigorous Gram-compactness unboundedness `∀ d, ∃ ε ∈ (0, 1/2], ¬ InTruncQM d` across all 6 families | `PutinarDegree.MotzkinRobinson` (`MotzkinRobinsonUpper`) |
| 4 | `mainTheorem3B_proved` | **SC Degeneration `(P13)` (`∀ ε ∈ (0, 1]`):** Exact bivariate identity + odd-degree Lukács on `[0, √2]` prove zero-logarithm `InTruncQM (4 * max 3 ⌈3/(4√ε)⌉)` (`≤ 3/√ε + 12 ≤ 2 √κ_BHC + 12`) and exact first-principles `bhcMargin = ε/(3 + 2ε)`, `bhcCond = (3 + 2ε)/ε` | `PutinarDegree.P13` |

### Exact Modeling, Source-Role & Priority Notes

- **Direct source role & priority qualification:** Baldi and Kočvara (`arXiv:2612.07255v1`) directly supply the conjectured Eq. (7) closed-form formula, the benchmark polynomial optimization families (`P1`–`P2`, `P10`–`P14`), Conjecture 3, and the first-principles Boundary Hessian Condition (`β_BHC` / `κ_BHC`, Definition 1), while this project supplies the analytical and Lean 4 proofs. Beyond separating the cited related works (Henrion 2026 `arXiv:2512.19141` for `P3`, Marshall 2006, Nie–Schweighofer 2007, Baldi–Mourrain 2023, Henrion–Le Franc–Magron 2025, Blomenhofer et al. `arXiv:2610.24638`), no exhaustive search of the wider real-algebra or polynomial-optimization literature was conducted; accordingly, global priority relative to the broader literature is not claimed and remains unknown (archival `paper/Main.tex` is preserved verbatim from immutable `v1.0.0`, and any priority phrasing therein should be read subject to this qualification).

- **Zero `Nat.sInf ∅ = 0` vacuity:** Every upper bound is stated directly as `InTruncQM B gs f` (paired with `sosdeg gs f ≤ B`), and every lower bound as `∀ d, InTruncQM d gs f → L ≤ d`. Every exact relaxation value bundles `ExactRelaxationValue` (primal membership, dual functional attainment in `DualCone`, `BddAbove`/`BddBelow`/`Nonempty`, and `fSos = fMom = v`).
- **First-principles BHC conditioning:** `bhcMargin` and `bhcCond` are defined directly from `MvPolynomial.pderiv` gradients/Hessians, variational `σ_min(A_J)`, KKT multipliers `λ_j > 0`, Rayleigh–Ritz `λ_min(H_J)`, and `EReal` empty-set infima `= +∞` (`max_∅ = 0`), matching Definition 1 of `arXiv:2612.07255v1` verbatim.
- **Stengle `(P3)` separation:** Problem 3 (`Eq. (8)`) was already solved by Didier Henrion (`arXiv:2512.19141`, *Open J. Math. Optim.* 7 (2026), `doi:10.5802/ojmo.53`) and is explicitly excluded from novelty claims.

---

## 3. Full Repository Results Outside `comparator.json`

Beyond the 4 compared declarations in `Challenge.lean`, the full 12-module repository (`PutinarDegree/Statement.lean` + `PutinarDegree/Master.lean`) also formally proves (with zero `sorry` and standard axioms only):

- **Main Theorem 4A — Netzer `(P12)` (`P12AndTransverse.lean`):** Exact first-principles `κ_BHC = ε⁻³` on `(0, 1/2]` and lower bound `d ≥ 1 / (2 √2 √ε) + 3 = Ω(κ_BHC^{1/6})` on `(0, 1/6]`.
- **Main Theorem 4B — Transverse Intersections `(P5)` & `(P6)` (`P12AndTransverse.lean`, `TransverseDual.lean`):** All-`k ≥ 2` `σ₀ = 0` structural lift `(P5, k) → (P6, 2k - 1)` with factor `1/4`; exact `ℚ(√2)` primal + `LDLᵀ` dual certifications for `(P5)` `ω = 2` (Eq. (9)) and `(P6)` `ω = 3` (Eq. (10)); and exact 9-moment rational strictly-PD dual proving `fSos ≤ fMom ≤ -210177/142281685 < p6Eq10EvenVal 4`, confirming Baldi–Kočvara's empirical `ω ≥ 8` caveat on p. 13.
- **Non-Vacuity (`NV1`–`NV5`):** Universal `-1 ∉ Q_d` across all 10 feasible benchmark sets plus concrete evaluations.

---

## 4. Standalone Python Verification Suite & Exploratory Solver Disclosure

The standalone verifier in [`verify/verify_putinar_degree.py`](verify/verify_putinar_degree.py) (`verify/test_verify.py`, `9` pytest tests, ~1.2s) uses **100% Python 3.10+ standard library only** (`fractions.Fraction`, exact `QSqrt2`, Sturm root counting, and exact $`LDL^\top`$, `max_abs_error = "0"`; `pytest` is used solely as the optional test runner; see [`verify/requirements.txt`](verify/requirements.txt)).

- **Exploratory solver disclosure:** During preliminary hypothesis discovery (not shipped as proof evidence), heuristic numerical diagnostics using `clarabel`, `mpmath`, `numpy`, `scipy`, and `sympy` were used to explore candidate degrees and dual moment tables prior to exact symbolic derivation.

---

## 5. Open Boundaries Preserved

The following four problems from `arXiv:2612.07255v1` remain **open** and are not claimed:

1. **Conjecture 1 (`conj:qualitative`):** General qualitative or quantitative uniform degree bound $`\Phi_{\mathbf{g}}`$ for arbitrary dimension $`n`$.
2. **Matching lower bounds for `(P10)`/`(P11)`/`(P13)` and tightening `(P12)`:** Proving matching $`\Omega(\varepsilon^{-1})`$ for Motzkin/Robinson, $`\Omega(\varepsilon^{-1/2})`$ for `(P13)`, and tightening `(P12)` from $`\Omega(\kappa_{\mathrm{BHC}}^{1/6})`$ to $`\Theta(\kappa_{\mathrm{BHC}}^{1/3})`$.
3. **Closed forms for all $`\omega`$ in `(P5)` Eq. (9) and `(P6)` Eq. (10), and general Conjecture 2 lower bound $`\Omega(\varepsilon^{-1/4})`$.**
4. **Problem 9 (`Eq. (11)`):** Proving geometric convergence and the exact asymptotic convergence factor $`r_\infty = (3 + 2\sqrt{2})/1600`$.

---

## 6. Repository Layout (`palomar` Branch)

```text
putinar-degree-bounds/
├── Challenge.lean                          # Palomar Mathlib-only Challenge (225L, 4 compared thms)
├── Solution.lean                           # Palomar Solution re-exporting PutinarDegree (10L)
├── comparator.json                         # Comparator config (4 selected universal theorems, enable_nanoda)
├── PutinarDegree.lean                      # Thin 0-declaration root barrel (25L)
├── PutinarDegree/                          # 12 acyclic Lean 4.36.0 module files (11,142L total)
│   ├── Statement.lean                      # Proof-free Mathlib-only full spec (515L, 0 user thms)
│   ├── Base.lean                           # Cone algebra, degree theory, weak duality, BHC scaling (1,013L)
│   ├── Lukacs.lean                         # Univariate SOS & Lukacs on [-1,1], [0,1], [0,sqrt(2)] (947L)
│   ├── Chebyshev.lean                      # T_n/U_n bounds, extremal growth, u cot u & tanh (658L)
│   ├── P1P2.lean                           # Main Thm 1: P1/P2 Eq. (7) all omega >= 2 & NV2 (1,506L)
│   ├── P14.lean                            # Main Thm 2: P14 LICQ two-sided Theta(kappa^{1/4}) & NV3 (983L)
│   ├── MotzkinRobinsonUpper.lean           # Main Thm 3A: k=1 SOS, Robinson reduction, 6-family upper (816L)
│   ├── MotzkinRobinson.lean                # Main Thm 3A: exact kappa_M/kappa_R, unboundedness & NV4 (1,472L)
│   ├── P13.lean                            # Main Thm 3B: P13 zero-log O(kappa^{1/2}), exact kappa & NV4 (822L)
│   ├── P12AndTransverse.lean               # Main Thm 4A (P12) + 4B (P5->P6 lift & P5 w=2) (1,259L)
│   ├── TransverseDual.lean                 # Main Thm 4B: P6 w=3 Q(sqrt(2)) & P6 w=4 separation & NV5 (1,062L)
│   └── Master.lean                         # All 6 headline specs & master theorem (89L)
├── scripts/
│   ├── check_axioms.lean                   # Fail-closed Tier 0 / 1a / 1b / 2 / 3 audit
│   └── specification_checks.lean           # Machine-checked SpecSanity & edge-case checks
├── verify/
│   ├── verify_putinar_degree.py            # Pure-stdlib exact Fraction/Q(sqrt(2)) verifier (max_abs_error = 0)
│   ├── test_verify.py                      # 9 pytest verification checks (~1.2s)
│   └── requirements.txt                    # Zero external runtime dependencies
├── paper/Main.{tex,pdf}                    # Archival v1.0.0 full-proof manuscript (immutable)
├── .github/workflows/
│   ├── verify.yml                          # Archival CI workflow (unchanged from main)
│   └── palomar-preflight.yml               # Official Palomar Mechanical Preflight workflow
├── formalization.yaml                      # Mathlib-initiative v0.4 formalization metadata
├── REVIEW_GUIDE.md                         # Notation, 3-col boundary sheet, SpecSanity, checksums
├── CITATION.cff / lakefile.toml / lake-manifest.json / lean-toolchain / LICENSE
```

---

## AI-Assistance and Methodology Disclosure

In the spirit of full scientific transparency, proof exploration, exact Python verification coding, Lean 4 formalization, and manuscript drafting were predominantly AI-assisted using Google Antigravity under the author's direction. The human author directed problem selection, soundness constraints, line-by-line auditing of formal specifications against the rendered PDF of `arXiv:2612.07255v1`, prior-art attribution, `Challenge.lean` selection, and explicit preservation of Lean-vs-prose and open-problem boundaries. All mathematical claims across the 12 declaration modules are independently machine-checked by the Lean 4.36.0 kernel (and sequential `lake env leanchecker -v` replay) against pinned Mathlib4 `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) without `sorry`, custom axioms, or compiler-override hooks; the 4 compared headline theorems in [`comparator.json`](comparator.json) are additionally verified via Palomar Comparator (`con-ron` and `NanoDa` replays configured in `.github/workflows/palomar-preflight.yml` and Palomar Registry).

---

## License & Contact

Released under the [MIT License](LICENSE).

Open to research collaboration, specification reviews, and formal-verification inquiries: kpclee22@gmail.com | ORCID: https://orcid.org/0009-0003-8085-8815
