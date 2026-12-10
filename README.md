# Quantitative Degree Bounds and Exact Moment-SOS Relaxations in Putinar's Positivstellensatz

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean-toolchain)
[![Mathlib4 v4.36.0](https://img.shields.io/badge/Mathlib4-v4.36.0-informational)](lake-manifest.json)
[![Kernel: 0 sorry | standard axioms](https://img.shields.io/badge/Kernel-0%20sorry%20%7C%20standard%20axioms-brightgreen)](scripts/check_axioms.lean)
[![Human Audit: Statement.lean (509 lines)](https://img.shields.io/badge/Human%20Audit-Statement.lean%20(509%20lines)-blueviolet)](PutinarDegree/Statement.lean)
[![Verify CI](https://github.com/kpcpark/putinar-degree-bounds/actions/workflows/verify.yml/badge.svg)](https://github.com/kpcpark/putinar-degree-bounds/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25052676.svg)](https://doi.org/10.5281/zenodo.25052676)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Formally verified in **Lean 4.36.0 + Mathlib4** (`11,070` lines across `12` strictly acyclic declaration modules plus `23`-line zero-declaration thin root barrel `PutinarDegree.lean` = `11,093` total lines in independent namespace `PutinarDegree`; `287` source theorems / `300` non-internal kernel theorems / `1,132` total kernel declarations; `0` `sorry` placeholders, `0` custom axioms, `0` `native_decide`, `0` `maxHeartbeats` overrides, `0` non-module-system warnings; fail-closed `scripts/check_axioms.lean` with Tier 0 `.olean` isolation on `PutinarDegree.Statement`, Tier 1a/1b computability audit on `19` exported computable definitions under standard three axioms, Tier 2 audit on `69` principal theorems across all `11` proof modules strictly inside `[propext, Classical.choice, Quot.sound]`, Tier 3 compiler-override & `unsafe` source guard across all `13` exported `.lean` files, machine-checked `scripts/specification_checks.lean`, and required sequential `lake env leanchecker -v` `.olean` replay) paired with a **proof-free human-auditable specification [`PutinarDegree/Statement.lean`](PutinarDegree/Statement.lean) (`509` lines, 5 explicit Mathlib-only imports; mapped 1:1 to `arXiv:2612.07255v1` in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md))**, a **pure Python 3.10+ standard-library** exact verification suite (`verify/verify_putinar_degree.py` & `verify/test_verify.py`, `max_abs_error = 0`), a self-contained full-proof manuscript (`paper/Main.tex`), and structured project metadata (`formalization.yaml`).

> **Quantitative Degree Bounds and Exact Moment-SOS Relaxations in Putinar's Positivstellensatz**
> Yoon-Jong Lee (2026)
> Resolving core open conjectures and moment-SOS benchmarks of Lorenzo Baldi and Michal Kočvara, *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*, [`arXiv:2612.07255v1`](https://arxiv.org/abs/2612.07255) (`[math.OC]`, cross `math.AG`, `math.NA`, 4 Dec 2026, `DOI: 10.48550/arXiv.2612.07255`).

- **Zenodo Archive (Concept DOI, all versions):** [`10.5281/zenodo.25052676`](https://doi.org/10.5281/zenodo.25052676)
- **Zenodo Version DOI (`v1.0.0`):** [`10.5281/zenodo.25052677`](https://doi.org/10.5281/zenodo.25052677)
- **Repository:** [`kpcpark/putinar-degree-bounds`](https://github.com/kpcpark/putinar-degree-bounds)
- **Manuscript:** [`paper/Main.pdf`](paper/Main.pdf) ([`paper/Main.tex`](paper/Main.tex))
- **Proof-free specification & audit map:** [`PutinarDegree/Statement.lean`](PutinarDegree/Statement.lean) · [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)
- **Formalization metadata:** [`formalization.yaml`](formalization.yaml)

---

## What a Human Must Check

Machine checking guarantees that every derivation obeys Lean 4's kernel rules, but human inspection is essential to confirm that the formal definitions match the real-algebraic, moment-SOS, and boundary Hessian conditioning conventions of `arXiv:2612.07255v1`. Inspect the single proof-free file **[`PutinarDegree/Statement.lean`](PutinarDegree/Statement.lean)** (`509` lines) together with **[`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)** (notation table, three-column boundary sheet, specification sanity checks, mutation audit table, and implicit conventions):

1. **Zero proof code & Mathlib-only isolation (Tier 0 `.olean` check):** `PutinarDegree/Statement.lean` declares `5` explicit `import Mathlib.*` lines (`L1–L5`; `7` direct header imports including Lean 4's `2` implicit `Init` entries), `0` local imports (`3,384` transitive external/toolchain module entries, `0` other `PutinarDegree.*` modules), `0` user `theorem`/`lemma`/`example`/`by` proofs (`20` Lean 4 compiler-auxiliary lemmas filtered by `isCompilerAuxName`), and `66` non-internal / `86` total kernel declarations.
2. **Model fidelity (`arXiv:2612.07255v1` pp. 4–10, 12–13, 17–24):** Bivariate real polynomials `Poly2 := MvPolynomial (Fin 2) ℝ`, total-degree truncated quadratic module `InTruncQM`, non-vacuous direct upper/lower degree bounds (avoiding `Nat.sInf ∅ = 0`), primal/dual moment-SOS bounds `fSos`/`fMom` bundled in `ExactRelaxationValue`, and first-principles `bhcMargin`/`bhcCond` computed directly from formal partial derivatives (`MvPolynomial.pderiv`), variational $`\sigma_{\min}(A_J)`$, KKT multipliers, Rayleigh-Ritz $`\lambda_{\min}(H_J)`$, and `EReal` empty-set infima $`+\infty`$.
3. **Fail-closed kernel, computability & source audit (`scripts/check_axioms.lean`):**
   - **Compile-time specification locks:** definitional equality between `putinarDegree_headline` (`PutinarDegree/Master.lean`) + all 5 sub-specification theorems and the `: Prop` specs in `PutinarDegree/Statement.lean`.
   - **Tier 0:** standalone `.olean` isolation of `PutinarDegree.Statement` (`trustLevel := 0, loadExts := false`).
   - **Tier 1a (`19` defs) & Tier 1b (`0` discrete defs):** all `19` exported computable definitions (`dot2`, `norm2Sq`, `semialgSet`, `zeroSet`, `IsSOS`, `InTruncQM`, `InTruncQMNoSig0`, `DualCone`, `ExactRelaxationValue`, `IsAdmissibleWith`, `IsSOS1`, and the `8` specification predicates) verified `!isNoncomputable && !isUnsafe` inside `[propext, Classical.choice, Quot.sound]`.
   - **Tier 2 (`69` theorems):** all `6` headline theorems in `PutinarDegree/Master.lean` plus `63` principal theorems spanning all `11` proof modules strictly inside `[propext, Classical.choice, Quot.sound]` with `!isUnsafe`.
   - **Tier 3 (`13` `.lean` files):** strips comments/strings/raw strings/char literals and rejects `unsafe`, `implemented_by`, `csimp`, and attribute `implemented_by`/`extern`/`csimp` (enforced in both `scripts/check_axioms.lean` and `.github/workflows/verify.yml`), followed by `scripts/specification_checks.lean` and required sequential `lake env leanchecker -v` `.olean` replay.

---

## 1. Summary of Main Results

| Result | Scope & Exact Statement | Lean Spec Theorem |
| :--- | :--- | :--- |
| **Main Theorem 1 (Singular Minimizers `(P1)` & `(P2)`, Eq. (7))** | For **every** integer $`\omega \ge 2`$, both `(P1)` and `(P2)` have zero duality gap and exact closed form $`f_{\mathrm{sos},\omega} = f_{\mathrm{mom},\omega} = -\frac{1}{(2\omega - 3)(2\omega - 1)}`$, proved via complex trigonometric primal SOS polynomials $`Q_\omega, P_\omega`$ and a positive Lagrange-orthogonal dual measure supported on the $`\omega`$ real roots of $`A_\omega(x) = (1 - x)P_\omega(x)`$. *(Stengle `(P3)` proved in Henrion 2026 is explicitly excluded.)* | `mainTheorem1` (`Master.lean` / `P1P2.lean`) |
| **Main Theorem 2 (LICQ Degeneration `(P14)`, Conjecture 3 Complete Resolution)** | For **every** $`\varepsilon \in (0, 1/2]`$ and $`m = \lceil 2/\sqrt{\varepsilon} \rceil`$: explicit upper bound `InTruncQM (4 * m)` ($`4m \le \frac{8}{\sqrt{\varepsilon}} + 4`$), universal lower bound $`d \ge \frac{1}{3\sqrt{\varepsilon}} + 4`$ across all even and odd $`d`$ via Chebyshev extremal growth, and exact first-principles $`\kappa_{\mathrm{BHC}} \in [\frac{\sqrt{2}}{3}\varepsilon^{-2}, \frac{2}{3}\varepsilon^{-2}]`$, establishing $`\operatorname{sosdeg} = \Theta(\kappa_{\mathrm{BHC}}^{1/4})`$ (**exact optimality of $`a = 1/4`$ in Conjecture 3**) | `mainTheorem2` (`Master.lean` / `P14.lean`) |
| **Main Theorem 3 (All 6 SOSC Families `(P10a-c)`/`(P11a-c)` & SC `(P13)` Zero-Log)** | **(3A)** Unified $`k = 1`$ worst-case SOS + 1-line Robinson-to-Motzkin reduction + disk-to-square lift prove $`O(\varepsilon^{-1}) = O(\kappa_{\mathrm{BHC}}^{1/4})`$ degree bounds, exact $`\kappa_M, \kappa_R`$, and Gram-compactness unboundedness `∀ d, ∃ ε ∈ (0, 1/2], ¬ InTruncQM d` across all 6 SOSC families (scaled and unnormalized). **(3B)** Exact bivariate identity + odd-degree Lukács on $`[0, \sqrt{2}]`$ prove zero-logarithm $`4 \max(3, \lceil 3/(4\sqrt{\varepsilon})\rceil) \le \frac{3}{\sqrt{\varepsilon}} + 12 \le 2\sqrt{\kappa_{\mathrm{BHC}}} + 12`$ and $`\kappa_{\mathrm{BHC}} = (3 + 2\varepsilon)/\varepsilon`$ on `(P13)` for all $`\varepsilon \in (0, 1]`$ | `mainTheorem3` (`Master.lean` / `MotzkinRobinson*.lean` / `P13.lean`) |
| **Main Theorem 4 (Netzer `(P12)` Lower Bound & Transverse `(P5)`/`(P6)`)** | **(4A)** Exact $`\kappa_{\mathrm{BHC}} = \varepsilon^{-3}`$ on $`(0, 1/2]`$ and lower bound $`d \ge \frac{1}{2\sqrt{2}\sqrt{\varepsilon}} + 3 = \Omega(\kappa_{\mathrm{BHC}}^{1/6})`$ on $`(0, 1/6]`$ for `(P12)`. **(4B)** Universal $`k \ge 2`$ $`\sigma_0 = 0`$ structural lift `(P5, k) → (P6, 2k - 1)` with factor $`1/4`$; exact $`\mathbb{Q}(\sqrt{2})`$ primal + $`LDL^\top`$ dual certification for `(P5)` $`\omega = 2`$ (Eq. (9)) and `(P6)` $`\omega = 3`$ (Eq. (10)); and exact 9-moment rational strictly-PD dual proving $`f_{\mathrm{sos},4}^{(P6)} \le f_{\mathrm{mom},4}^{(P6)} \le -\frac{210177}{142281685} < \mathrm{p6Eq10EvenVal}(4)`$, **confirming Baldi and Kočvara's empirical $`\omega \ge 8`$ caveat** | `mainTheorem4` (`Master.lean` / `P12AndTransverse.lean` / `TransverseDual.lean`) |
| **Non-Vacuity (`NV1`–`NV5`)** | Universal `-1 ∉ Q_d` across all `10` feasible benchmark sets plus concrete evaluations for `(P1)`/`(P2)`, `(P14)`, `(P10a)`/`(P11a)`/`(P13)`, and `(P5)`/`(P6)` | `nonVacuity` (`Master.lean`) |

---

## 2. Lean-vs-Prose & Transparency Boundaries

Full details are tabulated in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) §5:

- **Stengle `(P3)` separation:** Problem 3 (`Eq. (8)`) was already solved by Didier Henrion (`arXiv:2512.19141`, *Open J. Math. Optim.* 7 (2026), `doi:10.5802/ojmo.53`) and is explicitly excluded from novelty claims.
- **`(P6)` even-order `ω = 4` framing:** The strict separation `fMom gP6 fP6 4 ≤ -210177/142281685 < p6Eq10EvenVal 4` is **not** a disproof of Eq. (10); it is the first rigorous proof confirming Baldi and Kočvara's empirical observation (p. 13 of `arXiv:2612.07255v1`) that the even-order branch of Eq. (10) holds only for $`\omega \ge 8`$.
- **Explicit non-asymptotic bounds:** Every asymptotic `Θ`/`O`/`Ω` statement in prose summarizes an explicit, constant-tracked non-asymptotic inequality proved in `PutinarDegree/Statement.lean`.

---

## 3. Standalone Python Verification Suite & Exploratory Solver Disclosure

The standalone verifier in [`verify/verify_putinar_degree.py`](verify/verify_putinar_degree.py) (`verify/test_verify.py`, `9` pytest tests, ~1.2s) uses **100% Python 3.10+ standard library only** (`fractions.Fraction`, exact `QSqrt2`, Sturm root counting, and exact $`LDL^\top`$, `max_abs_error = "0"`; `pytest` is used solely as the optional test runner; see [`verify/requirements.txt`](verify/requirements.txt)).

- **Exploratory solver disclosure:** During preliminary hypothesis discovery (not shipped as proof evidence), heuristic numerical diagnostics using `clarabel`, `mpmath`, `numpy`, `scipy`, and `sympy` were used to explore candidate degrees and dual moment tables prior to exact symbolic derivation. No mathematical claim depends on any numerical solver: every check in `verify/verify_putinar_degree.py` is 100% pure-stdlib exact arithmetic (`max_abs_error = 0`), and every theorem in the paper is proved in the Lean 4.36.0 kernel.

---

## 4. Open Boundaries Preserved

The following four problems from `arXiv:2612.07255v1` remain **open** and are not claimed:

1. **Conjecture 1 (`conj:qualitative`):** Establishing a general qualitative or quantitative uniform degree bound $`\Phi_{\mathbf{g}}(d, M, N, \rho^{-1}, \gamma^{-1}, \kappa)`$ for arbitrary dimension $`n`$ and general Archimedean constraints $`\mathbf{g}`$.
2. **Matching lower bounds for `(P10)`/`(P11)`/`(P13)` and tightening `(P12)`:** Proving matching $`\Omega(\varepsilon^{-1})`$ lower bounds for Motzkin/Robinson, $`\Omega(\varepsilon^{-1/2})`$ for `(P13)`, and tightening `(P12)` from our $`\Omega(\varepsilon^{-1/2}) = \Omega(\kappa_{\mathrm{BHC}}^{1/6})`$ to the conjectured $`\Theta(\varepsilon^{-1}) = \Theta(\kappa_{\mathrm{BHC}}^{1/3})`$ ($`a = 1/3`$).
3. **Closed forms for all $`\omega`$ in `(P5)` Eq. (9) and `(P6)` Eq. (10), and general Conjecture 2 lower bound:** Proving Eq. (9) for all $`\omega \ge 3`$, proving Eq. (10) for all odd $`\omega`$ and even $`\omega \ge 8`$ (including explaining the $`\omega = 6 \to 8`$ regime transition), and proving the general transverse-intersection lower bound $`\Omega(\varepsilon^{-1/4})`$.
4. **Problem 9 (`Eq. (11)`):** Proving geometric convergence on the singleton feasible set and the exact asymptotic convergence factor $`r_\infty = (3 + 2\sqrt{2})/1600`$.

---

## 5. Repository Layout

```text
putinar-degree-bounds/
├── PutinarDegree.lean                      # Thin 0-declaration root barrel (23 lines)
├── PutinarDegree/
│   ├── Statement.lean                      # Proof-free Mathlib-only spec (509L, 0 user thms)
│   ├── Base.lean                           # Cone algebra, degree theory, weak duality, BHC scaling (1,007L)
│   ├── Lukacs.lean                         # Univariate SOS & Lukacs on [-1,1], [0,1], [0,sqrt(2)] (941L)
│   ├── Chebyshev.lean                      # T_n/U_n bounds, extremal growth, u cot u & tanh (652L)
│   ├── P1P2.lean                           # Main Thm 1: P1/P2 Eq. (7) all omega >= 2 & NV2 (1,500L)
│   ├── P14.lean                            # Main Thm 2: P14 LICQ two-sided Theta(kappa^{1/4}) & NV3 (977L)
│   ├── MotzkinRobinsonUpper.lean           # Main Thm 3A: k=1 SOS, Robinson reduction, 6-family upper (810L)
│   ├── MotzkinRobinson.lean                # Main Thm 3A: exact kappa_M/kappa_R, unboundedness & NV4 (1,466L)
│   ├── P13.lean                            # Main Thm 3B: P13 zero-log O(kappa^{1/2}), exact kappa & NV4 (816L)
│   ├── P12AndTransverse.lean               # Main Thm 4A (P12) + 4B (P5->P6 lift & P5 w=2) (1,253L)
│   ├── TransverseDual.lean                 # Main Thm 4B: P6 w=3 Q(sqrt(2)) & P6 w=4 separation & NV5 (1,056L)
│   └── Master.lean                         # All 6 headline specs & master theorem (83L)
├── scripts/
│   ├── check_axioms.lean                   # Fail-closed Tier 0 / 1a / 1b / 2 / 3 audit
│   └── specification_checks.lean           # Machine-checked SpecSanity & edge-case checks
├── verify/
│   ├── verify_putinar_degree.py            # Pure-stdlib exact Fraction/Q(sqrt(2)) verifier (max_abs_error = 0)
│   ├── test_verify.py                      # 9 pytest verification checks (~1.2s)
│   └── requirements.txt                    # Zero external runtime dependencies
├── paper/
│   ├── Main.tex                            # Self-contained full-proof manuscript
│   └── Main.pdf                            # Compiled manuscript (pdflatex 3-pass, 0 warnings)
├── .github/workflows/verify.yml            # Serial build, check_axioms, spec_checks, leanchecker, pytest
├── formalization.yaml                      # Mathlib-initiative v0.4 formalization metadata
├── REVIEW_GUIDE.md                         # Notation, 3-col boundary sheet, SpecSanity, checksums
├── CITATION.cff                            # Machine-readable citation metadata
├── lakefile.toml / lake-manifest.json / lean-toolchain
└── LICENSE                                 # MIT License
```

---

## AI-Assistance and Methodology Disclosure

In the spirit of full scientific transparency, proof exploration, exact Python verification coding, Lean 4 formalization, and manuscript drafting were predominantly AI-assisted using Google Antigravity under the author's direction. The human author directed problem selection, soundness constraints, line-by-line auditing of formal specifications against the rendered PDF of `arXiv:2612.07255v1` (and cited references), prior-art attribution, and explicit preservation of Lean-vs-prose and open-problem boundaries. All mathematical claims are independently machine-checked by the Lean 4.36.0 kernel against pinned Mathlib4 `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) without `sorry`, custom axioms, or compiler-override hooks.

---

## License & Contact

Released under the [MIT License](LICENSE).

Open to research collaboration, specification reviews, and formal-verification inquiries: kpclee22@gmail.com | ORCID: https://orcid.org/0009-0003-8085-8815
