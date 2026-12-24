# rv4: final review of the statements, the notebook, the README and the corrected paper

Read: the PDF of the paper in full (pages 1 to 33), `LinearStatisticsChallenge.lean` in full, `NOTEBOOK.md`, `README.md`, `blueprint/README.md`, `VENDORED.md`, pages 1 to 38 of `fixed/linear_statistics_fixed.pdf`. The proofs were not reviewed and the comparator was not run.
Checks: `scratch/rv4_num.py`, `scratch/rv4_num2.py` (numerics), `scratch/rv4_prop214.lean` (compiles without errors).

## Verdicts

1. **`LinearStatisticsChallenge.lean`: correct, one statement to strengthen.** No blocker. No contradictory hypothesis, harmful junk value or wrong constant found. All the numbered results of the paper are there, with the corrected constants. The Riemannian version of Proposition 2.14 is weaker than the paper (finding 1).
2. **`NOTEBOOK.md`: the mathematics of section 1 is right; small corrections.** Every claimed mistake that I recomputed is a real one. Some page and formula numbers are wrong, and 2.9 quotes a bound that is not the one proved.
3. **`README.md`: to be corrected.** The displayed Theorems 2.2 and 2.3 have the wrong normalization, two linked files do not exist, (17) is overstated, and the table lacks one part of Theorem 2.2.
4. **`fixed/linear_statistics_fixed.pdf`: the corrected constants and kernels agree with the notebook and with Lean**, but page 7 defines `H^{d-1}` in a way that contradicts Theorems 2.3 and 2.6 (finding 5).

## Independent verification of the constants

By hand, from (2), Szegő's formula and `J_ν(z) ~ √(2/(πz)) cos(…)`: all the corrected constants are confirmed. Numerically:

| Quantity | Computed | Lean / notebook | Printed |
|---|---|---|---|
| `B_d`, slope in `log L`, `d = 1, 2, 3, 4` | 0.63662, 0.63661, 0.31831, 0.10611 | 0.63662, 0.63662, 0.31831, 0.10610 | 0.31831, 0.15915, 0.03979, 0.00663 |
| Theorem 2.3, exact variance of a hemisphere of `𝕊²`, slope for `L = 60, 180` | 0.050656 | `2π C_2` = 0.050661 | 0.28209 |
| Theorem 2.3, `d = 1`, half circle (CUE), slope | 0.10128 | `2/(2π²)` = 0.10132 | |
| Theorem 2.2, `f = x₁`, `d = 1, 2, 3`, `L = 400` | 0.50000, 0.33333, 0.26001 | 0.50000, 0.33333, 0.26001 | |
| Proposition 2.12, Gaussian `f`, `d = 1, 2, 3`, `L = 60` | 0.15704, 0.30916, 0.38747 | 0.15704, 0.30916, 0.38748 | 0.15704, 0.50119, 1.41335 |
| Theorem 2.13, `d = 1, 2, 3` | 0.050661, 0.050629, 0.039788 | 0.050661, 0.050661, 0.039789 | 0.08979, 0.14557, 0.25724 |
| `∫ K_1²` for `besselKernel`, truncated at 400 | 0.99975, 0.78500, 0.52320 | `K_1(x,x) = a` = 1, 0.78540, 0.52360 | |
| `besselKernel` against the Fourier integral of the ball, `d = 2, 3` | equal to 12 digits | | |
| `C_{1,N}`, `C_{2,N}`, `N = 2000` | 1.77234, 3.99933 | `√π` = 1.77245, 4 | the same |

(In the rows of Propositions 2.12 and 2.13 "printed" is the printed constant, which belongs to the printed kernel.)

## Definitions that no referee had read (`ManifoldDefs.lean`)

* `metricMatrix`, `IsRiemannianVolume`: right. The derivative is that of the inverse chart, the inner product is the one of the fibre at the image point, and the condition for all the charts determines `V`.
* `gradient`, `laplacian`: right. In Mathlib `cov σ x (X x)` is `∇_X σ`, so the trace is the divergence. `leviCivitaConnection` is unique on differentiable fields, and `gradient d φ` is one for smooth `φ`.
* `IsLaplaceEigenbasis`: right. `lam 1 > 0` needs a connected manifold; this follows from `[MetricSpace M] [IsRiemannianManifold (𝓡 d) M]`, since distances are finite.
* `eigenCount`, `eigenKernel`: right. The set is finite for an eigenbasis on a compact manifold, so `ncard` has no junk value; `V(M)` is the factor for the normalized volume.
* `ballDiscrepancy`: right. The family is bounded by 1, so the real supremum has no junk value; negative radii give the empty ball.
* `ae_tendsto_ballDiscrepancy`: faithful to Proposition 2.1. The number of points increases strictly, as in the paper, and the joint law is arbitrary, which is stronger. `HasLaw (X k) μ P` has its arguments in the right order. `hL0` is harmless.
* `exists_lintegral_mul_kernel_le_riemannian`: true, but weaker than the paper: finding 1.

## Findings

### Major

1. **`exists_lintegral_mul_kernel_le_riemannian` (Challenge, `ManifoldElementary.lean`) — major.** Proposition 2.14 claims `∬_{d<2c} |g(x)-g(y)|² K ≤ C ∬_{d<3c/2} |g(x)-g(y)|²/d^{n+2s} ≤ C [g]²`, with `C` depending only on `Λ`, `d`, `s` (and on the constant of the volume). The Lean statement has only the bound with the integral over all of `M × M`, and `C` is chosen after `M`, `V` and `r₀`, so it may depend on them. The version with midpoints has both properties, but this one is presented as Proposition 2.14.
   Fix: replace the statement by the one of `scratch/rv4_prop214.lean`, which compiles and is deduced from `exists_lintegral_mul_kernel_le` in 25 lines: `(d : ℕ) (hs : 0 ≤ s) (hc : 0 < c) : ∃ C, 0 < C ∧ ∀ (M : Type*) [instances] (V) , IsRiemannianVolume d V → ∀ r₀, 0 < r₀ → (volume bound) → ∀ K Λ, … → ∀ g, Measurable g → … ≤ ofReal C * Λ * ∫⁻ x, ∫⁻ y in Metric.ball x (3 / 2 * r₀), …`. Then regenerate the challenge file. If the statement is kept, say in its docstring and in NOTEBOOK 2.11 that `C` depends on the manifold and that the integral on the right is over all of `M`.

2. **README, the displayed Theorems 2.2 and 2.3 — major.** They divide by `L^{d-1}` and `L^{d-1} log L`, but the limits `|||f|||²` and `C_d H^{d-1}(∂_* A)` of Lean, of the paper and of NOTEBOOK 1.3 and 1.16 are for `N^{1-1/d}` and `N^{1-1/d} log N`, `N = π_L`. With `L` the limits have the additional factors `(2/d!)^{1-1/d}` and `d (2/d!)^{1-1/d}`. The second one is 2 for `d = 2`. The Hausdorff form is also proved only for `d ≥ 2`.
   Fix: "**Theorem 2.2** (harmonic ensemble on `𝕊^d`, `N = π_L` points). `Var(∑ f(x_i)) / N^{1-1/d} → |||f|||²`, a seminorm equivalent to the one of `H^{1/2}(𝕊^d)`, and the statistic is asymptotically normal if `d ≥ 2` and `f` is bounded." and "**Theorem 2.3.** `Var(n_A) / (N^{1-1/d} log N) → C_d H^{d-1}(∂_* A)` for every Borel set `A ⊆ 𝕊^d`, `d ≥ 2` (for `d = 1`, with the total variation of `χ_A`)."

3. **README, "Status" — major.** `comparator/README.md` and `blueprint/QUALITY_PASS.md` do not exist in this commit, so two links are broken, and nothing in the repository supports "the comparator accepts the 59 theorems" or "Quality pass".
   Fix: add both files, with the date, commit and result of the final run, before publishing. Until then remove the two sentences. (The list itself is right: the 59 names of `comparator/config.json` are exactly the 59 theorems of the challenge file.)

4. **README, table row (17), and NOTEBOOK 2.6 — major.** `exists_abs_norm_harmonicKernel_sq_sub_le` is weaker than (17): it is about `|K_L|²` only, on `[1/L, π - 1/L]` instead of `[ε/L, π - ε/L]`, with an amplitude `κ_L → 1` and a phase `φ_L` that is not identified (the paper has `π(d+1)/4`). It is enough for the theorems, but it is not Szegő's formula.
   Fix, README: "Used in place of (17), Szegő's asymptotic: the asymptotic of `|K_L|²`, with a phase that is not identified". Fix, NOTEBOOK 2.6: add "Only `|K_L|²` is treated, and the phase is not identified: the proofs do not need it."

5. **Fixed paper, page 7 — major.** The new text says that `H^{d-1}` "is the (d-1)-Hausdorff measure, divided by the total volume if M is compact", so that `[χ_E]_{BV} = H^{d-1}(∂_*E)`. With this definition Theorem 2.3 (page 10, whose `C_d` contains `1/ω_d`) and Theorem 2.6 (page 12, `1/(4π√π)`) are wrong by the factors `ω_d` and `4π`, and page 26 (`[χ_A]_{BV} = H^{d-1}(∂_*A)/ω_d`) contradicts page 7.
   Fix: "by the structure theorem of De Giorgi, `[χ_E]_{BV} = H^{d-1}(∂_*E)`, or `H^{d-1}(∂_*E)` divided by the total volume of M if M is compact, because V is normalized. Here `∂_*E` is the measure theoretic boundary of E and `H^{d-1}` is the (d-1)-dimensional Hausdorff measure, which is never normalized."

### Minor

6. **README, table, Theorem 2.2.** The bound of `𝔼|N⁻¹∑f(x_i) - ∫f|` is part of the theorem and is not in the row. Fix: add `exists_lintegral_enorm_sub_le`.
7. **README and NOTEBOOK 4.2, "Not formalized".** These statements of the paper are neither proved here nor listed: (1) and the bound after it (page 1); the formula for the expectation (page 2); the limit of `K_N(z,z)/N` (page 4); the convergence of the finite Ginibre kernels (page 4); the asymptotic normality of `n_A` (page 8); that `ϱ_{2,L}` of the harmonic ensemble are not mollifiers (pages 10, 23); that Proposition 2.1 holds for other ensembles (page 7); that Proposition 2.14 applies to compact manifolds and to manifolds with curvature bounded above (page 14). Fix: add "and some remarks outside the numbered results:" with this list.
8. **README, Conventions.** The processes with `n` points are defined by the density `det(K(x_i,x_j))/n!`, and the paper uses the joint intensities (3). Fix: add this sentence.
9. **NOTEBOOK, Lemma 2.18.** The paper states it for `p > -2`, Lean for `p ≥ 1`, and no file for readers says so. Fix: add to 1.7 "The lemma is stated for `p > -2`, but `p`-mollifiers are defined for `p ≥ 1`; we prove it for `p ≥ 1`." The same change in Lemma 2.18 of the fixed paper (page 33).
10. **NOTEBOOK 1.3.** (a) `tendsto_evariance_countIn_harmonicEnsemble` is for `d ≥ 2`, but the item uses it for `d = 1`. Fix: add "for `d = 1` the Lean statement is the one with the total variation, `tendsto_evariance_countIn_harmonicEnsemble_spherePerimeter`". (b) The wrong value of `K_d` (1.1) also enters the printed constant: it is the reason for `π^{3/2}` in place of `π²`. Fix: "With this `B_d`, the right `K_d` and …".
11. **NOTEBOOK 1.4 and 1.18.** The line `ω_{d-1}/(2π²) = 1 + o(1)` and the use of the Riemann–Lebesgue lemma are on page 33. Fix: "Pages 12 and 33" and "Pages 32 and 33".
12. **NOTEBOOK 1.17.** "(ii) follows only together with (i)" is on page 28; only `H¹(𝕊^d)` is on page 29. Fix the page.
13. **NOTEBOOK 1.11.** No pages. Fix: page 20 (integral of the mollifiers, (31)), page 19 (global term), page 24 ((37)).
14. **NOTEBOOK 2.13.** In the paper (4) is the dimension `π_L` and the pointwise bound is (16), not (18). Fix: "the reproducing kernel (page 3), the dimension (4) and the bound (16)".
15. **NOTEBOOK 2.9.** The inequality quoted is not the one proved. `norm_integral_exp_linStat_mul_sub_one_le` says `|E exp(is(X-EX)) exp(s²V/2) - 1| ≤ exp(4M|s|³V) - 1` for `|s|M ≤ 1/2`. Fix: write this one.
16. **NOTEBOOK 1.9 is a little unfair.** On page 32 the paper says that in the radial case Theorem 2.9 "reduces to the results proved in [18]". Fix: "The paper refers to [18] for the radial case; what is needed is the version without compact support."
17. **NOTEBOOK, introduction and 1.14.** The printed constant of Proposition 2.12 is the right one for the printed kernel in the quadratic form (2); only the kernel is wrong. Fix: say it in 1.14, and in the introduction "The constants of Theorems 2.3 and 2.13 are not, and the one of Proposition 2.12 changes with the kernel".
18. **NOTEBOOK, missing misprints.** Page 9: `K_{d,p}[f]_p` should be `K_{d,p}[f]_p^p`, since for `p = 2` the limit is `[f]²_{1,2}`. Page 16: in `∫_{r≤d} k²` the factor `2^{d-1}` goes in the numerator. Page 23, after (36): the error is `O(1/L)`, not `O(1)`. Fix: add them to 1.17.
19. **Fixed paper, page 10.** `lim C_{p,L}^{-1} Var = K_{d,p}[f]_p` has not been corrected. Fix: `[f]_p^p`.
20. **NOTEBOOK, first line.** The pages are 1 to 35 of the advance-access PDF; the article is on pages 12869–12903 of the volume (`SOURCES.md`). Fix: say which numbering is used.
21. **`ae_tendsto_ballDiscrepancy`, docstring.** It does not say that `M` is connected, which follows from the instances. Fix: "compact connected Riemannian manifold".

## Points that were checked and are right

* The hypotheses "finite measure" in Theorems 2.8 and 2.13 and the centred statistic for `f ∈ L² ∖ L¹` are needed and recorded (NOTEBOOK 1.10). For the Ginibre kernel the quadratic form is treated for every Borel set.
* The theorems on infinite processes are conditional on a process with the kernel; README and NOTEBOOK 4 say so.
* The functions `h ≥ 0` in `IsAsympRadialMollifier`: no loss, since `|ϱ - max(h,0)| ≤ |ϱ - h|` for `ϱ ≥ 0`.
* "The limit is finite if and only if …" is contained in the limits in `[0, ∞]`, together with the two De Giorgi–Federer theorems.
* Universes: in Proposition 2.14 the constant may depend only on the universe. The families `Ω L` may be different spaces.
* Kernels: `spinor` and `sphericalKernel` give `N²(1-|x-y|²/4)^{N-1}`; `|ginibreKernel|` is (6); `besselKernel` has the right value at `x = y`.
* Exponents `d - 1` in `ℕ` are used only with `d ≥ 1`. The quotients by zero on the diagonal and at antipodal points are on null sets.
* README: 33 files, 16615 lines, the versions of Lean, Mathlib and Tau Ceti, and the numbers of copied files are right. All the Lean names in README and NOTEBOOK exist.

## What was done
All the findings were accepted. 1: `exists_lintegral_mul_kernel_le_riemannian` now has the statement proposed here. 2, 4, 6, 7, 8: README. 3: the two files were added. 5, 9, 19: the corrected paper. 9 to 18, 20: NOTEBOOK. 21: the docstring.
