# Formalization of Levi–Marzo–Ortega-Cerdà, *Linear statistics of determinantal point processes and norm representations* (2024)

A Lean 4 / Mathlib formalization of

> M. Levi, J. Marzo, J. Ortega-Cerdà, *Linear statistics of determinantal point processes and norm representations*, Int. Math. Res. Not. IMRN (2024), doi:[10.1093/imrn/rnae182](https://doi.org/10.1093/imrn/rnae182) (MR4805837).

The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

For a determinantal process with projection kernel `K`, the variance of the linear statistic `∑ f(x_i)` is `½ ∬ |f(x) - f(y)|² |K(x, y)|²`. When the intensity `L` grows, `|K|²` divided by its order behaves as a mollifier of a norm representation of Bourgain–Brezis–Mironescu type, so the limit is a norm of `f`: `∫|∇f|²`, the total variation (a perimeter, if `f = χ_A`), or the seminorm of `H^{1/2}`.

> **Theorem 2.2** (harmonic ensemble on `𝕊^d`, `N = π_L` points). `Var(∑ f(x_i)) / N^{1-1/d} → |||f|||²`, a seminorm equivalent to the one of `H^{1/2}(𝕊^d)`, and the statistic is asymptotically normal if `d ≥ 2` and `f` is bounded.
>
> **Theorem 2.3.** `Var(n_A) / (N^{1-1/d} log N) → C_d H^{d-1}(∂_* A)` for every Borel set `A ⊆ 𝕊^d`, `d ≥ 2` (for `d = 1`, with the total variation of `χ_A`).
>
> **Theorem 2.4.** Norm representation on the sphere: if `ϱ_n` are mollifiers, `∬ |f(x) - f(y)|^p / d(x, y)^p ϱ_n(d(x, y)) → K_{d,p} ∫|∇f|^p` for `p > 1`, and `K_{d,1} [f]_{BV}` for `p = 1`.
>
> **Theorem 2.9.** The same in `ℝ^d` with mollifiers that are only asymptotically radial.

The statements hold for all `f` in the space (`L²`, `L^p` or `L¹`), with limits in `[0, ∞]`: they contain the characterization of the functions with finite norm.

| Paper | Lean (namespace `LinearStatistics`) |
|---|---|
| (2), the variance, for `n` points and for infinite processes | `evariance_linStat_dppMeasure`, `evariance_pointStat`, `exists_isCentredStat`, `IsCentredStat.evariance_eq` |
| **Proposition 2.1**, discrepancy on compact manifolds | `ae_tendsto_ballDiscrepancy` (`ae_tendsto_discrepancy`) |
| **Theorem 2.2** | `exists_harmonicSeminormSq_equiv`, `tendsto_evariance_harmonicEnsemble`, `exists_lintegral_enorm_sub_le`, `tendsto_map_harmonicEnsemble_gaussianReal` |
| **Theorem 2.3** | `tendsto_evariance_countIn_harmonicEnsemble_spherePerimeter`, `tendsto_evariance_countIn_harmonicEnsemble` |
| **Theorem 2.4**, **Proposition 2.15** | `tendsto_sphereInteraction`, `tendsto_sphereInteraction_one`, `sphereInteraction_le`, `sphereInteraction_one_le` |
| **Theorems 2.5, 2.6**, **Lemma 2.16** (spherical ensemble) | `tendsto_evariance_sphericalEnsemble`, `tendsto_evariance_countIn_sphericalEnsemble`; `tendsto_sphericalMass_one`, `tendsto_sphericalMass_two`, `isSphereMollifier_sphericalMollifier` |
| **Theorems 2.7, 2.8**, **Lemma 2.17** (infinite Ginibre) | `tendsto_evariance_ginibre`, `tendsto_evariance_count_ginibre`, `isRadialMollifier_ginibreMollifier` |
| **Theorem 2.9** | `tendsto_interaction_asympRadial`, `tendsto_interaction_one_asympRadial` |
| **Theorems 2.10, 2.11**, **Lemma 2.18** (finite Ginibre) | `tendsto_evariance_finiteGinibreEnsemble`, `tendsto_evariance_countIn_finiteGinibreEnsemble`, `isAsympRadialMollifier_finiteGinibreMollifier` |
| **Proposition 2.12**, **Theorem 2.13** (Bessel process) | `tendsto_evariance_bessel`, `tendsto_evariance_count_bessel` |
| **Proposition 2.14** | `exists_lintegral_mul_kernel_le`, `exists_lintegral_mul_kernel_le_riemannian` |
| Quoted: Bourgain–Brezis–Mironescu, Dávila in `ℝ^d` | `tendsto_interaction`, `tendsto_interaction_one` |
| Quoted: De Giorgi–Federer in `ℝ^d` and `𝕊^d` | `perimeter_eq_euclideanHausdorffMeasure`, `spherePerimeter_eq_euclideanHausdorffMeasure` |
| Quoted: the central limit theorem (Soshnikov) | `tendsto_integral_exp_linStat` |
| In place of (17), Szegő's asymptotic: the asymptotic of `\|K_L\|²`, with a phase that is not identified | `exists_abs_norm_harmonicKernel_sq_sub_le` |

### Conventions of the statements

The measure of the sphere is normalized, `d(x, y)` is the geodesic distance and `H^{d-1}` is `μHE[d-1]`, with the Euclidean normalization. `∫|∇f|^p` is `∞` if `f` has no weak gradient. The processes with `n` points are defined by the density `det(K(x_i, x_j)) / n!`, instead of the joint intensities (3). The infinite processes are any point processes that are determinantal for the kernel in the sense of Tau Ceti (`TauCeti.IsDeterminantal`). For `f ∈ L²` that is not integrable the statistic is centred, a limit in quadratic mean (`IsCentredStat`).

### Results that the paper quotes

There is no hypothesis from the literature: all the quoted results that the proofs need are proved, here or in the libraries. The kernel of the harmonic ensemble and the local Weyl law come from two earlier formalizations, copied in `HarmonicEnsemble/` and `BeurlingLandau/`, see [`VENDORED.md`](VENDORED.md).

### Not formalized

The existence of the infinite processes, which the paper takes from the general theory; the results of other authors that the introduction only mentions; and some remarks outside the numbered results, listed in [`NOTEBOOK.md`](NOTEBOOK.md) (4.2).

## What the formalization found

The method and the orders of growth are right. [`NOTEBOOK.md`](NOTEBOOK.md) lists the corrections; the main ones:

- **Three constants**: those of Theorem 2.3 (1.2, 1.3), Theorem 2.13 (1.4) and Proposition 2.12 (1.14).
- **Two kernels in the introduction**: the printed kernel (6) of the infinite Ginibre ensemble lacks a phase (1.13), and the kernel (7) of the Bessel process is not a projection (1.14).
- **The regularization on the sphere** (1.15) does not converge to `f`: the weight has to be supported near the identity of the group.
- **Theorem 2.9** (1.6): two limits are interchanged without justification.

A corrected version of the paper is [`fixed/linear_statistics_fixed.pdf`](fixed/linear_statistics_fixed.pdf).

## Status

- No `sorry`. The main theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`. There is no hypothesis from the literature.
- 33 files, about 17000 lines, and the files copied in `HarmonicEnsemble/` and `BeurlingLandau/`; no warnings, and no linter is switched off.
- The [comparator](https://github.com/leanprover/comparator) accepts the 59 theorems of [`comparator/config.json`](comparator/config.json) against the self-contained file `LinearStatisticsChallenge.lean`, which imports only Mathlib. See [`comparator/README.md`](comparator/README.md).
- Quality pass with the filters of Tau Ceti: [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893` (functions of bounded variation and sets of finite perimeter, determinantal point processes, Riemannian manifolds), and the library `AnalysisToolkit` `v0.4.0` ([`joaquimortega/AnalysisToolkit`](https://github.com/joaquimortega/AnalysisToolkit), which fixes the versions of the other two). This library is private at present, so the project can be built only with access to it; `LinearStatisticsChallenge.lean` needs only Mathlib.

```sh
lake exe cache get
lake build LinearStatistics
```

## Repository

| Path | Content |
|---|---|
| `LinearStatistics/` | the formalization; the modules and the parts of the paper are in the table of [`blueprint/README.md`](blueprint/README.md) |
| `HarmonicEnsemble/`, `BeurlingLandau/` | copied from the formalizations of MR3550366 and MR2956935, see [`VENDORED.md`](VENDORED.md) |
| `LinearStatisticsChallenge.lean`, `LinearStatisticsSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | one detailed proof document per module, guides, quality pass |
| `reviews/` | independent reviews of the statements and proofs before the implementation, and of the final version |
| `NOTEBOOK.md` | errors, gaps, choices and simplifications |
| `fixed/` | the corrected paper (the TeX and the version with changes in red are kept locally) |

Made with Claude Code: design by Claude Opus 5.6, independent reviews by agents, implementation by Claude Sonnet 5.6. License: Apache-2.0.
