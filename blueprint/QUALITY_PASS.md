# Quality pass (Tau Ceti filters)

Scope: all the modules of `LinearStatistics/`. Five agents worked at the same time, each on its own files. `HarmonicEnsemble/` and `BeurlingLandau/` are copies without changes and were not part of the pass; they had their own in the papers they come from. No statement of a theorem in `comparator/challenge.json` changed in the pass. The statement of `exists_lintegral_mul_kernel_le_riemannian` (Proposition 2.14 on manifolds) was made stronger at the same time, because of the final review (`reviews/rv4_final.md`, finding 1).

## Q1. Copies of library lemmas
Replaced by the library:
* `Regularization`, `NormRepresentation`: the bound of `‖f(· + h) - f‖_p` by the gradient, the norm and the continuity of the gradient, Jensen's inequality for a weight (Tau Ceti).
* `RiemannLebesgue`: the null sets of the norm (`TauCeti.quasiMeasurePreserving_norm`).
* `QuadraticForms`: the lower bound of the measure of a cap (AnalysisToolkit, `exists_normSphereMeasure_cap_bounds`).
* `HarmonicKernel`: the limit of the ratio of Gamma functions (Tau Ceti), the comparison of a function with a bound of its derivative (Mathlib), the elementary facts on `geoDist` (AnalysisToolkit).
* `CentralLimit`: `IsSelfAdjoint.I_smul_mem_skewAdjoint` (Mathlib).
* Sphere modules: points of the unit sphere have norm 1, the gradient as an inner product (Mathlib); Jensen's inequality for powers and `∫ div Z = 0` for fields with compact support (Tau Ceti).
`exact?` was used on a part of the general lemmas that were kept. It closed none of them, but it stopped by timeout on about half, which does not prove that they are absent. The others were searched by name only.

## Q2. Lemmas proved twice
* `Ginibre`: the passage from the interaction to the variance is now two public theorems, `tendsto_varianceForm_of_tendsto_interaction_two` and `tendsto_varianceForm_indicator_of_tendsto_interaction_one`, for Theorems 2.7, 2.8, 2.10 and 2.11.
* `Variance`: the last step of formula (2). `Regularization`: `interaction_congr_ae`, public. `NormRepresentation`: one lemma for the cases `p > 1` and `p = 1`.
* `HarmonicKernel` and `RoughHarmonic/Weight` have the facts on dimensions, constants and integrals that `RoughHarmonic` and `SmoothHarmonic` repeated.
* `Constants`: `bbmConst_two`, `bbmConst_two_one` and `sphereArea_pos` are used in the other modules.
* `SphereGeometry` has the public facts on `circlePoint` and on the continuity of `geoDist`; `SphereCalculus/Prelim` the lemmas on the divergence; `SphereBoundary/Stereo` states its theorems directly, without the wrappers that `SphereBoundary` had.
* Not merged: `BesselProcess` and `SmoothHarmonic` share two arguments (the limit of `∫ h q_L` when `q_L = c κ_L (1 + cos) + error`, and the passage from finite to infinite integrals by truncation). The two modules use different measures and truncations.

## Q3. Hypotheses and imports
* `lintegral_gradient_regularize_le` loses the local integrability of `f`, and `tendsto_Gamma_add_one_add_div` (now private) a sign condition. Section variables that are not used are omitted in the helper lemmas.
* Imports that are not needed are removed from `Discrepancy`, `HarmonicKernel` and `QuadraticForms`. The others were judged by reading, not with a tool.
* `exists_lintegral_mul_kernel_le_manifold` is deleted: `exists_lintegral_mul_kernel_le_riemannian` replaces it.

## Q4. Long proofs
The long proofs are split into named lemmas, along the steps of the argument. Three proofs have between 83 and 86 lines (`norm_offSpan_exp_le`, `exists_abs_jacobiU_sq_sub_le`, `tendsto_interaction_of_close_to_radial`); no other has more than 80.

## Q5. Names and docstrings
Every module docstring says what is proved and how, and which items of `NOTEBOOK.md` it concerns.

## Q6. Blueprint
The documents have "Implementation notes": where the final proof differs from the text.

## Candidates for the library
| Name | File | Statement |
|---|---|---|
| `exists_lintegral_mul_kernel_le` | `QuadraticForms` | Silvestre's lemma on a measure space with midpoints |
| `lintegral_mul_comp_direction`, `lintegral_enorm_inner_rpow` | `Constants` | polar coordinates with a function of the direction; moments of `⟨v, ξ⟩` on the sphere |
| `tendsto_integral_mul_cos`, `map_dist_absolutelyContinuous` | `RiemannLebesgue` | the Riemann–Lebesgue lemma for `cos(Λδ - φ)` when the law of `δ` has a density |
| `essentialBoundary_preimage_linearIsometryEquiv` | `EssentialBoundary` | the essential boundary commutes with linear isometries |
| `fourier_indicator_ball`; `tendsto_fresnel` (private) | `BesselAsymptotics` | Fourier transform of the indicator of a ball; Fresnel's integral |
| `norm_le_mul_exp_of_deriv_le`, `exists_limit_of_deriv_le` (private) | `BesselAsymptotics/Wave` | Grönwall's bound and the limit when `‖F'‖ ≤ K r⁻² ‖F‖` |
| `integral_moment`, `norm_cexp_sub_sum_le` (private) | `FiniteGinibre` | Gaussian moments on `ℂ`; tail of the exponential series |
| `hasDerivAt_det`; `norm_exp_smul_le`, `norm_inv_sub_one_le`, `exists_mul_operator` (private) | `CentralLimit` | Jacobi's formula; exponentials of skew-adjoint elements; inverse of a perturbation of 1; the multiplication operator on `L²` |
| `isSFiniteKernel_pointKernel`, `generateFrom_measurableSet_isCompact_closure` (private) | `Variance` | a random point measure is an s-finite kernel; relatively compact sets generate the σ-algebra |
| `measure_le_abs_countIn_sub_le_exp`; `discr_ae_eventually_abs_countIn_sub_lt`, `discr_exists_net` (private) | `Discrepancy` | concentration of the number of points, uniform on polynomially many sets; nets on a compact manifold |
| `abs_sub_free_solution_le`, `abs_sub_le_abs_sub_of_abs_deriv_le` (private) | `HarmonicKernel` | perturbation of `y'' + N² y = 0`; comparison of increments |
| `integral_divergence_eq_zero`, `divergence_fun_smul`, `continuousOn_divergence` | `SphereCalculus/Prelim` | the divergence of a `C¹` field: integral, product rule, continuity |
| `lineReflection_add`, `contDiff_integral_comp_clm`, `eNorm_integral_rpow_le` | `SphereCalculus/Rotations` | the reflection that exchanges two unit vectors; averages of a `C¹` function over linear contractions; Jensen's inequality for the norm of an integral |
| `euclideanHausdorffMeasure_image_invStereo`, `lintegral_comp_invStereo` | `SphereBoundary/Stereo` | Hausdorff measures and integrals under the stereographic projection |
