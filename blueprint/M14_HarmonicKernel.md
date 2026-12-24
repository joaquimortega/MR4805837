# M14 The kernel of the harmonic ensemble
Everything is transferred from the vendored `HarmonicEnsemble/` (paper MR3550366). First a private lemma `harmonicKernel d L=HarmonicEnsemble.harmonicKernel d L` (`polySpace=spherePolys`, `dimPoly=spherePolysDim`, `coord=complexSphereCoord`, `normSurface=normSphereMeasure`: same definitions, `rfl` or `ext`).
* `isProjectionKernel_harmonicKernel`, `hasTrace_harmonicKernel`, `harmonicKernel_self`: `Kernel/Reproducing.lean:357,372,384`.
* `tendsto_spherePolysDim_div`: formula of the dimension in `Sphere/Dimension.lean`/`Kernel/HarmonicDimension.lean`, or AnalysisToolkit `Sphere/Euclidean/Dimension.lean`: `π_L=(2L+d)/d·binom(d+L-1,L)`; `binom(d+L-1,d-1)/L^{d-1}→1/(d-1)!`.
* (16): `Sphere/Jacobi.lean` has `|P_n(cos θ)|(1+nθ)≤C P_n(1)` for the parameters `(d/2,d/2-1)` (`HarmonicEnsemble.exists_abs_eval_cos_jacobiPoly_mul_le`, imported); multiply by `π_L/P_L(1)·P_L(1)` and `π_L≤CL^d` for `L≥1`.
* **(17)**, `exists_abs_norm_harmonicKernel_sq_sub_le`. Already proved in the module: `tendsto_Gamma_add_one_add_div`, `tendsto_two_mul_integral_jacobiU_sq`, `hasDerivAt_sqrt_meanG_mul` (the exact equation).
`N = meanN d L = L + d/2`, `q = meanQ d`, `m = meanDist`, `Q = meanBigQ d`, `M = meanBigM d`,
`E = meanE d L`, `E₀ = E(π/2)`, `I = [1/L, π-1/L]`, `L ≥ 2`, `s = t - π/2`.
1. `y² + y₁²/N² = E` (definition of `meanE`). `a = y cos(Ns) - (y₁/N) sin(Ns)`,
   `b = y sin(Ns) + (y₁/N) cos(Ns)`; `a' = (qy/N) sin(Ns)`, `b' = -(qy/N) cos(Ns)`,
   `y = a cos(Ns) + b sin(Ns)`; at `t = π/2`: `a₀² + b₀² = E₀`.
2. On `I`: `|q| ≤ Q/m²` (`abs_meanQ_le`), `y² ≤ E ≤ M E₀` (`meanG_mul_sq_le_meanE`, third part of
   `meanE_bounds`), and `|∫_{π/2}^t m⁻²| ≤ 1/m(t)`. So `|a-a₀|, |b-b₀| ≤ Q√(M E₀)/(N m(t))`.
3. `y₀ := a₀ cos(Ns) + b₀ sin(Ns)`; `|y² - y₀²| = |y-y₀||y+y₀| ≤ C E₀/(L m(t))`, and
   `y₀² = (E₀/2)(1 + cos(2Ns - ψ_L))`, `ψ_L = 2 arg(a₀ + i b₀)` (`Complex.arg`; trivial if `E₀ = 0`).
   As `2N = 2L + d`, put `φ_L = (2L+d)π/2 + ψ_L`.
4. **`L E₀ → 1/π`, both sides at once.** For `u = HarmonicEnsemble.jacobiU d L`, `u² = y²`
   (`JacobiMean.jacobiU_sq`). Outside `I`, `|u| ≤ C/√L` (`HarmonicEnsemble.abs_jacobiU_le`), so these
   two intervals give `O(1/L²)`. Integrate 3 over `I`:
   `∫₀^π u² = E₀(π/2 + O(1/L) + O(log L/L)) + O(1/L²)`; the first error is `∫_I cos` and the
   length `2/L`, the second is `∫_I dt/(L m) = 2 log(πL/2)/L`. And **`2L ∫₀^π u² → 1`**. This limit is
   proved in Lean: `tendsto_two_mul_integral_jacobiU_sq` (from `HarmonicEnsemble.integral_jacobiU_sq`).
   So `L E₀ (π + o(1)) = 1 + o(1)`. `exists_meanE_le` is not needed.
5. `HarmonicEnsemble.norm_sq_harmonicKernel`: `|K_L|² = A_L² P_L(cos θ)²`, `A_L = π_L/P_L(1)`,
   `A_L = Γ(L+d)Γ(d/2)/(Γ(d)Γ(L+d/2))` (`HarmonicEnsemble.dimPoly_div_eval_one`), so
   `A_L/L^{d/2} → Γ(d/2)/Γ(d)`.
6. `κ_L := A_L² E₀/(2 L^{d-1} jacobiConst d)`. By 4, 5 it tends to
   `Γ(d/2)²/(2πΓ(d)² jacobiConst d) = 1`. A convergent sequence is bounded, so the error is
   `A_L² L^{1-d}·C E₀/(L m) ≤ C'/(L m) ≤ C'/(L sin θ)`.

**Gamma ratios**: `tendsto_Gamma_add_one_add_div` with `s=d` and `s=d/2` and `Real.Gamma_add_one`; also for `tendsto_spherePolysDim_div`, with `HarmonicEnsemble.dimPoly_eq_Gamma`.
**Transfer**: `harmonicKernel`, `normSphereMeasure`, `spherePolysDim`, `sphereArea`, `geoDist` agree with the
   vendored ones by `rfl` (Lean, `scratch/rv2_a.lean`). `hasTrace` transfers directly;
   `isProjectionKernel_harmonicKernel` with `⟨h.measurable, h.memLp, h.conj_apply, h.integral_mul⟩`,
   `h := HarmonicEnsemble.isProjectionKernel_harmonicKernel hd L`.

## Implementation notes
* The Gamma ratio `Γ(L+1+s)/(L! L^s) → 1` is Tau Ceti's `Real.isEquivalent_Gamma_natCast_add_one_add` (private `tendsto_Gamma_add_one_add_div`).
* Steps 1–2 are the private lemma `abs_sub_free_solution_le`, for any solution of `y'' + (N² + q) y = 0` with `|q| ≤ Q/m²`, `|y| ≤ Y`; step 3 uses `re_mul_cos_add_im_mul_sin_sq`.
* Step 4: `exists_abs_integral_jacobiU_sq_sub_le` (the bound of `∫ u² - E₀π/2`), then `tendsto_natCast_mul_meanE` (the squeeze). The elementary integrals `∫ (1/t + 1/(π-t))` and `∫ t⁻²` are in `RoughHarmonic/Weight.lean`, which this module imports.
* The module also has the consequences of (4) that M15 and M18 share: `tendsto_spherePolysDim_atTop`, `tendsto_pow_div_spherePolysDim_rpow`, `pow_rpow_one_sub_inv`, and `jacobiConst_pos`.
