# M06 Calculus and regularization on the sphere
`F=homExt f`, `F(z)=f(z/|z|)`.
* `inner_sphereGrad_self`: `F(tx)=F(x)` for `t>0`; if `F` is differentiable at `x` the derivative in the direction `x` is 0; otherwise the gradient is 0.
* `hasDerivAt_geodesic`: `f(gγ(s))=F(gγ(s))` and the chain rule at a point `≠0`; `d/ds gγ(s)=gγ'(s)`. For `d≥1` `circlePoint` unfolds to the formula.
* `isSphereWeakGradient`: let `φ` be a smooth tangent field on `ℝ^{d+1}`, `W(z)=F(z)φ(z/|z|)`: it is `C¹` off 0, homogeneous of degree 0, and `⟨W(z),z⟩=0`. Let `η` be a smooth function with compact support in `(0,∞)`, `η≥0`, `η≠0`. `Z(z)=η(|z|)W(z)` is `C¹_c`, so `∫div Z=0`. `div Z=η(|z|)div W+η'(|z|)⟨z/|z|,W⟩=η(|z|)div W`. `div W` is homogeneous of degree `-1`, and at `x∈𝕊^d`: `div W(x)=f(x)sphereDiv φ(x)+⟨∇F(x),φ(x)⟩`, because the derivative of `z↦φ(z/|z|)` at `x` is `Dφ(x)∘(1-x⊗x)`, whose trace is `sphereDiv φ x`. Polar coordinates: `0=(∫η(r)r^{d-1}dr)·c·∫div W dσ`.
* `ae_eq`: for scalar smooth `ψ` on `ℝ^{d+1}` and a vector `v`, the field `φ(z)=ψ(z)(|z|²v-⟨v,z⟩z)` is smooth and tangent. With `H=G-G'` tangent: `0=∫⟨H,φ⟩dσ=∫ψ⟨H,v⟩dσ`. The restrictions of smooth functions are dense: `⟨H,v⟩=0` a.e.: `ae_eq_zero_of_integral_contDiff_smul_eq_zero`, which holds for any measure on `ℝ^{d+1}` with a locally integrable function, for `σ.map (↑)`.
* `sphereGradEnergy_eq`, `sphereTotalVar_eq`: as in M02. For `≥` in the second: `u=-G/|G|`; approximate `u` in `L¹(σ)` and a.e. by smooth fields `u_k` on `ℝ^{d+1}` with norm ≤1 (density of smooth functions in `L¹` of a finite measure on `ℝ^{d+1}`, then composition with a smooth retraction onto the ball, or convolution), then take the tangent part `|z|²u_k-⟨u_k,z⟩z`, which on the sphere has norm ≤1 and converges to `u`, as `u` is tangent.
* `isSphereC1_sphereRegularize`: `w_n` smooth on `ℒ(E)`. Fix `z₀≠0`, `x₀=z₀/|z₀|`. For `z` near `z₀`, `x=z/|z|`, `R(z)=2(x+x₀)⊗(x+x₀)/|x+x₀|²-1∈G` sends `x₀` to `x` and is smooth in `z`. By left invariance with `ν=R(z)μ`: `∫w_n(ν)f(ν⁻¹x)dν=∫w_n(R(z)μ)f(μ⁻¹x₀)dμ`. The integrand is `C¹` in `z` with derivative bounded by `C|f(μ⁻¹x₀)|`, integrable in `μ` (`lintegral_haarRot_circlePoint` with inversion invariance and a rotation; any `x₀`): `hasFDerivAt_integral_of_dominated_of_fderiv_le`, `continuous_of_dominated`; or `contDiffOn_convolution`-type lemmas. The normalizing integral is positive: `w_n` is positive near `1` and Haar measure is positive on open sets.
* `tendsto_lintegral_sphereRegularize_sub`: `‖f_n-f‖₁≤sup_{‖ν-1‖≤1/(n+1)}‖f(ν⁻¹·)-f‖₁→0`: density of `C(𝕊^d)` in `L¹`, uniform continuity, invariance of `σ`.
* **`∇f_n`**: `lintegral_sphereGrad_sphereRegularize_le`. Let `G` be a weak gradient of `f`, `H(x)=∫w̃_n(ν)νG(ν⁻¹x)dν` (`w̃_n` normalized), a tangent field. For a smooth tangent `φ`: `∫f_n div φ=∫w̃_n(ν)∫f(ν⁻¹x)div φ(x)dσdν=∫w̃_n∫f·div(ν⁻¹φ(ν·))=-∫w̃_n∫⟨G,ν⁻¹φ(ν·)⟩=-∫⟨H,φ⟩`. (`sphereDiv(ν⁻¹φ(ν·))(x)=sphereDiv φ(νx)`: trace is invariant under conjugation.) So `H` is a weak gradient of `f_n`, equal a.e. to `sphereGrad f_n`. Jensen, Tonelli, invariance: `∫|H|^p≤∫|G|^p`. Infimum over `G`.
* `…_le_sphereTotalVar`: `∫|∇f_n|=sphereTotalVar f_n`, and `∫f_n div φ=∫w̃_n(ν)[∫f div(ν⁻¹φ(ν·))]dν≤sphereTotalVar f`.
* Lower semicontinuity: as in M02, with `L¹(σ)` convergence and `sphereDiv φ` bounded on the sphere. For `p>1` the weak limit `G` of `∇f_n` must be replaced by its tangent part `G-⟨G,x⟩x` (its normal part is a weak limit of 0).
* `sphereInteraction_sphereRegularize_le`: Jensen, Tonelli, invariance of `σ` and `geoDist` under `ν⁻¹`.
* `sphereInteraction_le_of_sphereRegularize`: a subsequence of `f_n` converges a.e. (`TendstoInMeasure.exists_seq_tendsto_ae`); Fatou.
**Names.** Weak compactness: see M02 (uniform bound, `c↓ℓ`; the import of `Lp/Dual` is there). `isSphereC1_sphereRegularize` and `tendsto_lintegral_sphereRegularize_sub` do not assume `d≥1`: use `TauCeti.Probability.map_smul_haarProb` for any `x₀`. Polar coordinates: `TauCeti.integral_eq_integral_toSphere_integral_Ioi`.

## Implementation notes
* The module is split into `SphereCalculus/Prelim` (extension, divergence, projections),
  `SphereCalculus/Rotations` (the random rotation near the identity) and `SphereCalculus`.
* Integration by parts: the cut-off is `χ(|z|²)`, smooth at the origin, and
  `div(χ(|z|²) W) = χ(|z|²) div W` since `⟨W(z), z⟩ = 0`; no term with `η'` appears.
* Total variation: the approximations of `-G/|G|` are composed with `v ↦ 2v/(1+|v|²)`, then the
  tangent part is taken.
* Jensen's inequality for powers is `TauCeti.rpow_lintegral_le_measure_univ_rpow_mul`. The vanishing
  of `∫ div Z` for `Z ∈ C¹_c` is `TauCeti.integral_fderiv_eq_zero_of_hasCompactSupport`.
