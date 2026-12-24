# M08 De Giorgi–Federer on the sphere, d ≥ 2
`φ=invStereo d:ℝ^d→𝕊^d∖{-e₀}`, a homeomorphism onto the complement of the south pole `S=-e₀`; `λ=confFactor`, `0<λ≤2`.
* `dist_invStereo_sq`: `|φ(z)-φ(w)|²=2-2⟨φ(z),φ(w)⟩`, computation with `field_simp; ring`.
* `lintegral_comp_invStereo`: the image of `λ^ddz` under `φ` and `ω_dσ` agree. Way 1: both are the measure `H^d` (`μHE[d]`) of the sphere: `μHE[d]` restricted to the sphere is the surface measure (Tau Ceti/Mathlib: `toSphere` against `μHE`, search) and `euclideanHausdorffMeasure_image_invStereo` with `k=d`, `μHE[d]=volume` in `ℝ^d`. Way 2: `ν=φ_*(λ^ddz)/ω_d` is a probability that is invariant under rotations; uniqueness `eq_measure_univ_smul_uniformSphereMeasure`. Way 3: polar coordinates in `ℝ^d` and `|z|=tan(θ/2)`, `λ=1+cos θ`, `λdr=dθ`, `λr=sin θ`, for zonal functions plus invariance. AnalysisToolkit `Sphere/{Stereographic,SphericalCoordinates}.lean` have the case `d=2`.
* `euclideanHausdorffMeasure_image_invStereo`: fix `q>1`, `B_j={z∈B:q^j≤λ(z)<q^{j+1}}`, `j∈ℤ`, a countable Borel partition. On `B_j`, by the distance formula, `q^j|z-w|≤|φ(z)-φ(w)|≤q^{j+1}|z-w|`, so `q^{jk}μHE[k](B_j)≤μHE[k](φ(B_j))≤q^{(j+1)k}μHE[k](B_j)` (`LipschitzOnWith.hausdorffMeasure_image_le`, `AntilipschitzWith.le_hausdorffMeasure_image`; `μHE` is a constant multiple of `μH`), and the integral of `λ^k` over `B_j` is between the same bounds. Sum (`φ` injective, images Borel: `φ` is an embedding with inverse continuous on the image) and `q→1`.
* `preimage_essentialBoundary_invStereo`: `z∈∂_*` iff densities are neither 0 nor 1. `φ` is a homeomorphism onto an open set with `φ_*(λ^ddz)=ω_dσ` and near `z`: `B(φ(z),λ(z)r/q)⊆φ(B(z,r))⊆B(φ(z),qλ(z)r)` for small `r`, and `λ^d` is between `q^{-1}λ(z)^d` and `qλ(z)^d` near `z`. So density 0 of `A` at `φ(z)` is equivalent to density 0 of `φ⁻¹A` at `z` (doubling); density 1 is density 0 of the complement. Use the characterization of density 0 only.
* `spherePerimeter_eq_weightedPerimeter`: `e^{-W}=λ^{d-1}` for the given `W`. Let `f=χ_A`, `u=f∘φ`. For a smooth tangent field `Φ` on the sphere let `Y(z)=λ(z)^d(Dφ(z))^{-1}Φ(φ(z))`, that is `Y=λ^{d-2}Dφ(z)^TΦ(φ(z))`, because `Dφ^TDφ=λ²`. `Y` is smooth, `|Y|=λ^{d-1}|Φ∘φ|`.
  (1) `div Y=λ^d(sphereDiv Φ)∘φ`: for every `ψ∈C_c^∞(ℝ^d)` put `F=ψ∘φ⁻¹`, `C¹` on the sphere (0 near `S`). M06 gives `∫F div Φdσ=-∫⟨∇F,Φ⟩dσ`; by `lintegral_comp_invStereo` (real version) this is `∫ψλ^d(div Φ∘φ)dz=-∫⟨∇ψ,Y⟩dz=∫ψ div Y dz` (`⟨∇F,Φ⟩∘φ=Dψ(Dφ^{-1}Φ)`). Both continuous, so equal.
  (2) `≤`: let `|Φ|≤1`. `ω_d∫f div Φdσ=∫u div Y dz`. Cut off: `χ_R(z)=χ(z/R)`, `Y_R=χ_RY` test field with `|Y_R|≤λ^{d-1}`; `∫u div Y_R=∫uχ_R div Y+∫u⟨∇χ_R,Y⟩`, and `∫|∇χ_R||Y|≤(C/R)∫_{R≤|z|≤2R}λ^{d-1}≤CR^{-1}R^{d}R^{-2(d-1)}=CR^{1-d}→0` as `d≥2`. So `≤weightedPerimeter`, once the weighted perimeter is written as the supremum of `∫u div Y` over test fields with `|Y|≤e^{-W}` (definition in `Weighted/Basic.lean`; with fields `X`, `|X|≤1`, and the weighted divergence `div X-⟨∇W,X⟩`, `Y=e^{-W}X`).
  (3) `≥`: a test field `Y` with `|Y|≤λ^{d-1}` gives the tangent field `Φ=λ^{-d}Dφ(Y)∘φ⁻¹`, zero near `S`, `|Φ|≤1`, smooth on the sphere; extend it to `ℝ^{d+1}` by `Φ̃(z)=ζ(|z|)Φ(z/|z|)`, `ζ` a cut-off near `1`. Same identity (1).
* Conclusion: `W` is `C¹`. If one of the two sides is finite then `φ⁻¹A` has locally finite perimeter: from the perimeter by `exists_totalVariationOn_indicator_ne_top_of_weightedPerimeter_ne_top`; from the Hausdorff measure by Federer's criterion (on compact sets `λ≥c`). Then `weightedPerimeter_eq_lintegral_essentialBoundary_inter`, `preimage_essentialBoundary_invStereo` and `euclideanHausdorffMeasure_image_invStereo` with `k=d-1`; the point `S` has `μHE[d-1]({S})=0` as `d≥2`. No measurability of `∂_*` is needed.

## Details that take precedence over the text above
**Order**: `dist_invStereo_sq`, `euclideanHausdorffMeasure_image_invStereo`, `lintegral_comp_invStereo` (Way 1), the rest.

**Image lemma, for every set `B`.** Proof: take the Borel pieces on the whole space, `C_j = {z | q^j ≤ λ(z) < q^{j+1}}`, `j ∈ ℤ`.
* Right side: `∫⁻_B f = ∑_j ∫⁻_{C_j} f d(μ.restrict B)`, by `lintegral_iUnion` for `μ.restrict B`
  (compiled: `rv2_restrict` in `scratch/rv2_e.lean`), and `μ.restrict B C_j = μ(C_j ∩ B)`.
* Left side: `D_j = φ(C_j)` is Borel (`φ` is an embedding with open range), the `D_j` are disjoint and cover
  `φ(B)`, so `μ(φB) = ∑_j μ(φB ∩ D_j) = ∑_j μ(φ(B ∩ C_j))`: `measure_iUnion` for `μ.restrict (φB)`.
* On `B ∩ C_j` the Lipschitz sandwich needs no measurability.

**(a) The supremum over `|Y| ≤ e^{-W}`** need not be derived from the definition: it is
`TauCeti.weightedVariation_eq_iSup_norm_le_exp_neg` (test fields, for (3)) and
`TauCeti.weightedVariation_eq_iSup_contDiff_norm_le_exp_neg` (`C¹` fields, for (2)). Both need
`ContDiff ℝ 1 W` and `LocallyIntegrableOn u Ω`. `weightedVariation` is not exposed: go through
`weightedPerimeter_def`, `weightedVariation_def`.

**(b) Explicit formulas** instead of `(Dφ)^{-1}` and `Dφ^T`. Write `φ = (φ₀, φ')`, `φ₀ = λ-1`, `φ' = λz`,
`∇λ = -λ²z`. Then `Dφ(z)h = (-λ²⟨z,h⟩, λh - λ²⟨z,h⟩z)`. For a tangent field `Φ = (Φ₀, Φ')` tangency at
`φ(z)` is `λ⟨z,Φ'⟩ = -(λ-1)Φ₀`, and
`Y = λ^{d-1}(Φ'∘φ - (Φ₀∘φ) z)`, `|Y| = λ^{d-1}|Φ∘φ|`, `Dφ(z)Y = λ^d Φ∘φ`.
Checked by hand and numerically at a random point, `d = 3` (errors `1e-10`). Smoothness of `Y` is then `fun_prop`.
For (3): `φ⁻¹(x) = x'/(1+x₀)`.

**(c) `lintegral_comp_invStereo`: use Way 1, and prove the image lemma first.** The lemma to search for is
`TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure`
(`volume.toSphere = comap Subtype.val μHE[finrank ℝ E - 1]`); on `ℝ^d` use
`InnerProductSpace.euclideanHausdorffMeasure_eq_volume`. The south pole is null as `d ≥ 1`; the total mass is
the vendored `surface_real_univ`. Order: `dist_invStereo_sq`, image lemma, this one. The lemma is
visible in `SphereBoundary.lean` with its present imports (Lean, `scratch/rv2_i.lean`).

**(d) `preimage_essentialBoundary_invStereo`: quantitative inclusions.** `λ(w) = 1 + φ₀(w)`, so
`|λ(w) - λ(z)| ≤ |φ(w) - φ(z)|`. If `|φ(w)-φ(z)| ≤ ρ < λ(z)` then `|w-z| ≤ ρ/√(λ(z)(λ(z)-ρ))`. This proves the
left inclusion with no compactness; the right one is continuity of `λ`. Density one: `TauCeti.hasDensityAt_compl_zero_iff`
(needs `NullMeasurableSet`, and small closed balls with positive finite measure).

**(e) Finiteness.** Criterion:
`TauCeti.exists_perimeter_ne_top_of_euclideanHausdorffMeasure_essentialBoundary_inter_ne_top`; its hypothesis is
exactly "finite on compact sets". Its conclusion is about `perimeter`: rewrite with `TauCeti.perimeter_def` to get
the `totalVariationOn` form. If both sides are infinite: `ofReal(ω_d⁻¹) * ∞ = ∞`.

## Implementation notes
* The module is split into `SphereBoundary/Stereo` (the chart `φ`, measures, measure theoretic
  boundary), `SphereBoundary/PullBack` (the field `Y`) and `SphereBoundary`.
* The formulas are those of (b): `Y = λ^{d-1}(Φ' - Φ₀ z)`. The identity `div Y = λ^d (div Φ) ∘ φ`
  (`divergence_pullField`) holds for `d ≥ 1`; only the cut-off needs `d ≥ 2`.
* Cut-off: the error term is bounded by `C (1+|z|²)^{-(2d-1)/2}`, integrable for `d ≥ 2`, and it
  vanishes near every point for large `R`; dominated convergence replaces the estimate on the annulus.
* The null set of the south pole is `euclideanHausdorffMeasure_inter_range_invStereo`.
* Names: the theorems of `Stereo` no longer have the suffix `_aux`; the wrappers in
  `SphereBoundary` are gone.
