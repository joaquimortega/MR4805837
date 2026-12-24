# Review rv2: the sphere (M05, M06, M07, M08, M10, M14, M15)

Scope: `SphereGeometry`, `SphereCalculus`, `NormRepresentationSphere`, `SphereBoundary`,
`SphericalEnsemble`, `HarmonicKernel`, `RoughHarmonic` and their blueprints.

How things were checked. *Lean*: `scratch/rv2_{a,…,i}.lean` with `scripts/lbuild --file`
(a–f contain, on purpose, some `#check`s or terms that fail; g compiles completely, without `sorry`).
*Numerics*: `scratch/rv2_num.py` (double precision, scipy). *Hand*: everything else, in particular
the truth of the statements. No statement of the modules was proved in Lean by this review.

## Verdicts

| Module | Statements | Written proof |
|---|---|---|
| M05 `SphereGeometry` | true, no change | correct; imports missing (5) |
| M06 `SphereCalculus` | true, no change | correct; names and one import (6) |
| M07 `NormRepresentationSphere` | true, no change | correct |
| M08 `SphereBoundary` | true; drop one hypothesis (2) | two steps would stop an implementer (2), (3) |
| M10 `SphericalEnsemble` | true, no change | correct; one named route is private (9) |
| M14 `HarmonicKernel` | true, no change | **gap: `κ_L → 1`** (1); import missing (4) |
| M15 `RoughHarmonic` | true, no change | correct; citation number (10) |

**No blocker.** Majors: 1, 2, 3, 4, 5. The rest is minor.

Junk values and small cases looked at by hand: `d = 1` everywhere (`K_{1,p} = 1`, `ω_0 = 2`; `O(2)`
contains the reflections, so `±e₁` have the same weight); `d = 0` for the lemmas without `hd`; `L = 0, 1`
(only limits, or excluded by `1 ≤ L`, `2 ≤ L`); `N = 0` (kernel 0, trace 0), `N = 1`; antipodal points;
the north pole of the spherical ensemble; the diagonal (`0^p / 0^p * ϱ = 0` in `ℝ≥0∞`); mass `0`
or `∞`; energy `0` or `∞`; `l = ⊥`; `f ∈ L¹` only. The metric of `Sph d` is chordal and `HasDensityAt`
uses its closed balls; this is consistent with `μHE` on the sphere.

## Majors

### 1. M14, `exists_abs_norm_harmonicKernel_sq_sub_le`: `κ_L → 1` is not available as claimed
The blueprint says that `JacobiMean/Value.lean` "gives the limit of the normalized `E(π/2)`". It does
not. Its only public result on this is the **upper** bound `JacobiMean.exists_meanE_le`
(`E(π/2) ≤ (1/(πL))(1 + C₀ log L/L)`), and the integral lemmas next to it (`integral_jacobiU_sq_le`,
`integral_meanG_mul_sq`, `le_integral_meanE`, `abs_integral_meanQ_le`, `integral_inv_meanDist_le`, …)
are `private`. The lower bound must be proved. Three descriptions of the blueprint are also wrong:

* `meanG d t = sin(t/2)^(d+1) * cos(t/2)^(d-1)` exactly: not `sin^d…`, and no constant.
* "`y'/N` against `z√G/N`: they differ by `O(1/(Lm))` terms" is false: they are **equal**. With
  `y = √meanG·meanV`, `y₁ = √meanG·meanZ`: `y' = y₁`, `y₁' = -(N²+q)y`. Proved in Lean:
  `rv2_ode` in `scratch/rv2_d.lean`, from `hasDerivAt_meanG/V/Z`, `sin_cos_half_pos`, `HasDerivAt.sqrt`.
* "`m(t)≥sin t·(π/2)^{-1}…`": all that is needed is `sin t ≤ min t (π-t) = meanDist t`.

**Proposed text** (replace the bullet (19); names in `HarmonicEnsemble.JacobiMean` unless said).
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
   proved in Lean: `rv2_int` in `scratch/rv2_g.lean` (from `HarmonicEnsemble.integral_jacobiU_sq`).
   So `L E₀ (π + o(1)) = 1 + o(1)`. `exists_meanE_le` is not needed.
5. `HarmonicEnsemble.norm_sq_harmonicKernel`: `|K_L|² = A_L² P_L(cos θ)²`, `A_L = π_L/P_L(1)`,
   `A_L = Γ(L+d)Γ(d/2)/(Γ(d)Γ(L+d/2))` (`HarmonicEnsemble.dimPoly_div_eval_one`), so
   `A_L/L^{d/2} → Γ(d/2)/Γ(d)`.
6. `κ_L := A_L² E₀/(2 L^{d-1} jacobiConst d)`. By 4, 5 it tends to
   `Γ(d/2)²/(2πΓ(d)² jacobiConst d) = 1`. A convergent sequence is bounded, so the error is
   `A_L² L^{1-d}·C E₀/(L m) ≤ C'/(L m) ≤ C'/(L sin θ)`.

**Gamma ratios.** No public lemma was found by search; `tendsto_pochRatio_div_rpow` is private. Copy
`rv2_prod`, `rv2_ratio` of `scratch/rv2_g.lean` (compiled): for `s > 0`,
`Γ(n+1+s)/(n! n^s) → 1`, from `Real.GammaSeq_tendsto_Gamma`. Use it with `s = d` and `s = d/2`
and `Real.Gamma_add_one`; it also gives `tendsto_spherePolysDim_div` with `HarmonicEnsemble.dimPoly_eq_Gamma`.

Numerics (`d = 1..5`): `κ_400 = 1.0000, 1.0025, 1.0075, 1.0151, 1.0252`, and
`πLE₀ = 0.999, 0.998, 0.994, 0.990, 0.985`. The least `C` in (19) stays bounded for
`L = 2, 5, 20, 100, 400`: at most `0.15`.

### 2. M08: there is no measurability lemma for `essentialBoundary`
The last line of M08 relies on a "Tau Ceti `measurableSet_essentialBoundary`-type lemma". A search of
Tau Ceti finds none (only `measurableSet_reducedBoundary`). It is needed only because
`euclideanHausdorffMeasure_image_invStereo` assumes `hB : MeasurableSet B`.
**Fix: delete `hB`; the statement is true for every set `B`.**
```lean
theorem euclideanHausdorffMeasure_image_invStereo (k : ℕ) (B : Set (EuclideanSpace ℝ (Fin d))) :
    μHE[k] (invStereo d '' B) = ∫⁻ z in B, ENNReal.ofReal (confFactor z ^ k) ∂μHE[k]
```
Proof: take the Borel pieces on the whole space, `C_j = {z | q^j ≤ λ(z) < q^{j+1}}`, `j ∈ ℤ`.
* Right side: `∫⁻_B f = ∑_j ∫⁻_{C_j} f d(μ.restrict B)`, by `lintegral_iUnion` for `μ.restrict B`
  (compiled: `rv2_restrict` in `scratch/rv2_e.lean`), and `μ.restrict B C_j = μ(C_j ∩ B)`.
* Left side: `D_j = φ(C_j)` is Borel (`φ` is an embedding with open range), the `D_j` are disjoint and cover
  `φ(B)`, so `μ(φB) = ∑_j μ(φB ∩ D_j) = ∑_j μ(φ(B ∩ C_j))`: `measure_iUnion` for `μ.restrict (φB)`.
* On `B ∩ C_j` the Lipschitz sandwich needs no measurability.

`weightedPerimeter_eq_lintegral_essentialBoundary_inter` does not ask for it either. So nothing else is needed.

### 3. M08, `spherePerimeter_eq_weightedPerimeter` and `lintegral_comp_invStereo`: missing steps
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

### 4. M14, (18): the lemma exists but is not visible
Name: `HarmonicEnsemble.exists_abs_eval_cos_jacobiPoly_mul_le` (`HarmonicEnsemble/Sphere/Jacobi.lean:577`).
`JacobiBounds.lean` imports that file privately, so it is an unknown identifier with the present imports of
`HarmonicKernel.lean` (Lean, `scratch/rv2_b.lean`). **Fix:** add `import HarmonicEnsemble.Sphere.Jacobi`
(a non-public import suffices for proofs; Lean, `scratch/rv2_d.lean`).

### 5. M05: two imports are missing in `SphereGeometry.lean`
`HarmonicEnsemble.lintegral_geoDist` (for `lintegral_comp_geoDist`) and `AnalysisToolkit.planeRotation` (for
(R1)) are unknown there (Lean, `scratch/rv2_c.lean`). **Fix:** add `import HarmonicEnsemble.Zonal` and
`import AnalysisToolkit.Sphere.Euclidean.PlaneRotations`. The first is stated with `geoDist z x`; ours has
`geoDist x y` with `x` the variable: rewrite with `geoDist_comm`. For (R1) use `planeRotation` only, not
the product of reflections.

## Minors

6. **M06.** (a) `ae_eq`: the lemma to use is Mathlib `ae_eq_zero_of_integral_contDiff_smul_eq_zero`; it holds for
   any measure on a finite dimensional space with `LocallyIntegrable f μ`. Apply it on `ℝ^{d+1}` to `σ.map (↑)`.
   The remark that it needs a manifold is wrong. (b) Weak compactness:
   `MeasureTheory.Lp.exists_strictMono_tendsto_integral_inner_of_eLpNorm_le`; it is not visible: add
   `import TauCeti.MeasureTheory.Function.Lp.Dual`. (c) `isSphereC1_sphereRegularize` and
   `tendsto_lintegral_sphereRegularize_sub` have no `hd`, but the blueprint cites
   `lintegral_haarRot_circlePoint`, which has it. Use `TauCeti.Probability.map_smul_haarProb`, for any `x₀` and `d`.
   (d) Polar coordinates: `TauCeti.integral_eq_integral_toSphere_integral_Ioi`.
7. **Recipes for `Rot d`** (Lean, `scratch/rv2_f.lean`). `(continuous_id.smul continuous_const).measurable`
   for `g ↦ g • x` fails with a timeout of the type class search for `SMul (Rot d) (Sph d)`. These work: `by fun_prop`
   for `Continuous fun g : Rot d ↦ g • x`; `continuous_smul` for the pair; `rfl` for `↑(g • x) = (g : _ →L[ℝ] _) x`;
   `mul_smul`. For right and inversion invariance write `haveI := TauCeti.isMulRightInvariant_haarProb (Rot d)`
   and `haveI := TauCeti.isInvInvariant_haarProb (Rot d)`, then `lintegral_mul_right_eq_self`, `lintegral_inv_eq_self`.
   `uniformSphereMeasure` is not exposed: use `uniformSphereMeasure_def`, not unfolding. Add this to M05.
8. **M14, transfer.** `harmonicKernel`, `normSphereMeasure`, `spherePolysDim`, `sphereArea`, `geoDist` agree with the
   vendored ones by `rfl` (Lean, `scratch/rv2_a.lean`). `hasTrace` transfers directly;
   `isProjectionKernel_harmonicKernel` with `⟨h.measurable, h.memLp, h.conj_apply, h.integral_mul⟩`,
   `h := HarmonicEnsemble.isProjectionKernel_harmonicKernel hd L`.
9. **M10.** `integral_sphereCoherentVector_mul_conj` is private. Use the public
   `AnalysisToolkit.integral_inner_sphereCoherentVector` with `n = N-1` and vectors `u, v` of `ℂ^N`; this also covers
   the pole, since any `s(x)` gives a vector. Measure: `AnalysisToolkit.map_sphereOfComplex_chordalMeasure`
   (the factor `(4π)⁻¹`). `C_{1,N}`, `C_{2,N}` at `N = 10⁴`: `1.77243` (`√π = 1.77245`) and `3.99987`.
10. **Numbers of formulas.** The PDF and the numbering of `\label` in the TeX agree: `π_L` is **(4)**, the bound of
    the kernel is **(16)**, Szegő's formula is **(17)**, the limit of `C_L` is **(35)**. The scaffold says (3), (18), (19)
    (`HarmonicKernel.lean:18,46,52,62`, README line 19, M14, M15, M18) and (33) (`RoughHarmonic.lean:37`, README
    line 33). Replace. This report keeps (18), (19) for the scaffold's names.
11. **M07.** `[l.IsCountablyGenerated]` (`NormRepresentationSphere.lean:45`) looks unnecessary in all four
    theorems: the bounds hold for each `i`, and `liminf`/`limsup` comparison works for any filter. Drop it if
    the proofs confirm it; it is harmless.
12. **Style.** Unused binder `h0` in `SphereBoundary.lean:32`; lines over 100 characters `HarmonicKernel.lean:63`,
    `RoughHarmonic.lean:64`.

## Constants
| Constant | Check |
|---|---|
| `K_d = ω_d/(π ω_{d-1})` | equal to the Gamma expression, `d = 1..4` (numerics) |
| `B_d = 2^{d+2}ω_{d-1}Γ(d/2+1)²/(πω_dΓ(d+1)²)` | slope of `C_L/L^{d-1}` in `log L`, `L = 1000→2000`: `.6364, .632, .312, .1023` against `.6366, .6366, .3183, .1061` for `d = 1..4`, and approaching |
| `C_d = 2^{d+1/d}Γ(d/2+1)²/(dπ²Γ(d+1)^{1+1/d})` | equal to `(1/d)(Γ(d+1)/2)^{1-1/d}B_dK_d/2`, `d = 1..4` |
| `∫_ε^{π-ε}θ/sin²(θ/2) = 4+4log 2-4log ε+O(ε)` | `ε = 10⁻³`: `34.400` against `34.404`; the paper's (36) gives `11.6` |
| `√π`, `4`, `1/(4π√π)`, `K_{2,2} = 1/2` | hand and numerics |

## Errata of the paper
Items 1, 2, 3, 11, 15 of `notes/first_reading.md`, compared with the images of the pages: **all confirmed**. Items 5 and
16 (p. 16) also confirmed. Precisions and new ones, candidates for NOTEBOOK.md:
* p. 8, Theorem 2.3: printed `2^{1/d}Γ(d/2+1)²/(dπ^{3/2}Γ(d+1)^{1+1/d})`; right: `2^{d+1/d}`, `π²`, and `1/ω_d` if
  written with `H^{d-1}`.
* p. 19, (31): printed `lim_{L→∞}lim_{δ→∞}`; it must be `lim_{δ→0}limsup_{L→∞}`.
* p. 23, end of the proof of Theorem 2.3: `∫_{B(y,δ)^c}ϱ_L` is `O(1/log L)`, not `O(1/L)`: the integral of `|K_L|²` there is
  of order `L^{d-1}` and `C_L ~ L^{d-1}log L`. The conclusion holds.
* p. 23: the order of the smooth statistic is `L^{d-1}`, printed `L^{d+1}`; "`+O(1)`" after `(1/π)log L/L` must
  be `O(1/L)`.
* p. 14, proof of Theorem 2.2: `Var(n_A)` should be the variance of the linear statistic, and the factor `1/2` is lost.
* Simplification: the proof of (17) by variation of constants gives phase and amplitude at `π/2`; the
  amplitude follows from the norm `∫u²`, so neither Szegő's theorem nor the exact phase is needed.
