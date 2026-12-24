# Referee rv1: Euclidean part, variance, Ginibre
Scope: `Defs`, `Kernels`, `Constants`, `Regularization`, `NormRepresentation`, `EssentialBoundary`, `Variance`, `Ginibre`, `FiniteGinibre`; M01, M02, M03, M04, M09, M11. PDF pages read as images: 4-8, 10, 11, 13, 15-17, 25-33.
Lean checks: `scratch/rv1_a.lean`, `rv1_b.lean`, `rv1_c.lean` (all run with `scripts/lbuild --file`).

## Verdict
No false statement found, no blocker. Two statement changes are needed before freezing (F1, F2) and three written proofs have a step that fails as written (F3-F5).

| Module | Verdict |
|---|---|
| Defs | accept |
| Kernels | accept |
| Constants / M01 | accept |
| Regularization / M02 | accept statements; repair two steps of M02 (F3, F4) |
| NormRepresentation / M03 | accept after F2 |
| EssentialBoundary / M04 | accept; complete proof supplied (F6) |
| Variance / M09 | accept after F1 |
| Ginibre / M11 | accept statements; repair one step (F5) |
| FiniteGinibre / M11 | accept |

## Majors
**F1. `Variance.evariance_linStat_dppMeasure`: `[SFinite μ]` must be `[SigmaFinite μ]`.** The three lemmas that M09 names (`memLp_linStat_dppMeasure`, `variance_linStat_dppMeasure`, `isProbabilityMeasure_dppMeasure`) are stated under `variable [SigmaFinite μ]`; Lean answers `failed to synthesize SigmaFinite μ` (first version of `rv1_a.lean`). By a paper argument, not checked in Lean, the `SFinite` statement is still true (`K(x,x)` is integrable, so the process lives on a σ-finite part), but it needs a restriction argument about `Measure.pi` that nobody wants. All uses (`volume`, `normSphereMeasure`) are σ-finite.
Fix: replace `[SFinite μ]` by `[SigmaFinite μ]` in this theorem only. With it the proof is 15 lines and is done, without `sorry`: theorem `ev` in `scratch/rv1_a.lean`. `varianceForm_le` is right with `SFinite`.
Outside my scope, same defect: `CentralLimit.lean:38` has `variable … [SFinite μ]` and its theorems (lines 45-48) use `dppMeasure μ K n`; change it to `[SigmaFinite μ]`.

**F2. `NormRepresentation`: the hypothesis `(hΩ : IsOpen Ω)` is unused** in `tendsto_interaction_asympRadial`, `tendsto_interaction_one_asympRadial` and `tendsto_interaction_one_asympRadial_of_isWeakGradient`. M03 uses (a), (b), (c) only for the compact set `K₀ = tsupport f ⊆ Ω`; openness never enters. The unused-variable linter will fire and `GUIDE_impl.md` tells the implementer to stop there.
Fix: delete `(hΩ : IsOpen Ω)` from the three statements, say in the docstring "`Ω` need not be open", and delete the last line of M03.

**F3. M02, `gradEnergy_le_liminf_regularize`: the named lemma does not give `‖G‖_p ≤ liminf`.** `MeasureTheory.Lp.exists_strictMono_tendsto_integral_inner_of_eLpNorm_le` (exists, compiled) takes one constant `C : ℝ≥0` with `eLpNorm (u n) p ≤ C` for **all** `n` and returns `‖H‖_p ≤ C`.
Fix, replace the text by: "Let `ℓ` be the liminf, `ℓ < ∞`. For every real `c > ℓ` there is a subsequence with `∫|∇f_{n_k}|^p ≤ c` for all `k` (`Filter.exists_seq_forall_of_frequently` and a strictly monotone extraction). Apply the lemma with `C = c^{1/p}`: a weak limit `G_c` with `∫|G_c|^p ≤ c`. It is a weak gradient of `f`, so `gradEnergy p f ≤ c`. Let `c ↓ ℓ` (`le_of_forall_gt`)." Different `c` may give different `G_c`; this is harmless, as `gradEnergy` is an infimum. Say also: `q` is the conjugate exponent, with instances `Fact (1 ≤ p)`, `Fact (1 ≤ q)`, `HolderConjugate p q` in `ℝ≥0∞`, `q ≠ ∞` because `p > 1`; the test field enters as `MemLp.toLp`.

**F4. M02, `interaction_le_liminf_regularize`: the integrand need not converge a.e.** The weight `g` may be `∞` on a set of positive measure. If `f(x) = f(y)` and `f_n(x) ≠ f_n(y)`, the integrand is `∞` for every `n` and `0` in the limit (`rv1_c.lean`, first example). The statement is true.
Fix: before Fatou use the pointwise inequality `b * c ≤ liminf (a_n * c)` for `a_n → b` in `[0,∞]`: for `b = 0` the left side is `0`, otherwise `ENNReal.Tendsto.mul_const` (proved in `rv1_c.lean`). Apply it with `c = (edist x y ^ p)⁻¹ * g (dist x y)`. The same remark for `interaction_regularize_le`: pull the constant out with `lintegral_mul_const''` (no finiteness), not with `lintegral_mul_const'`.

**F5. M11, projection kernel: the named Gaussian lemma does not apply.** `integral_cexp_neg_mul_sq_norm_add` has the linear term `c * ⟪w, v⟫` with one complex `c` and a real vector `w`. Here the linear term is `L(z ū + u w̄) = L(z + w̄) Re u + L(-i z + i w̄) Im u`, two unrelated complex coefficients.
Fix: use `GaussianFourier.integral_cexp_neg_mul_sum_add` (`ι = Fin 2`, `b = L`, `c = ![L(z + w̄), L(-i z + i w̄)]`) with `Complex.volume_preserving_equiv_pi`. Then `(∑ c_i²)/(4L) = L z w̄` and the integral is `(π/L) e^{L z w̄}`.

## Minors
**F6. M04 can be shorter, and the case `n = 1` lacks a lemma.** `TauCeti.perimeter_le_euclideanHausdorffMeasure_essentialBoundary_inter` (`Slicing/Criterion.lean`, already imported) is `P ≤ H^{n-1}(∂)` in every dimension, so the discussion of `μHE < ∞` disappears. For `≥`: if `P = ∞`, trivial; if `P < ∞` and `n ≥ 2`, the theorem of `EssentialBoundary.lean`. For `n = 1` use `Real.perimeter_eq_encard_essentialBoundary_inter`, `LinearIsometryEquiv.perimeter_preimage` and `TauCeti.euclideanHausdorffMeasure_zero_apply`. I found no lemma in Tau Ceti for the essential boundary under an isometry (only translations): it must be proved.
Both theorems are proved in scratch: `tv` (`rv1_b.lean`, no `sorry`), `eb_preimage` and `p2` (`rv1_a.lean`; its only `sorry` is the imported `totalVar_eq_totalVariationOn`, that is, `tv`). They can be copied. The apply lemma is `TestFunction.divergenceCLM_apply`. Extra imports: `BoundedVariation.Isometry`, `Geometry.Euclidean.Volume.Measure`, both compiled.

**F7. M02: shortcut for the total variation.** `TauCeti.tendsto_lintegral_enorm_fderiv_normed_convolution` and `ContDiffBump.totalVariationOn_normed_convolution_le` (`BoundedVariation/Convolution.lean`, compiled) give `totalVar_le_liminf_regularize` and most of `lintegral_gradient_regularize_le_totalVar`. `regularize f n` is the convolution by `rfl`, and `‖gradient‖ = ‖fderiv‖`. Theorem `t1` in `rv1_a.lean` proves `∫|∇f_n| → totalVar f` (it uses `totalVar_eq_totalVariationOn`, proved in `rv1_b.lean`). Import `LinearStatistics.EssentialBoundary` for `totalVar_eq_totalVariationOn`; there is no cycle.

**F8. M03, step of Fatou.** `MeasureTheory.lintegral_liminf_le'` is already stated for a countably generated filter, also `⊥`. Delete the discussion of sequences.

**F9. M03, `…_asympRadial`, step 2.** For the pairs with `y ∈ K₀` one needs `|ϱ_i(x,y) - h_i(|x-y|)|` symmetric: write "by (d)". For the lower bound use `𝓘 ≥ 𝓘̃ - e_i` and `ENNReal.Tendsto.sub`, valid also if the limit is `∞` since `e_i → 0`. Here `ϱ_i = ofReal (ϱ_i).toReal` by `ne_top`.

**F10. M11 and errata item 7: "not enough if `p ≥ 2`" is imprecise.** `C_{p,n}·n/π = n^{p/2}/Γ(p/2+1)`, so `K_n(z,z) ~ n/π` leaves an error `o(n^{p/2})`, not enough for any `p > 0`, in particular for `p = 1` (Theorem 2.11). Replace by "for any `p > 0`".

**F11. M01.** The polar coordinates lemma is in `TauCeti/MeasureTheory/Constructions/HaarToSphere.lean` (compiled). `Sphere/Moments.lean` and `Sphere/AbsInner.lean` are **not** compiled; `NormRpow.lean` has integrals over balls and their complements, not Gaussian moments. So "search first" ends in the Gaussian computation: name `integral_rpow_mul_exp_neg_mul_rpow` (Mathlib, `MeasureTheory/Integral/Gamma.lean`).

**F12. M02, small details.** `totalVar_eq`: take a strongly measurable representative of `G` before defining `u`; `regularize` is only for real functions, so `φ_n⋆u` is the vector-valued convolution with `lsmul`. `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` exists; the other two names are only descriptions.

**F13. M11, finite kernel.** `integral_moment` in `../MR2956927/WeightedFekete/Ginibre.lean` is `private` and gives the orthogonality of the `ψ_k`; copy it with `integral_Ioi_exp_mul_pow`, `integrable_exp_mul_norm_pow`, `integrable_moment`. Then `isProjectionKernel_of_orthonormal` and `hasTrace_finiteRankKernel` (AnalysisToolkit) finish. `Stirling.le_factorial_stirling` exists.

**F14. Hypotheses that are redundant but not unused; keep.** `hf2` in `IsCentredStat.evariance_eq` follows from `hY` and `hf`. `[Nontrivial E]` in `perimeter_eq_euclideanHausdorffMeasure` (in dimension 0 both sides are 0).

## What was checked and is right
* Constants: `K_{d,2}=1/d`, `K_{2,1}=2/π`, `K_{d,1}=ω_d/(πω_{d-1})`; `∫h_{p,L}=1` (also numerically, `p=-1.5, .5, 1, 2`); `1/(4π)=(1/2π)(1/2)`; `1/(2π√π)=(1/(4√π))(2/π)`; bound `2C‖f‖²` of `varianceForm_le`. `harmonicSeminormSq`: the constant agrees with Darboux's formula and `π_L ~ 2L^d/Γ(d+1)`. `besselKernel`: Fourier transform of the ball of radius `L/2`. `spinor`: equal to `(z,1)/√(1+|z|²)`.
* `norm_ginibreKernel_sub_finiteGinibreKernel_le` and `norm_finiteGinibreKernel_le`: 1500 random points, `N ≤ 25`, 80 digits: no violation, largest ratio 0.37 in the first.
* Junk values: diagonal `0/0 = 0` in `interaction`, `gagliardoHalf`; `N = 0` in all the statements on the finite ensemble; `l = ⊥` (limits trivial, liminf `= ⊤`); `L ≤ 0` (only eventually); `f` without weak gradient (`⨅ ∅ = ⊤`, and `0 * ⊤ = 0` when `∫g = 0`); `(b)` with `toReal` (value 0 if the integral is `∞`, so it is excluded eventually); `tsupport f = ∅`; `C < 0` in `varianceForm_le` (then `X` is empty); dimension 0 in `Regularization`; sets of infinite area in `tendsto_varianceForm_ginibreKernel_indicator`.
* Instances: `volume` on `ℂ` is the one of the inner product space; `SigmaFinite`, `SigmaCompactSpace`, `SFinite (N ω)` are found in the context of `Variance`.

## Errata of the paper
Items of `notes/first_reading.md`: **5** confirmed (`k_{d+2}² ~ θ^{-(d+3)}` needs `H^{3/2}`; and (21) uses Proposition 2.14 only for `d(x,y) < 2c_M`). **6** confirmed, all four points. **7** confirmed, with the correction F10. **9** confirmed. **10** confirmed. **13** confirmed: convolution with `(L/π)e^{-L|z|²/2}` has norm `(L/π)(2π/L) = 2`.
New:
* p. 4: the limit process of kernel `π^{-1}e^{-|z-w|²/2}` has first intensity `1/π`, not one.
* p. 5: `W^{1,p}(𝕄) = {f ∈ L¹ …}`: should be `L^p` (for `𝕄 = ℝ^d` it matters).
* p. 25, last display of the page, and its continuation on p. 26: the domain `B(x,δ)^c` should be `B(x,δ)` (or `B(x,1)`), where (c) is assumed.
* p. 15-17: `|||·|||` in (20) has the factor `1/(2π)` and no other constant, while in (10) it must contain `(Γ(d+1)/2)^{1-1/d}Γ(d/2+1)²/(πΓ(d+1)²)`; the paper does not say so. The definition in `Kernels.lean` is the one of (10).
* p. 29, proof of Theorem 2.7: "`f ∈ H¹(𝕊^d)`" should be `f ∈ L²(ℂ)`.
* p. 31, proofs of Theorems 2.10 and 2.11: `K_N(z,w)²` should be `|K_N(z,w)|²`, and `ϱ_{p,N}(|z-w|)` should be `ϱ_{p,N}(z,w)`: it is not radial.
* Lemma 2.18 is printed for `p > -2`, but `p`-mollifiers are defined for `p ≥ 1`; the Lean statement has `p ≥ 1`.
