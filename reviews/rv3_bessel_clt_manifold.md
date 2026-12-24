# Referee rv3: Bessel, central limit theorem, quadratic forms, manifold
Scope: `BesselAsymptotics`, `RiemannLebesgue`, `BesselProcess`, `QuadraticForms`, `CentralLimit`, `SmoothHarmonic`, `Discrepancy`; M12, M13, M16, M17, M18, M19; the statements of `Variance` and `HarmonicKernel` that they use. PDF pages read as images: 4, 5, 7, 8, 11-18, 31-34.

How things were checked. **Lean**: only what is marked "compiled" below (`scratch/rv3_c.lean`, `rv3_c2.lean`, `rv3_c3.lean`, `rv3_c4.lean`, `rv3_CL.lean`, `rv3_D.lean`, `rv3_Q.lean`). **Numerically**: what is marked "numerical" (`scratch/rv3_num.py`, `rv3_num2.py`). Everything else, in particular the truth of the statements, is by reading and hand computation.

## Verdict
No false statement found, no blocker. One hypothesis to change (F1); three written proofs to repair or complete (F2-F4).

| Module | Verdict |
|---|---|
| BesselAsymptotics / M12 | accept statements; replace the written proof (F3) |
| RiemannLebesgue / M13 | accept |
| BesselProcess / M13 | accept; add one lemma (F5) |
| QuadraticForms / M16 | accept |
| CentralLimit / M17 | accept after F1; complete the written proof (F4) |
| SmoothHarmonic / M18 | accept; add one lemma (F5) |
| Discrepancy / M19 | accept statements; one step fails as written (F2) |

## Majors

**F1. `CentralLimit.lean:38`, `[SFinite μ]` must be `[SigmaFinite μ]`** (and `Variance.evariance_linStat_dppMeasure`; same finding as rv1 F1). `norm_integral_exp_linStat_mul_sub_one_le` and `tendsto_integral_exp_linStat` need `TauCeti.integral_prod_determinantalEnsemble` and the lemmas on `dppMeasure`, all of which ask for `[SigmaFinite μ]` (compiled `#check`). With `SFinite` the statement is still true, by hand: `∫K(x,x)=n<∞`, so `{K(x,x)>0}` is σ-finite and carries everything. But this needs a restriction argument for `Measure.pi` that M17 does not give.
Fix: `variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]`. The module elaborates with it (compiled, `rv3_CL.lean`). All the uses are finite measures or `volume`. `varianceForm_le` and `exists_lintegral_mul_kernel_le` can keep `SFinite`.

**F2. M19, `ae_tendsto_discrepancy`: `measure_le_abs_countIn_sub_le_min` gives nothing when the variance is 0.** Its exponent is `min (u²/(4 Var)) (u/2)` and in Lean `u²/(4·0)=0`, so the bound is `2` (compiled). This does happen: `∅ ∈ 𝒜_k`, and balls equal to `M`.
Fix: use `measure_le_abs_countIn_sub_le` (`0≤t≤1`: `≤ ofReal (2 exp (-(t u) + t² Var))`) with `u=ηN`, `t=η/2`, `0<η≤1`, `Var≤N`. The bound is `2 e^{-η²N/4}`. Proved without `sorry`: theorem `conc` in `rv3_D.lean`, which can be copied. `Var≤N`: `variance_countIn_dppMeasure` gives `Var=∫_{A×Aᶜ}|K|²≤∬|K|²=∫K(x,x)=N` (`IsProjectionKernel.integral_norm_sq`, `HasTrace`). Then `∑_k C N_k^{m+1} e^{-η²N_k/4}<∞` since `N_k≥k`.

**F3. M12, `exists_norm_besselJ_sub_le`: the text mixes two proofs and the first one is not complete** (it needs the asymptotics of the derivative, and an `O(t^{-3/2})` error at `ν=0` that it only sketches). There is no asymptotic formula for `J_ν` in Mathlib or Tau Ceti. `Bessel/HalfOrder` (`J_{1/2}`) is **not** compiled in Tau Ceti. Replace the paragraph by:

1. *ODE.* `u_ν(t)=√t J_ν(t)` is `C²` on `(0,∞)` and `u''=-(1-(ν²-1/4)/t²)u`. This is already proved by the same author in `../MR4348905/PolyInterp/Fuglede/Bessel.lean:280`, `exists_hasDerivAt_sqrt_mul_bessel` (no `sorry`), for `besselStar ν r=r^{-ν}J_ν(r)`. Copy with a provenance line: `hasDerivAt_besselStar`, `besselStar_contiguous`, `exists_hasDerivAt_sqrt_mul_bessel`, `exists_besselWave`, `norm_le_mul_exp_of_deriv_le`, `norm_besselWave_sub_le` and the definition of `besselStar` (`PolyInterp/Defs.lean:241`). Its imports `Zonal.MehlerHeine` and `Ball.Average` are for other parts of that file. Link: `besselJ a x=(x/2)^a·₀F₁(a+1; -(x/2)²)` by definition.
2. *Limit.* `F=e^{-ir}(u'+iu)` satisfies `‖F'‖≤K r^{-2}‖F‖`. So it is bounded on `[1,∞)`, it is Cauchy, and `F=F_∞+O(1/r)`. With `F_∞=b+ia`: `u=a cos t+b sin t+O(1/t)` and `u'=-a sin t+b cos t+O(1/t)`.
3. *Recurrence.* `J_{ν+1}=(ν/t)J_ν-J_ν'` (`Complex.hasDerivAt_besselJ`, compiled; the real variable version is `.comp_ofReal`, compiled in `rv3_c4.lean`) gives `a_{ν+1}=-b_ν`, `b_{ν+1}=a_ν`.
4. *Odd `d`.* Start at `ν=-1/2`, not at `1/2`: `TauCeti.cpow_mul_besselZonal_eq_gamma_mul_besselJ` with `n=1` and `TauCeti.besselZonal_one` (both compiled) give `J_{-1/2}(t)=√(2/πt)cos t`, so `(a,b)=(√(2/π),0)`. Step 3 gives `J_{1/2}(t)=√(2/πt)sin t`, exactly.
5. *Even `d`.* `ν=0`: `Complex.besselJ_zero_left_eq_integral` (compiled) is `J_0(t)=(2π)^{-1}∫_0^{2π}e^{it cos θ}dθ`. By symmetry it is `(2/π)∫_0^1cos(tu)(1-u²)^{-1/2}du`. Then (A) and (B) of M12. Only the error `O(1/t)` is needed, to identify `a=b=1/√π`; delete the discussion of the boundary terms and "do one more integration by parts". `Complex.integral_cpow_mul_exp_neg_mul_Ioi` exists.

Checked numerically: the pairs `(a,b)` and the `O(1/t)` error for `ν=-1/2,…,7/2` and `ν=0,…,4`.

*`besselKernel_eq_integral`*: name the source. `integral_exp_inner_ball` (`MR4348905/…/Bessel.lean:196`): `∫_{closedBall 0 1}e^{i⟨x,ξ⟩}=(2π)^{n/2}besselStar(n/2)‖ξ‖` for `n≥1`, **also at `ξ=0`**. Scale by `L/2`: `(L/2)^d(2π)^{d/2}(πLr)^{-d/2}J_{d/2}(πLr)=(L/2r)^{d/2}J_{d/2}(πLr)`; the sphere is null, so open or closed ball does not matter. It needs the private lemmas `integral_pow_two_mul_jacobiMeasure`, `integral_inner_pow_ball(_odd)`, `factorial_two_mul_eq`, and `Ball.Average`. Alternative: `fourier_indicator_ball` (`MR3742810/PeriodicRiesz/Special/BallEnergy.lean:441`), only for `ξ≠0`; `x=y` is then the volume.

**F4. M17: two library lemmas to name, and one interface.**
* Expectation of a product: `TauCeti.integral_prod_determinantalEnsemble` (`Probability/Determinantal/Ensemble.lean:264`, compiled): `∫∏_j u(x_j)=det(∫φ_i u conj φ_j)`. This is the **transpose** of `(⟨φ_i,e^{itf}φ_j⟩)`: use `Matrix.det_transpose`. Bridge: `IsProjectionKernel.exists_finiteRankKernel` and `dppMeasure_finiteRankKernel`.
* Jacobi's formula: `Matrix.hasFDerivAt_det`, `HasDerivAt.matrix_det` (Tau Ceti `Analysis/Calculus/FDeriv/Det/Basic.lean`, compiled). `matrix_det` has the variable in the same field as the entries, so it does not apply to `s ∈ ℝ` and complex entries. Bridge, proved without `sorry` (theorem `jac` in `rv3_c4.lean`):
```lean
theorem jac {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℂ) (A' : Matrix (Fin n) (Fin n) ℂ) (a : ℝ)
    (h : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) a) (hd : IsUnit (A a).det) :
    HasDerivAt (fun t ↦ (A t).det) ((A a).det * ((A a)⁻¹ * A').trace) a := by
  open scoped Matrix.Norms.Operator in
  have h1 : HasDerivAt A A' a := hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ h i j
  have h2 := ((Matrix.hasFDerivAt_det hd).restrictScalars ℝ).comp_hasDerivAt a h1
  exact h2
```
* The text leaves open "vectors and matrices, not operators, if easier". Decide it: `B(s)`, `Â`, `D(s)` are `n×n` matrices with the operator norm of `EuclideanSpace` (`Matrix.Norms.L2Operator`), because step 3 uses `‖e^{-isÂ}‖=1`, which is false for the `L∞` operator norm of `jac`. `w_j(s)=Qe^{isA}φ_j` are vectors of `H`, and `‖w‖²_{HS}=∑_j‖w_j‖²`. `jac` has entrywise hypotheses, so the two norms do not meet.
* Last line of M17: for `M<0`, `X` is empty and `n=0`, but `dppMeasure` is a **Dirac mass** on the unique point of `Fin 0 → X`, not the measure `0`. Replace by: "the integral is 1, the variance is 0 and both sides are 0".

Steps 1-5 and all the constants are right (hand computation): `|η|≤(2+2/7)s²MV≤3s²MV`, so `|ψ-1|≤e^{Mt³V}-1`. Numerically, with 19938 random projections and diagonal `f`, `|t|M≤1/2`: the largest ratio of the two sides of the Lean statement is 0.08.

## Minors

**F5. M13, M18: "the image under the distance is `≪dt`" should be a lemma.** It is the hypothesis of `tendsto_integral_mul_cos` and it is hidden in a parenthesis. State:
* `volume {t ∈ T}=0 → (volume.prod volume) {p | dist p.1 p.2 ∈ T}=0` on `ℝ^d`, `d≥1`: `Measure.prod_apply`, translation, and `lintegral_eq_lintegral_toSphere_lintegral_Ioi` (or the name in M01).
* the same for `(normSphereMeasure d).prod (normSphereMeasure d)` and `geoDist`: from `lintegral_comp_geoDist` (M05) with `F=1_T`.

**F6. M13: the integral of the cosine in (b).** The text is right: by parts, `|∫_1^L cos(2πs-φ)ds/s|≤1/π`. Do not try Riemann–Lebesgue there. If a library lemma is preferred: `TauCeti.norm_integral_mul_cexp_le_of_le_abs_deriv` (compiled) with `ψ(s)=1/s`.

**F7. M19, details for a literal implementer.**
* With `r=0`, `exists_volume_annulus_le` gives the ball itself (`Metric.ball z 0=∅`): delete "plus the centre".
* `riemannianVolume` is a finite measure (instance, compiled), and `normVolume` is a probability measure for `M` nonempty: proved in `rv3_D.lean` (`finnorm`), with the extra import `TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support` for `IsOpenPosMeasure`.
* `exists_volume_ball` is a two-sided estimate only for `r<r₀`. For `r₀≤ε≤1` use monotonicity, `vol(B(z,ε))≥vol(B(z,r₀/2))≥c`, uniform in `z`; no compactness argument is needed.
* `laplaceKernel`: reindex `idx L ≃ Fin card`, put `ψ_i=√(vol M)φ_i`, then `isProjectionKernel_of_orthonormal` and `hasTrace_finiteRankKernel`.
* `L_k→∞`: `idx` is monotone in `L`, so `L_k≤Λ` gives `N_k≤card idx(Λ)`, false for large `k`.
* `M` empty: `discrepancy` is `⨆` over an empty type, equal to 0. Treat it first.

**F8. M16.** `TauCeti.Manifold.isGeodesicSpace_of_completeSpace` has `I` explicit and its hypotheses are those of `exists_lintegral_mul_kernel_le_manifold` (compiled `#check`). The file is `Geometry/Manifold/Riemannian/Geodesic/MetricSegment.lean`. For the sphere, `AnalysisToolkit` `exists_orthonormal_geodesic` and `exists_geoDist_eq` give the midpoints also for antipodal pairs.

**F9. M12, `isProjectionKernel_besselKernel`.** Plancherel in Mathlib: `MeasureTheory.Lp.norm_fourier_eq`, `MeasureTheory.Lp.inner_fourier_eq` (`Analysis/Fourier/LpSpace.lean`). They are for classes in `Lp`; the step "the `L²` transform of `1_B` is a.e. the integral" must be written down.

**F10. Duplicates.** `HarmonicEnsemble` (vendored) and `AnalysisToolkit` both define `geoDist`, `Sph`; in every module `open` only `AnalysisToolkit`, to avoid ambiguous names.

## Errata of the paper
Checked on the PDF and right in `notes/first_reading.md` and `NOTEBOOK.md`: items 4, 5 (including the withdrawal of its second half: on `𝕊^d` one takes `c_M=π/2`), 8, 12, 14, 16.

New candidates for `NOTEBOOK.md`, all harmless for the results:
1. **Pages 12-13, Proposition 2.1.** The radii `j/N`, `0≤j≤N`, only reach 1. One needs `j` up to `diam(M)·N+O(1)`, and `D₁=∅` must be allowed. In the exponent of the concentration inequality the denominator should be `16(√(MN log N)+2N)`.
2. **Page 14.** `Var(n_A)` should be `Var(∑g(x_i))`. The last "=" in the sum over the rings should be `≤C`, since a pair belongs to up to three rings; and `C` also depends on the constant of the volume of the balls.
3. **Page 15.** The lower bound of `k²` by `sin^{-(d+1)}(θ/2)` lacks a factor `1/π`; the final inequality is right, as `2^{d+1}/π>1`.
4. **Page 16.** `3/(2 sin²cos²)` should be `3/(4 sin²(θ/2)cos²(θ/2))`; `k^{d+2}` should be `k_{d+2}`.
5. **Page 5.** "Bandlimited to the unit ball" does not agree with (7): the band is the ball of radius `1/2` in the normalization `e^{2πi⟨x,ξ⟩}`. (Add to item 14.)

Simplifications to record: the CLT for projection processes without Soshnikov (M17); the bound `|K_L|²≤CL^{d-1}/s(θ)` everywhere, which dominates the antipodal region (M18); `u=ηN` in the concentration step (M19).

## What was checked and is right
* **Numerical.** Theorem 2.2 with `f(x)=x_1`: `Var/N^{1-1/d}` for `L=10,100,1000` converges to `harmonicSeminormSq d f`; at `L=1000`, `d=1,2,3,4`: `.5, .333333, .260010, .214914`, with limits `.5, .333333, .260010, .214914`. The kernel has `∫|K_L|²=π_L`. Fourier transform of the ball, `d=1,2,3`. `∫|K_1|²=K_1(0,0)` for the Bessel kernel. `exists_abs_norm_besselKernel_sq_sub_le`: `Lr·|error|≤0.009` for `1≤Lr≤3000`, `d=1,…,6`.
* **Constants by hand.** `½·1/(2^dπ²)`; `C'K_{d,1}=π^{(d-5)/2}/(2^dΓ((d+1)/2))`; `ω_{d-1}c/(2C')=1`; `Γ`-factors of `harmonicSeminormSq`; `d=1` agrees with the CUE.
* **Junk and extreme values by hand.** `d=0` in `exists_norm_besselJ_sub_le`; `x=y`; infinite energies (`f ∉ H^{1/2}`); `K=∞` and `0·∞` on the diagonal and at antipodal points; `Λ=∞`, `m=0`, `s=0` in `exists_lintegral_mul_kernel_le` (`δ(x,x)=0` is not assumed, harmlessly); `L=0,1`; variance limit `v=0` (the limit law is a Dirac mass, `gaussianReal 0 0`); `n=0`, `M` empty, negative radii in `discrepancy`; `C` in `exists_lintegral_mul_kernel_le` may depend on the universe, used only at one.
* `TauCeti.IsDeterminantal` does include that `P` is a probability measure (`IsDeterminantal.isProbabilityMeasure`, no index), so `tendsto_evariance_bessel` lacks no hypothesis.
