# M10 The spherical ensemble
`x=(x₀,x₁,x₂)∈𝕊²`, `s(x)=spinor x∈ℂ²`, `|s(x)|=1`: for `x₂≠1`, `z=(x₀+ix₁)/(1-x₂)`, `1+|z|²=2/(1-x₂)`.
* `norm_sphericalKernel_sq`: `|⟨s(x),s(y)⟩|²=(1+⟨x,y⟩)/2=1-|x-y|²/4` (Hopf map; if one point is the pole direct check). `_eq_cos`: `(1+cos θ)/2=cos²(θ/2)`.
* Projection kernel: `K_N(x,y)=∑_{k<N}ψ_k(x)conj ψ_k(y)`, `ψ_k=√(N binom(N-1,k)) s₁^ks₂^{N-1-k}` (binomial theorem), orthonormal in `L²(σ)`. Route A: push forward to the plane: AnalysisToolkit `Sphere/PolynomialKernel.lean` (`sphereCoherentVector`, orthonormality for `chordalMeasure`) and `Sphere/Stereographic.lean` (`sphereOfComplex` maps `chordalMeasure` to `normSphereMeasure 2`); the pole is a null set, but the reproducing identity must hold at every pair of points: both sides are finite sums `∑ψ_k(x)conj ψ_l(y)∫…`, so orthonormality suffices, and it is an integral. Finite sums of orthonormal functions give `IsProjectionKernel`, `HasTrace`: Tau Ceti `finiteRankKernel`, or directly.
* `HasTrace` at `N=0`: kernel is `0`. `K_N(x,x)=N`.
* `sphericalMass p N=N^{(p-2)/2}·½∫_0^πN²cos^{2(N-1)}(r/2)r^psin r dr`. With `sin r=2sin(r/2)cos(r/2)`: `½·2N²∫cos^{2N-1}(r/2)sin(r/2)r^pdr`; by parts with `-cos^{2N}(r/2)/N` as primitive of `cos^{2N-1}sin`: `=N^{(p-2)/2}·N·p∫_0^πcos^{2N}(r/2)r^{p-1}dr`.
  `p=1`: `N^{1/2}∫_0^πcos^{2N}(r/2)dr`; `r=s/√N`: `∫_0^{π√N}cos^{2N}(s/(2√N))ds→∫_0^∞e^{-s²/4}ds=√π` by dominated convergence, `cos u≤e^{-u²/2}` on `[0,π/2]` gives the majorant `e^{-s²/4}`, and `cos^{2N}(s/(2√N))→e^{-s²/4}`.
  `p=2`: `2N∫cos^{2N}(r/2)r dr→2∫_0^∞e^{-s²/4}s ds=4`.
* Mollifier: (i) by `lintegral_comp_geoDist` and division by the mass (`0<mass<∞` for `N≥1`; at `N=0` irrelevant). (ii) for `r≥δ`: `N^{(p+2)/2}cos^{2(N-1)}(δ/2)π^p→0`, masses converge to a positive limit.
* Theorem 2.5: `varianceForm=½∬|f-f|²K²=½·C_{2,N}·𝓘_2(ϱ_{2,N},f)` (on the diagonal `r=0` both integrands vanish) `→½·4·K_{2,2}∫|∇f|²=∫|∇f|²`, `K_{2,2}=½`. Division by `√N^{2-p}=1`. `evariance_linStat_dppMeasure`: `K(x,x)f²=Nf²` integrable. If the limit is `∞`: `ENNReal.Tendsto.mul` with a positive finite limit.
* Theorem 2.6: `varianceForm_indicator`, `Var/√N=½C_{1,N}𝓘_1(ϱ_{1,N},χ_A)→½√π(2/π)[χ_A]_{BV}`, `[χ_A]_{BV}=H¹/(4π)` (`sphereArea 2=4π`): `1/(4π√π)`. `countIn A=linStat (A.indicator 1)`.
**Orthonormality**: public lemma `AnalysisToolkit.integral_inner_sphereCoherentVector` with `n=N-1` (it covers the pole, any `s(x)` gives a vector); measure: `AnalysisToolkit.map_sphereOfComplex_chordalMeasure`.

## Implementation notes
* The masses `C_{p,N}` are not shown to be positive and finite for each `N`: this is used only for large `N`, where it follows from the convergence of `C_{p,N}`.
* The Hopf identity is proved in two cases: away from the north pole (`normSq_spinor_inner_of_ne`), and with one point at the pole, where the spinor is `(1, 0)` (`normSq_spinor_fst`).
* The constants `K_{2,2}`, `K_{2,1}` are `bbmConst_two`, `bbmConst_two_one` of `Constants`.
