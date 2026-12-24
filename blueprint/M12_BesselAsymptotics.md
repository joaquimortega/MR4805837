# M12 Bessel functions of order d/2
**`exists_norm_besselJ_sub_le`.** `θ_ν=(2ν+1)π/4`, `d=2ν`.
1. *ODE.* `u_ν(t)=√t J_ν(t)` is `C²` on `(0,∞)` and `u''=-(1-(ν²-1/4)/t²)u`. This is already proved by the same author in `../MR4348905/PolyInterp/Fuglede/Bessel.lean:280`, `exists_hasDerivAt_sqrt_mul_bessel` (no `sorry`), for `besselStar ν r=r^{-ν}J_ν(r)`. Copy with a provenance line: `hasDerivAt_besselStar`, `besselStar_contiguous`, `exists_hasDerivAt_sqrt_mul_bessel`, `exists_besselWave`, `norm_le_mul_exp_of_deriv_le`, `norm_besselWave_sub_le` and the definition of `besselStar` (`PolyInterp/Defs.lean:241`). Its imports `Zonal.MehlerHeine` and `Ball.Average` are for other parts of that file. Link: `besselJ a x=(x/2)^a·₀F₁(a+1; -(x/2)²)` by definition.
2. *Limit.* `F=e^{-ir}(u'+iu)` satisfies `‖F'‖≤K r^{-2}‖F‖`. So it is bounded on `[1,∞)`, it is Cauchy, and `F=F_∞+O(1/r)`. With `F_∞=b+ia`: `u=a cos t+b sin t+O(1/t)` and `u'=-a sin t+b cos t+O(1/t)`.
3. *Recurrence.* `J_{ν+1}=(ν/t)J_ν-J_ν'` (`Complex.hasDerivAt_besselJ`, compiled; the real variable version is `.comp_ofReal`, compiled in `rv3_c4.lean`) gives `a_{ν+1}=-b_ν`, `b_{ν+1}=a_ν`.
4. *Odd `d`.* Start at `ν=-1/2`, not at `1/2`: `TauCeti.cpow_mul_besselZonal_eq_gamma_mul_besselJ` with `n=1` and `TauCeti.besselZonal_one` (both compiled) give `J_{-1/2}(t)=√(2/πt)cos t`, so `(a,b)=(√(2/π),0)`. Step 3 gives `J_{1/2}(t)=√(2/πt)sin t`, exactly.
5. *Even `d`.* `ν=0`: `Complex.besselJ_zero_left_eq_integral` (compiled) is `J_0(t)=(2π)^{-1}∫_0^{2π}e^{it cos θ}dθ`. By symmetry it is `(2/π)∫_0^1cos(tu)(1-u²)^{-1/2}du`. Then (A) and (B) of M12. Only the error `O(1/t)` is needed, to identify `a=b=1/√π`; delete the discussion of the boundary terms and "do one more integration by parts". `Complex.integral_cpow_mul_exp_neg_mul_Ioi` exists.

Checked numerically: the pairs `(a,b)` and the `O(1/t)` error for `ν=-1/2,…,7/2` and `ν=0,…,4`.

Details of step 5, with `t≥1`:
  `d=0`: Poisson integral `J_0(t)=(2/π)∫_0^1cos(tu)/√(1-u²)du` (from `J_0(t)=(1/π)∫_0^πcos(t sin s)ds`, or from the series and the Beta integrals). `u=1-v`: `J_0(t)=(2/π)Re(e^{it}∫_0^1e^{-itv}v^{-1/2}(2-v)^{-1/2}dv)`. Write `(2-v)^{-1/2}=2^{-1/2}+v m(v)`, `m` smooth on `[0,1]`.
   (A) `∫_0^1e^{-itv}v^{-1/2}dv=√(π/t)e^{-iπ/4}+O(1/t)`: the integral on `(0,∞)` is `Γ(1/2)(it)^{-1/2}` (limit `ε↓0` of `∫e^{-(ε+it)v}v^{-1/2}=Γ(1/2)(ε+it)^{-1/2}`, Mathlib `integral_cpow_mul_exp_neg_mul_Ioi`; to avoid conditionally convergent integrals on `(1,∞)`: integrate by parts for `ε>0`, `|∫_1^∞e^{-(ε+it)v}v^{-1/2}|≤2/t` uniformly in `ε`, and let `ε→0` on `(0,1)`).
   (B) `∫_0^1e^{-itv}v^{1/2}m(v)dv=O(1/t)`: by parts; `(√v m)'` is integrable.
   So `√t J_0(t)=(1/√π)(cos t+sin t)+O(t^{-1/2})`, which is enough to identify `a=b=1/√π` in step 2.
6. *End.* `a_ν cos t+b_ν sin t=√(2/π)cos(t-θ_ν)`: the pair `√(2/π)(cos θ_ν,sin θ_ν)` satisfies the recurrence of step 3 (`θ_{ν+1}=θ_ν+π/2`) and the initial values. Dividing by `√t`, the error is `O(t^{-3/2})`.
**`besselKernel_eq_integral`.** The Fourier transform of a ball: MR3742810 `PeriodicRiesz/Special/BallEnergy.lean:441` has it in some normalization (copy with a provenance line what is needed: also Tau Ceti `Bessel/Zonal/Fourier.lean`). Direct proof: the power series of the exponential, odd terms vanish, `∫_{B(0,R)}⟨ξ,v⟩^{2k}dξ=|v|^{2k}K_{d,2k}·ω_{d-1}R^{d+2k}/(d+2k)` (M01), compare with the series of `J_{d/2}`; `R=L/2`. At `x=y`: volume of the ball `π^{d/2}(L/2)^d/Γ(d/2+1)`.
* `besselKernel_one`: `J_{1/2}`, or `∫_{-L/2}^{L/2}e^{2πiξt}dξ`.
* `isProjectionKernel_besselKernel`: `K(x,y)=𝓕(1_B)(y-x)`. `1_B∈L¹∩L²`, Plancherel: `K(x,·)∈L²`, and `∫K(x,z)K(z,y)dz=⟨𝓕(1_Be_y),𝓕(1_Be_x)⟩`-type scalar product `=∫_Be^{2πi⟨ξ,x-y⟩}dξ`. Mathlib: `MeasureTheory.integral_inner_fourier…`/`Lp.fourierTransformₗᵢ`, search "Plancherel". Measurable: continuous in `x-y`.
* `norm_besselKernel_le`: modulus of the integral ≤ volume.
* `exists_abs_norm_besselKernel_sq_sub_le`: `t=πLr≥π`. `|K|²r^{d+1}/L^{d-1}=2^{-d}Lr J²(t)=2^{-d}(t/π)J²(t)`; `tJ²=(2/π)cos²(t-θ)+O(1/t)`, `2cos²a=1+cos 2a`: `=(1+cos(2t-(d+1)π/2))/(2^dπ²)+O(1/(Lr))`.
* *`besselKernel_eq_integral`*: name the source. `integral_exp_inner_ball` (`MR4348905/…/Bessel.lean:196`): `∫_{closedBall 0 1}e^{i⟨x,ξ⟩}=(2π)^{n/2}besselStar(n/2)‖ξ‖` for `n≥1`, **also at `ξ=0`**. Scale by `L/2`: `(L/2)^d(2π)^{d/2}(πLr)^{-d/2}J_{d/2}(πLr)=(L/2r)^{d/2}J_{d/2}(πLr)`; the sphere is null, so open or closed ball does not matter. It needs the private lemmas `integral_pow_two_mul_jacobiMeasure`, `integral_inner_pow_ball(_odd)`, `factorial_two_mul_eq`, and `Ball.Average`. Alternative: `fourier_indicator_ball` (`MR3742810/PeriodicRiesz/Special/BallEnergy.lean:441`), only for `ξ≠0`; `x=y` is then the volume.
* Plancherel: `MeasureTheory.Lp.norm_fourier_eq`, `MeasureTheory.Lp.inner_fourier_eq` (`Analysis/Fourier/LpSpace.lean`), for classes in `Lp`; the step "the `L²` transform of `1_B` is a.e. the integral" must be written.

## Implementation notes
* Step 5 (A): after `v = x²` the integral is the Fresnel integral `∫ e^{-ix²} dx`, the limit of Gaussian integrals (`integral_gaussian_complex_Ioi`), with an error `1/T` uniform in the damping. No integral of `v^{-1/2}` on `(0,∞)` is used.
* For `J₀` only `√r J₀(r) - √(2/π) cos (r - π/4) → 0` is proved; the rate `O(1/r)` comes from step 2.
* Steps 3 and 6 are one induction on `d` in steps of two: the recurrence shifts the phase by `π/2` (`tendsto_besselWave_add_one`).
* The Fourier transform of the ball is `fourier_indicator_ball` (`BesselAsymptotics/Ball`, for `ξ ≠ 0`); at `x = y` both sides are the volume (`volume_real_ball_half`, now public).
* The projection property uses `MeasureTheory.Integrable.integral_inner_fourier_fourier` of Tau Ceti (Parseval on `L¹ ∩ L²`), so no classes in `Lp` are needed.
