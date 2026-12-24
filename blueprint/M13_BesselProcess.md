# M13 Riemann–Lebesgue and the Bessel process
* `tendsto_integral_mul_cos`: `cos(Λδ-φ)=cos φ cos Λδ+sin φ sin Λδ`, the phases are bounded, so it is enough that `∫F e^{iΛδ}dμ→0`. The complex measure `δ_*(Fμ)` is absolutely continuous (`F^±`: finite measures `δ_*(F^±μ)≪δ_*μ≪dt`), with density `ϕ∈L¹(ℝ)`; `∫F e^{iΛδ}dμ=∫ϕ(t)e^{iΛt}dt→0`, Mathlib `Real.tendsto_integral_exp_smul_cocompact`.
* **Proposition 2.12**, all `f∈L²`. `J=gagliardoHalf f`, `w=|f(x)-f(y)|²`, `r=|x-y|`, `𝒱_L=varianceForm/L^{d-1}=½∬w|K_L|²/L^{d-1}`, `c=1/(2^dπ²)`.
  `J<∞`: near part `Lr<1`: `|K_L|²≤CL^{2d}`, `|K_L|²/L^{d-1}≤CL^{d+1}≤Cr^{-(d+1)}`: `≤C∬_{r<1/L}w/r^{d+1}→0` (dominated convergence, the diagonal has integrand 0/null measure). Far part `Lr≥1`: `|K|²/L^{d-1}=r^{-(d+1)}[c(1+cos(2πLr-φ))+O(1/(Lr))]`. `∬_{Lr≥1}cw/r^{d+1}→cJ`; the error is dominated by `Cw/r^{d+1}` and tends to 0 pointwise; the cosine: `F=w/r^{d+1}∈L¹`, `δ=r`: `tendsto_integral_mul_cos` on the product space (the image of `dx⊗dy` under `r` is `≪dt`: polar coordinates, fibre by fibre), minus the near part, which tends to 0.
  `J=∞`: for `0<ε`, `F_ε=1_{r≥ε}w/r^{d+1}∈L¹` as `f∈L²`; the same argument gives `liminf 𝒱_L≥(c/2)∬F_ε`, and `ε→0`, monotone convergence.
* `isWeakRadialMollifier_besselKernel`: `ϱ_L(t)=K_L(t)²t/(2C_L)`, `C_L=C'L^{d-1}log L`. (a): `K²≤CL^{d-1}t^{-(d+1)}` for `Lt≥1`: `∫_{|x|≥δ}ϱ_L/|x|≤(C/log L)∫_δ^∞t^{-2}dt`. (b): `∫_{|x|<1}ϱ_L=(ω_{d-1}/2C_L)∫_0^1K_L²t^ddt`. On `(0,1/L)`: `≤CL^{2d}L^{-(d+1)}/C_L→0`. On `(1/L,1)`: `K²t^d/L^{d-1}=t^{-1}[c(1+cos(2πLt-φ))+O(1/(Lt))]`: `c log L+c∫_{1/L}^1cos(2πLt-φ)dt/t+O(1)`, and the cosine integral is `∫_1^Lcos(2πs-φ)ds/s`, bounded (by parts). So the limit is `ω_{d-1}c/(2C')=1`: `ω_{d-1}=2π^{d/2}/Γ(d/2)`, `C'=π^{d/2-2}/(2^dΓ(d/2))`.
  The volume in polar coordinates: `lintegral_eq_lintegral_toSphere_lintegral_Ioi`; `toSphere(1)=ω_{d-1}`.
* **Theorem 2.13**: `K_L` depends on `|x-y|`; `varianceForm(χ_A)=C_L𝓘_1(ϱ_L,χ_A)`, `tendsto_interaction_one_of_weak` (`χ_A∈L¹`), `C'K_{d,1}=π^{(d-5)/2}/(2^dΓ((d+1)/2))`, and M04. M09 with `C=besselIntensity d L`.
* `map_dist_absolutelyContinuous`: if `volume T=0` then `(volume.prod volume){dist∈T}=0`: `Measure.prod_apply`, translation, polar coordinates `lintegral_eq_lintegral_toSphere_lintegral_Ioi`.
* The integral of the cosine in (b): by parts, `|∫_1^Lcos(2πs-φ)ds/s|≤1/π`; not Riemann–Lebesgue. Or `TauCeti.norm_integral_mul_cexp_le_of_le_abs_deriv` with `ψ(s)=1/s`.

## Implementation notes (`BesselProcess`)
* Proposition 2.12: no splitting into `Lr < 1` and `Lr ≥ 1`. The bound `|K_L|² r^{d+1} / L^{d-1} ≤ M` holds off the diagonal, so dominated convergence applies to the difference between the quotient and its oscillating main term on all of `ℝ^d × ℝ^d`.
* When `[f]_{1/2} = ∞` the sets `r ≥ 1/(n+1)` exhaust the complement of the diagonal.
* Condition (b): the integral of the cosine over `(1/L, 1)` is bounded by `1` (not `1/π`), by parts.
