# M18 Theorem 2.2
`N=π_L`, `w=|f(x)-f(y)|²`, `s(θ)=sin^{d+1}(θ/2)cos^{d-1}(θ/2)`, `T(f)=∬w/s(θ)`, `c=jacobiConst d`.
* `exists_harmonicSeminormSq_equiv`: `exists_sphereGagliardoHalf_equiv` times the positive constant.
* **(10)**, `T(f)<∞`. `𝒱_L=½∬w|K_L|²/L^{d-1}`.
  Near, `θ<1/L`: `|K_L|²≤CL^{2d}`, so `|K_L|²/L^{d-1}≤CL^{d+1}≤Cθ^{-(d+1)}≤C/s(θ)·`const: `≤C∬_{θ<1/L}w/s→0` (dominated convergence; `θ=0`: `w=0`).
  Antipodal, `θ>π-1/L`: `|K_L|²/L^{d-1}≤CL^{d-1}`, `w≤2f(x)²+2f(y)²`, `σ{y:θ>π-1/L}≤CL^{-d}`: `≤CL^{-1}‖f‖²→0`.
  Middle: (17): `|K_L|²/L^{d-1}=s^{-1}[cκ_L(1+cos((2L+d)θ-φ_L))+O(1/(L sin θ))]`. Main term `→cT(f)`; the cosine: `F=w/s∈L¹`, `δ=θ`, `tendsto_integral_mul_cos` (the image of `σ⊗σ` under `θ` is `c_dsin^{d-1}θdθ≪dθ`), corrected by the near and antipodal regions, where `∬F→0`; the error: `L sin θ≥2/π` on the region, so it is dominated by `CF` and tends to 0 pointwise. This replaces (23), where the paper dominates by `k_{d+2}²`, which is not integrable for `f∈H^{1/2}`.
  So `𝒱_L→(c/2)T(f)`. `L^{d-1}/N^{1-1/d}→(Γ(d+1)/2)^{1-1/d}`; product of constants `=(Γ(d+1)/2)^{1-1/d}Γ(d/2+1)²/(πΓ(d+1)²)`.
  `T(f)=∞`: for `ε>0` the function `F_ε=1_{ε<θ<π-ε}w/s` is integrable (`f∈L²`), the same argument on this region gives `liminf𝒱_L≥(c/2)∬F_ε`; `ε→0`. The set `θ∈{0,π}` is null.
* `exists_evariance_harmonicEnsemble_le`: `L≥1`: near: as above without limits. Middle: `|K_L|²/L^{d-1}≤C/s` from (17) for `L≥2` (`κ` bounded). Antipodal: `|K_L|²/L^{d-1}≤CL^{d-1}`, and there `s(θ)≤C(π-θ)^{d-1}≤CL^{-(d-1)}`, so again `≤C/s`! So `|K_L|²≤CL^{d-1}/s(θ)` everywhere, `𝒱_L≤CT(f)≤C'[f]²`. `L=1`: `|K_1|` bounded; `L=0`: `K_0=1`, `w≤π^{d+1}w/θ^{d+1}`. `L^{d-1}≤CN^{1-1/d}`. (Use this bound in the first part too: it gives domination of the antipodal region.)
* `exists_lintegral_enorm_sub_le`: `𝔼∑f(x_i)=N∫f` (`K_L(x,x)=N`), Cauchy–Schwarz on a probability space: `𝔼|N⁻¹S-∫f|≤N⁻¹√Var≤√C N^{-1+(1-1/d)/2}[f]_{1/2}`.
* CLT: `S=∑f(x_i)`, `a_L=√(N^{1-1/d})→∞` as `d≥2`; `√(N^{1+1/d})(S/N-∫f)=(S-𝔼S)/a_L`. `f` bounded: in `L²`. `Var S/a_L²→v=(harmonicSeminormSq d f).toReal` (finite by the equivalence), `tendsto_integral_exp_linStat`; Lévy: `ProbabilityMeasure.tendsto_iff_tendsto_charFun`, `charFun_gaussianReal`; convergence of the integrals of bounded continuous functions: `ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`.

## Implementation notes
* One bound holds everywhere, `|K_L|² s(θ) ≤ B L^{d-1}` (`exists_normSq_mul_weight_le`; its three regions are `normSq_mul_weight_le_of_lt`, `…_of_pi_sub_lt`, `…_of_mem_Icc`). Hence (10) does not split `𝕊^d × 𝕊^d`: (17) is used almost everywhere (`exists_tendsto_normSq_sub_cos`), with dominated convergence for the error and Riemann–Lebesgue for the cosine (`tendsto_integral_mul_normSq`).
* For `T(f) = ∞` the quotient `w/s` is truncated at height `n` (`tendsto_lintegral_mul_normSq`), not the region.
* The central limit theorem: convergence of the characteristic functions of `(S - 𝔼S)/a_L` is `tendsto_law_standardized`.
