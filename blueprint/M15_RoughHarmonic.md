# M15 Theorem 2.3
`k_L(r)=harmonicProfile d L r`; the kernel depends only on `⟨x,y⟩`, so `|K_L(x,y)|²=k_L(d(x,y))`. `c_d=ω_{d-1}/ω_d`.
* `tendsto_roughMass`: `C_L=c_d∫_0^πk_L(r)r sin^{d-1}r dr`. `[0,1/L]`: `k_L≤CL^{2d}`, `∫≤CL^{2d}L^{-(d+1)}=O(L^{d-1})`. `[π-1/L,π]`: `k_L≤CL^{2d-2}` by (16), `∫≤CL^{2d-2}·L^{-d}·π=O(L^{d-2})`. Middle, by (17): `sin^{d-1}r=2^{d-1}sin^{d-1}(r/2)cos^{d-1}(r/2)`, so `k_L r sin^{d-1}r/L^{d-1}=2^{d-1}(r/sin²(r/2))[c κ_L(1+cos((2L+d)r-φ_L))+O(1/(L sin r))]`, `c=jacobiConst d`.
  `∫_{1/L}^{π-1/L}r/sin²(r/2)dr=4 log L+O(1)`: `|r/sin²(r/2)-4/r|≤C` on `(0,π]`.
  The cosine: `4/r` part: `∫_{1/L}^{π}cos(Λr-φ)dr/r=O(1/(Λ/L))=O(1)` by parts, `Λ=2L+d`; the bounded part: `O(1)`.
  The error: `∫_{1/L}^{π-1/L}r/(sin²(r/2)L sin r)dr≤(C/L)(∫_{1/L}r^{-2}dr+∫dr/(π-r))=O(1)`.
  Total: `c_d2^{d-1}·c·4 log L·L^{d-1}`, and `2^{d+1}·2Γ(d/2+1)²/(πΓ(d+1)²)=2^{d+2}Γ²/(πΓ²)`. ✓. The paper has `4` instead of `2^{d+2}`.
* Mollifiers: (i) `lintegral_comp_geoDist`, mass 1 (eventually `0<C_L<∞`). (ii) on `[δ,π]`: `k_L≤CL^{2d}/(Lδ)²`… is not enough; use (17) on `[δ,π-1/L]`: `k_Lr sin^{d-1}r≤C_δL^{d-1}(1+1/(L sin r))`, integral `O(L^{d-1})`, and the end interval as above. Divided by `C_L~L^{d-1}log L`: 0.
* Theorems: `Var(n_A)=½C_L𝓘_1(ϱ_L,χ_A)`, Theorem 2.4: `→`. `L^{d-1}log L/(N^{1-1/d}log N)→(1/d)(Γ(d+1)/2)^{1-1/d}` from `N/L^d→2/Γ(d+1)`. Constant: `(1/d)(Γ(d+1)/2)^{1-1/d}·½B_dK_{d,1}`, `K_{d,1}=ω_d/(πω_{d-1})`. Second form: M08.

## Implementation notes
* `∫ r/sin²(r/2)` has the explicit antiderivative `roughPrim r = -2r cot(r/2) + 4 log sin(r/2)`, and the cosine term is integrated by parts against the whole weight: the splitting `4/r + bounded` is not used.
* The error of (17) on the middle interval is `abs_integral_roughInt_middle_sub_le`.
* Mollifiers, (ii): the pointwise bound on `[δ, π-1/L]` is `roughInt_le_of_le`, and the passage to the sphere is `sphereMass_indicator_le`.
* Theorem 2.3: the factor that multiplies the interaction is `tendsto_half_roughMass_mul`; `K_{d,1}` comes from `bbmConst_one`.
