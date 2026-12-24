# M01 Constants
* `bbmConst_pos`: Gamma positive at positive arguments.
* `bbmConst_two`: `Γ(3/2)=√π/2` (`Real.Gamma_nat_add_half`/`Real.Gamma_add_one`), `Γ(d/2+1)=(d/2)Γ(d/2)`.
* `bbmConst_one`: `Γ(1)=1`; `ω_d/ω_{d-1} = √π Γ(d/2)/Γ((d+1)/2)`; cast `((d-1:ℕ):ℝ)=d-1` as `d≥1`.
* `bbmConst_two_one`: `Γ(1)Γ(1)/(Γ(3/2)√π)`.
* `lintegral_mul_comp_direction`: polar coordinates. Tau Ceti: `lintegral_eq_lintegral_toSphere_lintegral_Ioi` (used in `Probability/Distributions/Uniform/Sphere/Basic.lean`): `∫ G = ∫_ξ ∫_{r>0} r^{n-1} G(rξ)`. For `G(h)=g(|h|)F(h/|h|)` the inner integral is `F(ξ) ∫ r^{n-1} g(r)`; do it for `F` and for `F=1` and use `uniformSphereMeasure = S(1)⁻¹ S`, `0<S(1)<∞`.
* `lintegral_enorm_inner_rpow`: by homogeneity and invariance; compute with a Gaussian. Let `n=finrank`, `c(v)=∫|⟨v,ξ⟩|^p dσ`. With `lintegral_mul_comp_direction` for `g(r)=r^p e^{-r²}`: `∫_E |⟨v,h⟩|^p e^{-|h|²}dh = (∫_E |h|^p e^{-|h|²}dh)·c(v)`.
  LHS for `v≠0`: isometry of `E` with `ℝ×ℝ^{n-1}` (or `stdOrthonormalBasis` and `EuclideanSpace`, first vector `v/|v|`): `|v|^p·Γ((p+1)/2)·π^{(n-1)/2}` (`∫_ℝ|t|^pe^{-t²}=Γ((p+1)/2)`). `∫_E|h|^pe^{-|h|²} = (nω̃_n/2)Γ((n+p)/2)` with `nω̃_n = 2π^{n/2}/Γ(n/2)`, so `= π^{n/2}Γ((n+p)/2)/Γ(n/2)`. The quotient is `K_{n,p}|v|^p`. (Mathlib: `integral_rpow_mul_exp_neg_mul_sq`-type lemmas; Tau Ceti `MeasureTheory/Integral/NormRpow`, `Probability/Distributions/Uniform/Sphere/Coordinate.lean` may give the moments directly: search first.) `v=0`: both sides are 0 as `p>0`.
* `tendsto_lintegral_ofReal_inner_sub_rpow`: dominated convergence on a finite measure: integrand ≤ `|v|^p`, and it tends to `|⟨v,ξ⟩|^p` pointwise (continuity). `𝓝[>] 0` is countably generated.

## Implementation notes
* `sphereArea_pos` is added.
* `lintegral_enorm_inner_rpow` is proved for a unit vector with an orthonormal basis that contains it, and then by homogeneity. The Gaussian moments are the two private lemmas of `Constants.lean`.
