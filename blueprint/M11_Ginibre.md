# M11 Ginibre
**Infinite.** * `norm_ginibreKernel`: real part of the exponent is `-L|z-w|²/2`.
* Projection kernel: Hermitian, `∫K(z,u)K(u,w)du=K(z,w)`: `(L/π)²e^{-L(|z|²+|w|²)/2}∫e^{L(z ū+u w̄)-L|u|²}du`, a Gaussian integral `=(π/L)e^{Lzw̄}`: the linear term is `L(z+w̄)Re u+L(-iz+iw̄)Im u`, two complex coefficients, so use `GaussianFourier.integral_cexp_neg_mul_sum_add` (`ι=Fin 2`, `b=L`, `c=![L(z+w̄),L(-iz+iw̄)]`) and `Complex.volume_preserving_equiv_pi`; `(∑c_i²)/(4L)=Lzw̄`. `∫|K|²=K(z,z)` follows.
* `lintegral_ginibreMollifier`: polar coordinates in `ℂ`: `2π·C(L/π)²∫_0^∞e^{-Lt²}t^{p+1}dt=C(L²/π)·Γ(p/2+1)/L^{p/2+1}`, `C=πΓ(p/2+1)⁻¹L^{(p-2)/2}`: 1. (`integral_rpow_mul_exp_neg_mul_rpow`-type.) At `t=0` with `p<0`, `0^p=0`: null set.
* Lemma 2.17: for `|z|≥δ`, change `z=u/√L`: `∫_{|u|≥√Lδ}h_{p,1}→0`.
* Theorems: `|K_L|²=(L^{(2-p)/2}Γ(p/2+1)/π)h_{p,L}(t)t^{-p}` for `t>0`. `p=2`: `varianceForm=(1/2π)𝓘_2(h_{2,L},f)→(1/2π)·½∫|∇f|²`. `p=1`: `Γ(3/2)=√π/2`, `varianceForm(χ_A)/√L=(1/(4√π))𝓘_1(h_{1,L},χ_A)→(1/(4√π))(2/π)H¹(∂_*A)`. `finrank ℝ ℂ=2`. `tendsto_interaction` needs only `LocallyIntegrable`; `L→∞` in `ℝ`, `atTop` countably generated; for `L≤0` nothing is needed (eventually).
* With the processes: M09 with `C=L/π`; the equality holds eventually: `Tendsto.congr'`.
**Finite.** * `K_N(z,w)=∑_{k<N}ψ_k(z)conj ψ_k(w)`, `ψ_k(z)=√(N/π)(√N z)^ke^{-N|z|²/2}/√k!`, orthonormal in `L²(ℂ)` (polar coordinates; `integral_moment` of `../MR2956927/WeightedFekete/Ginibre.lean`, private: copy it with `integral_Ioi_exp_mul_pow`, `integrable_exp_mul_norm_pow`, `integrable_moment` and a provenance line). Then `isProjectionKernel_of_orthonormal`, `hasTrace_finiteRankKernel` (AnalysisToolkit).
* `K_N(z,z)=(N/π)e^{-N|z|²}∑_{k<N}(N|z|²)^k/k!≤N/π`. `norm_…_le`: `|∑|≤e^{N|z||w|}`.
* Difference: `(N/π)e^{-N(|z|²+|w|²)/2}|∑_{k≥N}(Nzw̄)^k/k!|`, with `a=|z||w|≤q`: `∑_{k≥N}(Na)^k/k!≤(Na)^N/N!·1/(1-a)` (as `(N+j)!≥N!N^j`), `N^N/N!≤e^N/√N` (Stirling: `√(2πN)(N/e)^N≤N!`, Mathlib `Stirling.le_factorial_stirling`-type), `a^Ne^N=(ae^{1-a})^Ne^{aN}`, `ae^{1-a}` increasing on `[0,1]`, `e^{aN-N(|z|²+|w|²)/2}≤1`. `q<0` cannot happen.
* **Lemma 2.18.** `C_n=πΓ(p/2+1)⁻¹n^{(p-2)/2}`, `K⊆𝔻` compact, `K⊆{|z|≤λ}`, `0<λ<1`. `h_n(t)=(ginibreMollifier p n t).toReal`.
  Claim: `sup_{z∈K}∫_{B(z,1)}||K_n|²-|K_n^∞|²|dw` is exponentially small. If `|w|≤(1+λ)/(2λ)`: `|z||w|≤q=(1+λ)/2`, and `||a|²-|b|²|≤|a-b|(|a|+|b|)≤2(n/π)·√n(qe^{1-q})^n/(π(1-q))`. Else `|w|-|z|≥(1+λ)/(2λ)-λ=:κ>0`, both `≤(n/π)e^{-nκ²/2}`. The paper forgets this second case.
  (c): multiply by `C_n`: polynomial times exponential. (b): `∫_{B(z,1)}h_n=∫_{|u|<1}h_n→1` (Lemma 2.17), and (c) with `|z-w|^p≤1`. (a): `∫_{B(z,δ)^c}|K_n|²=K_n(z,z)-∫_{B(z,δ)}|K_n|²≤n/π-∫_{B(z,δ)}|K_n^∞|²+err=(n/π)e^{-nδ²}+err` for `δ≤1`, times `C_n`; for `δ>1` monotone. It is important that `K_n(z,z)≤n/π`: an asymptotic formula is not enough, for any `p>0`, as `C_n n~n^{p/2}`. (d): `|K_n|` symmetric. `ne_top`: `ofReal`.
* Theorems 2.10, 2.11: `Ω=𝔻`; constants as in the infinite case; `HasCompactSupport`: closed subset of a bounded set. `closure A⊆𝔻`: `tsupport(χ_A)⊆closure A`.

## Implementation notes
* Lemma 2.17: no change of variables. Outside the disc `h_{p,L} ≤ 2^{(p+2)/2} e^{-δ²L/2} h_{p,L/2}`, and `h_{p,L/2}` has mass one.
* Lemma 2.18 (a): the tail of the infinite kernel is bounded by `4 e^{-nδ²/2} |K^∞_{n/2}|²`, which gives `(2n/π) e^{-nδ²/2}` instead of the exact Gaussian integral `(n/π) e^{-nδ²}`.
* The passage from the norm representations to the variances is the same for the infinite and the finite ensembles. It is now in `Ginibre`: `tendsto_varianceForm_of_tendsto_interaction_two` and `tendsto_varianceForm_indicator_of_tendsto_interaction_one`.
