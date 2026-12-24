# M19 Proposition 2.1
`m=finrank ℝ E≥1`, `V=normVolume`, `M` compact (nonempty, otherwise trivial), `D₀` its diameter. `v=vol(M)∈(0,∞)`.
* `exists_finset_balls`: vendored `exists_volume_annulus_le`: `vol(B(z,r+t)∖B(z,r))≤C t(r+t)^{m-1}`. Let `ε=1/N`, `F` a maximal `ε`-separated subset of `M`: its cardinality is `≤C N^m` (the balls of radius `ε/2` are disjoint; `exists_volume_ball` gives `vol≥c ε^m` for small `ε`, and compactness for the rest: `ε≤1`). `𝒜={∅}∪{B(a,jε):a∈F,0≤j≤J}` with `J=⌈D₀N⌉+4`; `|𝒜|≤CN^{m+1}`. Given `B(z,r)`: if `r≤0`, `D₁=D₂=∅`. Let `r>0`; if `r>D₀` replace `r` by a radius `≤D₀+ε` with the same ball `M`. Take `a∈F` with `d(a,z)≤ε`, `j=⌊r/ε⌋`: `D₁=B(a,(j-1)ε)` (or `∅` if `j≤1`), `D₂=B(a,(j+2)ε)`. The difference is an annulus of width `3ε` and radius `≤D₀+4`: volume `≤C/N`. If `D₁=∅`: `vol(D₂)≤C(3ε)^m≤C/N` (annulus with inner radius 0).
* `ae_tendsto_discrepancy`. `N_k=card idx(L_k)`, strictly increasing, so `N_k≥k`; `L_k→∞` (if `L_k≤Λ` for infinitely many `k` then `N_k≤N(Λ)`). `N_k` is the trace of `laplaceKernel`; `isProjectionKernel`: `S.integral_mul`, `V=vol/v`. Weyl: `S.IsLaplace.weyl`: `|S.K L z z-κL^m|≤ηL^m` for `L≥L₀(η)`; integrate: `|N_k-vκL_k^m|≤ηvL_k^m`; so `sup_z|v S.K(z,z)/N_k-1|→0`: `𝔼n_D/N_k=∫_DvS.K/N_kdV→V(D)` uniformly in `D`.
  Take `𝒜_k` for `N=N_k`. Monotonicity: `n_{D₁}≤n_D≤n_{D₂}`: `|n_D/N_k-V(D)|≤max_{D'∈𝒜_k}|n_{D'}-𝔼n_{D'}|/N_k+sup_{D'}|𝔼n_{D'}/N_k-V(D')|+C/N_k`.
  Concentration: `measure_le_abs_countIn_sub_le_exp`, proved in the module: `P(|n_{D'}-𝔼n_{D'}|≥ηN_k)≤2e^{-η²N_k/4}`, `0<η≤1`, if `Var≤N_k` (`variance_countIn_dppMeasure`: `Var=∫_{A×Aᶜ}|K|²≤∬|K|²=∫K(x,x)=N_k`, `IsProjectionKernel.integral_norm_sq`, `HasTrace`). The lemma with `min` gives nothing when the variance is 0. Union bound: `≤CN_k^{m+1}e^{-η²N_k/4}`, summable as `N_k≥k`. Borel–Cantelli (`measure_limsup_atTop_eq_zero`) for `η=1/j`, countable intersection. The paper takes `a=√(MN log N)`, which gives a rate; for the statement `ηN` is enough and simpler. `HasLaw` transfers the probabilities.
  `⨆` over `p:M×ℝ`: bounded above by 1; `ciSup_le`, `M` nonempty.

## Details
* `riemannianVolume` is a finite measure (instance, compiled), and `normVolume` is a probability measure for `M` nonempty: proved in the module, `isProbabilityMeasure_normVolume`.
* `exists_volume_ball` is a two-sided estimate only for `r<r₀`. For `r₀≤ε≤1` use monotonicity, `vol(B(z,ε))≥vol(B(z,r₀/2))≥c`, uniform in `z`; no compactness argument is needed.
* `laplaceKernel`: reindex `idx L ≃ Fin card`, put `ψ_i=√(vol M)φ_i`, then `isProjectionKernel_of_orthonormal` and `hasTrace_finiteRankKernel`.
* `L_k→∞`: `idx` is monotone in `L`, so `L_k≤Λ` gives `N_k≤card idx(Λ)`, false for large `k`.
* `M` empty: `discrepancy` is `⨆` over an empty type, equal to 0. Treat it first.

## Implementation notes
* `F` is a separated set of maximal cardinality (`discr_exists_net`).
* In `exists_finset_balls` the radius `r>0` is replaced by `min r (D₀+ε)`, and `D₁=B(a,(j-1)ε)` with truncated subtraction, which is empty for `j≤1`. The annuli are always between these two radii (`discr_exists_ball_between`, `discr_exists_volume_annulus_le`): the case `D₁=∅` is not separate.
* The concentration and Borel–Cantelli step is stated for any sequence of projection processes with increasing numbers of points (`discr_ae_eventually_abs_countIn_sub_lt`). The indices are shifted by one, so that `N_k≥1`.
