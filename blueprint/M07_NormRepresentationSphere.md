# M07 Norm representations on the sphere
Write `𝓘(ϱ,f)=sphereInteraction p ϱ f`, `c_d=ω_{d-1}/ω_d`. By `lintegral_lintegral_sphere` and `geoDist_smul_circlePoint`:
(1) `𝓘(ϱ,f)=c_d∫_0^πϱ(r)sin^{d-1}r·r^{-p}𝔼|f(gγ(0))-f(gγ(r))|^pdr`.
* `sphereInteraction_le` for `C¹` functions: by `hasDerivAt_geodesic` and Jensen, `|f(gγ(r))-f(gγ(0))|^p≤r^{p-1}∫_0^r|⟨∇f(gγ(t)),gγ'(t)⟩|^pdt`. Take `𝔼`; by `lintegral_haarRot_flow` each term is the one with `t=0`, and by `lintegral_haarRot_inner` it is `K_{d,p}∫|∇f|^p`. So `r^{-p}𝔼|…|^p≤K_{d,p}∫|∇f|^pdσ`, and (1) gives the bound with `Q(ϱ)=sphereMass d ϱ`.
  General `f`: `sphereInteraction_le_of_sphereRegularize` with `B=K Q E`, `isSphereC1_sphereRegularize`, `lintegral_sphereGrad_sphereRegularize_le`. Same for the total variation.
* Lower bound for `C¹`: `∇f` (the gradient of `F=homExt f`) is uniformly continuous on the compact sphere, so for `η>0` there is `δ∈(0,π)` with `|f(gγ(r))-f(gγ(0))|≥r(|⟨∇f(ge₀),gγ'(0)⟩|-η)` for `0<r<δ`, all `g` (mean value theorem for `s↦f(gγ(s))-s⟨∇f(ge₀),gγ'(0)⟩`, derivative at `s` bounded by `|∇f(gγ(s))-∇f(ge₀)|+‖∇f‖_∞|γ'(s)-γ'(0)|≤η`). By (1): `𝓘(ϱ_i,f)≥c_η·c_d∫_0^δϱ_i sin^{d-1}`, `c_η=𝔼(|⟨∇f(ge₀),gγ'(0)⟩|-η)₊^p`, and the last factor is `∫_{d(x,y)<δ}ϱ_idσ→1` by (i) and (ii). Then `η→0`: `le_liminf_lintegral_haarRot_inner`. No Fatou in `i` is needed: `l.IsCountablyGenerated` may be unused here; if so report it.
* Theorem 2.4: as in M03: limsup with `sphereMass d ϱ_i=∫ϱ_i(d(x,y))dσ(x)→1` (`lintegral_comp_geoDist`), liminf by regularization. `W^{1,1}`: `sphereTotalVar f=∫|G|=sphereGradEnergy 1 f`.

## Implementation notes
* Lower bound: the uniform estimate comes from the uniform continuity of
  `(g, t) ↦ ⟨∇f(gγ(t)), gγ'(t)⟩` at `t = 0`, integrated from `0` to `r`; no mean value theorem.
* The lower bound and Theorem 2.4 hold for every filter: countable generation is not assumed.
