# M05 Integration on the sphere with rotations
`G=O(d+1)` acts on `𝕊^d`; `haarProb` is left and right invariant (compact group; Tau Ceti `RepresentationTheory/Compact/Haar.lean`, Mathlib `IsHaarMeasure…isMulRightInvariant` for compact groups). `d≥1`, so `e₀⊥e₁`.
**Rotations used.** (R1) `k_t∈G`: `k_te₀=γ(t)`, `k_te₁=γ'(t)`, identity on `{e₀,e₁}^⊥`; then `k_tγ(r)=γ(t+r)`, `k_tγ'(r)=γ'(t+r)`. Use `AnalysisToolkit.planeRotation` (imported). (R2) If `|u|=|v|` and `⟨u,w⟩=⟨v,w⟩`, the reflection in `(u-v)^⊥` sends `u` to `v` and fixes `w` (Mathlib `reflection_sub`). A `LinearIsometryEquiv` gives an element of `G` by `Unitary.linearIsometryEquiv`.
* `geoDist_smul_circlePoint`: `⟨gγ(s),gγ(r)⟩=cos(s-r)`, `arccos(cos t)=|t|` for `|t|≤π`.
* `measurePreserving_smul`: Tau Ceti `smulInvariantMeasure_uniformSphereMeasure`; `normSphereMeasure d=uniformSphereMeasure` by unfolding.
* `lintegral_haarRot_circlePoint`: `map_smul_haarProb`.
* `lintegral_haarRot_flow`: right translation by `k_t`.
* `lintegral_comp_geoDist`: vendored `HarmonicEnsemble/Zonal.lean`, `lintegral_geoDist` (its `Sph`, `normSurface`, `sphereArea`, `geoDist` unfold to ours).
* `lintegral_lintegral_sphere`: `∫_yF(x,y)dσ` at `x=ge₀` is `∫_yF(ge₀,gy)dσ(y)` (`measurePreserving_smul`); so `∬F=𝔼∫_yF(ge₀,gy)=∫_yΦ(y)dσ(y)`, `Φ(y)=𝔼F(ge₀,gy)`. `Φ(y)=Φ(y')` if `⟨e₀,y⟩=⟨e₀,y'⟩`, by (R2) with `w=e₀` and right invariance. So `Φ(y)=Φ(γ(d(y,e₀)))`, a function of the distance: `lintegral_comp_geoDist`. Measurability of `Φ`: Tonelli.
* `lintegral_haarRot_inner`: let `S` be the unit sphere of `e₀^⊥` (dimension `d≥1`), `τ` its uniform measure. For `u∈S`, (R2) with `w=e₀` gives `k` with `ke₀=e₀`, `ke₁=u`, so `𝔼|⟨V(ge₀),gu⟩|^p` does not depend on `u∈S`. Average in `u` and Tonelli: `𝔼∫_S|⟨g⁻¹V(ge₀),u⟩|^pdτ(u)`; `g⁻¹V(ge₀)∈e₀^⊥` by tangency; `lintegral_enorm_inner_rpow` in `e₀^⊥` (`finrank=d`) gives `K_{d,p}|V(ge₀)|^p`; then `lintegral_haarRot_circlePoint`.
* `le_liminf_lintegral_haarRot_inner`: the integrand increases to `|⟨…⟩|^p` as `η↓0`: Fatou along sequences, or monotone convergence, and the previous lemma.
**Recipes for `Rot d`.** `by fun_prop` proves `Continuous fun g : Rot d ↦ g • x`; `(continuous_id.smul continuous_const)` times out. `continuous_smul` for the pair; `rfl` for `↑(g • x)=(g : _ →L[ℝ] _) x`; `mul_smul`. `haveI := TauCeti.isMulRightInvariant_haarProb (Rot d)`, `haveI := TauCeti.isInvInvariant_haarProb (Rot d)`, then `lintegral_mul_right_eq_self`, `lintegral_inv_eq_self`. `uniformSphereMeasure` is not exposed: `uniformSphereMeasure_def`. The vendored `lintegral_geoDist` has `geoDist z x`: rewrite with `geoDist_comm`.
* `map_geoDist_absolutelyContinuous`: `lintegral_comp_geoDist` with `F=1_T`.

## Implementation notes
* The proofs follow the document. In (R2) the case `u = v` needs no separate treatment.
* `coe_circlePoint`, `continuous_circlePoint` and `continuous_geoDist_prod` are public in
  `SphereGeometry`; the modules above use them.
