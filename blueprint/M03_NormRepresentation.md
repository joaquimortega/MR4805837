# M03 Norm representations in ℝ^d
`n=finrank ℝ E≥1`, `K=K_{n,p}`, `𝓘(g,f)=∬|f(x)-f(y)|^p/|x-y|^p g(|x-y|)`. By `y=x+h`: `𝓘(g,f)=∫_h g(|h|)|h|^{-p}∫_x|f(x+h)-f(x)|^p`.
* `interaction_le_of_contDiff`: `|F(x+h)-F(x)|^p≤∫_0^1|⟨∇F(x+th),h⟩|^pdt` (FTC, Jensen); integrate in `x`, translation: `∫_x|F(x+h)-F(x)|^p≤∫_x|⟨∇F(x),h⟩|^p`. For `h≠0` divide by `|h|^p`: `|⟨∇F(x),h/|h|⟩|^p`. Tonelli and `lintegral_mul_comp_direction`, `lintegral_enorm_inner_rpow`. (`h=0` is a null set.)
* `interaction_le`: `interaction_le_liminf_regularize`, the bound for `f_k`, `lintegral_gradient_regularize_le`. If `∫g=0` and the energy is `∞` the right side is `0`: then `∫g=0` gives `g(|h|)=0` a.e. and the left side is 0. (With the bound for each `f_k`: `𝓘(g,f_k)≤K(∫g)∫|∇f_k|^p≤K(∫g)·gradEnergy`: monotonicity of `*` in `[0,∞]`, no special case.) `interaction_one_le`: same.
* `lintegral_gradient_le_liminf_interaction`: fix `x`, `v=∇F(x)`, `η>0`. There is `δ>0` with `|F(x+h)-F(x)-⟨v,h⟩|≤η|h|` for `|h|<δ`. So `|F(x+h)-F(x)|/|h|≥(|⟨v,h/|h|⟩|-η)₊`, and `∫_h|F(x+h)-F(x)|^p/|h|^pϱ_i(|h|)≥(∫_{|h|<δ}ϱ_i)·c_η`, `c_η=∫(|⟨v,ξ⟩|-η)₊^pdσ`. By (i),(ii) `∫_{|h|<δ}ϱ_i→1`. So the liminf is `≥c_η` for all `η>0`; `c_η→K|v|^p` (`tendsto_lintegral_ofReal_inner_sub_rpow`). Integrate in `x` with Fatou, `MeasureTheory.lintegral_liminf_le'`, which is stated for a countably generated filter. If `l=⊥` the liminf is `⊤`.
* `tendsto_interaction`, `tendsto_interaction_one`: limsup: `𝓘(ϱ_i,f)≤K(∫ϱ_i)·En→K·En` if `En<∞`; if `En=∞` nothing. liminf: for every `k`, `K∫|∇f_k|^p≤liminf_i𝓘(ϱ_i,f_k)≤liminf_i𝓘(ϱ_i,f)`; now `liminf_k` and M02 (`gradEnergy_le_liminf…`, `totalVar_le_liminf…`), `K` finite constant.
* `…_of_weak`: let `ϱ̃_i=ϱ_i1_{r<1}`. It is a radial mollifier: mass by (b); for `0<δ<1`, `∫_{δ≤|x|<1}ϱ_i≤∫_{|x|≥δ}ϱ_i/|x|^p→0`. The remainder: `∬_{|x-y|≥1}|f(x)-f(y)|^p/|x-y|^pϱ_i≤2^p‖f‖_p^p∫_{|h|≥1}ϱ_i/|h|^p→0` (`(a+b)^p≤2^{p-1}(a^p+b^p)`, Tonelli). `f∈L^p` is locally integrable.
* `…_asympRadial`: `K₀=tsupport f` compact in `Ω`; if `K₀=∅` then `f=0`, both sides 0. Choose `δ∈(0,1)`. Pairs with `f(x)≠f(y)` have `x∈K₀` or `y∈K₀`. Put `N_p=∫|f|^p<∞`.
  1. `∬_{|x-y|≥δ}|f(x)-f(y)|^p/|x-y|^pϱ_i≤2^{p-1}·2∫_{K₀}|f(x)|^p∫_{|x-y|≥δ}ϱ_i(x,y)/|x-y|^pdydx≤2^pN_p·sup_{K₀}(…)→0` by symmetry (d) and (a).
  2. With `h_i` of (c), `h̃_i(r)=ofReal(h_i r)1_{r<δ}`: `|𝓘-𝓘̃|` on `|x-y|<δ` is at most `∬_{|x-y|<δ}|f(x)-f(y)|^p/|x-y|^p|ϱ_i-h_i|≤2^pN_p sup_{K₀}∫_{B(x,1)}|ϱ_i-h_i|/|x-y|^p→0`. In `[0,∞]`: from `a≤b+|a-b|`, `b≤a+|a-b|`.
  3. `h̃_i` is a radial mollifier: fix `x∈K₀`; `|x-y|^p≤1` in `B(x,1)`, so (c) gives `∫_{B(x,1)}|ϱ_i-h_i|→0`, (b) `∫_{B(x,1)}h_i→1`, and `∫_{δ'≤|x-y|<1}h_i≤∫_{|x-y|≥δ'}ϱ_i/|x-y|^p+∫_{B(x,1)}|ϱ_i-h_i|→0`.
  4. `tendsto_interaction` for `h̃_i`, and 1, 2. The error terms tend to 0, so the limits agree also when the limit is `∞`.
  (`Ω` need not be open. In step 2, for the pairs with `y∈K₀`, `|ϱ_i(x,y)-h_i(|x-y|)|` is symmetric by (d). Lower bound: `𝓘≥𝓘̃-e_i` and `ENNReal.Tendsto.sub`, valid also if the limit is `∞`. `ϱ_i=ofReal(ϱ_i).toReal` by `ne_top`.)

## Implementation notes
* The increment estimate `∫|F(x+h)-F(x)|^p ≤ ∫|⟨∇F,h⟩|^p` is Tau Ceti's `ContDiff.setLIntegral_enorm_comp_add_sub_rpow_le`.
* The upper bound needs no case distinction when the energy is infinite.
* The theorems for `p > 1` and `p = 1` share `tendsto_interaction_of_regularize`.
* In Theorem 2.9 the radius is `δ = 1/2`. Steps 1, 2 and 4 are `tendsto_interaction_of_close_to_radial`, step 3 is `tendsto_lintegral_ball_of_asymp` and `isRadialMollifier_of_asymp`.
