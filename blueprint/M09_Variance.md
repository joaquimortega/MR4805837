# M09 Formula (2)
* `evariance_linStat_dppMeasure`: proved in the scaffold.
* `varianceForm_le`: `|a-b|²≤2a²+2b²`, `∫|K(x,y)|²dμ(y)=K(x,x)≤C`; the total is `½·4·C‖f‖²`.
* `varianceForm_indicator`: the difference is `0` or `±1`.
* `evariance_pointStat`. Let `ρ(x)=K(x,x).re∈[0,C]`, `Q(x,y)=ρ(x)ρ(y)-|K(x,y)|²≥0` (Cauchy–Schwarz for the projection kernel; AnalysisToolkit `intensityTwo`).
  1. **Second moment measure.** `M(S)=𝔼(N⊗N)(S)` on `X×X` and `M'=Q μ⊗μ+(diag)_*(ρμ)`. On rectangles `B×B'` with bounded windows both agree: write `B=B₁⊔D`, `B'=B₂⊔D`, `D=B∩B'`; `N(B)N(B')` is a sum of products for disjoint windows and `N(D)²`: Tau Ceti `lintegral_count_mul_count`, `lintegral_count_sq` (`Determinantal/PointProcess.lean`, `SecondMoment.lean`, compiled). `X` is σ-compact: the bounded Borel rectangles are a π-system that generates and `M'` is finite on `K_n×K_n`: `Measure.ext_of_generateFrom_of_iUnion`. (Kernel measurability: `N` measurable as a random measure; `Measure.bind`/`lintegral` with `Measurable.lintegral_kernel_prod`.)
  2. For `F≥0` measurable: `𝔼∬F dN dN=∬FQ+∫F(x,x)ρ`, `𝔼∫F dN=∫Fρ` (`lintegral_lintegral_eq_lintegral_mul`).
  3. With `F(x,y)=|f(x)||f(y)|`: `𝔼(∫|f|dN)²≤C²‖f‖₁²+C‖f‖₂²<∞`. So `∫|f|dN<∞` a.s., `pointStat N f∈L²(P)`; measurable by `f=f⁺-f⁻` and measurability of `ω↦∫⁻…dN ω`.
  4. With signs: `𝔼S²=∬f(x)f(y)Q+∫f²ρ`, `𝔼S=∫fρ`; `Var S=∫f²ρ-∬f(x)f(y)|K|²=½∬|f(x)-f(y)|²|K|²` (`half_integral_sub_mul_sub` of AnalysisToolkit, with `g=f`). `evariance=ofReal variance` for `L²`.
* `isCentredStat_pointStat`: constant sequence `u_k=f`.
* `exists_isCentredStat`: `u_k=f·1_{K_k∩{|f|≤k}}`, `K_k` compact exhaustion; `Y_k=pointStat u_k-𝔼`. `u_j-u_k∈L¹∩L²`, linearity a.s. (integrability of `u_k` w.r.t. `N ω`, a.s.), and `‖Y_j-Y_k‖₂²=varianceForm(u_j-u_k)≤2C‖u_j-u_k‖₂²`: Cauchy in `L²(P)`, complete. `Y` a measurable representative.
* `IsCentredStat.evariance_eq`: `𝔼Y=lim𝔼Y_k=0`, `evariance Y=‖Y‖₂²=lim‖Y_k‖₂²=lim varianceForm(u_k)`; and `|√V(u_k)-√V(f)|≤√V(u_k-f)≤√(2C)‖u_k-f‖₂→0` since `√(2·varianceForm)` is the `L²` norm of `(f(x)-f(y))K(x,y)` for `μ⊗μ`.

## Implementation notes
* The measure `M'` is `momentTwo`, and `M` is `(κ ×ₖ κ) ∘ₘ P` with `κ` the random point measure as an s-finite kernel (`pointKernel`).
* Step 1 is `comp_prod_pointKernel`; the computation on a rectangle is `comp_prod_pointKernel_apply_prod`.
* Steps 2 to 4 use signed integrals of `f(x)f(y)` for `M` (`integral_momentTwo_mul`, `memLp_pointStat_and_integral_sq`, `integral_pointStat_eq`); the bound with `|f|` of step 3 is not computed separately.
* The continuity of the quadratic form in `IsCentredStat.evariance_eq` is `tendsto_varianceForm`.
