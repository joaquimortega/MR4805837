# M17 The central limit theorem without Soshnikov
**Operator inequality.** `P` = projection on the span of `φ_i`, `Q=1-P`, `Â=PAP` (matrix `⟨φ_i,Aφ_j⟩`), `V=‖QAP‖²_{HS}=∑‖QAφ_i‖²`, `B(s)=(⟨φ_i,e^{isA}φ_j⟩)`. We may take `t≥0` (replace `A` by `-A`). `D(s)=e^{-isÂ}B(s)`, `n×n` matrices; `det D(s)=e^{-is tr Â}det B(s)`.
 1. `e^{isA}P-Pe^{isÂ}=i∫_0^se^{i(s-r)A}QAPe^{irÂ}dr` (derivative of `r↦e^{i(s-r)A}Pe^{irÂ}`). `w(s):=Qe^{isA}P=Q(e^{isA}P-Pe^{isÂ})`: `‖w(s)‖_{HS}≤s√V`, `‖w(s)‖≤sM`, and `‖w(s)-isQAP‖_{HS}≤∫_0^s((s-r)M+rM)√V dr=s²M√V` (`‖e^{iτA}-1‖≤|τ|M`).
 2. `D'(s)=ie^{-isÂ}(PAQ)w(s)`, since `d/ds B=iPAe^{isA}P=iÂB+iPAQe^{isA}P`.
 3. `‖D(s)-1‖≤∫_0^sM·rM dr=s²M²/2≤1/8`; `D` invertible, `‖D^{-1}-1‖≤(4/7)s²M²≤(2/7)sM`.
 4. Jacobi's formula: `(det D)'=det D·tr(D^{-1}D')`. `tr D'=i tr(PAQw)+i tr((e^{-isÂ}-1)PAQw)`; `i tr(PAQ·isQAP)=-sV`. By `|tr(XY)|≤‖X‖_{HS}‖Y‖_{HS}` and `|tr(ZXY)|≤‖Z‖‖X‖_{HS}‖Y‖_{HS}`: `tr(D^{-1}D')=-sV+η(s)`, `|η(s)|≤s²MV(1+1+2/7)≤3s²MV`.
 5. `ψ(s)=det D(s)e^{s²V/2}` satisfies `ψ'=ηψ`, `ψ(0)=1`: `ψ(t)=exp∫_0^tη`, `|ψ(t)-1|≤e^{|∫η|}-1≤e^{Mt³V}-1`. The statement has `4M|t|³V`, more than enough.
 In coordinates: HS norms are finite sums `∑_j‖Xφ_j‖²`; `PAQw` has entries `⟨QAφ_i,w_j⟩`, `w_j=Qe^{isA}φ_j`. Work with vectors `w_j(s)∈H` and matrices, not with operators, if easier.
**The process.** AnalysisToolkit `IsProjectionKernel.exists_finiteRankKernel`: `K(x,y)=∑φ_i(x)conj φ_i(y)`, `φ_i` orthonormal in `L²(μ)`. Andréief: `𝔼∏_je^{itf(x_j)}=det(∫conj φ_i e^{itf}φ_j dμ)` (Tau Ceti `determinantalEnsemble`: search the expectation of a product `∏g(x_j)`, "Andreief", `lintegral_prod`/`integral_det_mul_det`; otherwise expand both determinants and use orthogonality). `H=L²(μ;ℂ)`, `A`=multiplication by `f`, `‖A‖≤M`, self-adjoint, `e^{itA}`=multiplication by `e^{itf}` (uniqueness of the exponential: the multiplication operators form an algebra homomorphism `L^∞→ℒ(H)`, continuous; or check the power series on vectors).
 `m=∑∫f|φ_i|²=𝔼S`. `V=∑‖fφ_i‖²-∑|⟨φ_k,fφ_i⟩|²=∫f²K(x,x)-∬f(x)f(y)|K|²=Var S` (`covariance_linStat_dppMeasure`, `half_integral_sub_mul_sub`).
**Limit.** `t'=t/a_k→0`, `t'²Var/2→t²v/2`, `4M|t'|³Var=4M|t|³(Var/a_k²)/a_k→0`. So `𝔼e^{it'(S-𝔼S)}=(1+o(1))e^{-t'²Var/2}→e^{-t²v/2}`. `a_k>0` eventually. If `M<0` then `X` is empty: `|f|≤M` impossible; `n=0`, one configuration: handle, or replace `M` by `max M 0`: `dppMeasure` is then the Dirac mass on the unique point of `Fin 0→X`, the integral is 1, the variance 0 and both sides are 0.

## Interfaces (they take precedence)
* **Norms.** `B(s)`, `Â`, `D(s)` are `n×n` matrices with the operator norm of `EuclideanSpace` (`open scoped Matrix.Norms.L2Operator`), because step 3 uses `‖e^{-isÂ}‖=1`. `w_j(s)=Qe^{isA}φ_j` are vectors of `H`, `‖w‖²_{HS}=∑_j‖w_j‖²`.
* Jacobi's formula: `hasDerivAt_det`, proved in the module, with entrywise hypotheses, so the norms do not meet.
* Expectation of a product: `TauCeti.integral_prod_determinantalEnsemble` (`Probability/Determinantal/Ensemble.lean`): `∫∏_ju(x_j)=det(∫φ_iu conj φ_j)`, the transpose of `(⟨φ_i,e^{itf}φ_j⟩)`: `Matrix.det_transpose`. Bridge: `IsProjectionKernel.exists_finiteRankKernel`, `dppMeasure_finiteRankKernel`.

## Implementation notes
* The matrix `D(s)` and the factor `e^{-isÂ}` are not used: `‖B(s)-1‖≤sM≤1/2`, so `B(s)` is inverted directly (`norm_inv_sub_one_le`), and `tr(B^{-1}ÂB)=tr Â`. Then `(det B)'=det B·(i tr Â+i tr(B^{-1}C))`, with `C(s)=(⟨QAφ_i,w_j(s)⟩)` (`hasDerivAt_compression_exp`, `norm_I_mul_trace_add_le`).
* In step 1 the derivative is that of `r↦e^{i(s-r)A}∑_l(e^{irÂ})_{lj}φ_l` (`hasDerivAt_duhamel`), and both bounds follow from the mean value inequality, without integrals (`norm_offSpan_exp_le`).
* In step 5 no complex logarithm is taken (`norm_sub_one_le_of_deriv`).
* The multiplication operator is `exists_mul_operator`, and `e^{cA}` is identified on the power series (`inner_exp_mul_operator`). The determinant is `integral_prod_exp_dppMeasure_eq_det`.
* For `X` empty the statement is proved directly, with no condition on the sign of `M`.
