# M16 Proposition 2.14
* `exists_lintegral_mul_kernel_le`. `I(r)=∬_{r≤δ<2r}|g(x)-g(y)|²K`, `0<r≤r₀`. For a pair with `r≤ρ:=δ(x,y)<2r` let `z` be a midpoint and `B={w:δ(z,w)<ρ/4}`: `μ(B)≥c(ρ/4)^m≥c(r/4)^m` (`ρ/4<r₀/2`). For `w∈B`: `|δ(x,w)-ρ/2|<ρ/4`, so `r/4≤ρ/4<δ(x,w)<3ρ/4<3r/2`; the same for `y`. From `|g(x)-g(y)|²≤2|g(x)-g(w)|²+2|g(w)-g(y)|²` integrated over `B`:
  `c(r/4)^m|g(x)-g(y)|²≤2S_r(x)+2S_r(y)`, `S_r(x)=∫_{r/4<δ(x,w)<3r/2}|g(x)-g(w)|²dμ(w)`, measurable in `x`; the midpoint is used pointwise only.
  Multiply by `K1_{r≤δ<2r}`, integrate, symmetry of `K` and `δ`: `I(r)≤(4·4^m/(c r^m))∫S_r(x)Λr^{-2s}dμ(x)`, and on the domain of `S_r`, `r^{-(m+2s)}≤(3/2)^{m+2s}δ^{-(m+2s)}`. So `I(r)≤C₁Λ∬_{r/4<δ<3r/2}|g-g|²/δ^{m+2s}`.
  Sum over `r=2^{-k}r₀`, `k≥0`: the left sides cover `0<δ<2r₀` (`δ=0` means `x=y`, integrand 0). On the right each pair belongs to at most 3 of the rings (`δ/(3/2)<r<4δ`, ratio 6<8), all with `δ<3r₀/2`. `C=3C₁`.
* Manifold: `δ=dist`; midpoints by `isGeodesicSpace_of_completeSpace` and `IsGeodesicSpace.exists_dist_eq_dist_sub`. `riemannianVolume` σ-finite. Drop the restriction `δ<3r₀/2`.
* `exists_sphereGagliardoHalf_equiv`: left: `sin(θ/2)≤θ/2≤θ` and `cos≤1`, so `θ^{d+1}≥sin^{d+1}cos^{d-1}` (at `θ=0` numerator 0; at `θ=π`, `d≥2`, the denominator is 0 and the quotient is `∞` or `0`: fine for `≥`). Right: apply the proposition with `δ=geoDist`, `m=d`, `s=1/2`, `K=1/(sin^{d+1}cos^{d-1})`, `r₀=π/2`. Balls: `σ(cap(r))≥c r^d` for `r≤π/2` (AnalysisToolkit `Caps.lean` or `lintegral_comp_geoDist`). Kernel: `∫_{r≤θ<2r}K=c_d∫sin^{d-1}ρ/(sin^{d+1}(ρ/2)cos^{d-1}(ρ/2))dρ=c_d2^{d-1}∫_r^{π}dρ/sin²(ρ/2)≤C/r`. `2r₀=π`: the pairs with `θ=π` are a null set. Midpoints on the sphere: `(x+y)/|x+y|`, or for antipodal points any orthogonal unit vector (`d≥1`); with rotations: `x=gγ(0)`, `y=gγ(ρ)`, midpoint `gγ(ρ/2)`.
* `TauCeti.Manifold.isGeodesicSpace_of_completeSpace` has `I` explicit. Midpoints on the sphere, also for antipodal points: AnalysisToolkit `exists_orthonormal_geodesic`, `exists_geoDist_eq`.

## Implementation notes
* The ring estimate is split into `enorm_sq_mul_le_of_midpoint`, `lintegral_lintegral_add_mul_symm`, `lintegral_annulus_le_quotient` and `ring_constant_eq`.
* The lower bound for the measure of the caps is AnalysisToolkit's `exists_normSphereMeasure_cap_bounds`.
* The kernel on a ring is bounded with `sin(θ/2) ≥ θ/π`, which gives `Λ/r` without integrating `sin⁻²`.
* The midpoint on the sphere is `cos(θ/2) x + sin(θ/2) b`, with `b` from `exists_orthonormal_geodesic`.
