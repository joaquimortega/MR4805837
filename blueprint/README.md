# Blueprint
One file per group of modules; the Lean statements are in `LinearStatistics/<Module>.lean`, the proofs are written here. `[P]` = the paper (PDF).

| File | Lean modules | Paper | Depends on |
|---|---|---|---|
| M01_Constants | `Constants` | `K_{d,p}` | `Defs` |
| M02_Regularization | `Regularization` | (8), density theorems | `Defs` |
| M03_NormRepresentation | `NormRepresentation` | Bourgain–Brezis–Mironescu, Dávila in `ℝ^d`; Theorem 2.9 | M01, M02 |
| M04_EssentialBoundary | `EssentialBoundary` | De Giorgi–Federer in `ℝ^d` | `Defs` |
| M05_SphereGeometry | `SphereGeometry` | changes of variables on `𝕊^d` | M01 |
| M06_SphereCalculus | `SphereCalculus` | gradient, integration by parts, `f_ε` on `𝕊^d` | M05 |
| M07_NormRepresentationSphere | `NormRepresentationSphere` | Proposition 2.15, Theorem 2.4 | M05, M06 |
| M08_SphereBoundary | `SphereBoundary` | De Giorgi–Federer in `𝕊^d` | M04, M06 |
| M09_Variance | `Variance` | formula (2) | `Kernels` |
| M10_SphericalEnsemble | `SphericalEnsemble` | Lemma 2.16, Theorems 2.5, 2.6 | M07, M08, M09 |
| M11_Ginibre | `Ginibre`, `FiniteGinibre` | Lemmas 2.17, 2.18, Theorems 2.7, 2.8, 2.10, 2.11 | M03, M04, M09 |
| M12_BesselAsymptotics | `BesselAsymptotics` | asymptotics of `J_{d/2}` | `Kernels` |
| M13_BesselProcess | `RiemannLebesgue`, `BesselProcess` | Proposition 2.12, Theorem 2.13 | M03, M04, M09, M12 |
| M14_HarmonicKernel | `HarmonicKernel` | (4), (16), (17) | `HarmonicEnsemble/` |
| M15_RoughHarmonic | `RoughHarmonic` | Theorem 2.3 | M07, M08, M09, M14 |
| M16_QuadraticForms | `QuadraticForms` | Proposition 2.14, (20), (24) | M05 |
| M17_CentralLimit | `CentralLimit` | Soshnikov's theorem, quoted in the paper | M09 |
| M18_SmoothHarmonic | `SmoothHarmonic` | Theorem 2.2 | M13 (`RiemannLebesgue`), M14, M16, M17 |
| M19_Discrepancy | `Discrepancy` | Proposition 2.1 | `BeurlingLandau/` |
| (no document) | `ManifoldDefs`, `ManifoldElementary` | Propositions 2.1 and 2.14 with definitions that use only Mathlib | M16, M19 |

## Notation
`ω_d` = `sphereArea d` = `H^d(𝕊^d)`; `K_{d,p}` = `bbmConst d p`; `σ` = `normSphereMeasure d` (normalized); `θ = d(x,y)` = `geoDist x y ∈ [0,π]`; the metric of `Sph d` in Mathlib is the chordal one, `dist x y = 2 sin(θ/2)`.
`γ(r) = cos r e₀ + sin r e₁` = `circlePoint d r`; `G = O(d+1)` = `Rot d`, `g` Haar in `G` = `haarRot d`, `𝔼` = integral in `g`. `H^k` = `μHE[k]`. `π_L` = `spherePolysDim d L`.
Energies have values in `[0,∞]`: `∫|∇f|^p` = `gradEnergy p f` (`∞` without weak gradient), `[f]_{BV}` = `totalVar f`, `[f]²_{1/2}` = `gagliardoHalf f`; on the sphere `sphereGradEnergy`, `sphereTotalVar`, `sphereGagliardoHalf`, with `σ`.
So a statement `Tendsto … (𝓝 (c * gradEnergy 2 f))` contains "the limit is finite if and only if `f ∈ H¹`".

## Changes with respect to the paper
* The constants of Theorems 2.3 and 2.13, of (35), (36), the value of `K_d` on p. 6, the kernels (6) and (7) and the constants that depend on (7) are corrected.
* Dávila and Bourgain–Brezis–Mironescu in `ℝ^d` are proved, not quoted, with the same scheme as on the sphere: an exact upper bound (Jensen, Fubini, polar coordinates), a lower bound for `C¹` functions (Fatou), and the regularization. Theorem 2.9 is reduced to them: near the diagonal `ϱ_n` is replaced by the radial `h_n 1_{r<δ}`, which are radial mollifiers.
* On the sphere the Jacobians of `Φ_y`, `T_{y,t}` are replaced by the right invariance of the Haar measure of `O(d+1)`.
* The regularization on the sphere uses a weight supported near the identity of `O(d+1)`; the one of the paper does not converge to `f`.
* Theorem 2.2: the region `θ < 1/L` replaces `θ < ε/L`: its contribution tends to zero because the region shrinks. The central limit theorem is proved with the determinant (M17), not quoted from Soshnikov.
* Proposition 2.14 is proved in a space with midpoints; the injectivity radius is not needed.
* The De Giorgi–Federer theorem comes from Tau Ceti; on the sphere it is transferred by the stereographic projection.
* For the infinite processes and `f ∈ L² ∖ L¹` the variable is the centred linear statistic (`IsCentredStat`).
