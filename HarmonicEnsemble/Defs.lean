/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
public import TauCeti.RingTheory.Polynomial.Jacobi.Gegenbauer
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Definitions for "Energy and discrepancy of rotationally invariant determinantal point processes"

C. Beltrán, J. Marzo, J. Ortega-Cerdà, *Energy and discrepancy of rotationally invariant
determinantal point processes in high dimensional spheres*, J. Complexity 37 (2016), 76–109.

`Sph d` is the unit sphere `𝕊^d` of `ℝ^{d+1}` and `normSurface d` its normalized surface measure,
the measure `μ` of the paper. A point process with `n` points is given by the law of a random vector
`(x₁, …, x_n)`: `dppMeasure K n` has the density `det (K(x_i, x_j)) / n!`. The harmonic ensemble is
the process of the reproducing kernel `K_L` of the space `Π_L = polySpace d L`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Polynomial
open scoped ENNReal NNReal

namespace HarmonicEnsemble

/-! ### The sphere -/

/-- The unit sphere `𝕊^d` of `ℝ^{d+1}`. -/
abbrev Sph (d : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

variable {d : ℕ}

/-- The scalar product `⟨u, v⟩` of two points of the sphere. -/
def sphInner (u v : Sph d) : ℝ :=
  inner ℝ (u : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin (d + 1)))

/-- The geodesic distance `d(u, v) = arccos ⟨u, v⟩`. -/
def geoDist (u v : Sph d) : ℝ :=
  Real.arccos (inner ℝ (u : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin (d + 1))))

/-- The spherical cap `B(z, R) = {w | d(z, w) < R}`. -/
def cap (z : Sph d) (R : ℝ) : Set (Sph d) := {w | geoDist z w < R}

/-- The surface measure `σ` of `𝕊^d` (not normalized). -/
abbrev surface (d : ℕ) : Measure (Sph d) :=
  (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere

/-- The normalized surface measure `μ = σ / σ(𝕊^d)`. -/
def normSurface (d : ℕ) : Measure (Sph d) := (surface d univ)⁻¹ • surface d

/-- The surface area `ω_d = 2 π^{(d+1)/2} / Γ((d+1)/2)` of `𝕊^d`, formula (7). -/
def sphereArea (d : ℕ) : ℝ :=
  2 * Real.pi ^ (((d : ℝ) + 1) / 2) / Real.Gamma (((d : ℝ) + 1) / 2)

/-! ### Polynomials on the sphere -/

/-- The coordinate `u ↦ u_i` as a continuous complex function on the sphere. -/
def coord (d : ℕ) (i : Fin (d + 1)) : C(Sph d, ℂ) :=
  ⟨fun u ↦ (((u : EuclideanSpace ℝ (Fin (d + 1))) i : ℝ) : ℂ), by fun_prop⟩

/-- Restriction to the sphere of polynomials in `d + 1` variables with complex coefficients. -/
def evalSph (d : ℕ) : MvPolynomial (Fin (d + 1)) ℂ →ₐ[ℂ] C(Sph d, ℂ) :=
  MvPolynomial.aeval (coord d)

/-- The space `Π_L` of the restrictions to `𝕊^d` of the polynomials of degree at most `L`. It is
the span of the spherical harmonics of degree at most `L`, see
`HarmonicEnsemble.polySpace_eq_iSup`. -/
def polySpace (d L : ℕ) : Submodule ℂ C(Sph d, ℂ) :=
  (MvPolynomial.restrictTotalDegree (Fin (d + 1)) ℂ L).map (evalSph d).toLinearMap

/-- The space `ℋ_ℓ` of the spherical harmonics of degree `ℓ`: restrictions to the sphere of the
homogeneous polynomials `p` of degree `ℓ` that are harmonic, `∑ᵢ ∂²p/∂Xᵢ² = 0`. -/
def harmonicSpace (d l : ℕ) : Submodule ℂ C(Sph d, ℂ) :=
  (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ l ⊓
    LinearMap.ker (∑ i, (MvPolynomial.pderiv i).toLinearMap ∘ₗ
      (MvPolynomial.pderiv i).toLinearMap)).map (evalSph d).toLinearMap

/-- The dimension `π_L` of `Π_L`. -/
def dimPoly (d L : ℕ) : ℕ := Module.finrank ℂ (polySpace d L)

/-! ### Special functions -/

/-- The Jacobi polynomial `P_L^{(1+λ, λ)}`, `λ = (d - 2) / 2`, of the paper. -/
def jacobiPoly (d n : ℕ) : ℝ[X] := Polynomial.jacobi ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) n

/-- The Gegenbauer polynomial `C_k^{(d-1)/2}` of the paper. -/
def gegenbauerPoly (d k : ℕ) : ℝ[X] := Polynomial.gegenbauer (((d : ℝ) - 1) / 2) k

/-- The generalized hypergeometric function `_pF_q(a₁, …, a_p; b₁, …, b_q; z)`, formula (4). -/
def genHypergeometric (a b : List ℝ) (z : ℝ) : ℝ :=
  ∑' n : ℕ, (a.map fun x ↦ (ascPochhammer ℝ n).eval x).prod /
    (b.map fun x ↦ (ascPochhammer ℝ n).eval x).prod * z ^ n / n.factorial

/-- The function `F_L(s) = ₄F₃(-L, d+L, (d-s)/2, -s/2; d/2+1, d-s/2+L, -s/2-L; 1)` of (19). -/
def hypF (d L : ℕ) (s : ℝ) : ℝ :=
  genHypergeometric [-(L : ℝ), d + L, (d - s) / 2, -s / 2]
    [(d : ℝ) / 2 + 1, d - s / 2 + L, -s / 2 - L] 1

/-- The constant `C_{s,d}(L)` of Theorem 1. -/
def constL (s : ℝ) (d L : ℕ) : ℝ :=
  Real.Gamma (L + (d : ℝ) / 2) * Real.Gamma (L + (d : ℝ) / 2 + 1) * Real.Gamma (L + s / 2 + 1) /
    (Real.Gamma (L + 1) ^ 2 * Real.Gamma (L - s / 2 + d))

/-! ### Energies -/

/-- The Riesz `s`-energy `E_s(x) = ∑_{i ≠ j} ‖x_i - x_j‖^{-s}` of a configuration of points. -/
def rieszEnergy {n : ℕ} (s : ℝ) (x : Fin n → Sph d) : ℝ :=
  ∑ i, ∑ j with j ≠ i, (dist (x i) (x j) ^ s)⁻¹

/-- The logarithmic energy `E₀(x) = ∑_{i ≠ j} log (1 / ‖x_i - x_j‖)`. -/
def logEnergy {n : ℕ} (x : Fin n → Sph d) : ℝ :=
  ∑ i, ∑ j with j ≠ i, Real.log (dist (x i) (x j))⁻¹

/-- The minimal Riesz `s`-energy `ℰ(s, n)` of `n` different points of `𝕊^d`, `s > 0`. -/
def minRieszEnergy (d : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  ⨅ x : {x : Fin n → Sph d // Function.Injective x}, rieszEnergy s x.val

/-- The continuous `s`-energy `V_s(𝕊^d)` of the normalized surface measure, formula (5). -/
def contEnergy (d : ℕ) (s : ℝ) : ℝ :=
  ∫ x : Sph d, ∫ y : Sph d, (dist x y ^ s)⁻¹ ∂normSurface d ∂normSurface d

/-- The continuous logarithmic energy `V_log(𝕊^d)`. -/
def contLogEnergy (d : ℕ) : ℝ :=
  ∫ x : Sph d, ∫ y : Sph d, Real.log (dist x y)⁻¹ ∂normSurface d ∂normSurface d

/-! ### Determinantal point processes -/

/-- **Definition 1.** `K` is a projection kernel: it is Hermitian and the integral operator with
kernel `K` is a projection. All the identities hold at every point, because the density of the
process uses the values of `K` on the diagonal. -/
structure IsProjectionKernel (K : Sph d → Sph d → ℂ) : Prop where
  /-- The kernel is measurable. -/
  measurable : Measurable (Function.uncurry K)
  /-- The functions `K(x, ·)` are square integrable. -/
  memLp (x : Sph d) : MemLp (K x) 2 (normSurface d)
  /-- The kernel is Hermitian. -/
  conj_apply (x y : Sph d) : (starRingEnd ℂ) (K x y) = K y x
  /-- The kernel is reproducing: `∫ K(x, z) K(z, y) dμ(z) = K(x, y)`. -/
  integral_mul (x y : Sph d) : ∫ z, K x z * K z y ∂normSurface d = K x y

/-- The trace of the kernel `K` is `n`: `∫ K(x, x) dμ(x) = n`. -/
def HasTrace (K : Sph d → Sph d → ℂ) (n : ℕ) : Prop :=
  Integrable (fun x ↦ K x x) (normSurface d) ∧ ∫ x, K x x ∂normSurface d = n

/-- The determinantal process with `n` points of the kernel `K`: the random vector `(x₁, …, x_n)`
with density `det (K(x_i, x_j)) / n!`. -/
def dppMeasure (K : Sph d → Sph d → ℂ) (n : ℕ) : Measure (Fin n → Sph d) :=
  (Measure.pi fun _ : Fin n ↦ normSurface d).withDensity fun x ↦
    ENNReal.ofReal ((Matrix.of fun i j ↦ K (x i) (x j)).det.re / n.factorial)

/-- `K` is the reproducing kernel of the space `V` of functions on the sphere: it is Hermitian, the
functions `K(·, y)` are in `V`, and `P(x) = ∫ K(x, y) P(y) dμ(y)` for `P ∈ V`. -/
def IsReproducingKernel (V : Submodule ℂ C(Sph d, ℂ)) (K : Sph d → Sph d → ℂ) : Prop :=
  (∀ x y, (starRingEnd ℂ) (K x y) = K y x) ∧ (∀ y, ∃ Q ∈ V, ∀ x, Q x = K x y) ∧
    ∀ P ∈ V, ∀ x, P x = ∫ y, K x y * P y ∂normSurface d

/-- The kernel `K_L(x, y) = π_L / binom(L + d/2, L) · P_L^{(1+λ,λ)}(⟨x, y⟩)`. It is the reproducing
kernel of `Π_L`, see `HarmonicEnsemble.isReproducingKernel_polySpace_iff`. -/
def harmonicKernel (d L : ℕ) (x y : Sph d) : ℂ :=
  ((dimPoly d L / (jacobiPoly d L).eval 1 * (jacobiPoly d L).eval (sphInner x y) : ℝ) : ℂ)

/-- **Definition 2.** The harmonic ensemble, with `n = π_L` points. -/
def harmonicEnsemble (d L : ℕ) : Measure (Fin (dimPoly d L) → Sph d) :=
  dppMeasure (harmonicKernel d L) (dimPoly d L)

/-- The coefficients of an isotropic projection kernel, conditions (14) and (15): `a_k` is either
`(2k+d-1)/(d-1)` or `0`, only finitely many are not `0`, and `∑ a_k binom(d+k-2, k) = n`. -/
def IsIsotropicCoeff (d n : ℕ) (a : ℕ →₀ ℝ) : Prop :=
  (∀ k, a k = 0 ∨ a k = (2 * k + d - 1) / (d - 1)) ∧
    a.sum (fun k c ↦ c * ((d + k - 2).choose k : ℝ)) = n

/-- The function `K(t) = ∑_k a_k C_k^{(d-1)/2}(t)` of (13). -/
def isotropicFun (d : ℕ) (a : ℕ →₀ ℝ) (t : ℝ) : ℝ :=
  a.sum fun k c ↦ c * (gegenbauerPoly d k).eval t

/-- The isotropic kernel `K(x, y) = ∑_k a_k C_k^{(d-1)/2}(⟨x, y⟩)`. -/
def isotropicKernel (d : ℕ) (a : ℕ →₀ ℝ) (x y : Sph d) : ℂ :=
  (isotropicFun d a (sphInner x y) : ℂ)

/-! ### Linear statistics, discrepancy, separation -/

/-- The linear statistic `𝒳(φ) = ∑_j φ(x_j)`. -/
def linStat {n : ℕ} {F : Type*} [AddCommMonoid F] (φ : Sph d → F) (x : Fin n → Sph d) : F :=
  ∑ j, φ (x j)

/-- The number `n_A` of points of the configuration in the set `A`. -/
def countIn {n : ℕ} (A : Set (Sph d)) (x : Fin n → Sph d) : ℝ :=
  linStat (A.indicator fun _ ↦ (1 : ℝ)) x

/-- The spherical cap discrepancy `𝔻(x) = sup_A |n⁻¹ ∑_i χ_A(x_i) - μ(A)|`, `A` a cap. -/
def capDiscrepancy {n : ℕ} (x : Fin n → Sph d) : ℝ :=
  ⨆ A : Sph d × ℝ, |countIn (cap A.1 A.2) x / n - (normSurface d).real (cap A.1 A.2)|

/-- The number `G(t, x)` of the pairs `i < j` with `‖x_i - x_j‖ ≤ t`. -/
def closePairs {n : ℕ} (t : ℝ) (x : Fin n → Sph d) : ℕ :=
  Nat.card {p : Fin n × Fin n // p.1 < p.2 ∧ dist (x p.1) (x p.2) ≤ t}

/-- The separation distance `min_{i ≠ j} ‖x_i - x_j‖`. -/
def sepDist {n : ℕ} (x : Fin n → Sph d) : ℝ :=
  ⨅ p : {p : Fin n × Fin n // p.1 ≠ p.2}, dist (x p.val.1) (x p.val.2)

end HarmonicEnsemble
