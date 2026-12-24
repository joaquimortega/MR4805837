/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Defs
public import AnalysisToolkit.Determinantal.Process
public import AnalysisToolkit.Sphere.Euclidean.Surface
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import TauCeti.Probability.Determinantal.PointProcess
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic

/-!
# Definitions: the determinantal processes of the paper

The kernels of Section 1.1, the quadratic form of the variance, formula (2), and the linear
statistics of an infinite process. A process with `n` points is the random vector of
`AnalysisToolkit.dppMeasure`, and an infinite process is a random point measure with
`TauCeti.IsDeterminantal`.

Two kernels are corrected. The kernel of the infinite Ginibre process has the phase
`exp (i L Im (z conj w))`, that (6) omits: without it the operator has norm `2`. The Bessel kernel
is normalized so that the operator is a projection: the printed one is not, if `d ≥ 2`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal InnerProductSpace

namespace LinearStatistics

/-- The quadratic form of the variance, the right-hand side of (2):
`½ ∬ |f(x) - f(y)|² |K(x, y)|² dμ(x) dμ(y)`. -/
def varianceForm {X : Type*} [MeasurableSpace X] (μ : Measure X) (K : X → X → ℂ) (f : X → ℝ) :
    ℝ≥0∞ :=
  2⁻¹ * ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ 2 * ‖K x y‖ₑ ^ 2 ∂μ ∂μ

/-! ### The harmonic ensemble -/

/-- The kernel `K_L(x, y) = π_L / P_L(1) · P_L(⟨x, y⟩)` of the harmonic ensemble on `𝕊^d`, where
`P_L = P_L^{(d/2, d/2 - 1)}` is the Jacobi polynomial and `π_L` is the dimension of the space of the
polynomials of degree at most `L` on the sphere. -/
def harmonicKernel (d L : ℕ) (x y : Sph d) : ℂ :=
  ((spherePolysDim d L / (Polynomial.jacobi ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) L).eval 1 *
    (Polynomial.jacobi ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) L).eval
      (inner ℝ (x : EuclideanSpace ℝ (Fin (d + 1))) (y : EuclideanSpace ℝ (Fin (d + 1)))) : ℝ) : ℂ)

/-- The harmonic ensemble on `𝕊^d`: the determinantal process with `π_L` points and kernel
`K_L`. -/
def harmonicEnsemble (d L : ℕ) : Measure (Fin (spherePolysDim d L) → Sph d) :=
  dppMeasure (normSphereMeasure d) (harmonicKernel d L) (spherePolysDim d L)

/-- The square `|||f|||²_{1/2}` of the seminorm of Theorem 2.2:
`c_d ∬ |f(x) - f(y)|² / (sin^{d+1}(θ/2) cos^{d-1}(θ/2)) dσ dσ`, where `θ = d(x, y)` and
`c_d = (Γ(d+1)/2)^{1-1/d} Γ(d/2+1)² / (π Γ(d+1)²)`. -/
def harmonicSeminormSq (d : ℕ) (f : Sph d → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.Gamma (d + 1) / 2) ^ (1 - 1 / (d : ℝ)) * Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 /
    (Real.pi * Real.Gamma (d + 1) ^ 2)) *
  ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ 2 / ENNReal.ofReal
    (Real.sin (geoDist x y / 2) ^ (d + 1) * Real.cos (geoDist x y / 2) ^ (d - 1))
    ∂normSphereMeasure d ∂normSphereMeasure d

/-! ### The spherical ensemble -/

/-- The vector `(z, 1) / √(1 + |z|²)` of `ℂ²`, where `z = (x₀ + i x₁) / (1 - x₂)` is the
stereographic projection of `x ∈ 𝕊²` from the north pole; it is `(1, 0)` at the north pole. -/
def spinor (x : Sph 2) : ℂ × ℂ :=
  open Classical in
  if (x : EuclideanSpace ℝ (Fin 3)) 2 = 1 then (1, 0) else
    (((x : EuclideanSpace ℝ (Fin 3)) 0 + (x : EuclideanSpace ℝ (Fin 3)) 1 * Complex.I) /
      (√(2 * (1 - (x : EuclideanSpace ℝ (Fin 3)) 2)) : ℝ),
      (√((1 - (x : EuclideanSpace ℝ (Fin 3)) 2) / 2) : ℝ))

/-- The kernel of the spherical ensemble on `𝕊²`, with respect to the normalized surface measure:
`N (1 + z conj w)^{N-1} / ((1 + |z|²)^{(N-1)/2} (1 + |w|²)^{(N-1)/2})`, where `z` and `w` are the
stereographic projections of the points. -/
def sphericalKernel (N : ℕ) (x y : Sph 2) : ℂ :=
  N * ((spinor x).1 * (starRingEnd ℂ) (spinor y).1 + (spinor x).2 * (starRingEnd ℂ) (spinor y).2) ^
    (N - 1)

/-- The spherical ensemble with `N` points. -/
def sphericalEnsemble (N : ℕ) : Measure (Fin N → Sph 2) :=
  dppMeasure (normSphereMeasure 2) (sphericalKernel N) N

/-! ### The Ginibre processes -/

/-- The kernel (5) of the finite Ginibre ensemble,
`(N/π) e^{-N (|z|² + |w|²)/2} ∑_{k < N} (N z conj w)^k / k!`. -/
def finiteGinibreKernel (N : ℕ) (z w : ℂ) : ℂ :=
  N / Real.pi * Complex.exp (-(N * (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2)) *
    ∑ k ∈ Finset.range N, (N * z * (starRingEnd ℂ) w) ^ k / k.factorial

/-- The finite Ginibre ensemble with `N` points. -/
def finiteGinibreEnsemble (N : ℕ) : Measure (Fin N → ℂ) :=
  dppMeasure volume (finiteGinibreKernel N) N

/-- The kernel of the infinite Ginibre process with intensity `L/π`,
`(L/π) exp (L z conj w - L (|z|² + |w|²)/2)`. Its modulus is (6), `(L/π) e^{-L |z - w|²/2}`. -/
def ginibreKernel (L : ℝ) (z w : ℂ) : ℂ :=
  L / Real.pi * Complex.exp (L * (z * (starRingEnd ℂ) w) - L * (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2)

/-! ### The Bessel process -/

/-- The intensity `π^{d/2} / (2^d Γ(d/2+1)) L^d` of the Bessel process: the volume of the ball of
radius `L/2` of `ℝ^d`. -/
def besselIntensity (d : ℕ) (L : ℝ) : ℝ :=
  Real.pi ^ ((d : ℝ) / 2) / (2 ^ d * Real.Gamma ((d : ℝ) / 2 + 1)) * L ^ d

/-- The kernel `K_L(x, y) = (L / (2|x-y|))^{d/2} J_{d/2}(π L |x - y|)` of the Bessel process on
`ℝ^d`: the reproducing kernel of the functions of `L²` with spectrum in the ball of radius `L/2`.
For `d = 1` it is `sin (π L (x - y)) / (π (x - y))`. -/
def besselKernel (d : ℕ) (L : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℂ :=
  open Classical in
  if x = y then (besselIntensity d L : ℂ) else
    ((L / (2 * dist x y)) ^ ((d : ℝ) / 2) : ℝ) *
      Complex.besselJ ((d : ℂ) / 2) ((Real.pi * L * dist x y : ℝ) : ℂ)

/-! ### Linear statistics of infinite processes -/

section Infinite

variable {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [MeasurableSpace X]

/-- The linear statistic `∑_{x ∈ Ξ} f(x) = ∫ f dΞ` of a point process. -/
def pointStat (N : Ω → TauCeti.PointMeasure X) (f : X → ℝ) (ω : Ω) : ℝ :=
  ∫ x, f x ∂(N ω : Measure X)

/-- `Y` is the **centred linear statistic** of `f` for the point process `N`: the limit in `L²(P)`
of the variables `∑ u_k(x) - 𝔼 ∑ u_k(x)`, for a sequence `u_k ∈ L¹ ∩ L²` that converges to `f` in
`L²`. For `f ∈ L²` the sum `∑ f(x)` need not converge absolutely, and this variable replaces
`∑ f(x) - 𝔼 ∑ f(x)`. -/
def IsCentredStat (P : Measure Ω) (N : Ω → TauCeti.PointMeasure X) (μ : Measure X) (f : X → ℝ)
    (Y : Ω → ℝ) : Prop :=
  MemLp Y 2 P ∧ ∃ u : ℕ → X → ℝ, (∀ k, Measurable (u k)) ∧ (∀ k, Integrable (u k) μ) ∧
    (∀ k, MemLp (u k) 2 μ) ∧ Tendsto (fun k ↦ eLpNorm (u k - f) 2 μ) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ eLpNorm
      (fun ω ↦ pointStat N (u k) ω - ∫ ω', pointStat N (u k) ω' ∂P - Y ω) 2 P) atTop (𝓝 0)

end Infinite

end LinearStatistics
