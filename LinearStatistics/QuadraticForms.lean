/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.SphereGeometry
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

/-!
# Quadratic forms and the Gagliardo seminorm

Proposition 2.14 of the paper: the lemma of Silvestre on a space with midpoints and balls of volume
at least `c r^m`, and its corollaries for complete Riemannian manifolds and for the sphere.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal ContDiff Manifold
open Module Bundle

namespace LinearStatistics

attribute [local instance]
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- **Proposition 2.14**, in a space with a distance function `δ` that has midpoints, where the
balls have measure at least `c r^m` for `r ≤ r₀`. If the kernel `K ≥ 0` satisfies
`∫_{r ≤ δ(x,y) < 2r} K(x, y) dμ(y) ≤ Λ r^{-2s}` for `0 < r ≤ r₀`, then
`∬_{δ < 2r₀} |g(x)-g(y)|² K ≤ C Λ ∬_{δ < 3r₀/2} |g(x)-g(y)|² / δ^{m+2s}`, where `C` depends only on
`c`, `m` and `s`. -/
theorem exists_lintegral_mul_kernel_le (m : ℕ) {s : ℝ} (hs : 0 ≤ s) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X) [SFinite μ] (δ : X → X → ℝ),
      Measurable (Function.uncurry δ) → (∀ x y, 0 ≤ δ x y) →
      (∀ x y, δ x y = 0 → x = y) → (∀ x y, δ x y = δ y x) →
      (∀ x y z, δ x z ≤ δ x y + δ y z) →
      (∀ x y, ∃ z, δ x z = δ x y / 2 ∧ δ z y = δ x y / 2) →
      ∀ r₀ : ℝ, 0 < r₀ →
      (∀ x r, 0 < r → r ≤ r₀ → ENNReal.ofReal (c * r ^ m) ≤ μ {y | δ x y < r}) →
      ∀ (K : X → X → ℝ≥0∞) (Λ : ℝ≥0∞), Measurable (Function.uncurry K) →
      (∀ x y, K x y = K y x) →
      (∀ x r, 0 < r → r ≤ r₀ →
        ∫⁻ y in {y | r ≤ δ x y ∧ δ x y < 2 * r}, K x y ∂μ ≤ Λ * ENNReal.ofReal (r ^ (-(2 * s)))) →
      ∀ g : X → ℝ, Measurable g →
        ∫⁻ x, ∫⁻ y in {y | δ x y < 2 * r₀}, ‖g x - g y‖ₑ ^ 2 * K x y ∂μ ∂μ ≤
          ENNReal.ofReal C * Λ * ∫⁻ x, ∫⁻ y in {y | δ x y < 3 / 2 * r₀},
            ‖g x - g y‖ₑ ^ 2 / ENNReal.ofReal (δ x y ^ (m + 2 * s)) ∂μ ∂μ := by
  sorry

/-- **Proposition 2.14** for a complete Riemannian manifold of dimension `m`, where the balls of
radius `r ≤ r₀` have volume at least `c r^m`. No condition on the injectivity radius is needed. -/
theorem exists_lintegral_mul_kernel_le_manifold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] {M : Type*} [MetricSpace M] [CompleteSpace M] [SecondCountableTopology M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    [MeasurableSpace M] [BorelSpace M] {s : ℝ} (hs : 0 ≤ s) {c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    (hb : ∀ (x : M) (r : ℝ), 0 < r → r ≤ r₀ → ENNReal.ofReal (c * r ^ finrank ℝ E) ≤
      TauCeti.riemannianVolume I M (Metric.ball x r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : M → M → ℝ≥0∞) (Λ : ℝ≥0∞), Measurable (Function.uncurry K) →
      (∀ x y, K x y = K y x) →
      (∀ x r, 0 < r → r ≤ r₀ → ∫⁻ y in Metric.ball x (2 * r) \ Metric.ball x r, K x y
        ∂TauCeti.riemannianVolume I M ≤ Λ * ENNReal.ofReal (r ^ (-(2 * s)))) →
      ∀ g : M → ℝ, Measurable g →
        ∫⁻ x, ∫⁻ y in Metric.ball x (2 * r₀), ‖g x - g y‖ₑ ^ 2 * K x y
          ∂TauCeti.riemannianVolume I M ∂TauCeti.riemannianVolume I M ≤
          ENNReal.ofReal C * Λ * ∫⁻ x, ∫⁻ y, ‖g x - g y‖ₑ ^ 2 /
            ENNReal.ofReal (dist x y ^ (finrank ℝ E + 2 * s))
            ∂TauCeti.riemannianVolume I M ∂TauCeti.riemannianVolume I M := by
  sorry

/-- The kernel `k²` of the proof of Theorem 2.2 gives a seminorm equivalent to `[g]_{1/2}`:
`[g]²_{1/2} ≤ ∬ |g(x)-g(y)|² / (sin^{d+1}(θ/2) cos^{d-1}(θ/2)) ≤ C [g]²_{1/2}`. -/
theorem exists_sphereGagliardoHalf_equiv {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Sph d → ℝ, Measurable g →
      sphereGagliardoHalf g ≤ ∫⁻ x, ∫⁻ y, ‖g x - g y‖ₑ ^ 2 / ENNReal.ofReal
        (Real.sin (geoDist x y / 2) ^ (d + 1) * Real.cos (geoDist x y / 2) ^ (d - 1))
        ∂normSphereMeasure d ∂normSphereMeasure d ∧
      ∫⁻ x, ∫⁻ y, ‖g x - g y‖ₑ ^ 2 / ENNReal.ofReal
        (Real.sin (geoDist x y / 2) ^ (d + 1) * Real.cos (geoDist x y / 2) ^ (d - 1))
        ∂normSphereMeasure d ∂normSphereMeasure d ≤ ENNReal.ofReal C * sphereGagliardoHalf g := by
  sorry

end LinearStatistics
