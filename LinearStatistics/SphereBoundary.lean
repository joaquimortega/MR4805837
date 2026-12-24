/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.EssentialBoundary
public import LinearStatistics.SphereCalculus
public import TauCeti.Analysis.BoundedVariation.Weighted.ReducedBoundary

/-!
# Perimeter and the measure theoretic boundary on the sphere

The theorem of De Giorgi and Federer on `𝕊^d`, `d ≥ 2`, from the one of `ℝ^d` by the stereographic
projection, which is conformal.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace LinearStatistics

variable {d : ℕ}

/-- The inverse of the stereographic projection from the south pole `-e₀`:
`z ↦ ((1 - |z|²) e₀ + 2 z) / (1 + |z|²)`. -/
def invStereo (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) : Sph d :=
  ⟨WithLp.toLp 2 (Fin.cons ((1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2)) fun i ↦ 2 * z i / (1 + ‖z‖ ^ 2)), by
    have hz : ∑ i, z i ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs, div_pow, mul_pow,
      ← Finset.sum_div, ← Finset.mul_sum, hz]
    field_simp
    ring⟩

/-- The conformal factor `λ(z) = 2 / (1 + |z|²)`. -/
def confFactor {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) : ℝ := 2 / (1 + ‖z‖ ^ 2)

/-- `|φ(z) - φ(w)|² = λ(z) λ(w) |z - w|²` for the inverse `φ` of the stereographic projection. -/
theorem dist_invStereo_sq (z w : EuclideanSpace ℝ (Fin d)) :
    dist (invStereo d z) (invStereo d w) ^ 2 = confFactor z * confFactor w * dist z w ^ 2 := by
  sorry

/-- The image of the surface measure: `∫ F dσ = ω_d⁻¹ ∫ F(φ(z)) λ(z)^d dz`. -/
theorem lintegral_comp_invStereo (hd : 1 ≤ d) {F : Sph d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂normSphereMeasure d =
      ENNReal.ofReal (sphereArea d)⁻¹ * ∫⁻ z : EuclideanSpace ℝ (Fin d),
        F (invStereo d z) * ENNReal.ofReal (confFactor z ^ d) := by
  sorry

/-- The change of the Hausdorff measure under the stereographic projection. -/
theorem euclideanHausdorffMeasure_image_invStereo (k : ℕ) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : MeasurableSet B) :
    μHE[k] (invStereo d '' B) = ∫⁻ z in B, ENNReal.ofReal (confFactor z ^ k) ∂μHE[k] := by
  sorry

/-- The measure theoretic boundary is preserved by the stereographic projection. -/
theorem preimage_essentialBoundary_invStereo (hd : 1 ≤ d) {A : Set (Sph d)}
    (hA : MeasurableSet A) :
    invStereo d ⁻¹' TauCeti.essentialBoundary (normSphereMeasure d) A =
      TauCeti.essentialBoundary volume (invStereo d ⁻¹' A) := by
  sorry

/-- The perimeter on the sphere is a weighted perimeter in `ℝ^d`. -/
theorem spherePerimeter_eq_weightedPerimeter (hd : 2 ≤ d) {A : Set (Sph d)}
    (hA : MeasurableSet A) :
    spherePerimeter A = ENNReal.ofReal (sphereArea d)⁻¹ *
      TauCeti.weightedPerimeter
        (fun z : EuclideanSpace ℝ (Fin d) ↦ -((d : ℝ) - 1) * Real.log (confFactor z)) ⊤
        (invStereo d ⁻¹' A) := by
  sorry

/-- **De Giorgi and Federer** on the sphere, `d ≥ 2`: `[χ_A]_{BV(𝕊^d)} = H^{d-1}(∂_* A) / ω_d`. The
factor `1/ω_d` is there because the total variation is defined with the normalized measure. -/
theorem spherePerimeter_eq_euclideanHausdorffMeasure (hd : 2 ≤ d) {A : Set (Sph d)}
    (hA : MeasurableSet A) :
    spherePerimeter A = ENNReal.ofReal (sphereArea d)⁻¹ *
      μHE[d - 1] (TauCeti.essentialBoundary (normSphereMeasure d) A) := by
  sorry

end LinearStatistics
