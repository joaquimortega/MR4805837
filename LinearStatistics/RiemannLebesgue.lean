/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Defs

/-!
# The Riemann-Lebesgue lemma for functions of the distance

If `F` is integrable and the image of the measure under `δ` has a density, the integrals of
`F cos (Λ δ - φ)` tend to zero when `Λ → ∞`, uniformly in the phase `φ`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

namespace LinearStatistics

/-- `∫ F(x) cos (Λ_i δ(x) - φ_i) dμ(x) → 0` if `Λ_i → ∞` and the image of `μ` under `δ` is
absolutely continuous. The phases `φ_i` are arbitrary. -/
theorem tendsto_integral_mul_cos {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {l : Filter ι} {F : X → ℝ} (hF : Integrable F μ) {δ : X → ℝ} (hδ : Measurable δ)
    (hac : μ.map δ ≪ volume) {Λ φ : ι → ℝ} (hΛ : Tendsto Λ l atTop) :
    Tendsto (fun i ↦ ∫ x, F x * Real.cos (Λ i * δ x - φ i) ∂μ) l (𝓝 0) := by
  sorry

/-- The image of the Lebesgue measure of `ℝ^d × ℝ^d` under the distance is absolutely continuous. -/
theorem map_dist_absolutelyContinuous {d : ℕ} (hd : 1 ≤ d) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume).map (fun p ↦ dist p.1 p.2) ≪
      volume := by
  sorry

end LinearStatistics
