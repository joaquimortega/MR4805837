/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Defs
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# The constant of the norm representations

`K_{d,p}` is the mean of `|⟨e, ξ⟩|^p` over the unit sphere of `ℝ^d`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace LinearStatistics

open TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `K_{d,p} > 0` for `d ≥ 1`, `p > 0`. -/
theorem bbmConst_pos {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) : 0 < bbmConst d p := by
  sorry

/-- `K_{d,2} = 1/d`. -/
theorem bbmConst_two {d : ℕ} (hd : 1 ≤ d) : bbmConst d 2 = 1 / d := by
  sorry

/-- `K_d = K_{d,1} = ω_d / (π ω_{d-1})`. The paper has `√π` instead of `π`. -/
theorem bbmConst_one {d : ℕ} (hd : 1 ≤ d) :
    bbmConst d 1 = sphereArea d / (Real.pi * sphereArea (d - 1)) := by
  sorry

/-- `K_{2,1} = 2/π`. -/
theorem bbmConst_two_one : bbmConst 2 1 = 2 / Real.pi := by
  sorry

/-- `∫ |⟨v, ξ⟩|^p dσ(ξ) = K_{d,p} |v|^p` over the unit sphere of a space of dimension `d ≥ 1`, with
the normalized surface measure. -/
theorem lintegral_enorm_inner_rpow [Nontrivial E] {p : ℝ} (hp : 0 < p) (v : E) :
    ∫⁻ ξ : Metric.sphere (0 : E) 1, ‖⟪v, (ξ : E)⟫_ℝ‖ₑ ^ p ∂uniformSphereMeasure E =
      ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * ‖v‖ₑ ^ p := by
  sorry

/-- The truncated means `∫ (|⟨v, ξ⟩| - η)₊^p dσ(ξ)` tend to `K_{d,p} |v|^p` as `η → 0`. -/
theorem tendsto_lintegral_ofReal_inner_sub_rpow [Nontrivial E] {p : ℝ} (hp : 0 < p) (v : E) :
    Tendsto (fun η : ℝ ↦ ∫⁻ ξ : Metric.sphere (0 : E) 1,
        ENNReal.ofReal (|⟪v, (ξ : E)⟫_ℝ| - η) ^ p ∂uniformSphereMeasure E) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * ‖v‖ₑ ^ p)) := by
  sorry

/-- Polar coordinates with a direction:
`∫ g(|h|) F(h/|h|) dh = (∫ g(|h|) dh) (∫ F dσ)`. -/
theorem lintegral_mul_comp_direction [Nontrivial E] {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {F : E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h : E, g ‖h‖ * F (‖h‖⁻¹ • h) =
      (∫⁻ h : E, g ‖h‖) * ∫⁻ ξ : Metric.sphere (0 : E) 1, F ξ ∂uniformSphereMeasure E := by
  sorry

end LinearStatistics
