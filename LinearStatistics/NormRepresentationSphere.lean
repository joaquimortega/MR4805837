/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.SphereCalculus

/-!
# Norm representations on the sphere

Proposition 2.15 and Theorem 2.4 of the paper.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace LinearStatistics

variable {d : ℕ}

/-- The mass `Q(ϱ) = (ω_{d-1}/ω_d) ∫₀^π ϱ(r) sin^{d-1}(r) dr` of Proposition 2.15. -/
def sphereMass (d : ℕ) (ϱ : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (sphereArea (d - 1) / sphereArea d) *
    ∫⁻ r in Ioo 0 Real.pi, ϱ r * ENNReal.ofReal (Real.sin r ^ (d - 1))

/-- **Proposition 2.15**: `I_{d,p}(ϱ, f) ≤ K_{d,p} Q(ϱ) ∫ |∇f|^p dσ`. -/
theorem sphereInteraction_le (hd : 1 ≤ d) {f : Sph d → ℝ} (hf : Integrable f (normSphereMeasure d))
    {p : ℝ} (hp : 1 ≤ p) {ϱ : ℝ → ℝ≥0∞} (hϱ : Measurable ϱ) :
    sphereInteraction p ϱ f ≤
      ENNReal.ofReal (bbmConst d p) * sphereMass d ϱ * sphereGradEnergy p f := by
  sorry

/-- **Proposition 2.15**, for functions of bounded variation:
`I_{d,1}(ϱ, f) ≤ K_d Q(ϱ) [f]_{BV}`. -/
theorem sphereInteraction_one_le (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) {ϱ : ℝ → ℝ≥0∞} (hϱ : Measurable ϱ) :
    sphereInteraction 1 ϱ f ≤
      ENNReal.ofReal (bbmConst d 1) * sphereMass d ϱ * sphereTotalVar f := by
  sorry

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ϱ : ι → ℝ → ℝ≥0∞}

/-- The lower bound for a `C¹` function. -/
theorem lintegral_sphereGrad_le_liminf_sphereInteraction (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : IsSphereC1 f) {p : ℝ} (hp : 1 ≤ p) (hϱ : IsSphereMollifier d l ϱ) :
    ENNReal.ofReal (bbmConst d p) * ∫⁻ x, ‖sphereGrad f x‖ₑ ^ p ∂normSphereMeasure d ≤
      liminf (fun i ↦ sphereInteraction p (ϱ i) f) l := by
  sorry

/-- **Theorem 2.4**, `1 < p < ∞`; the limit is `∞` if `f` is not in `W^{1,p}`. The paper assumes
that `f ∈ L^p`. -/
theorem tendsto_sphereInteraction (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) {p : ℝ} (hp : 1 < p)
    (hϱ : IsSphereMollifier d l ϱ) :
    Tendsto (fun i ↦ sphereInteraction p (ϱ i) f) l
      (𝓝 (ENNReal.ofReal (bbmConst d p) * sphereGradEnergy p f)) := by
  sorry

/-- **Theorem 2.4**, `p = 1`: the limit is `K_d [f]_{BV}`. -/
theorem tendsto_sphereInteraction_one (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) (hϱ : IsSphereMollifier d l ϱ) :
    Tendsto (fun i ↦ sphereInteraction 1 (ϱ i) f) l
      (𝓝 (ENNReal.ofReal (bbmConst d 1) * sphereTotalVar f)) := by
  sorry

/-- **Theorem 2.4**, `p = 1` and `f ∈ W^{1,1}`: the limit is `K_d ∫ |∇f|`. -/
theorem tendsto_sphereInteraction_one_of_isSphereWeakGradient (hd : 1 ≤ d) {f : Sph d → ℝ}
    {G : Sph d → Amb d} (hG : IsSphereWeakGradient f G) (hϱ : IsSphereMollifier d l ϱ) :
    Tendsto (fun i ↦ sphereInteraction 1 (ϱ i) f) l
      (𝓝 (ENNReal.ofReal (bbmConst d 1) * sphereGradEnergy 1 f)) := by
  sorry

end LinearStatistics
