/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.HarmonicKernel
public import LinearStatistics.QuadraticForms
public import LinearStatistics.RiemannLebesgue
public import LinearStatistics.CentralLimit

/-!
# Smooth linear statistics of the harmonic ensemble

Theorem 2.2 of the paper.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal InnerProductSpace
open ProbabilityTheory

namespace LinearStatistics

variable {d : ℕ}

/-- The seminorm `|||f|||_{1/2}` is equivalent to `[f]_{1/2}`, with constants that depend only on
the dimension. -/
theorem exists_harmonicSeminormSq_equiv (hd : 1 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ f : Sph d → ℝ, Measurable f →
      ENNReal.ofReal c * sphereGagliardoHalf f ≤ harmonicSeminormSq d f ∧
      harmonicSeminormSq d f ≤ ENNReal.ofReal C * sphereGagliardoHalf f := by
  sorry

/-- **Theorem 2.2**, (10): `Var (∑ f(x_i)) / N^{1-1/d} → |||f|||²_{1/2}` for the harmonic ensemble
on `𝕊^d` and `f ∈ L²`; the limit is `∞` if `f ∉ H^{1/2}`. -/
theorem tendsto_evariance_harmonicEnsemble (hd : 1 ≤ d) {f : Sph d → ℝ} (hf : Measurable f)
    (hf2 : MemLp f 2 (normSphereMeasure d)) :
    Tendsto (fun L : ℕ ↦ evariance (linStat f) (harmonicEnsemble d L) /
        ENNReal.ofReal ((spherePolysDim d L : ℝ) ^ (1 - 1 / (d : ℝ)))) atTop
      (𝓝 (harmonicSeminormSq d f)) := by
  sorry

/-- The bound of the variance that is uniform in the number of points:
`Var (∑ f(x_i)) ≤ C N^{1-1/d} [f]²_{1/2}`. -/
theorem exists_evariance_harmonicEnsemble_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (f : Sph d → ℝ), Measurable f → MemLp f 2 (normSphereMeasure d) →
      evariance (linStat f) (harmonicEnsemble d L) ≤
        ENNReal.ofReal (C * (spherePolysDim d L : ℝ) ^ (1 - 1 / (d : ℝ))) *
          sphereGagliardoHalf f := by
  sorry

/-- **Theorem 2.2**, the error of the Monte Carlo method:
`𝔼 |N⁻¹ ∑ f(x_i) - ∫ f dσ| ≤ C [f]_{1/2} / √(N^{1+1/d})`. -/
theorem exists_lintegral_enorm_sub_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (f : Sph d → ℝ), Measurable f → MemLp f 2 (normSphereMeasure d) →
      ∫⁻ x, ‖linStat f x / spherePolysDim d L - ∫ y, f y ∂normSphereMeasure d‖ₑ
          ∂harmonicEnsemble d L ≤
        ENNReal.ofReal (C / √((spherePolysDim d L : ℝ) ^ (1 + 1 / (d : ℝ)))) *
          sphereGagliardoHalf f ^ (1 / 2 : ℝ) := by
  sorry

/-- The harmonic ensemble is a probability measure. -/
theorem isProbabilityMeasure_harmonicEnsemble (hd : 1 ≤ d) (L : ℕ) :
    IsProbabilityMeasure (harmonicEnsemble d L) := by
  sorry

/-- **Theorem 2.2**, the central limit theorem: for `d ≥ 2` and a bounded function `f ∈ H^{1/2}`,
`√(N^{1+1/d}) (N⁻¹ ∑ f(x_i) - ∫ f dσ)` converges in law to `N(0, |||f|||²_{1/2})`. -/
theorem tendsto_map_harmonicEnsemble_gaussianReal (hd : 2 ≤ d) {f : Sph d → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) (hf2 : sphereGagliardoHalf f ≠ ∞) (φ : ℝ → ℝ)
    (hφ : Continuous φ) (hφb : ∃ B, ∀ s, |φ s| ≤ B) :
    Tendsto (fun L : ℕ ↦ ∫ x, φ (√((spherePolysDim d L : ℝ) ^ (1 + 1 / (d : ℝ))) *
        (linStat f x / spherePolysDim d L - ∫ y, f y ∂normSphereMeasure d)) ∂harmonicEnsemble d L)
      atTop (𝓝 (∫ s, φ s ∂gaussianReal 0 (harmonicSeminormSq d f).toNNReal)) := by
  sorry

end LinearStatistics
