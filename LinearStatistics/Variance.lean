/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Kernels
public import AnalysisToolkit.Determinantal.LinearStatistic
public import TauCeti.Probability.Determinantal.SecondMoment

/-!
# The variance of a linear statistic, formula (2)

For the processes with `n` points it comes from AnalysisToolkit. For the infinite processes it is
proved here from the second factorial moments, first for `f ∈ L¹ ∩ L²` and then, for the centred
linear statistic, for `f ∈ L²`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal
open ProbabilityTheory

namespace LinearStatistics

/-- Formula (2) for a process with `n` points. -/
theorem evariance_linStat_dppMeasure {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {K : X → X → ℂ} {n : ℕ} (hK : IsProjectionKernel μ K)
    (hn : HasTrace μ K n) {f : X → ℝ} (hf : Measurable f)
    (hf2 : Integrable (fun x ↦ (K x x).re * f x ^ 2) μ) :
    evariance (linStat f) (dppMeasure μ K n) = varianceForm μ K f := by
  have := isProbabilityMeasure_dppMeasure hK hn
  have hi := hK.integrable_norm_sub_sq hf.aestronglyMeasurable (by simpa using hf2)
  have hi' : Integrable (fun p : X × X ↦ (f p.1 - f p.2) ^ 2 * ‖K p.1 p.2‖ ^ 2) (μ.prod μ) := by
    simpa using hi
  obtain ⟨h1, h2⟩ := variance_linStat_dppMeasure hK hn hf.aestronglyMeasurable hi'
  have hKm : Measurable fun p : X × X ↦ K p.1 p.2 := hK.measurable
  rw [← h1.ofReal_variance_eq, h2, ENNReal.ofReal_mul (by norm_num),
    ofReal_integral_eq_lintegral_ofReal hi' (.of_forall fun p ↦ by positivity), varianceForm,
    lintegral_prod _ (by fun_prop)]
  congr 1
  · rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
  · refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _), ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ← Real.norm_eq_abs, ofReal_norm,
      ofReal_norm]

/-- The quadratic form of a projection kernel with bounded diagonal is bounded in `L²`. -/
theorem varianceForm_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {K : X → X → ℂ} (hK : IsProjectionKernel μ K) {C : ℝ} (hC : ∀ x, (K x x).re ≤ C) {f : X → ℝ}
    (hf : Measurable f) :
    varianceForm μ K f ≤ 2 * ENNReal.ofReal C * eLpNorm f 2 μ ^ 2 := by
  sorry

/-- For a characteristic function `|f(x) - f(y)|² = |f(x) - f(y)|`. -/
theorem varianceForm_indicator {X : Type*} [MeasurableSpace X] (μ : Measure X) (K : X → X → ℂ)
    (A : Set X) :
    varianceForm μ K (A.indicator 1) = 2⁻¹ * ∫⁻ x, ∫⁻ y,
      ‖A.indicator (1 : X → ℝ) x - A.indicator (1 : X → ℝ) y‖ₑ * ‖K x y‖ₑ ^ 2 ∂μ ∂μ := by
  sorry

section Infinite

variable {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω} [TopologicalSpace X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ] {N : Ω → TauCeti.PointMeasure X}
  {K : X → X → ℂ}

/-- Formula (2) for an infinite process and `f ∈ L¹ ∩ L²`. -/
theorem evariance_pointStat (h : TauCeti.IsDeterminantal P N K μ) (hK : IsProjectionKernel μ K)
    {C : ℝ} (hC : ∀ x, (K x x).re ≤ C) {f : X → ℝ} (hf : Measurable f) (hf1 : Integrable f μ)
    (hf2 : MemLp f 2 μ) :
    MemLp (pointStat N f) 2 P ∧ evariance (pointStat N f) P = varianceForm μ K f := by
  sorry

/-- For `f ∈ L¹ ∩ L²` the centred linear statistic is `∑ f(x) - 𝔼 ∑ f(x)`. -/
theorem isCentredStat_pointStat (h : TauCeti.IsDeterminantal P N K μ)
    (hK : IsProjectionKernel μ K) {C : ℝ} (hC : ∀ x, (K x x).re ≤ C) {f : X → ℝ}
    (hf : Measurable f) (hf1 : Integrable f μ) (hf2 : MemLp f 2 μ) :
    IsCentredStat P N μ f fun ω ↦ pointStat N f ω - ∫ ω', pointStat N f ω' ∂P := by
  sorry

/-- For `f ∈ L²` there is a centred linear statistic. -/
theorem exists_isCentredStat (h : TauCeti.IsDeterminantal P N K μ) (hK : IsProjectionKernel μ K)
    {C : ℝ} (hC : ∀ x, (K x x).re ≤ C) {f : X → ℝ} (hf : Measurable f) (hf2 : MemLp f 2 μ) :
    ∃ Y, IsCentredStat P N μ f Y := by
  sorry

/-- Formula (2) for an infinite process and `f ∈ L²`. -/
theorem IsCentredStat.evariance_eq {f : X → ℝ} {Y : Ω → ℝ} (hY : IsCentredStat P N μ f Y)
    (h : TauCeti.IsDeterminantal P N K μ) (hK : IsProjectionKernel μ K) {C : ℝ}
    (hC : ∀ x, (K x x).re ≤ C) (hf : Measurable f) (hf2 : MemLp f 2 μ) :
    evariance Y P = varianceForm μ K f := by
  sorry

end Infinite

end LinearStatistics
