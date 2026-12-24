/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Variance
public import LinearStatistics.NormRepresentation
public import LinearStatistics.EssentialBoundary

/-!
# The infinite Ginibre process

Lemma 2.17 and Theorems 2.7 and 2.8 of the paper.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal InnerProductSpace
open ProbabilityTheory

namespace LinearStatistics

/-- `|K_L(z, w)| = (L/π) e^{-L |z - w|²/2}`, formula (6). -/
theorem norm_ginibreKernel {L : ℝ} (hL : 0 ≤ L) (z w : ℂ) :
    ‖ginibreKernel L z w‖ = L / Real.pi * Real.exp (-(L * dist z w ^ 2 / 2)) := by
  sorry

/-- `K_L(z, z) = L/π`. -/
theorem ginibreKernel_self (L : ℝ) (z : ℂ) : ginibreKernel L z z = (L / Real.pi : ℝ) := by
  sorry

/-- The kernel of the infinite Ginibre process is a projection kernel. -/
theorem isProjectionKernel_ginibreKernel {L : ℝ} (hL : 0 < L) :
    IsProjectionKernel volume (ginibreKernel L) := by
  sorry

/-- The function `h_{p,L}(t) = π Γ(p/2+1)⁻¹ L^{(p-2)/2} K_L(t)² t^p` of Lemma 2.17. -/
def ginibreMollifier (p L t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.pi / Real.Gamma (p / 2 + 1) * L ^ ((p - 2) / 2) *
    (L / Real.pi * Real.exp (-(L * t ^ 2 / 2))) ^ 2 * t ^ p)

/-- `∫ h_{p,L}(|z|) dz = 1`. -/
theorem lintegral_ginibreMollifier {p : ℝ} (hp : -2 < p) {L : ℝ} (hL : 0 < L) :
    ∫⁻ z : ℂ, ginibreMollifier p L ‖z‖ = 1 := by
  sorry

/-- **Lemma 2.17**: the functions `h_{p,L}` are radial mollifiers on `ℂ`, `p > -2`. -/
theorem isRadialMollifier_ginibreMollifier {p : ℝ} (hp : -2 < p) :
    IsRadialMollifier ℂ atTop (ginibreMollifier p) := by
  sorry

/-- **Theorem 2.7**, for the quadratic form of the variance:
`½ ∬ |f(z) - f(w)|² |K_L(z, w)|² → (4π)⁻¹ ∫ |∇f|²` for every locally integrable `f`. -/
theorem tendsto_varianceForm_ginibreKernel {f : ℂ → ℝ} (hf : LocallyIntegrable f) :
    Tendsto (fun L : ℝ ↦ varianceForm volume (ginibreKernel L) f) atTop
      (𝓝 (ENNReal.ofReal (1 / (4 * Real.pi)) * gradEnergy 2 f)) := by
  sorry

/-- **Theorem 2.8**, for the quadratic form of the variance and every Borel set. -/
theorem tendsto_varianceForm_ginibreKernel_indicator {A : Set ℂ} (hA : MeasurableSet A) :
    Tendsto (fun L : ℝ ↦ varianceForm volume (ginibreKernel L) (A.indicator 1) /
        ENNReal.ofReal √L) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * Real.pi * √Real.pi)) *
        μHE[1] (TauCeti.essentialBoundary volume A))) := by
  sorry

variable {Ω : ℝ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)}
  {N : ∀ L, Ω L → TauCeti.PointMeasure ℂ}

/-- **Theorem 2.7**: `Var (∑ f(x)) → (4π)⁻¹ ∫ |∇f|²` for the infinite Ginibre process with intensity
`L/π` and `f ∈ L²(ℂ)`. The variable is the centred linear statistic; for `f ∈ L¹ ∩ L²` it is
`∑ f(x) - 𝔼 ∑ f(x)`, by `isCentredStat_pointStat`. The limit is `∞` if `f ∉ H¹`. -/
theorem tendsto_evariance_ginibre
    (h : ∀ᶠ L in atTop, TauCeti.IsDeterminantal (P L) (N L) (ginibreKernel L) volume)
    {f : ℂ → ℝ} (hf : Measurable f) (hf2 : MemLp f 2) {Y : ∀ L, Ω L → ℝ}
    (hY : ∀ᶠ L in atTop, IsCentredStat (P L) (N L) volume f (Y L)) :
    Tendsto (fun L ↦ evariance (Y L) (P L)) atTop
      (𝓝 (ENNReal.ofReal (1 / (4 * Real.pi)) * gradEnergy 2 f)) := by
  sorry

/-- **Theorem 2.7** for the linear statistic of `f ∈ L¹ ∩ L²`. -/
theorem tendsto_evariance_pointStat_ginibre
    (h : ∀ᶠ L in atTop, TauCeti.IsDeterminantal (P L) (N L) (ginibreKernel L) volume)
    {f : ℂ → ℝ} (hf : Measurable f) (hf1 : Integrable f) (hf2 : MemLp f 2) :
    Tendsto (fun L ↦ evariance (pointStat (N L) f) (P L)) atTop
      (𝓝 (ENNReal.ofReal (1 / (4 * Real.pi)) * gradEnergy 2 f)) := by
  sorry

/-- **Theorem 2.8**: `Var (n_A) / √L → H¹(∂_* A) / (2 π √π)` for the infinite Ginibre process and a
Borel set of finite area. -/
theorem tendsto_evariance_count_ginibre
    (h : ∀ᶠ L in atTop, TauCeti.IsDeterminantal (P L) (N L) (ginibreKernel L) volume)
    {A : Set ℂ} (hA : MeasurableSet A) (hv : volume A ≠ ∞) :
    Tendsto (fun L ↦ evariance (pointStat (N L) (A.indicator 1)) (P L) / ENNReal.ofReal √L) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * Real.pi * √Real.pi)) *
        μHE[1] (TauCeti.essentialBoundary volume A))) := by
  sorry

end LinearStatistics
