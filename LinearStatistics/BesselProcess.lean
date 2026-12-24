/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.BesselAsymptotics
public import LinearStatistics.RiemannLebesgue
public import LinearStatistics.Variance
public import LinearStatistics.NormRepresentation
public import LinearStatistics.EssentialBoundary

/-!
# The Bessel process

Proposition 2.12 and Theorem 2.13 of the paper, with the kernel normalized so that it is a
projection.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal InnerProductSpace
open ProbabilityTheory

namespace LinearStatistics

variable {d : ℕ}

/-- **Proposition 2.12**, for the quadratic form of the variance:
`½ ∬ |f(x) - f(y)|² |K_L(x, y)|² / L^{d-1} → (2^{d+1} π²)⁻¹ [f]²_{1/2}`. -/
theorem tendsto_varianceForm_besselKernel (hd : 1 ≤ d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) (hf2 : MemLp f 2) :
    Tendsto (fun L : ℝ ↦ varianceForm volume (besselKernel d L) f / ENNReal.ofReal (L ^ (d - 1)))
      atTop (𝓝 (ENNReal.ofReal (1 / (2 ^ (d + 1) * Real.pi ^ 2)) * gagliardoHalf f)) := by
  sorry

/-- The functions `ϱ_L(t) = K_L(t)² t / (2 C_L)`, with
`C_L = π^{d/2-2} / (2^d Γ(d/2)) L^{d-1} log L`, satisfy the conditions (a) and (b) for `p = 1`. -/
theorem isWeakRadialMollifier_besselKernel (hd : 1 ≤ d) :
    IsWeakRadialMollifier (EuclideanSpace ℝ (Fin d)) (atTop : Filter ℝ) 1 fun L t ↦
      ENNReal.ofReal (‖besselKernel d L (EuclideanSpace.single ⟨0, hd⟩ t) 0‖ ^ 2 * t /
        (2 * (Real.pi ^ ((d : ℝ) / 2 - 2) / (2 ^ d * Real.Gamma ((d : ℝ) / 2)) *
          L ^ (d - 1) * Real.log L))) := by
  sorry

variable {Ω : ℝ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)}
  {N : ∀ L, Ω L → TauCeti.PointMeasure (EuclideanSpace ℝ (Fin d))}

/-- **Proposition 2.12**: `Var (∑ f(x)) / L^{d-1} → (2^{d+1} π²)⁻¹ [f]²_{1/2}` for the Bessel
process and `f ∈ L²(ℝ^d)`; the variable is the centred linear statistic. The limit is `∞` if
`f ∉ H^{1/2}`. -/
theorem tendsto_evariance_bessel (hd : 1 ≤ d)
    (h : ∀ᶠ L in atTop, TauCeti.IsDeterminantal (P L) (N L) (besselKernel d L) volume)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hf2 : MemLp f 2) {Y : ∀ L, Ω L → ℝ}
    (hY : ∀ᶠ L in atTop, IsCentredStat (P L) (N L) volume f (Y L)) :
    Tendsto (fun L ↦ evariance (Y L) (P L) / ENNReal.ofReal (L ^ (d - 1))) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 ^ (d + 1) * Real.pi ^ 2)) * gagliardoHalf f)) := by
  sorry

/-- **Theorem 2.13**: `Var (n_A) / (L^{d-1} log L) → C_d H^{d-1}(∂_* A)` for the Bessel process and
a Borel set of finite volume, where `C_d = π^{(d-5)/2} / (2^d Γ((d+1)/2))`. -/
theorem tendsto_evariance_count_bessel (hd : 1 ≤ d)
    (h : ∀ᶠ L in atTop, TauCeti.IsDeterminantal (P L) (N L) (besselKernel d L) volume)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hv : volume A ≠ ∞) :
    Tendsto (fun L ↦ evariance (pointStat (N L) (A.indicator 1)) (P L) /
        ENNReal.ofReal (L ^ (d - 1) * Real.log L)) atTop
      (𝓝 (ENNReal.ofReal (Real.pi ^ (((d : ℝ) - 5) / 2) /
          (2 ^ d * Real.Gamma (((d : ℝ) + 1) / 2))) *
        μHE[d - 1] (TauCeti.essentialBoundary volume A))) := by
  sorry

end LinearStatistics
