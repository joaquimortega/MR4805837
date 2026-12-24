/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Kernels
public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic

/-!
# Bessel functions of order `d/2`

The asymptotic formula of `J_{d/2}`, and the Bessel kernel as the Fourier transform of a ball.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal InnerProductSpace Real

namespace LinearStatistics

/-- `J_{d/2}(t) = √(2/(πt)) cos (t - (d+1)π/4) + O(t^{-3/2})` for `t ≥ 1`. -/
theorem exists_norm_besselJ_sub_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      ‖Complex.besselJ ((d : ℂ) / 2) t -
        ((√(2 / (Real.pi * t)) * Real.cos (t - (d + 1) * Real.pi / 4) : ℝ) : ℂ)‖ ≤
        C * t ^ (-(3 / 2) : ℝ) := by
  sorry

variable {d : ℕ}

/-- The Bessel kernel is the Fourier transform of the ball of radius `L/2`:
`K_L(x, y) = ∫_{|ξ| < L/2} e^{2πi ⟨ξ, x - y⟩} dξ`. -/
theorem besselKernel_eq_integral (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L)
    (x y : EuclideanSpace ℝ (Fin d)) :
    besselKernel d L x y =
      ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (L / 2),
        Complex.exp (2 * Real.pi * Complex.I * (⟪ξ, x - y⟫_ℝ : ℝ)) := by
  sorry

/-- For `d = 1` the kernel is the sine kernel. -/
theorem besselKernel_one {L : ℝ} (hL : 0 < L) {x y : EuclideanSpace ℝ (Fin 1)} (h : x ≠ y) :
    besselKernel 1 L x y =
      ((Real.sin (Real.pi * L * (x 0 - y 0)) / (Real.pi * (x 0 - y 0)) : ℝ) : ℂ) := by
  sorry

/-- The Bessel kernel is a projection kernel for the Lebesgue measure. -/
theorem isProjectionKernel_besselKernel (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) :
    IsProjectionKernel (volume : Measure (EuclideanSpace ℝ (Fin d))) (besselKernel d L) := by
  sorry

/-- `|K_L(x, y)| ≤ K_L(x, x)`. -/
theorem norm_besselKernel_le (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖besselKernel d L x y‖ ≤ besselIntensity d L := by
  sorry

/-- The size of the kernel far from the diagonal: with `r = |x - y|`,
`| |K_L|² r^{d+1} / L^{d-1} - (1 + cos (2πLr - (d+1)π/2)) / (2^d π²) | ≤ C / (L r)` if `L r ≥ 1`. -/
theorem exists_abs_norm_besselKernel_sq_sub_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → ∀ x y : EuclideanSpace ℝ (Fin d), 1 ≤ L * dist x y →
      |‖besselKernel d L x y‖ ^ 2 * dist x y ^ (d + 1) / L ^ (d - 1) -
        (1 + Real.cos (2 * Real.pi * L * dist x y - (d + 1) * Real.pi / 2)) /
          (2 ^ d * Real.pi ^ 2)| ≤ C / (L * dist x y) := by
  sorry

end LinearStatistics
