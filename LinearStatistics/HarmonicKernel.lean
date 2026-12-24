/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Kernels
public import HarmonicEnsemble.Special.JacobiBounds
public import HarmonicEnsemble.Special.JacobiMean.Energy
public import HarmonicEnsemble.Special.JacobiMean.Value
public import HarmonicEnsemble.Kernel.Reproducing
public import HarmonicEnsemble.Linear.Constant

/-!
# The kernel of the harmonic ensemble

The bound (18) and the asymptotic formula of the Jacobi polynomials (Szegő 8.21.13), in the form
that the proofs of Theorems 2.2 and 2.3 use: for the square of the kernel, with a free phase.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

namespace LinearStatistics

variable {d : ℕ}

/-- The kernel is a projection kernel. -/
theorem isProjectionKernel_harmonicKernel (hd : 1 ≤ d) (L : ℕ) :
    IsProjectionKernel (normSphereMeasure d) (harmonicKernel d L) := by
  sorry

/-- The harmonic ensemble has `π_L` points. -/
theorem hasTrace_harmonicKernel (d L : ℕ) :
    HasTrace (normSphereMeasure d) (harmonicKernel d L) (spherePolysDim d L) := by
  sorry

/-- `K_L(x, x) = π_L`. -/
theorem harmonicKernel_self (d L : ℕ) (x : Sph d) :
    harmonicKernel d L x x = (spherePolysDim d L : ℂ) := by
  sorry

/-- `π_L / L^d → 2/Γ(d+1)`, formula (3). -/
theorem tendsto_spherePolysDim_div (hd : 1 ≤ d) :
    Tendsto (fun L : ℕ ↦ (spherePolysDim d L : ℝ) / (L : ℝ) ^ d) atTop
      (𝓝 (2 / Real.Gamma (d + 1))) := by
  sorry

/-- The bound (18): `|K_L(x, y)| ≤ C L^d / (1 + L θ)`, where `θ = d(x, y)`. -/
theorem exists_norm_harmonicKernel_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ x y : Sph d,
      ‖harmonicKernel d L x y‖ ≤ C * (L : ℝ) ^ d / (1 + L * geoDist x y) := by
  sorry

/-- The limit constant `2 Γ(d/2+1)² / (π Γ(d+1)²)` of `|K_L|²`. -/
def jacobiConst (d : ℕ) : ℝ :=
  2 * Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 / (Real.pi * Real.Gamma (d + 1) ^ 2)

/-- The asymptotic formula (19): there are amplitudes `κ_L → 1` and phases `φ_L` such that
`|K_L|² sin^{d+1}(θ/2) cos^{d-1}(θ/2) / L^{d-1}` is
`c_d κ_L (1 + cos ((2L+d) θ - φ_L)) + O(1/(L sin θ))`, uniformly in `1/L ≤ θ ≤ π - 1/L`. -/
theorem exists_abs_norm_harmonicKernel_sq_sub_le (hd : 1 ≤ d) :
    ∃ (C : ℝ) (κ φ : ℕ → ℝ), 0 < C ∧ Tendsto κ atTop (𝓝 1) ∧ ∀ L : ℕ, 2 ≤ L → ∀ x y : Sph d,
      1 / (L : ℝ) ≤ geoDist x y → geoDist x y ≤ Real.pi - 1 / L →
      |‖harmonicKernel d L x y‖ ^ 2 * (Real.sin (geoDist x y / 2) ^ (d + 1) *
          Real.cos (geoDist x y / 2) ^ (d - 1)) / (L : ℝ) ^ (d - 1) -
        jacobiConst d * κ L * (1 + Real.cos ((2 * L + d) * geoDist x y - φ L))| ≤
        C / (L * Real.sin (geoDist x y)) := by
  sorry

end LinearStatistics
