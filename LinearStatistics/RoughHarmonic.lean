/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.HarmonicKernel
public import LinearStatistics.Variance
public import LinearStatistics.NormRepresentationSphere
public import LinearStatistics.SphereBoundary

/-!
# Rough linear statistics of the harmonic ensemble

Theorem 2.3 of the paper.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal InnerProductSpace
open ProbabilityTheory

namespace LinearStatistics

variable {d : ℕ}

/-- The value of `|K_L|²` at distance `r`. -/
def harmonicProfile (d L : ℕ) (r : ℝ) : ℝ :=
  ‖harmonicKernel d L (circlePoint d 0) (circlePoint d r)‖ ^ 2

/-- The constant `C_L = ∫ K_L(d(x, y))² d(x, y) dσ(x)`. -/
def roughMass (d L : ℕ) : ℝ≥0∞ :=
  sphereMass d fun r ↦ ENNReal.ofReal (harmonicProfile d L r * r)

/-- Formula (35), with the constant corrected:
`C_L / (L^{d-1} log L) → B_d = 2^{d+2} ω_{d-1} Γ(d/2+1)² / (π ω_d Γ(d+1)²)`. -/
theorem tendsto_roughMass (hd : 1 ≤ d) :
    Tendsto (fun L : ℕ ↦ roughMass d L / ENNReal.ofReal ((L : ℝ) ^ (d - 1) * Real.log L)) atTop
      (𝓝 (ENNReal.ofReal (2 ^ (d + 2) * sphereArea (d - 1) * Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 /
        (Real.pi * sphereArea d * Real.Gamma (d + 1) ^ 2)))) := by
  sorry

/-- The functions `ϱ_L = C_L⁻¹ K_L² d` are radial mollifiers on the sphere. -/
theorem isSphereMollifier_harmonicProfile (hd : 1 ≤ d) :
    IsSphereMollifier d atTop fun (L : ℕ) (r : ℝ) ↦
      ENNReal.ofReal (harmonicProfile d L r * r) / roughMass d L := by
  sorry

/-- **Theorem 2.3** with the total variation of the characteristic function, `d ≥ 1`. The total
variation is defined with the normalized measure. -/
theorem tendsto_evariance_countIn_harmonicEnsemble_spherePerimeter (hd : 1 ≤ d) {A : Set (Sph d)}
    (hA : MeasurableSet A) :
    Tendsto (fun L : ℕ ↦ evariance (countIn A) (harmonicEnsemble d L) /
        ENNReal.ofReal ((spherePolysDim d L : ℝ) ^ (1 - 1 / (d : ℝ)) *
          Real.log (spherePolysDim d L))) atTop
      (𝓝 (ENNReal.ofReal (2 ^ (d + 1 / (d : ℝ)) * Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 /
          (d * Real.pi ^ 2 * Real.Gamma (d + 1) ^ (1 + 1 / (d : ℝ)))) * spherePerimeter A)) := by
  sorry

/-- **Theorem 2.3**: `Var (n_A) / (N^{1-1/d} log N) → C_d H^{d-1}(∂_* A)` for the harmonic ensemble
on `𝕊^d`, `d ≥ 2`, and any Borel set, where
`C_d = 2^{d+1/d} Γ(d/2+1)² / (d π² ω_d Γ(d+1)^{1+1/d})`. The constant of the paper is not
correct. -/
theorem tendsto_evariance_countIn_harmonicEnsemble (hd : 2 ≤ d) {A : Set (Sph d)}
    (hA : MeasurableSet A) :
    Tendsto (fun L : ℕ ↦ evariance (countIn A) (harmonicEnsemble d L) /
        ENNReal.ofReal ((spherePolysDim d L : ℝ) ^ (1 - 1 / (d : ℝ)) *
          Real.log (spherePolysDim d L))) atTop
      (𝓝 (ENNReal.ofReal (2 ^ (d + 1 / (d : ℝ)) * Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 /
          (d * Real.pi ^ 2 * sphereArea d * Real.Gamma (d + 1) ^ (1 + 1 / (d : ℝ)))) *
        μHE[d - 1] (TauCeti.essentialBoundary (normSphereMeasure d) A))) := by
  sorry

end LinearStatistics
