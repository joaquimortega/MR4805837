/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Variance
public import LinearStatistics.NormRepresentationSphere
public import LinearStatistics.SphereBoundary
public import AnalysisToolkit.Sphere.Stereographic
public import AnalysisToolkit.Sphere.PolynomialKernel

/-!
# The spherical ensemble

Lemma 2.16 and Theorems 2.5 and 2.6 of the paper.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal InnerProductSpace
open ProbabilityTheory

namespace LinearStatistics

/-- `|K_N(x, y)|² = N² (1 - |x - y|²/4)^{N-1}`. -/
theorem norm_sphericalKernel_sq (N : ℕ) (x y : Sph 2) :
    ‖sphericalKernel N x y‖ ^ 2 = N ^ 2 * (1 - dist x y ^ 2 / 4) ^ (N - 1) := by
  sorry

/-- `|K_N(x, y)|² = N² cos^{2(N-1)}(d(x, y)/2)`, with the geodesic distance. -/
theorem norm_sphericalKernel_sq_eq_cos (N : ℕ) (x y : Sph 2) :
    ‖sphericalKernel N x y‖ ^ 2 = N ^ 2 * Real.cos (geoDist x y / 2) ^ (2 * (N - 1)) := by
  sorry

/-- The kernel of the spherical ensemble is a projection kernel. -/
theorem isProjectionKernel_sphericalKernel {N : ℕ} (hN : 1 ≤ N) :
    IsProjectionKernel (normSphereMeasure 2) (sphericalKernel N) := by
  sorry

/-- The spherical ensemble has `N` points. -/
theorem hasTrace_sphericalKernel (N : ℕ) :
    HasTrace (normSphereMeasure 2) (sphericalKernel N) N := by
  sorry

/-- The constant `C_{p,N} = N^{(p-2)/2} ∫ |K_N(x, y)|² d(x, y)^p dσ(x)` of Lemma 2.16. -/
def sphericalMass (p : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((N : ℝ) ^ ((p - 2) / 2)) * sphereMass 2 fun r ↦
    ENNReal.ofReal (N ^ 2 * Real.cos (r / 2) ^ (2 * (N - 1)) * r ^ p)

/-- The mollifiers `ϱ_{p,N}(r) = N^{(p-2)/2} K_N(r)² r^p / C_{p,N}` of Lemma 2.16. -/
def sphericalMollifier (p : ℝ) (N : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((N : ℝ) ^ ((p - 2) / 2) *
    (N ^ 2 * Real.cos (r / 2) ^ (2 * (N - 1)) * r ^ p)) / sphericalMass p N

/-- **Lemma 2.16**: `C_{1,N} → √π`. -/
theorem tendsto_sphericalMass_one :
    Tendsto (sphericalMass 1) atTop (𝓝 (ENNReal.ofReal √Real.pi)) := by
  sorry

/-- **Lemma 2.16**: `C_{2,N} → 4`. -/
theorem tendsto_sphericalMass_two : Tendsto (sphericalMass 2) atTop (𝓝 4) := by
  sorry

/-- **Lemma 2.16**: the functions `ϱ_{p,N}` are radial mollifiers on `𝕊²`, `p ∈ {1, 2}`. -/
theorem isSphereMollifier_sphericalMollifier {p : ℝ} (hp : p = 1 ∨ p = 2) :
    IsSphereMollifier 2 atTop (sphericalMollifier p) := by
  sorry

/-- **Theorem 2.5**: `Var (∑ f(x_i)) → ∫ |∇f|² dσ` for the spherical ensemble and `f ∈ L²(𝕊²)`; the
limit is `∞` if `f ∉ H¹`. -/
theorem tendsto_evariance_sphericalEnsemble {f : Sph 2 → ℝ} (hf : Measurable f)
    (hf2 : MemLp f 2 (normSphereMeasure 2)) :
    Tendsto (fun N : ℕ ↦ evariance (linStat f) (sphericalEnsemble N)) atTop
      (𝓝 (sphereGradEnergy 2 f)) := by
  sorry

/-- **Theorem 2.6**: `Var (n_A) / √N → H¹(∂_* A) / (4 π √π)` for the spherical ensemble and a Borel
set `A ⊆ 𝕊²`; both sides are `∞` if `A` is not a Caccioppoli set. -/
theorem tendsto_evariance_countIn_sphericalEnsemble {A : Set (Sph 2)} (hA : MeasurableSet A) :
    Tendsto (fun N : ℕ ↦ evariance (countIn A) (sphericalEnsemble N) / ENNReal.ofReal √N) atTop
      (𝓝 (ENNReal.ofReal (1 / (4 * Real.pi * √Real.pi)) *
        μHE[1] (TauCeti.essentialBoundary (normSphereMeasure 2) A))) := by
  sorry

end LinearStatistics
