/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Ginibre

/-!
# The finite Ginibre ensemble

Lemma 2.18 and Theorems 2.10 and 2.11 of the paper.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal InnerProductSpace
open ProbabilityTheory

namespace LinearStatistics

/-- The kernel of the finite Ginibre ensemble is a projection kernel. -/
theorem isProjectionKernel_finiteGinibreKernel (N : ℕ) :
    IsProjectionKernel volume (finiteGinibreKernel N) := by
  sorry

/-- The finite Ginibre ensemble has `N` points. -/
theorem hasTrace_finiteGinibreKernel (N : ℕ) : HasTrace volume (finiteGinibreKernel N) N := by
  sorry

/-- `0 ≤ K_N(z, z) ≤ N/π`. -/
theorem finiteGinibreKernel_self_le (N : ℕ) (z : ℂ) :
    0 ≤ (finiteGinibreKernel N z z).re ∧ (finiteGinibreKernel N z z).re ≤ N / Real.pi := by
  sorry

/-- `|K_N(z, w)| ≤ (N/π) e^{-N (|z| - |w|)²/2}`. -/
theorem norm_finiteGinibreKernel_le (N : ℕ) (z w : ℂ) :
    ‖finiteGinibreKernel N z w‖ ≤ N / Real.pi * Real.exp (-(N * (‖z‖ - ‖w‖) ^ 2 / 2)) := by
  sorry

/-- For `|z w| ≤ q < 1` the two Ginibre kernels are exponentially close:
`|K_N^∞(z, w) - K_N(z, w)| ≤ √N (q e^{1-q})^N / (π (1 - q))`. -/
theorem norm_ginibreKernel_sub_finiteGinibreKernel_le {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq : q < 1)
    {z w : ℂ} (h : ‖z‖ * ‖w‖ ≤ q) :
    ‖ginibreKernel N z w - finiteGinibreKernel N z w‖ ≤
      √N * (q * Real.exp (1 - q)) ^ N / (Real.pi * (1 - q)) := by
  sorry

/-- The functions `ϱ_{p,n}(z, w) = π Γ(p/2+1)⁻¹ n^{(p-2)/2} |K_n(z, w)|² |z - w|^p` of
Lemma 2.18. -/
def finiteGinibreMollifier (p : ℝ) (n : ℕ) (z w : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.pi / Real.Gamma (p / 2 + 1) * (n : ℝ) ^ ((p - 2) / 2) *
    ‖finiteGinibreKernel n z w‖ ^ 2 * dist z w ^ p)

/-- **Lemma 2.18**: the functions `ϱ_{p,n}` are asymptotically radial `p`-mollifiers in the unit
disc, for `p ≥ 1`. -/
theorem isAsympRadialMollifier_finiteGinibreMollifier {p : ℝ} (hp : 1 ≤ p) :
    IsAsympRadialMollifier atTop p (Metric.ball (0 : ℂ) 1) (finiteGinibreMollifier p) := by
  sorry

/-- **Theorem 2.10**: `Var (∑ f(x_i)) → (4π)⁻¹ ∫ |∇f|²` for the finite Ginibre ensemble and
`f ∈ L²(ℂ)` with compact support in the open unit disc; the limit is `∞` if `f ∉ H¹`. -/
theorem tendsto_evariance_finiteGinibreEnsemble {f : ℂ → ℝ} (hf : Measurable f) (hf2 : MemLp f 2)
    (hs : tsupport f ⊆ Metric.ball 0 1) :
    Tendsto (fun N : ℕ ↦ evariance (linStat f) (finiteGinibreEnsemble N)) atTop
      (𝓝 (ENNReal.ofReal (1 / (4 * Real.pi)) * gradEnergy 2 f)) := by
  sorry

/-- **Theorem 2.11**: `Var (n_A) / √N → H¹(∂_* A) / (2 π √π)` for the finite Ginibre ensemble and a
Borel set `A` whose closure is contained in the open unit disc. -/
theorem tendsto_evariance_countIn_finiteGinibreEnsemble {A : Set ℂ} (hA : MeasurableSet A)
    (hs : closure A ⊆ Metric.ball 0 1) :
    Tendsto (fun N : ℕ ↦ evariance (countIn A) (finiteGinibreEnsemble N) / ENNReal.ofReal √N) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * Real.pi * √Real.pi)) *
        μHE[1] (TauCeti.essentialBoundary volume A))) := by
  sorry

end LinearStatistics
