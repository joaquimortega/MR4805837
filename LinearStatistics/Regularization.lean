/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Defs

/-!
# Regularization in Euclidean spaces

The convolution `f_ε = f ⋆ φ_ε` with a smooth bump does not increase the energies. This replaces the
density theorems that the paper quotes, (8).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace LinearStatistics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The smooth bump of radius `1/(n+1)` at the origin. -/
def bump (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) :
    ContDiffBump (0 : E) :=
  ⟨1 / (2 * (n + 1)), 1 / (n + 1), by positivity, by
    apply one_div_lt_one_div_of_lt <;> [positivity; linarith [n.cast_nonneg (α := ℝ)]]⟩

/-- The regularization `f_n(x) = ∫ φ_n(z) f(x - z) dz`. -/
def regularize (f : E → ℝ) (n : ℕ) (x : E) : ℝ :=
  ∫ z, (bump E n).normed volume z * f (x - z)

/-- The regularization of a locally integrable function is smooth. -/
theorem contDiff_regularize {f : E → ℝ} (hf : LocallyIntegrable f) (n : ℕ) :
    ContDiff ℝ ∞ (regularize f n) := by
  sorry

/-- The regularizations converge almost everywhere. -/
theorem ae_tendsto_regularize {f : E → ℝ} (hf : LocallyIntegrable f) :
    ∀ᵐ x, Tendsto (fun n ↦ regularize f n x) atTop (𝓝 (f x)) := by
  sorry

/-- The regularizations converge in `L¹` of every compact set. -/
theorem tendsto_lintegral_regularize_sub {f : E → ℝ} (hf : LocallyIntegrable f) {K : Set E}
    (hK : IsCompact K) :
    Tendsto (fun n ↦ ∫⁻ x in K, ‖regularize f n x - f x‖ₑ) atTop (𝓝 0) := by
  sorry

/-- For a smooth function the weak gradient is the gradient. -/
theorem isWeakGradient_gradient {F : E → ℝ} (hF : ContDiff ℝ 1 F) :
    IsWeakGradient F (gradient F) := by
  sorry

/-- Weak gradients are unique. -/
theorem IsWeakGradient.ae_eq {f : E → ℝ} {G G' : E → E} (h : IsWeakGradient f G)
    (h' : IsWeakGradient f G') : G =ᵐ[volume] G' := by
  sorry

/-- The energy of a function with weak gradient `G` is `∫ |G|^p`. -/
theorem IsWeakGradient.gradEnergy_eq {f : E → ℝ} {G : E → E} (h : IsWeakGradient f G) (p : ℝ) :
    gradEnergy p f = ∫⁻ x, ‖G x‖ₑ ^ p := by
  sorry

/-- If `f` has a weak gradient, then `[f]_{BV} = ∫ |∇f|`. -/
theorem IsWeakGradient.totalVar_eq {f : E → ℝ} {G : E → E} (h : IsWeakGradient f G) :
    totalVar f = ∫⁻ x, ‖G x‖ₑ := by
  sorry

/-- The regularization does not increase the energy. -/
theorem lintegral_gradient_regularize_le {f : E → ℝ} (hf : LocallyIntegrable f) {p : ℝ}
    (hp : 1 ≤ p) (n : ℕ) :
    ∫⁻ x, ‖gradient (regularize f n) x‖ₑ ^ p ≤ gradEnergy p f := by
  sorry

/-- The regularization does not increase the total variation. -/
theorem lintegral_gradient_regularize_le_totalVar {f : E → ℝ} (hf : LocallyIntegrable f) (n : ℕ) :
    ∫⁻ x, ‖gradient (regularize f n) x‖ₑ ≤ totalVar f := by
  sorry

/-- Lower semicontinuity of the total variation. -/
theorem totalVar_le_liminf_regularize {f : E → ℝ} (hf : LocallyIntegrable f) :
    totalVar f ≤ liminf (fun n ↦ ∫⁻ x, ‖gradient (regularize f n) x‖ₑ) atTop := by
  sorry

/-- Lower semicontinuity of the energy, for `p > 1`. -/
theorem gradEnergy_le_liminf_regularize {f : E → ℝ} (hf : LocallyIntegrable f) {p : ℝ}
    (hp : 1 < p) :
    gradEnergy p f ≤ liminf (fun n ↦ ∫⁻ x, ‖gradient (regularize f n) x‖ₑ ^ p) atTop := by
  sorry

/-- The regularization does not increase the interaction with a radial weight. -/
theorem interaction_regularize_le {f : E → ℝ} (hf : LocallyIntegrable f) {p : ℝ} (hp : 1 ≤ p)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) (n : ℕ) :
    interaction p (fun x y ↦ g (dist x y)) (regularize f n) ≤
      interaction p (fun x y ↦ g (dist x y)) f := by
  sorry

/-- The interaction is lower semicontinuous along the regularizations. -/
theorem interaction_le_liminf_regularize {f : E → ℝ} (hf : LocallyIntegrable f) {p : ℝ}
    (hp : 1 ≤ p) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    interaction p (fun x y ↦ g (dist x y)) f ≤
      liminf (fun n ↦ interaction p (fun x y ↦ g (dist x y)) (regularize f n)) atTop := by
  sorry

end LinearStatistics
