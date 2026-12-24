/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.SphereGeometry
import TauCeti.MeasureTheory.Function.Lp.Dual

/-!
# Calculus and regularization on the sphere

The gradient of a function of class `C¹` on the sphere, by means of its extension homogeneous of
degree `0`; the integration by parts; and the regularization by an average over rotations near the
identity.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace LinearStatistics

variable {d : ℕ}

/-- The extension `f(z/|z|)` of a function on the sphere, homogeneous of degree `0`; it is `0` at
the origin. -/
def homExt (f : Sph d → ℝ) (z : Amb d) : ℝ :=
  if h : z = 0 then 0 else f ⟨‖z‖⁻¹ • z, by simp [norm_smul, h]⟩

/-- The function `f` is of class `C¹` on the sphere. -/
def IsSphereC1 (f : Sph d → ℝ) : Prop :=
  ContDiffOn ℝ 1 (homExt f) {0}ᶜ

/-- The gradient of a function on the sphere: the gradient of `f(z/|z|)`. -/
def sphereGrad (f : Sph d → ℝ) (x : Sph d) : Amb d :=
  gradient (homExt f) x

/-- The gradient is tangent. -/
theorem inner_sphereGrad_self (f : Sph d → ℝ) (x : Sph d) :
    ⟪sphereGrad f x, (x : Amb d)⟫_ℝ = 0 := by
  sorry

/-- A `C¹` function is continuous. -/
theorem IsSphereC1.continuous {f : Sph d → ℝ} (hf : IsSphereC1 f) : Continuous f := by
  sorry

/-- The gradient of a `C¹` function is continuous. -/
theorem IsSphereC1.continuous_sphereGrad {f : Sph d → ℝ} (hf : IsSphereC1 f) :
    Continuous (sphereGrad f) := by
  sorry

/-- The derivative along the geodesic `t ↦ g γ(t)`. -/
theorem IsSphereC1.hasDerivAt_geodesic (hd : 1 ≤ d) {f : Sph d → ℝ} (hf : IsSphereC1 f) (g : Rot d)
    (t : ℝ) :
    HasDerivAt (fun s ↦ f (g • circlePoint d s))
      ⟪sphereGrad f (g • circlePoint d t), (g : Amb d →L[ℝ] Amb d) (circleTangent d t)⟫_ℝ t := by
  sorry

/-- The gradient of a `C¹` function is its weak gradient. -/
theorem IsSphereC1.isSphereWeakGradient (hd : 1 ≤ d) {f : Sph d → ℝ} (hf : IsSphereC1 f) :
    IsSphereWeakGradient f (sphereGrad f) := by
  sorry

/-- Weak gradients are unique. -/
theorem IsSphereWeakGradient.ae_eq (hd : 1 ≤ d) {f : Sph d → ℝ} {G G' : Sph d → Amb d}
    (h : IsSphereWeakGradient f G) (h' : IsSphereWeakGradient f G') :
    G =ᵐ[normSphereMeasure d] G' := by
  sorry

/-- The energy of a function with weak gradient `G` is `∫ |G|^p`. -/
theorem IsSphereWeakGradient.sphereGradEnergy_eq (hd : 1 ≤ d) {f : Sph d → ℝ} {G : Sph d → Amb d}
    (h : IsSphereWeakGradient f G) (p : ℝ) :
    sphereGradEnergy p f = ∫⁻ x, ‖G x‖ₑ ^ p ∂normSphereMeasure d := by
  sorry

/-- If `f` has a weak gradient, then `[f]_{BV} = ∫ |∇f|`. -/
theorem IsSphereWeakGradient.sphereTotalVar_eq (hd : 1 ≤ d) {f : Sph d → ℝ} {G : Sph d → Amb d}
    (h : IsSphereWeakGradient f G) :
    sphereTotalVar f = ∫⁻ x, ‖G x‖ₑ ∂normSphereMeasure d := by
  sorry

/-! ### Regularization -/

/-- A smooth weight on the rotations, supported in the ball of radius `1/(n+1)` about the
identity. -/
def rotBump (d n : ℕ) : ContDiffBump (1 : Amb d →L[ℝ] Amb d) :=
  ⟨1 / (2 * (n + 1)), 1 / (n + 1), by positivity, by
    apply one_div_lt_one_div_of_lt <;> [positivity; linarith [n.cast_nonneg (α := ℝ)]]⟩

/-- The regularization `f_n(x) = ∫ w_n(ν) f(ν⁻¹ x) dν / ∫ w_n(ν) dν`. -/
def sphereRegularize (f : Sph d → ℝ) (n : ℕ) (x : Sph d) : ℝ :=
  (∫ ν : Rot d, rotBump d n (ν : Amb d →L[ℝ] Amb d) ∂haarRot d)⁻¹ *
    ∫ ν : Rot d, rotBump d n (ν : Amb d →L[ℝ] Amb d) * f (ν⁻¹ • x) ∂haarRot d

/-- The regularizations are of class `C¹`. -/
theorem isSphereC1_sphereRegularize {f : Sph d → ℝ} (hf : Integrable f (normSphereMeasure d))
    (n : ℕ) : IsSphereC1 (sphereRegularize f n) := by
  sorry

/-- The regularizations converge in `L¹`. -/
theorem tendsto_lintegral_sphereRegularize_sub {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) :
    Tendsto (fun n ↦ ∫⁻ x, ‖sphereRegularize f n x - f x‖ₑ ∂normSphereMeasure d) atTop (𝓝 0) := by
  sorry

/-- The regularization does not increase the energy. -/
theorem lintegral_sphereGrad_sphereRegularize_le (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    ∫⁻ x, ‖sphereGrad (sphereRegularize f n) x‖ₑ ^ p ∂normSphereMeasure d ≤
      sphereGradEnergy p f := by
  sorry

/-- The regularization does not increase the total variation. -/
theorem lintegral_sphereGrad_sphereRegularize_le_sphereTotalVar (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) (n : ℕ) :
    ∫⁻ x, ‖sphereGrad (sphereRegularize f n) x‖ₑ ∂normSphereMeasure d ≤ sphereTotalVar f := by
  sorry

/-- Lower semicontinuity of the total variation. -/
theorem sphereTotalVar_le_liminf_sphereRegularize (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) :
    sphereTotalVar f ≤
      liminf (fun n ↦ ∫⁻ x, ‖sphereGrad (sphereRegularize f n) x‖ₑ ∂normSphereMeasure d)
        atTop := by
  sorry

/-- Lower semicontinuity of the energy, for `p > 1`. -/
theorem sphereGradEnergy_le_liminf_sphereRegularize (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) {p : ℝ} (hp : 1 < p) :
    sphereGradEnergy p f ≤
      liminf (fun n ↦ ∫⁻ x, ‖sphereGrad (sphereRegularize f n) x‖ₑ ^ p ∂normSphereMeasure d)
        atTop := by
  sorry

/-- The regularization does not increase the interaction. -/
theorem sphereInteraction_sphereRegularize_le {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) {p : ℝ} (hp : 1 ≤ p) {ϱ : ℝ → ℝ≥0∞}
    (hϱ : Measurable ϱ) (n : ℕ) :
    sphereInteraction p ϱ (sphereRegularize f n) ≤ sphereInteraction p ϱ f := by
  sorry

/-- If all the regularizations satisfy a bound for the interaction, the function satisfies it. -/
theorem sphereInteraction_le_of_sphereRegularize {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) {p : ℝ} (hp : 1 ≤ p) {ϱ : ℝ → ℝ≥0∞}
    (hϱ : Measurable ϱ) {B : ℝ≥0∞} (hB : ∀ n, sphereInteraction p ϱ (sphereRegularize f n) ≤ B) :
    sphereInteraction p ϱ f ≤ B := by
  sorry

end LinearStatistics
