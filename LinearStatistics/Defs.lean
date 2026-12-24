/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Determinantal.LinearStatistic
public import AnalysisToolkit.Sphere.Euclidean.Defs
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Basic

/-!
# Definitions: energies, total variation, mollifiers

The function spaces and the norm representations of M. Levi, J. Marzo and J. Ortega-Cerdà, *Linear
statistics of determinantal point processes and norm representations*, IMRN 2024, Section 1.2.

All the seminorms have values in `[0, ∞]`, and are `∞` for a function that is not in the space.
On the sphere the measure is the normalized surface measure, as in the paper.

The measure theoretic boundary `∂_* A` of the paper is `TauCeti.essentialBoundary`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal ContDiff InnerProductSpace

namespace LinearStatistics

/-! ### Constants -/

/-- The area `ω_d = 2 π^{(d+1)/2} / Γ((d+1)/2)` of the unit sphere `𝕊^d` of `ℝ^{d+1}`. -/
def sphereArea (d : ℕ) : ℝ :=
  2 * Real.pi ^ (((d : ℝ) + 1) / 2) / Real.Gamma (((d : ℝ) + 1) / 2)

/-- The constant `K_{d,p} = Γ(d/2) Γ((p+1)/2) / (Γ((d+p)/2) √π)` of the norm representations. It
is the mean of `|⟨e, ξ⟩|^p` over the unit sphere of `ℝ^d` (`lintegral_enorm_inner_rpow`). -/
def bbmConst (d : ℕ) (p : ℝ) : ℝ :=
  Real.Gamma ((d : ℝ) / 2) * Real.Gamma ((p + 1) / 2) /
    (Real.Gamma (((d : ℝ) + p) / 2) * √Real.pi)

/-! ### Euclidean spaces -/

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The divergence of a vector field on a Euclidean space: the trace of its derivative. -/
def divergence (φ : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E)

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- `G` is the weak gradient of `f`: both are locally integrable and
`∫ f div φ = -∫ ⟨G, φ⟩` for every smooth vector field `φ` of compact support. -/
structure IsWeakGradient (f : E → ℝ) (G : E → E) : Prop where
  /-- The function is locally integrable. -/
  locallyIntegrable : LocallyIntegrable f
  /-- The gradient is locally integrable. -/
  locallyIntegrable_gradient : LocallyIntegrable G
  /-- Integration by parts. -/
  integral_mul_divergence (φ : E → E) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ x, f x * divergence φ x = -∫ x, ⟪G x, φ x⟫_ℝ

/-- The energy `[f]_{1,p}^p = ∫ |∇f|^p`, with the weak gradient; it is `∞` if `f` has no weak
gradient. For `f ∈ L^p` it is finite if and only if `f ∈ W^{1,p}`. -/
def gradEnergy (p : ℝ) (f : E → ℝ) : ℝ≥0∞ :=
  ⨅ (G : E → E) (_ : IsWeakGradient f G), ∫⁻ x, ‖G x‖ₑ ^ p

/-- The total variation `[f]_{BV}`: the supremum of `∫ f div φ` over the smooth vector fields `φ`
of compact support with `|φ| ≤ 1`. -/
def totalVar (f : E → ℝ) : ℝ≥0∞ :=
  ⨆ (φ : E → E) (_ : ContDiff ℝ ∞ φ) (_ : HasCompactSupport φ) (_ : ∀ x, ‖φ x‖ ≤ 1),
    ENNReal.ofReal (∫ x, f x * divergence φ x)

/-- The perimeter of a set: the total variation of its characteristic function. -/
def perimeter (A : Set E) : ℝ≥0∞ :=
  totalVar (A.indicator 1)

/-- The double integral `∬ |f(x) - f(y)|^p / |x - y|^p ϱ(x, y) dx dy`. -/
def interaction (p : ℝ) (ϱ : E → E → ℝ≥0∞) (f : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p / edist x y ^ p * ϱ x y

/-- The Gagliardo seminorm `[f]_s^2 = ∬ |f(x) - f(y)|² / |x - y|^{d + 2s} dx dy` for `s = 1/2`,
that is, with the exponent `d + 1`. -/
def gagliardoHalf (f : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ 2 / edist x y ^ (Module.finrank ℝ E + 1)

/-- A family of **radial mollifiers** on `ℝ^d`, (9) of the paper: `∫ ϱ_i(|x|) dx → 1` and
`∫_{|x| ≥ δ} ϱ_i(|x|) dx → 0` for every `δ > 0`. -/
structure IsRadialMollifier (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] {ι : Type*} (l : Filter ι)
    (ϱ : ι → ℝ → ℝ≥0∞) : Prop where
  /-- The functions are measurable. -/
  measurable (i : ι) : Measurable (ϱ i)
  /-- Condition (i). -/
  tendsto_lintegral : Tendsto (fun i ↦ ∫⁻ x : E, ϱ i ‖x‖) l (𝓝 1)
  /-- Condition (ii). -/
  tendsto_compl_ball (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun i ↦ ∫⁻ x in (Metric.ball (0 : E) δ)ᶜ, ϱ i ‖x‖) l (𝓝 0)

/-- **Asymptotically radial `p`-mollifiers** in the open set `Ω` (Section 2.5 of the paper). The
functions `h i` in (c) do not depend on the point `x`: this is how the paper uses them. -/
structure IsAsympRadialMollifier {ι : Type*} (l : Filter ι) (p : ℝ) (Ω : Set E)
    (ϱ : ι → E → E → ℝ≥0∞) : Prop where
  /-- The functions are measurable. -/
  measurable (i : ι) : Measurable (Function.uncurry (ϱ i))
  /-- (a): the mass is concentrated on the diagonal. -/
  tendsto_compl_ball (δ : ℝ) (hδ : 0 < δ) (K : Set E) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    Tendsto (fun i ↦ ⨆ x ∈ K, ∫⁻ y in (Metric.ball x δ)ᶜ, ϱ i x y / edist x y ^ p) l (𝓝 0)
  /-- (b): the mass near the diagonal tends to one. -/
  tendsto_ball (K : Set E) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    TendstoUniformlyOn (fun i x ↦ (∫⁻ y in Metric.ball x 1, ϱ i x y).toReal) (fun _ ↦ 1) l K
  /-- (c): near the diagonal the functions are almost radial. -/
  exists_radial : ∃ h : ι → ℝ → ℝ, (∀ i, Measurable (h i)) ∧ (∀ i t, 0 ≤ h i t) ∧
    ∀ K : Set E, IsCompact K → K ⊆ Ω → Tendsto (fun i ↦ ⨆ x ∈ K, ∫⁻ y in Metric.ball x 1,
      ‖(ϱ i x y).toReal - h i (dist x y)‖ₑ / edist x y ^ p) l (𝓝 0)
  /-- The functions are finite. -/
  ne_top (i : ι) (x y : E) : ϱ i x y ≠ ⊤
  /-- (d): symmetry. -/
  symm (i : ι) (x y : E) : ϱ i x y = ϱ i y x

end Euclidean

/-! ### The sphere -/

section Sphere

variable {d : ℕ}

/-- A vector field on `ℝ^{d+1}` that is tangent to the sphere `𝕊^d` at its points. Every smooth
vector field on the sphere is the restriction of a smooth one of this kind. -/
def IsTangent (φ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) : Prop :=
  ∀ x : Sph d, ⟪φ x, (x : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = 0

/-- The divergence on the sphere `𝕊^d` of a tangent vector field: the trace of the derivative on
the tangent space, `tr Dφ(x) - ⟨Dφ(x) x, x⟩`. -/
def sphereDiv (φ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)))
    (x : Sph d) : ℝ :=
  divergence φ x - ⟪fderiv ℝ φ x x, (x : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ

/-- `G` is the weak gradient of `f` on the sphere: a tangent field with
`∫ f div φ dσ = -∫ ⟨G, φ⟩ dσ` for every smooth tangent field `φ`. -/
structure IsSphereWeakGradient (f : Sph d → ℝ) (G : Sph d → EuclideanSpace ℝ (Fin (d + 1))) :
    Prop where
  /-- The function is integrable. -/
  integrable : Integrable f (normSphereMeasure d)
  /-- The gradient is integrable. -/
  integrable_gradient : Integrable G (normSphereMeasure d)
  /-- The gradient is tangent. -/
  inner_eq_zero (x : Sph d) : ⟪G x, (x : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = 0
  /-- Integration by parts. -/
  integral_mul_sphereDiv (φ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)))
    (hφ : ContDiff ℝ ∞ φ) (ht : IsTangent φ) :
    ∫ x, f x * sphereDiv φ x ∂normSphereMeasure d = -∫ x, ⟪G x, φ x⟫_ℝ ∂normSphereMeasure d

/-- The energy `∫ |∇f|^p dσ` on the sphere, `∞` if `f` has no weak gradient. -/
def sphereGradEnergy (p : ℝ) (f : Sph d → ℝ) : ℝ≥0∞ :=
  ⨅ (G : Sph d → EuclideanSpace ℝ (Fin (d + 1))) (_ : IsSphereWeakGradient f G),
    ∫⁻ x, ‖G x‖ₑ ^ p ∂normSphereMeasure d

/-- The total variation `[f]_{BV(𝕊^d)}` with respect to the normalized surface measure. -/
def sphereTotalVar (f : Sph d → ℝ) : ℝ≥0∞ :=
  ⨆ (φ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) (_ : ContDiff ℝ ∞ φ)
    (_ : IsTangent φ) (_ : ∀ x : Sph d, ‖φ x‖ ≤ 1),
    ENNReal.ofReal (∫ x, f x * sphereDiv φ x ∂normSphereMeasure d)

/-- The perimeter of a subset of the sphere with respect to the normalized surface measure. -/
def spherePerimeter (A : Set (Sph d)) : ℝ≥0∞ :=
  sphereTotalVar (A.indicator 1)

/-- `I_{d,p}(ϱ, f) = ∬ |f(x) - f(y)|^p / d(x, y)^p ϱ(d(x, y)) dσ(x) dσ(y)`, with the geodesic
distance. -/
def sphereInteraction (p : ℝ) (ϱ : ℝ → ℝ≥0∞) (f : Sph d → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p / ENNReal.ofReal (geoDist x y) ^ p * ϱ (geoDist x y)
    ∂normSphereMeasure d ∂normSphereMeasure d

/-- The Gagliardo seminorm `[f]_{1/2}^2 = ∬ |f(x) - f(y)|² / d(x, y)^{d+1} dσ dσ`. -/
def sphereGagliardoHalf (f : Sph d → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ 2 / ENNReal.ofReal (geoDist x y) ^ (d + 1)
    ∂normSphereMeasure d ∂normSphereMeasure d

/-- A family of **radial mollifiers** on `𝕊^d`, (9) of the paper. -/
structure IsSphereMollifier (d : ℕ) {ι : Type*} (l : Filter ι) (ϱ : ι → ℝ → ℝ≥0∞) : Prop where
  /-- The functions are measurable. -/
  measurable (i : ι) : Measurable (ϱ i)
  /-- Condition (i). -/
  tendsto_lintegral (y : Sph d) :
    Tendsto (fun i ↦ ∫⁻ x, ϱ i (geoDist x y) ∂normSphereMeasure d) l (𝓝 1)
  /-- Condition (ii). -/
  tendsto_compl_cap (y : Sph d) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun i ↦ ∫⁻ x in {x | δ ≤ geoDist x y}, ϱ i (geoDist x y) ∂normSphereMeasure d) l
      (𝓝 0)

end Sphere

end LinearStatistics
