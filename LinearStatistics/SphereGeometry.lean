/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Constants
public import AnalysisToolkit.Sphere.Euclidean.Surface
public import TauCeti.Probability.Distributions.Uniform.Sphere.Rotation
import HarmonicEnsemble.Zonal
import AnalysisToolkit.Sphere.Euclidean.PlaneRotations

/-!
# Integration on the sphere with random rotations

If `g` is a random rotation, with the Haar measure of `O(d+1)`, the pair of points
`(g e₀, g (cos r e₀ + sin r e₁))` is uniform among the pairs at distance `r`. The invariance of the
Haar measure under right multiplication replaces the Jacobians of the changes of variables in the
proof of Proposition 2.15.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal ContDiff InnerProductSpace
open TauCeti.Probability

namespace LinearStatistics

/-- The ambient space `ℝ^{d+1}` of the sphere `𝕊^d`. -/
abbrev Amb (d : ℕ) : Type := EuclideanSpace ℝ (Fin (d + 1))

/-- The orthogonal group of a Euclidean space is a topological group. -/
theorem isTopologicalGroup_unitary (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : IsTopologicalGroup (unitary (E →L[ℝ] E)) :=
  inferInstance

/-- The orthogonal group `O(d+1)`. -/
abbrev Rot (d : ℕ) : Type := unitary (Amb d →L[ℝ] Amb d)

/-- The orthogonal group is a topological group. The instance for a general inner product space is
not found for `EuclideanSpace`. -/
instance isTopologicalGroupRot (d : ℕ) : IsTopologicalGroup (Rot d) :=
  isTopologicalGroup_unitary (Amb d)

/-- The normalized Haar measure of `O(d+1)`. -/
abbrev haarRot (d : ℕ) : Measure (Rot d) := TauCeti.haarProb (Rot d)

/-- The point `γ(r) = cos r e₀ + sin r e₁` of the sphere. For `d ≥ 1` it is a geodesic with unit
speed. -/
def circlePoint (d : ℕ) (r : ℝ) : Sph d :=
  if h : (0 : Fin (d + 1)) = 1 then ⟨EuclideanSpace.single 0 1, by simp⟩ else
    ⟨Real.cos r • EuclideanSpace.single 0 1 + Real.sin r • EuclideanSpace.single 1 1, by
      have ho : ⟪Real.cos r • EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ),
          Real.sin r • EuclideanSpace.single (1 : Fin (d + 1)) (1 : ℝ)⟫_ℝ = 0 := by
        simp [inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left, h]
      have h2 := norm_add_sq_real (Real.cos r • EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ))
        (Real.sin r • EuclideanSpace.single (1 : Fin (d + 1)) (1 : ℝ))
      rw [ho, norm_smul, norm_smul, PiLp.norm_single, PiLp.norm_single] at h2
      simp only [norm_one, mul_one, mul_zero, add_zero, Real.norm_eq_abs, sq_abs,
        Real.cos_sq_add_sin_sq] at h2
      rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, h2,
        one_pow]⟩

/-- The velocity `γ'(r) = -sin r e₀ + cos r e₁` of the geodesic `γ`. -/
def circleTangent (d : ℕ) (r : ℝ) : Amb d :=
  -Real.sin r • EuclideanSpace.single 0 1 + Real.cos r • EuclideanSpace.single 1 1

variable {d : ℕ}

/-- `d(g γ(s), g γ(r)) = |s - r|` for `|s - r| ≤ π`. -/
theorem geoDist_smul_circlePoint (hd : 1 ≤ d) (g : Rot d) {s r : ℝ} (h : |s - r| ≤ Real.pi) :
    geoDist (g • circlePoint d s) (g • circlePoint d r) = |s - r| := by
  sorry

/-- The rotations preserve the measure of the sphere. -/
theorem measurePreserving_smul (g : Rot d) :
    MeasurePreserving (fun x : Sph d ↦ g • x) (normSphereMeasure d) (normSphereMeasure d) := by
  sorry

/-- The law of `g γ(r)` is the normalized surface measure. -/
theorem lintegral_haarRot_circlePoint (hd : 1 ≤ d) (r : ℝ) {F : Sph d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F (g • circlePoint d r) ∂haarRot d = ∫⁻ x, F x ∂normSphereMeasure d := by
  sorry

/-- The geodesic flow is a right multiplication: the law of `(g γ(t), g γ(t+r), g γ'(t))` does not
depend on `t`. -/
theorem lintegral_haarRot_flow (hd : 1 ≤ d) (t r : ℝ)
    {F : Sph d × Sph d × Amb d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F (g • circlePoint d t, g • circlePoint d (t + r),
        (g : Amb d →L[ℝ] Amb d) (circleTangent d t)) ∂haarRot d =
      ∫⁻ g, F (g • circlePoint d 0, g • circlePoint d r,
        (g : Amb d →L[ℝ] Amb d) (circleTangent d 0)) ∂haarRot d := by
  sorry

/-- The integral over pairs of points:
`∬ F dσ dσ = (ω_{d-1}/ω_d) ∫₀^π sin^{d-1} r 𝔼 F(g γ(0), g γ(r)) dr`. -/
theorem lintegral_lintegral_sphere (hd : 1 ≤ d) {F : Sph d → Sph d → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ x, ∫⁻ y, F x y ∂normSphereMeasure d ∂normSphereMeasure d =
      ENNReal.ofReal (sphereArea (d - 1) / sphereArea d) *
        ∫⁻ r in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin r ^ (d - 1)) *
          ∫⁻ g, F (g • circlePoint d 0) (g • circlePoint d r) ∂haarRot d := by
  sorry

/-- The integral of a function of the distance to a point. -/
theorem lintegral_comp_geoDist (hd : 1 ≤ d) (y : Sph d) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (geoDist x y) ∂normSphereMeasure d =
      ENNReal.ofReal (sphereArea (d - 1) / sphereArea d) *
        ∫⁻ r in Ioo 0 Real.pi, F r * ENNReal.ofReal (Real.sin r ^ (d - 1)) := by
  sorry

/-- Given `g e₀ = x`, the vector `g e₁` is uniform in the unit sphere of the tangent space at `x`.
So `𝔼 |⟨V(g e₀), g e₁⟩|^p = K_{d,p} ∫ |V|^p dσ` for a tangent field `V`. -/
theorem lintegral_haarRot_inner (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) {V : Sph d → Amb d}
    (hV : Measurable V) (ht : ∀ x, ⟪V x, (x : Amb d)⟫_ℝ = 0) :
    ∫⁻ g, ‖⟪V (g • circlePoint d 0), (g : Amb d →L[ℝ] Amb d) (circleTangent d 0)⟫_ℝ‖ₑ ^ p
        ∂haarRot d =
      ENNReal.ofReal (bbmConst d p) * ∫⁻ x, ‖V x‖ₑ ^ p ∂normSphereMeasure d := by
  sorry

/-- The truncated version of `lintegral_haarRot_inner`, for the lower bound. -/
theorem le_liminf_lintegral_haarRot_inner (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) {V : Sph d → Amb d}
    (hV : Measurable V) (ht : ∀ x, ⟪V x, (x : Amb d)⟫_ℝ = 0) :
    ENNReal.ofReal (bbmConst d p) * ∫⁻ x, ‖V x‖ₑ ^ p ∂normSphereMeasure d ≤
      liminf (fun η : ℝ ↦ ∫⁻ g, ENNReal.ofReal (|⟪V (g • circlePoint d 0),
        (g : Amb d →L[ℝ] Amb d) (circleTangent d 0)⟫_ℝ| - η) ^ p ∂haarRot d) (𝓝[>] 0) := by
  sorry

/-- The image of `σ ⊗ σ` under the distance is absolutely continuous. -/
theorem map_geoDist_absolutelyContinuous {d : ℕ} (hd : 1 ≤ d) :
    ((normSphereMeasure d).prod (normSphereMeasure d)).map (fun p ↦ geoDist p.1 p.2) ≪ volume := by
  sorry

end LinearStatistics
