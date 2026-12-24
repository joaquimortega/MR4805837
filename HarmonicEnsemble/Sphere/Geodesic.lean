/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Defs
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Geodesic and chordal distance on the sphere (M01)

The metric of `Sph d` in Mathlib is the chordal one, `‖u - v‖`, while the paper (J. Marzo and
J. Ortega-Cerdà, *Equivalent norms for polynomials on the sphere*, §1.1) uses the geodesic distance
`d(u, v) = arccos ⟨u, v⟩`. This file relates them, `‖u - v‖ = 2 sin (d(u, v)/2)`, and compares
caps with balls. It also constructs great circles through two points.

The triangle inequality is that of the unoriented angle, and the comparisons of the distances
follow from `(2/π) x ≤ sin x ≤ x` on `[0, π/2]`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace HarmonicEnsemble

variable {d : ℕ}

/-- Points of `ℝ^{d+1}`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin (d + 1))

/-- The sphere is not empty. -/
theorem nonempty_sph (d : ℕ) : Nonempty (Sph d) :=
  (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype

/-- The orthogonal complement of the line through a point of `𝕊^d` has dimension `d`. -/
private theorem finrank_orthogonal_sph (u : Sph d) : Module.finrank ℝ (ℝ ∙ (u : 𝔼 d))ᗮ = d := by
  have : Fact (Module.finrank ℝ (𝔼 d) = d + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere u)

/-- `|⟨u, v⟩| ≤ 1` for points of the sphere. -/
private theorem abs_inner_le_one (u v : Sph d) : |inner ℝ (u : 𝔼 d) (v : 𝔼 d)| ≤ 1 := by
  simpa using abs_real_inner_le_norm (u : 𝔼 d) (v : 𝔼 d)

/-- The cosine of the geodesic distance is the inner product. -/
theorem cos_geoDist (u v : Sph d) :
    Real.cos (geoDist u v) = inner ℝ (u : 𝔼 d) (v : 𝔼 d) :=
  Real.cos_arccos (abs_le.1 (abs_inner_le_one u v)).1 (abs_le.1 (abs_inner_le_one u v)).2

/-- The geodesic distance is the angle between the two vectors. -/
private theorem geoDist_eq_angle (u v : Sph d) :
    geoDist u v = InnerProductGeometry.angle (u : 𝔼 d) (v : 𝔼 d) := by
  simp [geoDist, InnerProductGeometry.angle]

/-- `‖x - y‖² = 2 - 2⟨x, y⟩`. -/
theorem dist_sq_eq (x y : Sph d) : dist x y ^ 2 = 2 - 2 * sphInner x y := by
  rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, norm_eq_of_mem_sphere x,
    norm_eq_of_mem_sphere y, sphInner]
  ring

/-- The geodesic distance is nonnegative. -/
theorem geoDist_nonneg (u v : Sph d) : 0 ≤ geoDist u v :=
  Real.arccos_nonneg _

/-- The geodesic distance is at most `π`. -/
theorem geoDist_le_pi (u v : Sph d) : geoDist u v ≤ Real.pi :=
  Real.arccos_le_pi _

/-- The geodesic distance is symmetric. -/
theorem geoDist_comm (u v : Sph d) : geoDist u v = geoDist v u := by
  rw [geoDist, geoDist, real_inner_comm]

/-- The triangle inequality for the geodesic distance. -/
theorem geoDist_triangle (u v w : Sph d) : geoDist u w ≤ geoDist u v + geoDist v w := by
  simp only [geoDist_eq_angle]
  exact InnerProductGeometry.angle_le_angle_add_angle _ _ _

/-- The geodesic distance to a point is continuous. -/
theorem continuous_geoDist (u : Sph d) : Continuous (geoDist u) := by
  unfold geoDist
  fun_prop

/-- The chord of an arc. -/
private theorem dist_eq_two_mul_sin (u v : Sph d) : dist u v = 2 * Real.sin (geoDist u v / 2) := by
  have h0 := geoDist_nonneg u v
  have h1 := geoDist_le_pi u v
  have hsin : 0 ≤ Real.sin (geoDist u v / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  refine (sq_eq_sq₀ dist_nonneg (by linarith)).1 ?_
  have hc := Real.cos_two_mul' (geoDist u v / 2)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), cos_geoDist] at hc
  rw [dist_sq_eq, sphInner, hc]
  linear_combination (-2 : ℝ) * Real.sin_sq_add_cos_sq (geoDist u v / 2)

/-- The chord is shorter than the arc. -/
theorem dist_le_geoDist (u v : Sph d) : dist u v ≤ geoDist u v := by
  have := Real.sin_le (x := geoDist u v / 2) (by linarith [geoDist_nonneg u v])
  rw [dist_eq_two_mul_sin]
  linarith

/-- The arc is at most twice as long as the chord. -/
theorem geoDist_le_two_mul_dist (u v : Sph d) : geoDist u v ≤ 2 * dist u v := by
  have h0 := geoDist_nonneg u v
  have h := Real.mul_le_sin (x := geoDist u v / 2) (by linarith)
    (by linarith [geoDist_le_pi u v])
  have h4 : geoDist u v / 4 ≤ 2 / Real.pi * (geoDist u v / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
    nlinarith [Real.pi_le_four]
  rw [dist_eq_two_mul_sin]
  linarith

/-- The chordal diameter of the sphere is at most `2`. -/
theorem dist_le_two (u v : Sph d) : dist u v ≤ 2 := by
  rw [dist_eq_two_mul_sin]
  linarith [Real.sin_le_one (geoDist u v / 2)]

/-- The geodesic balls are open. -/
theorem isOpen_cap (u : Sph d) (δ : ℝ) : IsOpen (cap u δ) :=
  isOpen_lt (continuous_geoDist u) continuous_const

/-- The geodesic ball is contained in the chordal ball of the same radius. -/
theorem cap_subset_ball (u : Sph d) (δ : ℝ) : cap u δ ⊆ ball u δ := by
  intro v hv
  rw [mem_ball, dist_comm]
  exact (dist_le_geoDist u v).trans_lt hv

/-- The chordal ball of radius `δ` is contained in the geodesic ball of radius `2δ`. -/
private theorem ball_subset_cap (u : Sph d) (δ : ℝ) : ball u δ ⊆ cap u (2 * δ) := by
  intro v hv
  rw [mem_ball, dist_comm] at hv
  exact (geoDist_le_two_mul_dist u v).trans_lt (by linarith)

/-- The chordal ball of radius `δ / 2` is contained in the geodesic ball of radius `δ`. -/
theorem ball_half_subset_cap (u : Sph d) (δ : ℝ) : ball u (δ / 2) ⊆ cap u δ := by
  simpa only [mul_div_cancel₀ δ two_ne_zero] using ball_subset_cap u (δ / 2)

/-- An orthonormal pair of vectors of `ℝ^{d+1}`: an oriented great circle. -/
structure IsONPair (a b : 𝔼 d) : Prop where
  /-- The first vector is a unit vector. -/
  norm_left : ‖a‖ = 1
  /-- The second vector is a unit vector. -/
  norm_right : ‖b‖ = 1
  /-- The two vectors are orthogonal. -/
  inner_eq_zero : inner ℝ a b = 0

/-- For `d ≥ 1` every point `u` of the sphere has a unit vector orthogonal to it. -/
private theorem exists_unit_orthogonal (hd : 1 ≤ d) (u : Sph d) :
    ∃ b : 𝔼 d, IsONPair (u : 𝔼 d) b := by
  have hfin := finrank_orthogonal_sph u
  have hne : (ℝ ∙ (u : 𝔼 d))ᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hfin
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨‖w‖⁻¹ • w, norm_eq_of_mem_sphere u, norm_smul_inv_norm hw0, ?_⟩
  rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw, mul_zero]

/-- For `d ≥ 1` there is a great circle through any two points `u`, `v` (also if `v = ± u`). -/
theorem exists_isONPair (hd : 1 ≤ d) (u v : Sph d) : ∃ b : 𝔼 d, IsONPair (u : 𝔼 d) b ∧
    (v : 𝔼 d) = Real.cos (geoDist u v) • (u : 𝔼 d) + Real.sin (geoDist u v) • b := by
  set θ := geoDist u v
  set w : 𝔼 d := (v : 𝔼 d) - Real.cos θ • (u : 𝔼 d) with hw
  have hc : Real.cos θ = inner ℝ (u : 𝔼 d) (v : 𝔼 d) := cos_geoDist u v
  have huw : inner ℝ (u : 𝔼 d) w = 0 := by
    rw [hw, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere, hc]
    ring
  have hwn : ‖w‖ ^ 2 = Real.sin θ ^ 2 := by
    rw [hw, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, real_inner_comm, ← hc]
    linear_combination -Real.sin_sq_add_cos_sq θ
  have hsin : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi (geoDist_nonneg u v) (geoDist_le_pi u v)
  have hnw : ‖w‖ = Real.sin θ := (sq_eq_sq₀ (norm_nonneg _) hsin).1 hwn
  have hv : (v : 𝔼 d) = Real.cos θ • (u : 𝔼 d) + w := by rw [hw]; abel
  rcases eq_or_ne (Real.sin θ) 0 with h0 | h0
  · obtain ⟨b, hb⟩ := exists_unit_orthogonal hd u
    refine ⟨b, hb, ?_⟩
    have : w = 0 := norm_eq_zero.1 (hnw.trans h0)
    rw [h0, zero_smul]
    rwa [this] at hv
  · refine ⟨(Real.sin θ)⁻¹ • w, ⟨norm_eq_of_mem_sphere u, ?_, ?_⟩, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hsin, hnw, inv_mul_cancel₀ h0]
    · rw [real_inner_smul_right, huw, mul_zero]
    · rwa [smul_inv_smul₀ h0]

end HarmonicEnsemble
