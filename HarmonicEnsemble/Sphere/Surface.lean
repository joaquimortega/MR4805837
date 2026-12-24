/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Sphere.SpherePoly
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# The surface measure: size of the balls and invariance under rotations (M13a)

Properties of the surface measure `σ` of `𝕊^d` that J. Marzo and J. Ortega-Cerdà, *Equivalent norms
for polynomials on the sphere*, use without comment: `σ(B(u, δ))` is comparable to `δ^d`
(`HarmonicEnsemble.exists_surface_ball_bounds`), and `σ` is invariant under the rotations
`HarmonicEnsemble.rot`.

A linear isometry of `ℝ^{d+1}` preserves `σ`; this gives the invariance under rotations and, with
a reflection, that `σ(B(u, δ))` does not depend on `u`. The measure of the ball around the first
vector of the basis is that of its cone, which is compared with two boxes. Mathlib's bound
`Measure.toSphereBallBound` is not used: its exponent is `d + 1` instead of `d`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise

namespace HarmonicEnsemble

variable {d : ℕ}

/-- The action of a linear isometry of `ℝ^{d+1}` on the sphere preserves the surface measure. -/
theorem measurePreserving_sphereMap
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (f : Sph d → Sph d) (hf : ∀ x : Sph d, (f x : EuclideanSpace ℝ (Fin (d + 1))) = T x) :
    MeasurePreserving f (surface d) (surface d) := by
  have hfT : f = Subtype.map T fun x hx ↦ by simpa using hx :=
    funext fun x ↦ Subtype.ext (hf x)
  have hcont : Continuous f := hfT ▸ T.continuous.subtype_map _
  refine ⟨hcont.measurable, ?_⟩
  rw [hfT, T.map_toSphere, T.measurePreserving.map_eq]

/-- The measure of a ball does not depend on its centre. -/
private theorem surface_ball_eq (u v : Sph d) (δ : ℝ) :
    surface d (ball u δ) = surface d (ball v δ) := by
  set T := (ℝ ∙ ((v : EuclideanSpace ℝ (Fin (d + 1))) - u))ᗮ.reflection
  have hTv : T v = u := Submodule.reflection_sub (by simp)
  have hmem : ∀ x : Sph d, T x ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
    simp
  set f : Sph d → Sph d := fun x ↦ ⟨T x, hmem x⟩
  have hf : MeasurePreserving f (surface d) (surface d) :=
    measurePreserving_sphereMap T f fun _ ↦ rfl
  have hfv : f v = u := Subtype.ext hTv
  have hpre : f ⁻¹' ball u δ = ball v δ := by
    ext x
    have : dist (f x) u = dist x v := by
      rw [← hfv, Subtype.dist_eq, Subtype.dist_eq]
      exact T.dist_map _ _
    simp [this]
  rw [← hpre, hf.measure_preimage measurableSet_ball.nullMeasurableSet]

/-- The volume of a box of `ℝ^n`. -/
private theorem volume_box {n : ℕ} (a b : Fin n → ℝ) :
    volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Ioo (a i) (b i)} =
      ∏ i, ENNReal.ofReal (b i - a i) := by
  have hset : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Ioo (a i) (b i)} =
      WithLp.ofLp ⁻¹' univ.pi fun i ↦ Ioo (a i) (b i) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi]
  rw [hset, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo]

/-- The upper bound for the cone over a ball centred at the first vector of the basis. -/
private theorem volume_cone_le (e : Sph d)
    (he : (e : EuclideanSpace ℝ (Fin (d + 1))) = EuclideanSpace.single 0 1) {δ : ℝ}
    (hδ : 0 < δ) :
    volume (Ioo (0 : ℝ) 1 • (Subtype.val '' ball e δ)) ≤
      ENNReal.ofReal (2 * 2 ^ d) * ENNReal.ofReal (δ ^ d) := by
  set a : Fin (d + 1) → ℝ := Fin.cons 1 fun _ ↦ δ with ha
  have hsub : Ioo (0 : ℝ) 1 • (Subtype.val '' ball e δ) ⊆
      {x : EuclideanSpace ℝ (Fin (d + 1)) | ∀ i, x i ∈ Ioo (-a i) (a i)} := by
    rintro _ ⟨t, ht, _, ⟨v, hv, rfl⟩, rfl⟩ i
    have hv1 : ‖(v : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := by simp
    have hkey : |t * (v : EuclideanSpace ℝ (Fin (d + 1))) i| < a i := by
      rw [abs_mul, abs_of_pos ht.1]
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · have h1 : |(v : EuclideanSpace ℝ (Fin (d + 1))) 0| ≤ 1 := by
          rw [← Real.norm_eq_abs]
          exact (PiLp.norm_apply_le _ _).trans_eq hv1
        calc t * |(v : EuclideanSpace ℝ (Fin (d + 1))) 0| ≤ t * 1 := by
              gcongr
              exact ht.1.le
          _ < a 0 := by simpa [ha] using ht.2
      · have h1 : |(v : EuclideanSpace ℝ (Fin (d + 1))) j.succ| < δ := by
          have h2 := PiLp.norm_apply_le
            ((v : EuclideanSpace ℝ (Fin (d + 1))) - (e : EuclideanSpace ℝ (Fin (d + 1)))) j.succ
          rw [mem_ball, Subtype.dist_eq, dist_eq_norm] at hv
          simp only [he, PiLp.sub_apply, PiLp.single_apply, Fin.succ_ne_zero, ite_false,
            sub_zero, Real.norm_eq_abs] at h2 hv
          exact h2.trans_lt hv
        calc t * |(v : EuclideanSpace ℝ (Fin (d + 1))) j.succ|
              ≤ 1 * |(v : EuclideanSpace ℝ (Fin (d + 1))) j.succ| := by
              gcongr
              exact ht.2.le
          _ < a j.succ := by simpa [ha] using h1
    exact abs_lt.1 hkey
  refine (measure_mono hsub).trans_eq ?_
  rw [volume_box, Fin.prod_univ_succ]
  simp only [ha, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, sub_neg_eq_add]
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← two_mul δ, mul_pow]
  congr 1
  ring

/-- A point of the box `|x_i| < δ / (16 d)`, `i ≥ 1`, is within `δ / 16` of the first axis. -/
private theorem norm_sub_smul_single_le (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : ∀ j : Fin d, x j.succ ∈ Ioo (-(δ / (16 * d))) (δ / (16 * d))) :
    ‖x - x 0 • EuclideanSpace.single 0 1‖ ≤ δ / 16 := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  set w := x - x 0 • EuclideanSpace.single 0 1 with hw
  have hsq : ‖w‖ ^ 2 ≤ (δ / 16) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    have h0 : w 0 = 0 := by simp [hw]
    have hj : ∀ j : Fin d, w j.succ ^ 2 ≤ (δ / (16 * d)) ^ 2 := by
      intro j
      have h2 : w j.succ = x j.succ := by simp [hw, Fin.succ_ne_zero]
      rw [h2]
      exact sq_le_sq' (hx j).1.le (hx j).2.le
    calc w 0 ^ 2 + ∑ j : Fin d, w j.succ ^ 2 ≤ 0 + ∑ _j : Fin d, (δ / (16 * d)) ^ 2 := by
          rw [h0, zero_pow two_ne_zero]
          exact add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ hj j)
      _ = (δ / 16) ^ 2 / d := by
          rw [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
      _ ≤ (δ / 16) ^ 2 := div_le_self (by positivity) (by exact_mod_cast hd)
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- Normalising a vector close to the positive multiple `c • e` of a unit vector `e` gives a vector
close to `e`. -/
private theorem norm_inv_norm_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) {e : E} (he : ‖e‖ = 1) {c : ℝ} (hc : 0 < c) :
    ‖‖x‖⁻¹ • x - e‖ ≤ 2 * (‖x - c • e‖ / c) := by
  have h := NormedSpace.dist_normalize_le_two_mul_dist he (c⁻¹ • x)
  have h1 : c⁻¹ • x - e = c⁻¹ • (x - c • e) := by rw [smul_sub, inv_smul_smul₀ hc.ne']
  rwa [NormedSpace.normalize_smul_of_pos (inv_pos.2 hc), dist_comm, dist_eq_norm, dist_comm,
    dist_eq_norm, h1, norm_smul, norm_inv, Real.norm_of_nonneg hc.le, inv_mul_eq_div] at h

/-- The box `1/4 < x_0 < 1/2`, `|x_i| < δ / (16 d)` for `i ≥ 1`, lies in the cone over the ball of
radius `δ` centred at the first vector of the basis. -/
private theorem box_subset_cone (hd : 1 ≤ d) (e : Sph d)
    (he : (e : EuclideanSpace ℝ (Fin (d + 1))) = EuclideanSpace.single 0 1) {δ : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 2) {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx0 : x 0 ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hx : ∀ j : Fin d, x j.succ ∈ Ioo (-(δ / (16 * d))) (δ / (16 * d))) :
    x ∈ Ioo (0 : ℝ) 1 • (Subtype.val '' ball e δ) := by
  have hx0pos : 0 < x 0 := lt_trans (by norm_num) hx0.1
  set e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1 with he₀
  have he₀1 : ‖e₀‖ = 1 := by simp [he₀]
  have hwle : ‖x - x 0 • e₀‖ ≤ δ / 16 := norm_sub_smul_single_le hd hδ hx
  have habs : |‖x‖ - x 0| ≤ ‖x - x 0 • e₀‖ := by
    have := abs_norm_sub_norm_le x (x 0 • e₀)
    rwa [norm_smul, he₀1, mul_one, Real.norm_of_nonneg hx0pos.le] at this
  have hxpos : 0 < ‖x‖ := by linarith [(abs_le.1 habs).1, hx0.1]
  have hxlt : ‖x‖ < 1 := by linarith [(abs_le.1 habs).2, hx0.2]
  have hvmem : ‖x‖⁻¹ • x ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxpos.ne']
  have hclose : ‖‖x‖⁻¹ • x - e₀‖ < δ := by
    have h : ‖x - x 0 • e₀‖ / x 0 ≤ δ / 4 := by
      rw [div_le_iff₀ hx0pos]
      nlinarith [hx0.1]
    linarith [norm_inv_norm_smul_sub_le x he₀1 hx0pos]
  refine ⟨‖x‖, ⟨hxpos, hxlt⟩, _, ⟨⟨_, hvmem⟩, ?_, rfl⟩, smul_inv_smul₀ hxpos.ne' x⟩
  rw [mem_ball, Subtype.dist_eq, dist_eq_norm, he]
  exact hclose

/-- The lower bound for the cone over a ball centred at the first vector of the basis. -/
private theorem le_volume_cone (hd : 1 ≤ d) (e : Sph d)
    (he : (e : EuclideanSpace ℝ (Fin (d + 1))) = EuclideanSpace.single 0 1) {δ : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 2) :
    ENNReal.ofReal ((1 / 4) * (1 / (8 * d)) ^ d) * ENNReal.ofReal (δ ^ d) ≤
      volume (Ioo (0 : ℝ) 1 • (Subtype.val '' ball e δ)) := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  set s : ℝ := δ / (16 * d) with hs
  have : 0 < s := by positivity
  set a : Fin (d + 1) → ℝ := Fin.cons (1 / 4) fun _ ↦ -s with ha
  set b : Fin (d + 1) → ℝ := Fin.cons (1 / 2) fun _ ↦ s with hb
  have hsub : {x : EuclideanSpace ℝ (Fin (d + 1)) | ∀ i, x i ∈ Ioo (a i) (b i)} ⊆
      Ioo (0 : ℝ) 1 • (Subtype.val '' ball e δ) := fun x hx ↦
    box_subset_cone hd e he hδ hδ2 (by simpa [ha, hb] using hx 0)
      fun j ↦ by simpa [ha, hb] using hx j.succ
  refine le_trans (le_of_eq ?_) (measure_mono hsub)
  rw [volume_box, Fin.prod_univ_succ]
  simp only [ha, hb, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, sub_neg_eq_add]
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have : s + s = 1 / (8 * d) * δ := by
    rw [hs]
    field_simp
    ring
  rw [this, mul_pow]
  ring

/-- **Size of the balls**: `σ(B(u, δ))` is comparable to `δ^d`. -/
theorem exists_surface_ball_bounds (hd : 1 ≤ d) : ∃ c C : ℝ≥0, 0 < c ∧ ∀ (u : Sph d) (δ : ℝ),
    0 < δ → δ ≤ 2 → c * ENNReal.ofReal (δ ^ d) ≤ surface d (ball u δ) ∧
      surface d (ball u δ) ≤ C * ENNReal.ofReal (δ ^ d) := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨(d + 1 : ℕ) * Real.toNNReal ((1 / 4) * (1 / (8 * d)) ^ d),
    (d + 1 : ℕ) * Real.toNNReal (2 * 2 ^ d), ?_, fun u δ hδ hδ2 ↦ ?_⟩
  · exact mul_pos (by positivity) (Real.toNNReal_pos.2 (by positivity))
  have hemem : EuclideanSpace.single 0 1 ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
    simp
  set e : Sph d := ⟨_, hemem⟩
  rw [surface_ball_eq u e, Measure.toSphere_apply' _ measurableSet_ball, finrank_euclideanSpace_fin,
    ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_natCast, mul_assoc, mul_assoc]
  exact ⟨mul_le_mul_right (le_volume_cone hd e rfl hδ hδ2) _,
    mul_le_mul_right (volume_cone_le e rfl hδ) _⟩

/-- The upper bound `σ(B(u, δ)) ≤ K δ^d`, without restriction on the radius. -/
theorem exists_surface_ball_le (hd : 1 ≤ d) : ∃ K : ℝ≥0, ∀ (u : Sph d) (δ : ℝ), 0 < δ →
    surface d (ball u δ) ≤ K * ENNReal.ofReal (δ ^ d) := by
  obtain ⟨c, C, -, h⟩ := exists_surface_ball_bounds hd
  refine ⟨max C (surface d univ).toNNReal, fun u δ hδ ↦ ?_⟩
  rcases le_or_gt δ 2 with h2 | h2
  · exact (h u δ hδ h2).2.trans (by gcongr; exact le_max_left _ _)
  · have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (δ ^ d) :=
      ENNReal.one_le_ofReal.2 (one_le_pow₀ (by linarith))
    calc surface d (ball u δ) ≤ surface d univ := measure_mono (subset_univ _)
      _ = ((surface d univ).toNNReal : ℝ≥0∞) * 1 := by
        rw [ENNReal.coe_toNNReal (measure_ne_top _ _), mul_one]
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- The surface measure of the sphere is not zero. -/
theorem surface_ne_zero (d : ℕ) : surface d ≠ 0 := Measure.toSphere_ne_zero _

/-- The surface measure is invariant under rotations. -/
theorem measurePreserving_rot {a b : EuclideanSpace ℝ (Fin (d + 1))} (h : IsONPair a b) (t : ℝ) :
    MeasurePreserving (rot h t) (surface d) (surface d) := by
  let R : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    { toFun := rotVec a b t
      map_add' := fun x y ↦ by
        simp only [rotVec, inner_add_left]
        module
      map_smul' := fun c x ↦ by
        simp only [rotVec, real_inner_smul_left, RingHom.id_apply]
        module }
  let I : EuclideanSpace ℝ (Fin (d + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    ⟨R, norm_rotVec h t⟩
  exact measurePreserving_sphereMap (I.toLinearIsometryEquiv rfl) (rot h t) fun _ ↦ rfl

end HarmonicEnsemble
