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
`(g e₀, g (cos r e₀ + sin r e₁))` is uniform among the pairs at distance `r`. The file proves this
(`lintegral_lintegral_sphere`), and the formula for the mean of `|⟨V(g e₀), g e₁⟩|^p` for a tangent
field `V` (`lintegral_haarRot_inner`). The invariance of the Haar measure under right
multiplication replaces the Jacobians of the changes of variables in the proof of Proposition 2.15
of the paper (item 2.4 of `NOTEBOOK.md`).

## Implementation notes

* `lintegral_haarRot_flow` needs no measurability of `F`, because translation by `k_t` preserves
  every lower integral.
* In the proofs of `lintegral_lintegral_sphere` and `lintegral_haarRot_inner` the reflection in
  `(u - v)ᗮ` needs no case distinction for `u = v`, where it is the identity.
* The rotation `k_t` is `AnalysisToolkit.planeRotation`; its action on `γ(r)` follows from
  `planeRotationFun_add`, since `γ(r)` is the rotation of `e₀` by the angle `r`.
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

private theorem zero_ne_one_fin (hd : 1 ≤ d) : (0 : Fin (d + 1)) ≠ 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact Fin.zero_ne_one

private theorem orthonormal_pair (hd : 1 ≤ d) :
    Orthonormal ℝ ![(EuclideanSpace.single 0 1 : Amb d), EuclideanSpace.single 1 1] := by
  have h := zero_ne_one_fin hd
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> simp
  · fin_cases i <;> fin_cases j <;>
      simp [EuclideanSpace.inner_single_left, h, h.symm] at hij ⊢

/-- The formula for `γ(r)`, for `d ≥ 1`. -/
theorem coe_circlePoint (hd : 1 ≤ d) (r : ℝ) :
    (circlePoint d r : Amb d) =
      Real.cos r • EuclideanSpace.single 0 1 + Real.sin r • EuclideanSpace.single 1 1 := by
  rw [circlePoint, dite_eq_right (zero_ne_one_fin hd)]

/-- The geodesic `γ` is continuous. -/
theorem continuous_circlePoint (hd : 1 ≤ d) : Continuous (circlePoint d) := by
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def, coe_circlePoint hd]
  fun_prop

/-- The geodesic distance is continuous on pairs of points. -/
theorem continuous_geoDist_prod : Continuous fun q : Sph d × Sph d ↦ geoDist q.1 q.2 :=
  Real.continuous_arccos.comp ((continuous_subtypeVal.comp continuous_fst).inner
    (continuous_subtypeVal.comp continuous_snd))

/-- The scalar product of two points of the geodesic `γ`. -/
theorem inner_circlePoint (hd : 1 ≤ d) (s r : ℝ) :
    ⟪(circlePoint d s : Amb d), (circlePoint d r : Amb d)⟫_ℝ = Real.cos (s - r) := by
  have h := zero_ne_one_fin hd
  simp [coe_circlePoint hd, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_single_left, h, h.symm, Real.cos_sub]
  ring

private theorem inner_rot (g : Rot d) (x y : Amb d) :
    ⟪(g : Amb d →L[ℝ] Amb d) x, (g : Amb d →L[ℝ] Amb d) y⟫_ℝ = ⟪x, y⟫_ℝ :=
  ContinuousLinearMap.inner_map_map_of_mem_unitary g.property x y

private theorem coe_rot_smul (g : Rot d) (x : Sph d) :
    ((g • x : Sph d) : Amb d) = (g : Amb d →L[ℝ] Amb d) x :=
  rfl

private theorem continuous_rot_smul (x : Sph d) : Continuous fun g : Rot d ↦ g • x := by
  fun_prop

/-- A function of `g` is integrated after a right translation. -/
private theorem lintegral_haarRot_mul_right (k : Rot d) (f : Rot d → ℝ≥0∞) :
    ∫⁻ g, f (g * k) ∂haarRot d = ∫⁻ g, f g ∂haarRot d :=
  haveI := TauCeti.isMulRightInvariant_haarProb (Rot d)
  lintegral_mul_right_eq_self f k

/-- The reflection that sends `u` to `v`, as an element of `O(d+1)`; it fixes the vectors `w`
with `⟨u, w⟩ = ⟨v, w⟩`. -/
private theorem exists_rot_eq {u v : Amb d} (h : ‖u‖ = ‖v‖) :
    ∃ k : Rot d, (k : Amb d →L[ℝ] Amb d) u = v ∧
      ∀ w : Amb d, ⟪u, w⟫_ℝ = ⟪v, w⟫_ℝ → (k : Amb d →L[ℝ] Amb d) w = w := by
  refine ⟨Unitary.linearIsometryEquiv.symm (ℝ ∙ (u - v))ᗮ.reflection,
    Submodule.reflection_sub h, fun w hw ↦ ?_⟩
  refine Submodule.reflection_mem_subspace_eq_self ?_
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, hw, sub_self]

/-- `d(g γ(s), g γ(r)) = |s - r|` for `|s - r| ≤ π`. -/
theorem geoDist_smul_circlePoint (hd : 1 ≤ d) (g : Rot d) {s r : ℝ} (h : |s - r| ≤ Real.pi) :
    geoDist (g • circlePoint d s) (g • circlePoint d r) = |s - r| := by
  rw [geoDist, coe_rot_smul, coe_rot_smul, inner_rot, inner_circlePoint hd, ← Real.cos_abs,
    Real.arccos_cos (abs_nonneg _) h]

private theorem normSphereMeasure_eq_uniform (d : ℕ) :
    normSphereMeasure d = uniformSphereMeasure (Amb d) := by
  rw [uniformSphereMeasure_def]
  rfl

/-- The rotations preserve the measure of the sphere. -/
theorem measurePreserving_smul (g : Rot d) :
    MeasurePreserving (fun x : Sph d ↦ g • x) (normSphereMeasure d) (normSphereMeasure d) := by
  rw [normSphereMeasure_eq_uniform]
  exact MeasureTheory.measurePreserving_smul g _

/-- The law of `g γ(r)` is the normalized surface measure. -/
theorem lintegral_haarRot_circlePoint (r : ℝ) {F : Sph d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F (g • circlePoint d r) ∂haarRot d = ∫⁻ x, F x ∂normSphereMeasure d := by
  rw [normSphereMeasure_eq_uniform, ← map_smul_haarProb (circlePoint d r),
    lintegral_map hF (continuous_rot_smul _).measurable]

/-- The geodesic flow is a right multiplication: the law of `(g γ(t), g γ(t+r), g γ'(t))` does not
depend on `t`. -/
theorem lintegral_haarRot_flow (hd : 1 ≤ d) (t r : ℝ)
    (F : Sph d × Sph d × Amb d → ℝ≥0∞) :
    ∫⁻ g, F (g • circlePoint d t, g • circlePoint d (t + r),
        (g : Amb d →L[ℝ] Amb d) (circleTangent d t)) ∂haarRot d =
      ∫⁻ g, F (g • circlePoint d 0, g • circlePoint d r,
        (g : Amb d →L[ℝ] Amb d) (circleTangent d 0)) ∂haarRot d := by
  have h := orthonormal_pair hd
  set k : Rot d := Unitary.linearIsometryEquiv.symm (planeRotation h t)
  have hk' (x : Amb d) : (k : Amb d →L[ℝ] Amb d) x = planeRotationFun
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) t x := rfl
  have hγ (r : ℝ) : (circlePoint d r : Amb d) = planeRotationFun
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) r (EuclideanSpace.single 0 1) := by
    have h0 := zero_ne_one_fin hd
    rw [coe_circlePoint hd, planeRotationFun]
    simp [EuclideanSpace.inner_single_left, h0.symm]
    module
  have hp (r : ℝ) : k • circlePoint d r = circlePoint d (t + r) := by
    ext1
    rw [coe_rot_smul, hk', hγ, hγ, planeRotationFun_add h]
  have ht : (k : Amb d →L[ℝ] Amb d) (circleTangent d 0) = circleTangent d t := by
    have h0 := zero_ne_one_fin hd
    rw [hk', planeRotationFun]
    simp [circleTangent, EuclideanSpace.inner_single_left, h0]
    module
  have hp0 : k • circlePoint d 0 = circlePoint d t := by rw [hp, add_zero]
  rw [← lintegral_haarRot_mul_right k (fun g ↦ F (g • circlePoint d 0, g • circlePoint d r,
    (g : Amb d →L[ℝ] Amb d) (circleTangent d 0)))]
  refine lintegral_congr fun g ↦ ?_
  rw [mul_smul, mul_smul, hp0, hp, ← ht]
  rfl

/-- The integral of a function of the distance to a point. -/
theorem lintegral_comp_geoDist (hd : 1 ≤ d) (y : Sph d) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (geoDist x y) ∂normSphereMeasure d =
      ENNReal.ofReal (sphereArea (d - 1) / sphereArea d) *
        ∫⁻ r in Ioo 0 Real.pi, F r * ENNReal.ofReal (Real.sin r ^ (d - 1)) := by
  have h (x : Sph d) : geoDist x y = HarmonicEnsemble.geoDist y x := by
    rw [geoDist, real_inner_comm]
    rfl
  simp only [h]
  exact HarmonicEnsemble.lintegral_geoDist hd y hF

/-- The integral over pairs of points:
`∬ F dσ dσ = (ω_{d-1}/ω_d) ∫₀^π sin^{d-1} r 𝔼 F(g γ(0), g γ(r)) dr`. -/
theorem lintegral_lintegral_sphere (hd : 1 ≤ d) {F : Sph d → Sph d → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ x, ∫⁻ y, F x y ∂normSphereMeasure d ∂normSphereMeasure d =
      ENNReal.ofReal (sphereArea (d - 1) / sphereArea d) *
        ∫⁻ r in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin r ^ (d - 1)) *
          ∫⁻ g, F (g • circlePoint d 0) (g • circlePoint d r) ∂haarRot d := by
  set e := circlePoint d 0 with he
  set Φ : Sph d → ℝ≥0∞ := fun y ↦ ∫⁻ g, F (g • e) (g • y) ∂haarRot d with hΦ
  have hm : Measurable fun p : Rot d × Sph d ↦ F (p.1 • e) (p.1 • p.2) :=
    hF.comp (((continuous_rot_smul e).comp continuous_fst).prodMk continuous_smul).measurable
  have h1 : ∫⁻ x, ∫⁻ y, F x y ∂normSphereMeasure d ∂normSphereMeasure d =
      ∫⁻ y, Φ y ∂normSphereMeasure d := by
    have hG : Measurable fun x ↦ ∫⁻ y, F x y ∂normSphereMeasure d :=
      hF.lintegral_prod_right'
    rw [← lintegral_haarRot_circlePoint 0 hG, hΦ,
      ← lintegral_lintegral_swap (f := fun g y ↦ F (g • e) (g • y)) hm.aemeasurable]
    refine lintegral_congr fun g ↦ ?_
    exact ((measurePreserving_smul g).lintegral_comp
      (hF.comp (measurable_prodMk_left (x := g • e)))).symm
  have h2 (y : Sph d) : Φ y = Φ (circlePoint d (geoDist y e)) := by
    set y' := circlePoint d (geoDist y e) with hy'
    have hin : ⟪(y : Amb d), (e : Amb d)⟫_ℝ = ⟪(y' : Amb d), (e : Amb d)⟫_ℝ := by
      have hb : |⟪(y : Amb d), (e : Amb d)⟫_ℝ| ≤ 1 := by
        simpa using abs_real_inner_le_norm (y : Amb d) (e : Amb d)
      rw [abs_le] at hb
      rw [hy', he, inner_circlePoint hd, sub_zero, geoDist, ← he, Real.cos_arccos hb.1 hb.2]
    obtain ⟨k, hk, hfix⟩ := exists_rot_eq (u := (y : Amb d)) (v := (y' : Amb d)) (by simp)
    have hky : k • y = y' := Subtype.ext hk
    have hke : k • e = e := Subtype.ext (hfix _ hin)
    simp only [hΦ]
    rw [← lintegral_haarRot_mul_right k (fun g ↦ F (g • e) (g • y))]
    simp only [mul_smul, hky, hke]
  have hΦm : Measurable Φ := hm.lintegral_prod_left'
  rw [h1, lintegral_congr h2,
    lintegral_comp_geoDist hd e (F := fun r ↦ Φ (circlePoint d r))
      (hΦm.comp (continuous_circlePoint hd).measurable)]
  congr 1
  exact lintegral_congr fun r ↦ mul_comm _ _

/-- Given `g e₀ = x`, the vector `g e₁` is uniform in the unit sphere of the tangent space at `x`.
So `𝔼 |⟨V(g e₀), g e₁⟩|^p = K_{d,p} ∫ |V|^p dσ` for a tangent field `V`. -/
theorem lintegral_haarRot_inner (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) {V : Sph d → Amb d}
    (hV : Measurable V) (ht : ∀ x, ⟪V x, (x : Amb d)⟫_ℝ = 0) :
    ∫⁻ g, ‖⟪V (g • circlePoint d 0), (g : Amb d →L[ℝ] Amb d) (circleTangent d 0)⟫_ℝ‖ₑ ^ p
        ∂haarRot d =
      ENNReal.ofReal (bbmConst d p) * ∫⁻ x, ‖V x‖ₑ ^ p ∂normSphereMeasure d := by
  set e := circlePoint d 0 with he
  set e₀ : Amb d := EuclideanSpace.single 0 1 with he₀
  set e₁ : Amb d := EuclideanSpace.single 1 1 with he₁
  set W : Submodule ℝ (Amb d) := (ℝ ∙ e₀)ᗮ with hW
  have h0 := zero_ne_one_fin hd
  have hee : (e : Amb d) = e₀ := by simp [he, coe_circlePoint hd, he₀]
  have htan : circleTangent d 0 = e₁ := by simp [circleTangent, he₁]
  have hrank : Module.finrank ℝ W = d := by
    have h := (ℝ ∙ e₀).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (by simp [he₀]), finrank_euclideanSpace_fin, ← hW] at h
    omega
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set τ := uniformSphereMeasure W
  set J : Rot d → Amb d → ℝ≥0∞ := fun g u ↦
    ‖⟪V (g • e), (g : Amb d →L[ℝ] Amb d) u⟫_ℝ‖ₑ ^ p with hJ
  have hm : Measurable fun q : Rot d × Metric.sphere (0 : W) 1 ↦ J q.1 ((q.2 : W) : Amb d) := by
    have h1 : Measurable fun q : Rot d × Metric.sphere (0 : W) 1 ↦ V (q.1 • e) :=
      hV.comp ((continuous_rot_smul e).comp continuous_fst).measurable
    have h2 : Measurable fun q : Rot d × Metric.sphere (0 : W) 1 ↦
        (q.1 : Amb d →L[ℝ] Amb d) ((q.2 : W) : Amb d) :=
      Continuous.measurable (by fun_prop)
    exact (h1.inner h2).eNorm.pow_const p
  -- the integral does not depend on the unit vector orthogonal to `e₀`
  have hind (u : Metric.sphere (0 : W) 1) :
      ∫⁻ g, J g ((u : W) : Amb d) ∂haarRot d = ∫⁻ g, J g e₁ ∂haarRot d := by
    have hu : ‖((u : W) : Amb d)‖ = 1 := by
      rw [Submodule.norm_coe]
      exact mem_sphere_zero_iff_norm.1 u.property
    obtain ⟨k, hk, hfix⟩ := exists_rot_eq (u := e₁) (v := ((u : W) : Amb d))
      (by rw [hu, he₁, PiLp.norm_single, norm_one])
    have hke : k • e = e := by
      refine Subtype.ext ?_
      rw [coe_rot_smul, hee]
      refine hfix _ ?_
      have h1 : ⟪e₁, e₀⟫_ℝ = 0 := by
        simp [he₀, he₁, EuclideanSpace.inner_single_left, h0.symm]
      rw [h1, real_inner_comm]
      exact (Submodule.mem_orthogonal_singleton_iff_inner_right.1 (u : W).property).symm
    rw [← lintegral_haarRot_mul_right k (fun g ↦ J g e₁)]
    refine lintegral_congr fun g ↦ ?_
    simp only [hJ, mul_smul, hke, ← hk]
    rfl
  have hinner (g : Rot d) : ∫⁻ u, J g ((u : W) : Amb d) ∂τ =
      ENNReal.ofReal (bbmConst d p) * ‖V (g • e)‖ₑ ^ p := by
    set w : Amb d := ((star g : Rot d) : Amb d →L[ℝ] Amb d) (V (g • e))
    have hgw : (g : Amb d →L[ℝ] Amb d) w = V (g • e) := by
      change ((g * star g : Rot d) : Amb d →L[ℝ] Amb d) (V (g • e)) = _
      rw [Unitary.mul_star_self]
      rfl
    have hwW : w ∈ W := by
      rw [hW, Submodule.mem_orthogonal_singleton_iff_inner_left, ← inner_rot g, hgw, ← hee,
        ← coe_rot_smul]
      exact ht _
    have hnorm : ‖(⟨w, hwW⟩ : W)‖ₑ = ‖V (g • e)‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, ← Submodule.norm_coe, ← hgw,
        ContinuousLinearMap.norm_map_of_mem_unitary g.property]
    have h := lintegral_enorm_inner_rpow hp (⟨w, hwW⟩ : W)
    rw [hrank, hnorm] at h
    rw [← h]
    refine lintegral_congr fun u ↦ ?_
    simp only [hJ, ← hgw, inner_rot, Submodule.coe_inner]
  have hVm : Measurable fun x : Sph d ↦ ‖V x‖ₑ ^ p := hV.eNorm.pow_const p
  calc ∫⁻ g, ‖⟪V (g • e), (g : Amb d →L[ℝ] Amb d) (circleTangent d 0)⟫_ℝ‖ₑ ^ p ∂haarRot d
      = ∫⁻ _ : Metric.sphere (0 : W) 1, (∫⁻ g, J g e₁ ∂haarRot d) ∂τ := by
        rw [lintegral_const, measure_univ, mul_one, htan]
    _ = ∫⁻ u, ∫⁻ g, J g ((u : W) : Amb d) ∂haarRot d ∂τ :=
        lintegral_congr fun u ↦ (hind u).symm
    _ = ∫⁻ g, ∫⁻ u, J g ((u : W) : Amb d) ∂τ ∂haarRot d :=
        (lintegral_lintegral_swap hm.aemeasurable).symm
    _ = ∫⁻ g, ENNReal.ofReal (bbmConst d p) * ‖V (g • e)‖ₑ ^ p ∂haarRot d :=
        lintegral_congr hinner
    _ = ENNReal.ofReal (bbmConst d p) * ∫⁻ x, ‖V x‖ₑ ^ p ∂normSphereMeasure d := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          he, lintegral_haarRot_circlePoint 0 hVm]

/-- The truncated version of `lintegral_haarRot_inner`, for the lower bound. -/
theorem le_liminf_lintegral_haarRot_inner (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) {V : Sph d → Amb d}
    (hV : Measurable V) (ht : ∀ x, ⟪V x, (x : Amb d)⟫_ℝ = 0) :
    ENNReal.ofReal (bbmConst d p) * ∫⁻ x, ‖V x‖ₑ ^ p ∂normSphereMeasure d ≤
      liminf (fun η : ℝ ↦ ∫⁻ g, ENNReal.ofReal (|⟪V (g • circlePoint d 0),
        (g : Amb d →L[ℝ] Amb d) (circleTangent d 0)⟫_ℝ| - η) ^ p ∂haarRot d) (𝓝[>] 0) := by
  set a : Rot d → ℝ := fun g ↦ ⟪V (g • circlePoint d 0),
    (g : Amb d →L[ℝ] Amb d) (circleTangent d 0)⟫_ℝ
  have ham : Measurable a := by
    have h1 : Measurable fun g : Rot d ↦ V (g • circlePoint d 0) :=
      hV.comp (continuous_rot_smul _).measurable
    have h2 : Measurable fun g : Rot d ↦ (g : Amb d →L[ℝ] Amb d) (circleTangent d 0) :=
      Continuous.measurable (by fun_prop)
    exact h1.inner h2
  set f : ℕ → Rot d → ℝ≥0∞ := fun n g ↦ ENNReal.ofReal (|a g| - 1 / (n + 1)) ^ p
  have hmono : Monotone f := fun m n hmn g ↦ by
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hp.le
    gcongr
  have hsup (g : Rot d) : ⨆ n, f n g = ‖a g‖ₑ ^ p := by
    refine iSup_eq_of_tendsto (fun m n hmn ↦ hmono hmn g) ?_
    refine (ENNReal.continuous_rpow_const.tendsto _).comp ?_
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.tendsto_ofReal ?_
    simpa using (tendsto_const_nhds (x := |a g|)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [← lintegral_haarRot_inner hd hp hV ht]
  change ∫⁻ g, ‖a g‖ₑ ^ p ∂haarRot d ≤ _
  simp_rw [← hsup]
  rw [lintegral_iSup (fun n ↦ by fun_prop) hmono]
  refine iSup_le fun n ↦ le_liminf_of_le (h := ?_)
  have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hpos] with η hη
  refine lintegral_mono fun g ↦ ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hp.le
  exact sub_le_sub_left hη.2.le _

/-- The image of `σ ⊗ σ` under the distance is absolutely continuous. -/
theorem map_geoDist_absolutelyContinuous {d : ℕ} (hd : 1 ≤ d) :
    ((normSphereMeasure d).prod (normSphereMeasure d)).map (fun p ↦ geoDist p.1 p.2) ≪ volume := by
  have hm : Measurable fun q : Sph d × Sph d ↦ geoDist q.1 q.2 :=
    continuous_geoDist_prod.measurable
  refine Measure.AbsolutelyContinuous.mk fun T hT hT0 ↦ ?_
  have hF : Measurable (T.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hT
  have hind : ∫⁻ q : Sph d × Sph d, T.indicator 1 (geoDist q.1 q.2)
      ∂(normSphereMeasure d).prod (normSphereMeasure d) =
      (normSphereMeasure d).prod (normSphereMeasure d)
        ((fun q : Sph d × Sph d ↦ geoDist q.1 q.2) ⁻¹' T) :=
    lintegral_indicator_one (hm hT)
  have hFm : Measurable fun q : Sph d × Sph d ↦ T.indicator (1 : ℝ → ℝ≥0∞) (geoDist q.1 q.2) :=
    hF.comp hm
  rw [Measure.map_apply hm hT, ← hind, lintegral_prod_symm _ hFm.aemeasurable]
  have h0 : ∫⁻ r in Ioo 0 Real.pi, T.indicator 1 r * ENNReal.ofReal (Real.sin r ^ (d - 1)) = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero (ae_restrict_of_ae ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hT0] with r hr
    simp [hr]
  simp [lintegral_comp_geoDist hd _ hF, h0]

end LinearStatistics
