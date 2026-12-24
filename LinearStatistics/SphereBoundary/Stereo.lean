/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TauCeti.Analysis.BoundedVariation.EssentialBoundary
public import LinearStatistics.SphereCalculus
import TauCeti.Geometry.Euclidean.Volume.Sphere
import HarmonicEnsemble.Zonal

/-!
# The stereographic projection and the measure theoretic boundary

The inverse `φ` of the stereographic projection from the south pole, its conformal factor `λ`, the
change of the Hausdorff measures and of the surface measure under `φ`, and the invariance of the
measure theoretic boundary.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace LinearStatistics

variable {d : ℕ}

/-- The inverse of the stereographic projection from the south pole `-e₀`:
`z ↦ ((1 - |z|²) e₀ + 2 z) / (1 + |z|²)`. -/
def invStereo (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) : Sph d :=
  ⟨WithLp.toLp 2 (Fin.cons ((1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2)) fun i ↦ 2 * z i / (1 + ‖z‖ ^ 2)), by
    have hz : ∑ i, z i ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs, div_pow, mul_pow,
      ← Finset.sum_div, ← Finset.mul_sum, hz]
    field_simp
    ring⟩

/-- The conformal factor `λ(z) = 2 / (1 + |z|²)`. -/
def confFactor {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) : ℝ := 2 / (1 + ‖z‖ ^ 2)

/-- The conformal factor is positive. -/
theorem confFactor_pos (z : EuclideanSpace ℝ (Fin d)) : 0 < confFactor z := by
  unfold confFactor; positivity

/-- The conformal factor is smooth. -/
theorem contDiff_confFactor {n : WithTop ℕ∞} :
    ContDiff ℝ n (confFactor : EuclideanSpace ℝ (Fin d) → ℝ) :=
  contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ)) fun z ↦
    (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne'

/-- The conformal factor is continuous. -/
theorem continuous_confFactor :
    Continuous (confFactor : EuclideanSpace ℝ (Fin d) → ℝ) :=
  (contDiff_confFactor (n := 0)).continuous

/-- The last `d` coordinates of a vector of `ℝ^{d+1}`. -/
def tailCLM (d : ℕ) : Amb d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ x i.succ
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }

/-- The coordinates of `tailCLM`. -/
theorem tailCLM_apply (x : Amb d) (i : Fin d) : tailCLM d x i = x i.succ := rfl

/-- The inner product, split in the first and the other coordinates. -/
theorem inner_eq_zero_add_tail (x y : Amb d) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + ⟪tailCLM d x, tailCLM d y⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_succ, tailCLM_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- The norm, split in the first and the other coordinates. -/
theorem norm_sq_eq_zero_add_tail (x : Amb d) :
    ‖x‖ ^ 2 = x 0 ^ 2 + ‖tailCLM d x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_zero_add_tail, real_inner_self_eq_norm_sq]
  ring

/-- The first coordinate of `φ(z)` is `λ(z) - 1`. -/
theorem invStereo_zero (z : EuclideanSpace ℝ (Fin d)) :
    (invStereo d z : Amb d) 0 = confFactor z - 1 := by
  change (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) = 2 / (1 + ‖z‖ ^ 2) - 1
  have : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  field_simp
  ring

/-- The other coordinates of `φ(z)` are `λ(z) z`. -/
theorem tail_invStereo (z : EuclideanSpace ℝ (Fin d)) :
    tailCLM d (invStereo d z : Amb d) = confFactor z • z := by
  ext i
  change 2 * z i / (1 + ‖z‖ ^ 2) = 2 / (1 + ‖z‖ ^ 2) * z i
  ring

/-- `|φ(z) - φ(w)|² = λ(z) λ(w) |z - w|²` for the inverse `φ` of the stereographic projection. -/
theorem dist_invStereo_sq (z w : EuclideanSpace ℝ (Fin d)) :
    dist (invStereo d z) (invStereo d w) ^ 2 = confFactor z * confFactor w * dist z w ^ 2 := by
  rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real,
    inner_eq_zero_add_tail, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, invStereo_zero,
    invStereo_zero, tail_invStereo, tail_invStereo, real_inner_smul_left, real_inner_smul_right]
  unfold confFactor
  have : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
  push_cast
  field_simp
  ring

/-- The stereographic projection `x ↦ x' / (1 + x₀)`, junk at the south pole. -/
def stereoProj (d : ℕ) (x : Sph d) : EuclideanSpace ℝ (Fin d) :=
  (1 + (x : Amb d) 0)⁻¹ • tailCLM d x

/-- The projection is a left inverse of `φ`. -/
theorem stereoProj_invStereo (z : EuclideanSpace ℝ (Fin d)) :
    stereoProj d (invStereo d z) = z := by
  rw [stereoProj, invStereo_zero, tail_invStereo, add_sub_cancel, smul_smul,
    inv_mul_cancel₀ (confFactor_pos z).ne', one_smul]

private theorem injective_invStereo : Function.Injective (invStereo d) :=
  Function.LeftInverse.injective stereoProj_invStereo

/-- `φ` is continuous. -/
theorem continuous_invStereo : Continuous (invStereo d) := by
  have h : ∀ z : EuclideanSpace ℝ (Fin d), (1 : ℝ) + ‖z‖ ^ 2 ≠ 0 := fun z ↦
    (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne'
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero]
    fun_prop (disch := exact h)
  | succ i =>
    simp only [Fin.cons_succ]
    fun_prop (disch := exact h)

/-- `φ` is a measurable embedding. -/
theorem measurableEmbedding_invStereo : MeasurableEmbedding (invStereo d) :=
  continuous_invStereo.measurableEmbedding injective_invStereo

/-- The change of the Hausdorff measure under the stereographic projection, up to a factor `q^k`
on a set where `q^j ≤ λ < q^{j+1}`. -/
private theorem measure_image_invStereo_band (k : ℕ) {q : ℝ} (hq : 1 < q) (j : ℤ)
    (S : Set (EuclideanSpace ℝ (Fin d))) (hS : ∀ z ∈ S, confFactor z ∈ Ico (q ^ j) (q ^ (j + 1))) :
    μHE[k] (invStereo d '' S) ≤ ENNReal.ofReal ((q ^ (j + 1)) ^ k) * μHE[k] S ∧
      ENNReal.ofReal ((q ^ j) ^ k) * μHE[k] S ≤ μHE[k] (invStereo d '' S) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have ha : 0 < q ^ j := zpow_pos hq0 j
  have hb : 0 < q ^ (j + 1) := zpow_pos hq0 _
  have hd (z w : EuclideanSpace ℝ (Fin d)) : dist (invStereo d z) (invStereo d w) =
      √(confFactor z * confFactor w) * dist z w := by
    rw [← Real.sqrt_sq dist_nonneg, dist_invStereo_sq,
      Real.sqrt_mul (mul_nonneg (confFactor_pos _).le (confFactor_pos _).le),
      Real.sqrt_sq dist_nonneg]
  have h1 : LipschitzOnWith (q ^ (j + 1)).toNNReal (invStereo d) S := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz w hw ↦ ?_
    rw [Real.coe_toNNReal _ hb.le, hd]
    refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
    rw [Real.sqrt_le_left hb.le, sq]
    exact mul_le_mul (hS z hz).2.le (hS w hw).2.le (confFactor_pos _).le hb.le
  have h2 : LipschitzOnWith (q ^ j)⁻¹.toNNReal (stereoProj d) (invStereo d '' S) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [Real.coe_toNNReal _ (inv_nonneg.2 ha.le), stereoProj_invStereo, stereoProj_invStereo,
      le_inv_mul_iff₀ ha, hd]
    refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    exact mul_le_mul (hS z hz).1 (hS w hw).1 ha.le (confFactor_pos _).le
  have key {X Y : Type} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [BorelSpace X]
      [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} {s : Set X} {c : ℝ} (hc : 0 ≤ c)
      (hf : LipschitzOnWith c.toNNReal f s) :
      μHE[k] (f '' s) ≤ ENNReal.ofReal (c ^ k) * μHE[k] s := by
    have h := hf.hausdorffMeasure_image_le (d := k) (Nat.cast_nonneg k)
    rw [ENNReal.rpow_natCast, ← ENNReal.ofReal, ← ENNReal.ofReal_pow hc] at h
    simp only [Measure.euclideanHausdorffMeasure_def, _root_.smul_apply]
    rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_left_comm]
    gcongr
  refine ⟨key hb.le h1, ?_⟩
  have h3 := key (inv_nonneg.2 ha.le) h2
  rw [image_image] at h3
  simp only [stereoProj_invStereo, image_id'] at h3
  calc ENNReal.ofReal ((q ^ j) ^ k) * μHE[k] S
      ≤ ENNReal.ofReal ((q ^ j) ^ k) *
          (ENNReal.ofReal ((q ^ j)⁻¹ ^ k) * μHE[k] (invStereo d '' S)) := by gcongr
    _ = μHE[k] (invStereo d '' S) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
        mul_inv_cancel₀ ha.ne', one_pow, ENNReal.ofReal_one, one_mul]

/-- The change of the Hausdorff measure under the stereographic projection. -/
theorem euclideanHausdorffMeasure_image_invStereo (k : ℕ) (B : Set (EuclideanSpace ℝ (Fin d))) :
    μHE[k] (invStereo d '' B) = ∫⁻ z in B, ENNReal.ofReal (confFactor z ^ k) ∂μHE[k] := by
  set I := ∫⁻ z in B, ENNReal.ofReal (confFactor z ^ k) ∂μHE[k]
  set T := μHE[k] (invStereo d '' B) with hT
  have key (q : ℝ) (hq : 1 < q) :
      T ≤ ENNReal.ofReal (q ^ k) * I ∧ I ≤ ENNReal.ofReal (q ^ k) * T := by
    have hq0 : 0 < q := zero_lt_one.trans hq
    set C : ℤ → Set (EuclideanSpace ℝ (Fin d)) :=
      fun j ↦ confFactor ⁻¹' Ico (q ^ j) (q ^ (j + 1))
    have hCm (j : ℤ) : MeasurableSet (C j) :=
      continuous_confFactor.measurable measurableSet_Ico
    have hCd : Pairwise (Function.onFun Disjoint C) := fun i j hij ↦
      ((zpow_right_mono₀ hq.le).pairwise_disjoint_on_Ico_succ hij).preimage _
    have hCu : ⋃ j, C j = univ := eq_univ_of_forall fun z ↦
      mem_iUnion.2 (exists_mem_Ico_zpow (confFactor_pos z) hq)
    have hIs : I = ∑' j, ∫⁻ z in C j, ENNReal.ofReal (confFactor z ^ k) ∂(μHE[k].restrict B) := by
      rw [← lintegral_iUnion hCm hCd, hCu, setLIntegral_univ]
    have hTs : T = ∑' j, μHE[k] (invStereo d '' (B ∩ C j)) := by
      have hDm (j : ℤ) : MeasurableSet (invStereo d '' C j) :=
        measurableEmbedding_invStereo.measurableSet_image.2 (hCm j)
      have h := measure_iUnion (μ := μHE[k].restrict (invStereo d '' B))
        (f := fun j ↦ invStereo d '' C j)
        (fun i j hij ↦ (disjoint_image_iff injective_invStereo).2 (hCd hij)) hDm
      rw [← image_iUnion, hCu, Measure.restrict_apply
        (measurableEmbedding_invStereo.measurableSet_image.2 .univ),
        inter_eq_right.2 (image_mono (subset_univ B))] at h
      rw [hT, h]
      refine tsum_congr fun j ↦ ?_
      rw [Measure.restrict_apply (hDm j), ← image_inter injective_invStereo, inter_comm]
    have hb (j : ℤ) := measure_image_invStereo_band k hq j (B ∩ C j) fun z hz ↦ hz.2
    have hres (j : ℤ) : μHE[k].restrict B (C j) = μHE[k] (B ∩ C j) := by
      rw [Measure.restrict_apply (hCm j), inter_comm]
    have hstep (j : ℤ) : ENNReal.ofReal ((q ^ (j + 1)) ^ k) =
        ENNReal.ofReal (q ^ k) * ENNReal.ofReal ((q ^ j) ^ k) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, zpow_add_one₀ hq0.ne', mul_comm q]
    have hlow (j : ℤ) : ENNReal.ofReal ((q ^ j) ^ k) * μHE[k] (B ∩ C j) ≤
        ∫⁻ z in C j, ENNReal.ofReal (confFactor z ^ k) ∂(μHE[k].restrict B) := by
      rw [← hres, ← setLIntegral_const]
      refine setLIntegral_mono' (hCm j) fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
      exact pow_le_pow_left₀ (zpow_pos hq0 j).le hz.1 k
    have hup (j : ℤ) : ∫⁻ z in C j, ENNReal.ofReal (confFactor z ^ k) ∂(μHE[k].restrict B) ≤
        ENNReal.ofReal ((q ^ (j + 1)) ^ k) * μHE[k] (B ∩ C j) := by
      rw [← hres, ← setLIntegral_const]
      refine setLIntegral_mono' (hCm j) fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
      exact pow_le_pow_left₀ (confFactor_pos z).le hz.2.le k
    refine ⟨?_, ?_⟩
    · rw [hTs, hIs, ← ENNReal.tsum_mul_left]
      refine _root_.tsum_le_tsum fun j ↦ (hb j).1.trans ?_
      rw [hstep, mul_assoc]
      gcongr
      exact hlow j
    · rw [hTs, hIs, ← ENNReal.tsum_mul_left]
      refine _root_.tsum_le_tsum fun j ↦ (hup j).trans ?_
      rw [hstep, mul_assoc]
      gcongr
      exact (hb j).2
  have hlim (x : ℝ≥0∞) : Tendsto (fun q : ℝ ↦ ENNReal.ofReal (q ^ k) * x) (𝓝[>] 1) (𝓝 x) := by
    have h : Tendsto (fun q : ℝ ↦ ENNReal.ofReal (q ^ k)) (𝓝[>] 1) (𝓝 1) := by
      have := (ENNReal.continuous_ofReal.comp (continuous_pow k)).tendsto (1 : ℝ)
      simp only [Function.comp_def, one_pow, ENNReal.ofReal_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const h (b := x) (Or.inl one_ne_zero)
  refine le_antisymm (ge_of_tendsto (hlim I) ?_) (ge_of_tendsto (hlim T) ?_)
  · filter_upwards [self_mem_nhdsWithin] with q hq using (key q hq).1
  · filter_upwards [self_mem_nhdsWithin] with q hq using (key q hq).2

/-- A point of the sphere other than the south pole is the image of its projection. -/
theorem invStereo_stereoProj {x : Sph d} (h0 : 1 + (x : Amb d) 0 ≠ 0) :
    invStereo d (stereoProj d x) = x := by
  have hn := norm_sq_eq_zero_add_tail (x : Amb d)
  rw [norm_eq_of_mem_sphere x] at hn
  have hl : confFactor (stereoProj d x) = 1 + (x : Amb d) 0 := by
    have ht : ‖tailCLM d (x : Amb d)‖ ^ 2 = 1 - (x : Amb d) 0 ^ 2 := by linarith
    rw [confFactor, stereoProj, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ht]
    have h2 : 2 + (x : Amb d) 0 * 2 ≠ 0 := fun h ↦ h0 (by linarith)
    field_simp
    rw [div_eq_one_iff_eq fun h ↦ h2 (by linear_combination h)]
    ring
  refine Subtype.ext (PiLp.ext fun i ↦ ?_)
  cases i using Fin.cases with
  | zero => rw [invStereo_zero, hl, add_sub_cancel_left]
  | succ i =>
    have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (tail_invStereo (stereoProj d x))
    rw [← tailCLM_apply, this, hl, stereoProj, smul_smul, mul_inv_cancel₀ h0, one_smul,
      tailCLM_apply]

/-- The complement of the range of `φ` is the south pole, which is null for `H^k`, `k ≥ 1`. -/
theorem euclideanHausdorffMeasure_inter_range_invStereo {k : ℕ} (hk : 0 < k) (s : Set (Sph d)) :
    μHE[k] (s ∩ range (invStereo d)) = μHE[k] s := by
  set S : Sph d := ⟨-EuclideanSpace.single 0 1, by simp⟩ with hS
  have hr : ({S}ᶜ : Set (Sph d)) ⊆ range (invStereo d) := by
    intro x hx
    have hn := norm_sq_eq_zero_add_tail (x : Amb d)
    rw [norm_eq_of_mem_sphere x] at hn
    refine ⟨stereoProj d x, invStereo_stereoProj fun h0 ↦ hx (Subtype.ext ?_)⟩
    have hx0 : (x : Amb d) 0 = -1 := by linarith
    rw [hx0] at hn
    have ht : tailCLM d (x : Amb d) = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff]; linarith
    ext i
    cases i using Fin.cases with
    | zero => simp [hS, hx0]
    | succ i =>
      have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) ht
      simpa [hS, tailCLM_apply] using this
  refine measure_inter_conull (measure_mono_null (compl_subset_comm.1 hr) ?_)
  have : NullSingletonClass (μH[(k : ℝ)] : Measure (Sph d)) :=
    Measure.nullSingletonClass_hausdorff _ (by exact_mod_cast hk)
  rw [Measure.euclideanHausdorffMeasure_def, _root_.smul_apply, measure_singleton, smul_zero]

/-- The surface measure of the sphere is the image of the measure `λ^d dz`. -/
private theorem sphereMeasure_eq_map (hd : 1 ≤ d) :
    sphereMeasure d = (volume.withDensity fun z : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (confFactor z ^ d)).map (invStereo d) := by
  have hH : sphereMeasure d = (μHE[d] : Measure (Sph d)) := by
    have h1 : sphereMeasure d = (μHE[d] : Measure (Amb d)).comap (↑) := by
      rw [sphereMeasure, TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure,
        finrank_euclideanSpace_fin, Nat.add_sub_cancel]
    ext s _
    rw [h1, (MeasurableEmbedding.subtypeVal Metric.isClosed_sphere.measurableSet).comap_apply,
      isometry_subtypeVal.euclideanHausdorffMeasure_image]
  have hvol : (μHE[d] : Measure (EuclideanSpace ℝ (Fin d))) = volume :=
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume d
  ext s hs
  rw [Measure.map_apply continuous_invStereo.measurable hs,
    withDensity_apply _ (continuous_invStereo.measurable hs), hH]
  have h := euclideanHausdorffMeasure_image_invStereo d (invStereo d ⁻¹' s)
  rw [hvol] at h
  rw [← h, image_preimage_eq_inter_range, euclideanHausdorffMeasure_inter_range_invStereo hd]

/-- The normalized surface measure is `ω_d⁻¹` times the image of `λ^d dz`. -/
theorem normSphereMeasure_eq_map (hd : 1 ≤ d) :
    normSphereMeasure d = ENNReal.ofReal (sphereArea d)⁻¹ •
      (volume.withDensity fun z : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (confFactor z ^ d)).map (invStereo d) := by
  have hu : sphereMeasure d univ = ENNReal.ofReal (sphereArea d) := by
    rw [sphereMeasure, TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure,
      (MeasurableEmbedding.subtypeVal Metric.isClosed_sphere.measurableSet).comap_apply, image_univ,
      Subtype.range_coe, TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal,
      finrank_euclideanSpace_fin, sphereArea]
    push_cast
    rfl
  rw [← sphereMeasure_eq_map hd, normSphereMeasure, hu,
    ENNReal.ofReal_inv_of_pos
      (show 0 < sphereArea d from HarmonicEnsemble.sphereArea_pos d)]

/-- The image of the surface measure: `∫ F dσ = ω_d⁻¹ ∫ F(φ(z)) λ(z)^d dz`. -/
theorem lintegral_comp_invStereo (hd : 1 ≤ d) {F : Sph d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂normSphereMeasure d =
      ENNReal.ofReal (sphereArea d)⁻¹ * ∫⁻ z : EuclideanSpace ℝ (Fin d),
        F (invStereo d z) * ENNReal.ofReal (confFactor z ^ d) := by
  rw [normSphereMeasure_eq_map hd, lintegral_smul_measure,
    lintegral_map hF continuous_invStereo.measurable, lintegral_withDensity_eq_lintegral_mul _
      (by exact (continuous_confFactor.pow d).measurable.ennreal_ofReal)
      (by exact hF.comp continuous_invStereo.measurable), smul_eq_mul]
  simp only [Pi.mul_apply, mul_comm]

/-- `1 + φ₀ = λ`. -/
theorem one_add_invStereo_zero (z : EuclideanSpace ℝ (Fin d)) :
    1 + (invStereo d z : Amb d) 0 = confFactor z := by
  rw [invStereo_zero, add_sub_cancel]

/-- `|λ(w) - λ(z)| ≤ |φ(w) - φ(z)|`. -/
private theorem abs_confFactor_sub_le (z w : EuclideanSpace ℝ (Fin d)) :
    |confFactor w - confFactor z| ≤ dist (invStereo d w) (invStereo d z) := by
  have h := PiLp.norm_apply_le ((invStereo d w : Amb d) - (invStereo d z : Amb d)) 0
  rwa [PiLp.sub_apply, invStereo_zero, invStereo_zero, sub_sub_sub_cancel_right,
    Real.norm_eq_abs, ← dist_eq_norm, ← Subtype.dist_eq] at h

/-- Comparison of two proportions. -/
private theorem div_le_ofReal_mul_div {a b a' b' : ℝ≥0∞} {m n : ℝ} (hn : 0 < n)
    (ha : a ≤ ENNReal.ofReal m * a') (hb : ENNReal.ofReal n * b' ≤ b) :
    a / b ≤ ENNReal.ofReal (m / n) * (a' / b') := by
  refine (ENNReal.div_le_div ha hb).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos hn, ENNReal.mul_div_mul_comm
    (Or.inl (ENNReal.ofReal_pos.2 hn).ne') (Or.inl ENNReal.ofReal_ne_top)]

/-- A quantity that is bounded by a multiple of one that tends to zero tends to zero. -/
private theorem tendsto_zero_of_le_const_mul {f g : ℝ → ℝ≥0∞} {c K : ℝ} (hc : 0 < c)
    (hg : Tendsto g (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ r in 𝓝[>] 0, f r ≤ ENNReal.ofReal K * g (c * r)) : Tendsto f (𝓝[>] 0) (𝓝 0) := by
  have hm : Tendsto (fun r ↦ c * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuous_const_mul c).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hc hr
  have h2 := ENNReal.Tendsto.const_mul (hg.comp hm) (a := ENNReal.ofReal K)
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ ↦ zero_le) h

/-! ### Densities at a point and at its image -/

/-- The measure `λ^d dz` of `ℝ^d`, a multiple of the pull back of the surface measure. -/
private abbrev confVolume (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun w ↦ ENNReal.ofReal (confFactor w ^ d)

/-- The surface measure in the chart. -/
private theorem normSphereMeasure_eq_confVolume (hd : 1 ≤ d) {E : Set (Sph d)}
    (hE : MeasurableSet E) :
    normSphereMeasure d E =
      ENNReal.ofReal (sphereArea d)⁻¹ * confVolume d (invStereo d ⁻¹' E) := by
  rw [normSphereMeasure_eq_map hd, _root_.smul_apply,
    Measure.map_apply continuous_invStereo.measurable hE, smul_eq_mul]

private theorem ofReal_inv_sphereArea_ne_zero (d : ℕ) : ENNReal.ofReal (sphereArea d)⁻¹ ≠ 0 :=
  (ENNReal.ofReal_pos.2 (inv_pos.2 (HarmonicEnsemble.sphereArea_pos d))).ne'

/-- The ratios that define the densities, read in the chart. -/
private theorem normSphereMeasure_ratio_eq (hd : 1 ≤ d) {E : Set (Sph d)} (hE : MeasurableSet E)
    (x : Sph d) (r : ℝ) :
    normSphereMeasure d (E ∩ Metric.closedBall x r) /
        normSphereMeasure d (Metric.closedBall x r) =
      confVolume d (invStereo d ⁻¹' E ∩ invStereo d ⁻¹' Metric.closedBall x r) /
        confVolume d (invStereo d ⁻¹' Metric.closedBall x r) := by
  rw [normSphereMeasure_eq_confVolume hd (hE.inter measurableSet_closedBall),
    normSphereMeasure_eq_confVolume hd measurableSet_closedBall, preimage_inter,
    ENNReal.mul_div_mul_left _ _ (ofReal_inv_sphereArea_ne_zero d) ENNReal.ofReal_ne_top]

/-- Near `z` the conformal factor is between `λ(z)/2` and `2 λ(z)`. -/
private theorem exists_confFactor_mem_closedBall (z : EuclideanSpace ℝ (Fin d)) :
    ∃ δ > 0, ∀ w ∈ Metric.closedBall z δ,
      confFactor z / 2 ≤ confFactor w ∧ confFactor w ≤ 2 * confFactor z := by
  have hl0 : 0 < confFactor z := confFactor_pos z
  have h : ∀ᶠ w in 𝓝 z, confFactor w ∈ Icc (confFactor z / 2) (2 * confFactor z) :=
    continuous_confFactor.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  exact Metric.nhds_basis_closedBall.eventually_iff.1 h

variable {z : EuclideanSpace ℝ (Fin d)} {δ : ℝ}

/-- `λ^d dz` and `dz` are comparable near `z`. -/
private theorem confVolume_mem_Icc_of_subset (hball : ∀ w ∈ Metric.closedBall z δ,
      confFactor z / 2 ≤ confFactor w ∧ confFactor w ≤ 2 * confFactor z)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : s ⊆ Metric.closedBall z δ) :
    ENNReal.ofReal ((confFactor z / 2) ^ d) * volume s ≤ confVolume d s ∧
      confVolume d s ≤ ENNReal.ofReal ((2 * confFactor z) ^ d) * volume s := by
  have hl0 : 0 < confFactor z := confFactor_pos z
  have hm : Measurable fun w : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (confFactor w ^ d) :=
    (continuous_confFactor.pow d).measurable.ennreal_ofReal
  rw [confVolume, withDensity_apply' _ s, ← setLIntegral_const, ← setLIntegral_const]
  constructor
  · refine setLIntegral_mono hm fun w hw ↦ ENNReal.ofReal_le_ofReal ?_
    exact pow_le_pow_left₀ (by positivity) (hball w (hs hw)).1 d
  · refine setLIntegral_mono measurable_const fun w hw ↦ ENNReal.ofReal_le_ofReal ?_
    exact pow_le_pow_left₀ (confFactor_pos w).le (hball w (hs hw)).2 d

/-- A small ball about `z` is mapped into the ball of radius `2 λ(z) s` about `φ(z)`. -/
private theorem closedBall_subset_preimage_invStereo (hball : ∀ w ∈ Metric.closedBall z δ,
      confFactor z / 2 ≤ confFactor w ∧ confFactor w ≤ 2 * confFactor z) {s : ℝ} (hs : s ≤ δ) :
    Metric.closedBall z s ⊆
      invStereo d ⁻¹' Metric.closedBall (invStereo d z) (2 * confFactor z * s) := by
  intro w hw
  have hl0 : 0 < confFactor z := confFactor_pos z
  have hs0 : 0 ≤ s := dist_nonneg.trans hw
  have hw' := (hball w (Metric.closedBall_subset_closedBall hs hw)).2
  rw [mem_preimage, Metric.mem_closedBall]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [dist_invStereo_sq]
  calc confFactor w * confFactor z * dist w z ^ 2
      ≤ 2 * confFactor z * confFactor z * s ^ 2 := by
        gcongr
        exact Metric.mem_closedBall.1 hw
    _ ≤ (2 * confFactor z * s) ^ 2 := by nlinarith [sq_nonneg (confFactor z * s)]

/-- The preimage of a small ball about `φ(z)` is in the ball of radius `2 r / λ(z)` about `z`. -/
private theorem preimage_invStereo_closedBall_subset (z : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : r ≤ confFactor z / 2) :
    invStereo d ⁻¹' Metric.closedBall (invStereo d z) r ⊆
      Metric.closedBall z (2 * (r / confFactor z)) := by
  intro w hw
  set l := confFactor z with hl
  have hl0 : 0 < l := confFactor_pos z
  rw [mem_preimage, Metric.mem_closedBall] at hw
  have hr0 : 0 ≤ r := dist_nonneg.trans hw
  have h1 := (abs_le.1 ((abs_confFactor_sub_le z w).trans hw)).1
  have h2 : l / 2 ≤ confFactor w := by linarith
  have h3 := pow_le_pow_left₀ dist_nonneg hw 2
  rw [dist_invStereo_sq, ← hl] at h3
  have h4 : l / 2 * l * dist w z ^ 2 ≤ r ^ 2 := le_trans (by gcongr) h3
  rw [Metric.mem_closedBall]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg r]

/-- The volume of a dilated ball. -/
private theorem volume_closedBall_mul (z : EuclideanSpace ℝ (Fin d)) {a s : ℝ} (ha : 0 ≤ a)
    (hs : 0 ≤ s) : volume (Metric.closedBall z (a * s)) =
      ENNReal.ofReal (a ^ d) * volume (Metric.closedBall z s) := by
  rw [Measure.addHaar_closedBall_mul volume z ha hs,
    finrank_euclideanSpace_fin, Measure.addHaar_closedBall_center volume z]

/-- Density `0` of `E` at `φ(z)` gives density `0` of `φ⁻¹ E` at `z`. -/
private theorem hasDensityAt_zero_preimage_invStereo (hd : 1 ≤ d) {E : Set (Sph d)}
    (hE : MeasurableSet E) (h : TauCeti.HasDensityAt (normSphereMeasure d) E (invStereo d z) 0) :
    TauCeti.HasDensityAt volume (invStereo d ⁻¹' E) z 0 := by
  obtain ⟨δ, hδ, hball⟩ := exists_confFactor_mem_closedBall z
  set l := confFactor z with hl
  have hl0 : 0 < l := confFactor_pos z
  set x := invStereo d z with hx
  rw [TauCeti.hasDensityAt_iff] at h ⊢
  refine tendsto_zero_of_le_const_mul (c := 2 * l) (K := 16 ^ d) (by positivity) h ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (δ / 4) (1 / 4) by positivity)] with t ht
  have ht0 : 0 < t := ht.1
  have htδ : t ≤ δ / 4 := ht.2.le.trans (min_le_left _ _)
  have ht4 : t ≤ 1 / 4 := ht.2.le.trans (min_le_right _ _)
  have hr : 2 * l * t ≤ l / 2 := by nlinarith
  have hsub : invStereo d ⁻¹' Metric.closedBall x (2 * l * t) ⊆ Metric.closedBall z (4 * t) := by
    refine (preimage_invStereo_closedBall_subset z hr).trans_eq ?_
    rw [← hl]
    congr 1
    field_simp
    ring
  rw [normSphereMeasure_ratio_eq hd hE]
  have htt : Metric.closedBall z t ⊆ Metric.closedBall z δ :=
    Metric.closedBall_subset_closedBall (by linarith)
  have h4t : Metric.closedBall z (4 * t) ⊆ Metric.closedBall z δ :=
    Metric.closedBall_subset_closedBall (by linarith)
  have key := div_le_ofReal_mul_div (m := ((l / 2) ^ d)⁻¹) (n := ((8 * l) ^ d)⁻¹)
    (a := volume (invStereo d ⁻¹' E ∩ Metric.closedBall z t))
    (b := volume (Metric.closedBall z t))
    (a' := confVolume d (invStereo d ⁻¹' E ∩ invStereo d ⁻¹' Metric.closedBall x (2 * l * t)))
    (b' := confVolume d (invStereo d ⁻¹' Metric.closedBall x (2 * l * t)))
    (by positivity) ?_ ?_
  · refine key.trans_eq ?_
    rw [inv_div_inv, ← div_pow, show 8 * l / (l / 2) = 16 by field_simp; ring]
  · rw [ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 (by positivity)).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    refine (confVolume_mem_Icc_of_subset hball (inter_subset_right.trans htt)).1.trans
      (measure_mono ?_)
    exact inter_subset_inter_right _
      (closedBall_subset_preimage_invStereo hball (by linarith))
  · rw [ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.div_eq_inv_mul]
    refine ENNReal.div_le_of_le_mul' ?_
    refine (measure_mono hsub).trans ((confVolume_mem_Icc_of_subset hball h4t).2.trans_eq ?_)
    rw [volume_closedBall_mul z (by norm_num) ht0.le, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow, ← hl, show 2 * l * 4 = 8 * l by ring]

/-- Density `0` of `φ⁻¹ E` at `z` gives density `0` of `E` at `φ(z)`. -/
private theorem hasDensityAt_zero_of_preimage_invStereo (hd : 1 ≤ d) {E : Set (Sph d)}
    (hE : MeasurableSet E) (h : TauCeti.HasDensityAt volume (invStereo d ⁻¹' E) z 0) :
    TauCeti.HasDensityAt (normSphereMeasure d) E (invStereo d z) 0 := by
  obtain ⟨δ, hδ, hball⟩ := exists_confFactor_mem_closedBall z
  set l := confFactor z with hl
  have hl0 : 0 < l := confFactor_pos z
  set x := invStereo d z with hx
  rw [TauCeti.hasDensityAt_iff] at h ⊢
  refine tendsto_zero_of_le_const_mul (c := 2 / l) (K := 16 ^ d) (by positivity) h ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (l / 2) (δ * l / 2) by positivity)]
    with r hr
  have hr0 : 0 < r := hr.1
  have hrl : r ≤ l / 2 := hr.2.le.trans (min_le_left _ _)
  have hρ : 2 * (r / l) ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ hl0]
    linarith [hr.2.le.trans (min_le_right _ _)]
  have hρ0 : 0 < r / l := div_pos hr0 hl0
  have hhalf : Metric.closedBall z (r / l / 2) ⊆ invStereo d ⁻¹' Metric.closedBall x r := by
    refine (closedBall_subset_preimage_invStereo hball (by linarith)).trans_eq ?_
    rw [← hl]
    congr 2
    field_simp
  rw [normSphereMeasure_ratio_eq hd hE, show 2 / l * r = 2 * (r / l) by ring]
  have key := div_le_ofReal_mul_div (m := (2 * l) ^ d) (n := (l / 8) ^ d)
    (a := confVolume d (invStereo d ⁻¹' E ∩ invStereo d ⁻¹' Metric.closedBall x r))
    (b := confVolume d (invStereo d ⁻¹' Metric.closedBall x r))
    (a' := volume (invStereo d ⁻¹' E ∩ Metric.closedBall z (2 * (r / l))))
    (b' := volume (Metric.closedBall z (2 * (r / l))))
    (by positivity) ?_ ?_
  · refine key.trans_eq ?_
    rw [← div_pow, show 2 * l / (l / 8) = 16 by field_simp; ring]
  · refine (measure_mono (inter_subset_inter_right _
      (preimage_invStereo_closedBall_subset z hrl))).trans ?_
    rw [← hl]
    exact (confVolume_mem_Icc_of_subset hball
      (inter_subset_right.trans (Metric.closedBall_subset_closedBall hρ))).2
  · refine le_trans (le_of_eq ?_) ((confVolume_mem_Icc_of_subset hball
      (Metric.closedBall_subset_closedBall (by linarith : r / l / 2 ≤ δ))).1.trans
        (measure_mono hhalf))
    rw [show 2 * (r / l) = 4 * (r / l / 2) by ring,
      volume_closedBall_mul z (by norm_num) (by positivity : (0 : ℝ) ≤ r / l / 2), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow, ← hl, show l / 8 * 4 = l / 2 by ring]

/-- The measure theoretic boundary is preserved by the stereographic projection. -/
theorem preimage_essentialBoundary_invStereo (hd : 1 ≤ d) {A : Set (Sph d)}
    (hA : MeasurableSet A) :
    invStereo d ⁻¹' TauCeti.essentialBoundary (normSphereMeasure d) A =
      TauCeti.essentialBoundary volume (invStereo d ⁻¹' A) := by
  ext z
  set x := invStereo d z with hx
  have hzero {E : Set (Sph d)} (hE : MeasurableSet E) :
      TauCeti.HasDensityAt (normSphereMeasure d) E x 0 ↔
        TauCeti.HasDensityAt volume (invStereo d ⁻¹' E) z 0 :=
    ⟨hasDensityAt_zero_preimage_invStereo hd hE, hasDensityAt_zero_of_preimage_invStereo hd hE⟩
  -- density `1` is density `0` of the complement
  have hpos : ∀ᶠ r in 𝓝[>] 0, normSphereMeasure d (Metric.closedBall x r) ≠ 0 ∧
      normSphereMeasure d (Metric.closedBall x r) ≠ (⊤ : ℝ≥0∞) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    refine ⟨?_, measure_ne_top _ _⟩
    obtain ⟨δ, hδ, hball⟩ := exists_confFactor_mem_closedBall z
    have hl0 : 0 < confFactor z := confFactor_pos z
    set s := min δ (r / (2 * confFactor z)) with hs
    have hs0 : 0 < s := lt_min hδ (by positivity)
    have hsub : Metric.closedBall z s ⊆ invStereo d ⁻¹' Metric.closedBall x r := by
      refine (closedBall_subset_preimage_invStereo hball (min_le_left _ _)).trans
        (preimage_mono (Metric.closedBall_subset_closedBall ?_))
      have := min_le_right δ (r / (2 * confFactor z))
      rw [← hs, le_div_iff₀ (by positivity)] at this
      linarith
    have hν0 : confVolume d (Metric.closedBall z s) ≠ 0 := by
      refine (lt_of_lt_of_le ?_ (confVolume_mem_Icc_of_subset hball
        (Metric.closedBall_subset_closedBall (min_le_left _ _))).1).ne'
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne'
        (Metric.measure_closedBall_pos volume z hs0).ne'
    rw [normSphereMeasure_eq_confVolume hd measurableSet_closedBall]
    exact mul_ne_zero (ofReal_inv_sphereArea_ne_zero d) fun h0 ↦ hν0 (measure_mono_null hsub h0)
  have hpos' : ∀ᶠ r in 𝓝[>] 0, volume (Metric.closedBall z r) ≠ 0 ∧
      volume (Metric.closedBall z r) ≠ (⊤ : ℝ≥0∞) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact ⟨(Metric.measure_closedBall_pos volume z hr).ne', measure_closedBall_lt_top.ne⟩
  have hone : TauCeti.HasDensityAt (normSphereMeasure d) A x 1 ↔
      TauCeti.HasDensityAt volume (invStereo d ⁻¹' A) z 1 := by
    rw [← TauCeti.hasDensityAt_compl_zero_iff hA.nullMeasurableSet hpos,
      ← TauCeti.hasDensityAt_compl_zero_iff
        (hA.preimage continuous_invStereo.measurable).nullMeasurableSet hpos',
      ← preimage_compl]
    exact hzero hA.compl
  simp only [mem_preimage, TauCeti.mem_essentialBoundary, TauCeti.mem_essentialInterior,
    TauCeti.mem_essentialExterior, ← hx, hone, hzero hA]

end LinearStatistics
