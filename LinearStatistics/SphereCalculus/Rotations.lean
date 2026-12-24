/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.SphereCalculus.Prelim

/-!
# Averages over rotations close to the identity

The definition of the regularization on the sphere and the auxiliary facts about the law of the
random rotation for `LinearStatistics.SphereCalculus`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace LinearStatistics

variable {d : ℕ}

/-- A smooth weight on the rotations, supported in the ball of radius `1/(n+1)` about the
identity. -/
def rotBump (d n : ℕ) : ContDiffBump (1 : Amb d →L[ℝ] Amb d) :=
  ⟨1 / (2 * (n + 1)), 1 / (n + 1), by positivity, by
    apply one_div_lt_one_div_of_lt <;> [positivity; linarith [n.cast_nonneg (α := ℝ)]]⟩

/-- The regularization `f_n(x) = ∫ w_n(ν) f(ν⁻¹ x) dν / ∫ w_n(ν) dν`. -/
def sphereRegularize (f : Sph d → ℝ) (n : ℕ) (x : Sph d) : ℝ :=
  (∫ ν : Rot d, rotBump d n (ν : Amb d →L[ℝ] Amb d) ∂haarRot d)⁻¹ *
    ∫ ν : Rot d, rotBump d n (ν : Amb d →L[ℝ] Amb d) * f (ν⁻¹ • x) ∂haarRot d

/-- The weight `w_n(ν) / ∫ w_n`. -/
def rotWeight (d n : ℕ) (ν : Rot d) : ℝ :=
  (∫ ν : Rot d, rotBump d n (ν : Amb d →L[ℝ] Amb d) ∂haarRot d)⁻¹ *
    rotBump d n (ν : Amb d →L[ℝ] Amb d)

/-- The law with density `rotWeight` with respect to the Haar measure. -/
def rotLaw (d n : ℕ) : Measure (Rot d) :=
  (haarRot d).withDensity fun ν ↦ ENNReal.ofReal (rotWeight d n ν)

/-- The weight is continuous on the rotations. -/
theorem continuous_rotBump_coe (d n : ℕ) :
    Continuous fun ν : Rot d ↦ rotBump d n (ν : Amb d →L[ℝ] Amb d) :=
  (rotBump d n).continuous.comp continuous_subtypeVal

/-- The weight is integrable. -/
theorem integrable_rotBump (d n : ℕ) :
    Integrable (fun ν : Rot d ↦ rotBump d n (ν : Amb d →L[ℝ] Amb d)) (haarRot d) :=
  (continuous_rotBump_coe d n).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The integral of the weight is positive. -/
theorem integral_rotBump_pos (d n : ℕ) :
    0 < ∫ ν : Rot d, rotBump d n (ν : Amb d →L[ℝ] Amb d) ∂haarRot d := by
  refine (continuous_rotBump_coe d n).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) (fun _ ↦ (rotBump d n).nonneg) (x := 1) ?_
  refine ((rotBump d n).pos_of_mem_ball ?_).ne'
  exact Metric.mem_ball_self (rotBump d n).rOut_pos

/-- The normalized weight is continuous. -/
theorem continuous_rotWeight (d n : ℕ) : Continuous (rotWeight d n) :=
  continuous_const.mul (continuous_rotBump_coe d n)

/-- The normalized weight is nonnegative. -/
theorem rotWeight_nonneg (d n : ℕ) (ν : Rot d) : 0 ≤ rotWeight d n ν :=
  mul_nonneg (inv_nonneg.2 (integral_rotBump_pos d n).le) (rotBump d n).nonneg

/-- The law of the random rotation is a probability measure. -/
instance isProbabilityMeasure_rotLaw (d n : ℕ) : IsProbabilityMeasure (rotLaw d n) := by
  refine ⟨?_⟩
  have hi : Integrable (rotWeight d n) (haarRot d) := (integrable_rotBump d n).const_mul _
  rw [rotLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (rotWeight_nonneg d n))]
  unfold rotWeight
  rw [integral_const_mul, inv_mul_cancel₀ (integral_rotBump_pos d n).ne', ENNReal.ofReal_one]

/-- Integrals against the law of the random rotation. -/
theorem integral_rotLaw (n : ℕ) (u : Rot d → ℝ) :
    ∫ ν, u ν ∂rotLaw d n = ∫ ν, rotWeight d n ν * u ν ∂haarRot d := by
  rw [rotLaw, integral_withDensity_eq_integral_toReal_smul
    (continuous_rotWeight d n).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun ν ↦ ?_)
  simp only [ENNReal.toReal_ofReal (rotWeight_nonneg d n ν), smul_eq_mul]

/-- Haar integrable functions are integrable for the law. -/
theorem integrable_rotLaw {u : Rot d → ℝ} (hu : Integrable u (haarRot d)) (n : ℕ) :
    Integrable u (rotLaw d n) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_rotWeight d n).continuousOn
  rw [rotLaw, integrable_withDensity_iff (continuous_rotWeight d n).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (rotWeight_nonneg d n _)]
  exact hu.mul_bdd (continuous_rotWeight d n).aestronglyMeasurable
    (Eventually.of_forall fun ν ↦ hC ν (mem_univ ν))

/-- The regularization as an integral against the law. -/
theorem sphereRegularize_eq (f : Sph d → ℝ) (n : ℕ) (x : Sph d) :
    sphereRegularize f n x = ∫ ν, f (ν⁻¹ • x) ∂rotLaw d n := by
  rw [integral_rotLaw, sphereRegularize, ← integral_const_mul]
  simp only [rotWeight, mul_assoc]

/-- A rotation is undone by its inverse. -/
theorem inv_smul_smul_rot (ν : Rot d) (x : Sph d) : ν⁻¹ • ν • x = x := by
  rw [← mul_smul, inv_mul_cancel, one_smul]

/-- The inverse of a rotation is undone by the rotation. -/
theorem smul_inv_smul_rot (ν : Rot d) (x : Sph d) : ν • ν⁻¹ • x = x := by
  rw [← mul_smul, mul_inv_cancel, one_smul]

/-- The action of the inverse is jointly continuous. -/
theorem continuous_inv_smul :
    Continuous fun q : Rot d × Sph d ↦ q.1⁻¹ • q.2 :=
  continuous_smul.comp ((continuous_fst.inv).prodMk continuous_snd)

/-- The law of `ν⁻¹ x` is the surface measure. -/
theorem map_inv_smul_haarRot (x : Sph d) :
    (haarRot d).map (fun ν : Rot d ↦ ν⁻¹ • x) = normSphereMeasure d := by
  have := TauCeti.isInvInvariant_haarProb (Rot d)
  have h1 : Continuous fun g : Rot d ↦ g • x := by fun_prop
  have h2 : (fun ν : Rot d ↦ ν⁻¹ • x) = (fun g : Rot d ↦ g • x) ∘ Inv.inv := rfl
  rw [h2, ← Measure.map_map h1.measurable measurable_inv]
  have h3 : (haarRot d).map Inv.inv = haarRot d := Measure.map_inv_eq_self _
  rw [h3, TauCeti.Probability.map_smul_haarProb, TauCeti.Probability.uniformSphereMeasure_def]
  rfl

/-- An integrable function of `ν⁻¹ x` is integrable in `ν`. -/
theorem integrable_inv_smul {f : Sph d → ℝ} (hf : Integrable f (normSphereMeasure d))
    (x : Sph d) : Integrable (fun ν : Rot d ↦ f (ν⁻¹ • x)) (haarRot d) := by
  rw [← map_inv_smul_haarRot x] at hf
  exact hf.comp_measurable
    (continuous_inv_smul.comp (continuous_id.prodMk continuous_const)).measurable

/-- Functions equal a.e. on the sphere give functions equal a.e. on the rotations. -/
theorem ae_eq_inv_smul {f g : Sph d → ℝ} (h : f =ᵐ[normSphereMeasure d] g) (x : Sph d) :
    (fun ν : Rot d ↦ f (ν⁻¹ • x)) =ᵐ[haarRot d] fun ν ↦ g (ν⁻¹ • x) := by
  rw [← map_inv_smul_haarRot x] at h
  exact ae_of_ae_map
    (continuous_inv_smul.comp (continuous_id.prodMk continuous_const)).measurable.aemeasurable h

/-- The regularization depends only on the class of the function. -/
theorem sphereRegularize_congr {f g : Sph d → ℝ} (h : f =ᵐ[normSphereMeasure d] g)
    (n : ℕ) : sphereRegularize f n = sphereRegularize g n := by
  funext x
  rw [sphereRegularize, sphereRegularize]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_eq_inv_smul h x] with ν hν
  rw [hν]

/-- The orthogonal map as a map of the ambient space has norm at most one. -/
theorem norm_coe_rot_le (μ : Rot d) : ‖(μ : Amb d →L[ℝ] Amb d)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul, Unitary.norm_map]

/-- An average of a `C¹` function with compact support composed with contractions is `C¹`. -/
theorem contDiff_integral_comp_clm {α V : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] [SecondCountableTopology α] {ν : Measure α}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {b : V → ℝ} (hbs : ContDiff ℝ 1 b) (hbc : HasCompactSupport b)
    {R : α → V →L[ℝ] V} (hRc : Continuous R) (hRn : ∀ μ, ‖R μ‖ ≤ 1)
    {k : α → ℝ} (hk : Integrable k ν) :
    ContDiff ℝ 1 fun A : V ↦ ∫ μ, b (R μ A) * k μ ∂ν := by
  have hbd : Continuous (fderiv ℝ b) := hbs.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (hbc.fderiv ℝ).exists_bound_of_continuous hbd
  obtain ⟨M, hM⟩ := hbc.exists_bound_of_continuous hbs.continuous
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hcomp : ∀ A : V, Continuous fun μ ↦ R μ A := fun A ↦ hRc.clm_apply continuous_const
  have hmeas : ∀ A : V, AEStronglyMeasurable (fun μ ↦ k μ • (fderiv ℝ b (R μ A)).comp (R μ)) ν :=
    fun A ↦ hk.aestronglyMeasurable.smul
      ((hbd.comp (hcomp A)).clm_comp hRc).aestronglyMeasurable
  have hbound : ∀ (A : V) μ, ‖k μ • (fderiv ℝ b (R μ A)).comp (R μ)‖ ≤ C * ‖k μ‖ := by
    intro A μ
    rw [norm_smul, mul_comm C]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul (hC _) (hRn μ) (norm_nonneg _) hC0).trans_eq (mul_one C)
  have hderiv : ∀ A : V, HasFDerivAt (fun A : V ↦ ∫ μ, b (R μ A) * k μ ∂ν)
      (∫ μ, k μ • (fderiv ℝ b (R μ A)).comp (R μ) ∂ν) A := by
    intro A
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun A μ ↦ k μ • (fderiv ℝ b (R μ A)).comp (R μ))
      (bound := fun μ ↦ C * ‖k μ‖) univ_mem (Eventually.of_forall fun B ↦ ?_) ?_
      (hmeas A) (Eventually.of_forall fun μ B _ ↦ hbound B μ) (hk.norm.const_mul C)
      (Eventually.of_forall fun μ B _ ↦ ?_)
    · exact (hbs.continuous.comp (hcomp B)).aestronglyMeasurable.mul hk.aestronglyMeasurable
    · exact hk.bdd_mul (hbs.continuous.comp (hcomp A)).aestronglyMeasurable
        (Eventually.of_forall fun μ ↦ hM _)
    · exact ((hbs.differentiable one_ne_zero _).hasFDerivAt.comp B (R μ).hasFDerivAt).mul_const
        (k μ)
  refine contDiff_one_iff_hasFDerivAt.2
    ⟨fun A ↦ ∫ μ, k μ • (fderiv ℝ b (R μ A)).comp (R μ) ∂ν, ?_, hderiv⟩
  refine continuous_of_dominated (bound := fun μ ↦ C * ‖k μ‖) hmeas
    (fun A ↦ Eventually.of_forall (hbound A)) (hk.norm.const_mul C)
    (Eventually.of_forall fun μ ↦ ?_)
  exact ((hbd.comp (R μ).continuous).clm_comp continuous_const).const_smul (k μ)

/-- The average of the smooth weight composed on the right with rotations is `C¹`. -/
theorem contDiff_integral_rotBump (n : ℕ) {k : Rot d → ℝ} (hk : Integrable k (haarRot d)) :
    ContDiff ℝ 1 fun A : Amb d →L[ℝ] Amb d ↦
      ∫ μ : Rot d, rotBump d n (A.comp (μ : Amb d →L[ℝ] Amb d)) * k μ ∂haarRot d :=
  contDiff_integral_comp_clm (V := Amb d →L[ℝ] Amb d) (rotBump d n).contDiff
    (rotBump d n).hasCompactSupport
    (R := fun μ : Rot d ↦
      (ContinuousLinearMap.compL ℝ (Amb d) (Amb d) (Amb d)).flip (μ : Amb d →L[ℝ] Amb d))
    ((ContinuousLinearMap.compL ℝ (Amb d) (Amb d) (Amb d)).flip.continuous.comp
      continuous_subtypeVal)
    (fun μ ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by
      rw [one_mul]
      exact (A.opNorm_comp_le _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (norm_coe_rot_le μ))) hk

/-- The reflection in the line of `p`, as a continuous linear map. -/
def lineReflection (p : Amb d) : Amb d →L[ℝ] Amb d :=
  (2 * (‖p‖ ^ 2)⁻¹) • (innerSL ℝ p).smulRight p - ContinuousLinearMap.id ℝ (Amb d)

/-- The formula is the reflection in the line. -/
theorem lineReflection_eq (p : Amb d) :
    lineReflection p =
      (Unitary.linearIsometryEquiv.symm (ℝ ∙ p).reflection : Amb d →L[ℝ] Amb d) := by
  ext1 v
  change _ = (ℝ ∙ p).reflection v
  rw [Submodule.reflection_apply, Submodule.starProjection_singleton]
  change (2 * (‖p‖ ^ 2)⁻¹) • (⟪p, v⟫_ℝ • p) - v = 2 • ((⟪p, v⟫_ℝ / ‖p‖ ^ 2) • p) - v
  module

/-- The reflection in the line of `x + y` sends `y` to `x`. -/
theorem lineReflection_add {x y : Amb d} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : x + y ≠ 0) : lineReflection (x + y) y = x := by
  have h1 : ‖x + y‖ ^ 2 = 2 * ⟪x + y, y⟫_ℝ := by
    rw [norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq, hx, hy]
    ring
  have h2 : ⟪x + y, y⟫_ℝ ≠ 0 := by
    intro h0
    rw [h0, mul_zero, sq_eq_zero_iff, norm_eq_zero] at h1
    exact h h1
  have h3 : 2 * (‖x + y‖ ^ 2)⁻¹ * ⟪x + y, y⟫_ℝ = 1 := by
    rw [h1]
    field_simp
  change (2 * (‖x + y‖ ^ 2)⁻¹) • (⟪x + y, y⟫_ℝ • (x + y)) - y = x
  rw [smul_smul, h3, one_smul, add_sub_cancel_right]

/-- The reflection depends smoothly on the line. -/
theorem contDiffAt_lineReflection {p : Amb d → Amb d} {z : Amb d} (hp : ContDiffAt ℝ 1 p z)
    (h : p z ≠ 0) : ContDiffAt ℝ 1 (fun z ↦ lineReflection (p z)) z := by
  have h1 : ContDiffAt ℝ 1 (fun z ↦ 2 * (‖p z‖ ^ 2)⁻¹) z :=
    contDiffAt_const.mul ((hp.norm_sq ℝ).inv (pow_ne_zero 2 (norm_ne_zero_iff.2 h)))
  have hl : ContDiffAt ℝ 1 (fun z ↦ (innerSL ℝ (p z), p z)) z :=
    ((innerSL ℝ).contDiff.contDiffAt.comp z hp).prodMk hp
  have hb : ContDiff ℝ 1 fun q : (Amb d →L[ℝ] ℝ) × Amb d ↦ q.1.smulRight q.2 :=
    isBoundedBilinearMap_smulRight.contDiff
  have h2 : ContDiffAt ℝ 1 (fun z ↦ (innerSL ℝ (p z)).smulRight (p z)) z :=
    hb.contDiffAt.comp z hl
  exact (h1.smul h2).sub contDiffAt_const

/-- Invariance of the lower integral under rotations. -/
theorem lintegral_comp_rot (ν : Rot d) {F : Sph d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (ν • x) ∂normSphereMeasure d = ∫⁻ x, F x ∂normSphereMeasure d :=
  (measurePreserving_smul ν).lintegral_comp hF

/-- Invariance of the integral under rotations. -/
theorem integral_comp_rot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ν : Rot d)
    (u : Sph d → E) :
    ∫ x, u (ν • x) ∂normSphereMeasure d = ∫ x, u x ∂normSphereMeasure d := by
  have h : Continuous fun x : Sph d ↦ ν • x :=
    continuous_smul.comp (continuous_const.prodMk continuous_id)
  have hinj : Function.Injective fun x : Sph d ↦ ν • x :=
    Function.LeftInverse.injective (g := fun x ↦ ν⁻¹ • x) (inv_smul_smul_rot ν)
  exact (measurePreserving_smul ν).integral_comp (h.isClosedEmbedding hinj).measurableEmbedding u

/-- A rotation close to the identity moves the points of the sphere little. -/
theorem dist_inv_smul_le (ν : Rot d) (x : Sph d) :
    dist (ν⁻¹ • x) x ≤ ‖(ν : Amb d →L[ℝ] Amb d) - 1‖ := by
  set y := ν⁻¹ • x
  have hx : x = ν • y := (smul_inv_smul_rot ν x).symm
  rw [dist_comm, Subtype.dist_eq, dist_eq_norm, hx]
  change ‖(ν : Amb d →L[ℝ] Amb d) y - y‖ ≤ _
  exact ((ν : Amb d →L[ℝ] Amb d) - 1).le_of_opNorm_le le_rfl (y : Amb d) |>.trans_eq
    (by rw [norm_coe_sph, mul_one])

/-- The random rotation is close to the identity. -/
theorem ae_rotLaw_norm_sub_one_lt (d n : ℕ) :
    ∀ᵐ ν : Rot d ∂rotLaw d n, ‖(ν : Amb d →L[ℝ] Amb d) - 1‖ < 1 / (n + 1) := by
  rw [rotLaw, ae_withDensity_iff (continuous_rotWeight d n).measurable.ennreal_ofReal]
  refine Eventually.of_forall fun ν hν ↦ ?_
  have h : (ν : Amb d →L[ℝ] Amb d) ∈ Function.support (rotBump d n) := by
    intro h0
    exact hν (by simp [rotWeight, h0])
  rw [(rotBump d n).support_eq, Metric.mem_ball, dist_eq_norm] at h
  exact h

/-- Rotations are continuous in `L¹`. -/
theorem exists_forall_lintegral_inv_smul_sub_le {g : Sph d → ℝ}
    (hg : Integrable g (normSphereMeasure d)) (hgm : Measurable g) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ δ > 0, ∀ ν : Rot d, ‖(ν : Amb d →L[ℝ] Amb d) - 1‖ < δ →
      ∫⁻ x, ‖g (ν⁻¹ • x) - g x‖ₑ ∂normSphereMeasure d ≤ ε := by
  have h3 : ε / 3 ≠ 0 := (ENNReal.div_pos hε ENNReal.ofNat_ne_top).ne'
  obtain ⟨h, hh, -⟩ := hg.exists_boundedContinuous_lintegral_sub_le h3
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε / 3 := by
    obtain ⟨r, -, hr0, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 (pos_iff_ne_zero.2 h3)
    exact ⟨r, ENNReal.ofReal_pos.1 hr0, hr.le⟩
  have hu : UniformContinuous h := CompactSpace.uniformContinuous_of_continuous h.continuous
  obtain ⟨δ, hδ, hδh⟩ := Metric.uniformContinuous_iff.1 hu r hr0
  refine ⟨δ, hδ, fun ν hν ↦ ?_⟩
  have hsm : Measurable fun x : Sph d ↦ ν⁻¹ • x :=
    (continuous_smul.comp (continuous_const.prodMk continuous_id)).measurable
  have hdm : Measurable fun x ↦ ‖g x - h x‖ₑ := (hgm.sub h.continuous.measurable).eNorm
  have hmid : ∫⁻ x, ‖h (ν⁻¹ • x) - h x‖ₑ ∂normSphereMeasure d ≤ ε / 3 := by
    refine (lintegral_mono (g := fun _ ↦ ε / 3) fun x ↦ ?_).trans (by simp)
    have := hδh ((dist_inv_smul_le ν x).trans_lt hν)
    rw [← ofReal_norm, ← dist_eq_norm]
    exact (ENNReal.ofReal_le_ofReal this.le).trans hr
  have h1 : ∫⁻ x, ‖g (ν⁻¹ • x) - h (ν⁻¹ • x)‖ₑ ∂normSphereMeasure d ≤ ε / 3 :=
    (lintegral_comp_rot ν⁻¹ hdm).trans_le hh
  have h2 : ∫⁻ x, ‖h x - g x‖ₑ ∂normSphereMeasure d ≤ ε / 3 := by
    refine le_of_eq_of_le (lintegral_congr fun x ↦ ?_) hh
    rw [← eNorm_neg, neg_sub]
  have hm1 : Measurable fun x ↦ ‖g (ν⁻¹ • x) - h (ν⁻¹ • x)‖ₑ := hdm.comp hsm
  have hm2 : Measurable fun x ↦ ‖h (ν⁻¹ • x) - h x‖ₑ :=
    ((h.continuous.measurable.comp hsm).sub h.continuous.measurable).eNorm
  calc ∫⁻ x, ‖g (ν⁻¹ • x) - g x‖ₑ ∂normSphereMeasure d
      ≤ ∫⁻ x, ‖g (ν⁻¹ • x) - h (ν⁻¹ • x)‖ₑ + ‖h (ν⁻¹ • x) - h x‖ₑ + ‖h x - g x‖ₑ
          ∂normSphereMeasure d := by
        refine lintegral_mono fun x ↦ ?_
        refine le_of_eq_of_le ?_
          ((eNorm_add_le _ _).trans (add_le_add_left (eNorm_add_le _ _) _))
        rw [sub_add_sub_cancel, sub_add_sub_cancel]
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by
        rw [lintegral_add_left (f := fun x ↦ _ + _) (hm1.add hm2), lintegral_add_left hm1]
        exact add_le_add (add_le_add h1 hmid) h2
    _ = ε := ENNReal.add_thirds ε

/-- Jensen's inequality for a power of an integral against a probability measure. -/
theorem rpow_lintegral_le {α : Type*} [MeasurableSpace α] {κ : Measure α}
    [IsProbabilityMeasure κ] {a : α → ℝ≥0∞} (ha : AEMeasurable a κ) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, a x ∂κ) ^ p ≤ ∫⁻ x, a x ^ p ∂κ := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp
  have hpq := Real.HolderConjugate.conjExponent hp'
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq κ hpq ha (g := fun _ ↦ 1) aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one, measure_univ] at h
  refine (ENNReal.rpow_le_rpow h (zero_le_one.trans hp)).trans_eq ?_
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (zero_lt_one.trans hp').ne', ENNReal.rpow_one]

/-- Jensen's inequality for the norm of an integral. -/
theorem eNorm_integral_rpow_le {α E : Type*} [MeasurableSpace α] {κ : Measure α}
    [IsProbabilityMeasure κ] [NormedAddCommGroup E] [NormedSpace ℝ E] {u : α → E}
    (hu : AEStronglyMeasurable u κ) {p : ℝ} (hp : 1 ≤ p) :
    ‖∫ x, u x ∂κ‖ₑ ^ p ≤ ∫⁻ x, ‖u x‖ₑ ^ p ∂κ :=
  (ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) (zero_le_one.trans hp)).trans
    (rpow_lintegral_le hu.eNorm hp)

/-- The field `ν⁻¹ φ (ν z)`. -/
def conjField (ν : Rot d) (φ : Amb d → Amb d) (z : Amb d) : Amb d :=
  (Unitary.linearIsometryEquiv ν).symm (φ (Unitary.linearIsometryEquiv ν z))

/-- The conjugate of a smooth field is smooth. -/
theorem contDiff_conjField (ν : Rot d) {φ : Amb d → Amb d} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (conjField ν φ) :=
  (Unitary.linearIsometryEquiv ν).symm.toContinuousLinearEquiv.contDiff.comp
    (hφ.comp (Unitary.linearIsometryEquiv ν).toContinuousLinearEquiv.contDiff)

/-- The action of a rotation on the sphere. -/
theorem coe_smul_rot (ν : Rot d) (x : Sph d) :
    ((ν • x : Sph d) : Amb d) = Unitary.linearIsometryEquiv ν x := rfl

/-- The inner product with the conjugate field. -/
theorem inner_conjField (ν : Rot d) (φ : Amb d → Amb d) (w : Amb d) (y : Sph d) :
    ⟪w, conjField ν φ y⟫_ℝ = ⟪Unitary.linearIsometryEquiv ν w, φ (ν • y : Sph d)⟫_ℝ := by
  rw [conjField, coe_smul_rot,
    ← (Unitary.linearIsometryEquiv ν).inner_map_map w, LinearIsometryEquiv.apply_symm_apply]

/-- The conjugate of a tangent field is tangent. -/
theorem isTangent_conjField (ν : Rot d) {φ : Amb d → Amb d} (ht : IsTangent φ) :
    IsTangent (conjField ν φ) := by
  intro y
  rw [real_inner_comm, inner_conjField, ← coe_smul_rot, real_inner_comm]
  exact ht (ν • y)

/-- The conjugation preserves the bound of the norm. -/
theorem norm_conjField_le (ν : Rot d) {φ : Amb d → Amb d} (h1 : ∀ x : Sph d, ‖φ x‖ ≤ 1)
    (x : Sph d) : ‖conjField ν φ x‖ ≤ 1 := by
  rw [conjField, LinearIsometryEquiv.norm_map, ← coe_smul_rot]
  exact h1 (ν • x)

/-- The divergence commutes with the conjugation. -/
theorem sphereDiv_conjField (ν : Rot d) {φ : Amb d → Amb d} (hφ : ContDiff ℝ ∞ φ)
    (y : Sph d) : sphereDiv (conjField ν φ) y = sphereDiv φ (ν • y) := by
  set e := (Unitary.linearIsometryEquiv ν).toContinuousLinearEquiv
  have hφ1 : Differentiable ℝ φ := (hφ.of_le (m := 1) (by exact_mod_cast le_top)).differentiable
    one_ne_zero
  have hd' : HasFDerivAt (conjField ν φ)
      ((e.symm : Amb d →L[ℝ] Amb d).comp
        ((fderiv ℝ φ (e y)).comp (e : Amb d →L[ℝ] Amb d))) (y : Amb d) :=
    (e.symm : Amb d →L[ℝ] Amb d).hasFDerivAt.comp (y : Amb d)
      ((hφ1 (e y)).hasFDerivAt.comp (y : Amb d) e.hasFDerivAt)
  have hy : ((ν • y : Sph d) : Amb d) = e y := rfl
  have htr : LinearMap.trace ℝ (Amb d) (((e.symm : Amb d →L[ℝ] Amb d).comp
        ((fderiv ℝ φ (e y)).comp (e : Amb d →L[ℝ] Amb d)) : Amb d →L[ℝ] Amb d) :
          Amb d →ₗ[ℝ] Amb d) =
      LinearMap.trace ℝ (Amb d) (fderiv ℝ φ (e y) : Amb d →ₗ[ℝ] Amb d) := by
    exact LinearMap.trace_conj' (fderiv ℝ φ (e y) : Amb d →ₗ[ℝ] Amb d) e.symm.toLinearEquiv
  rw [sphereDiv, sphereDiv, divergence, divergence, hd'.fderiv, htr, hy]
  congr 1
  change ⟪(Unitary.linearIsometryEquiv ν).symm (fderiv ℝ φ (e y) (e y)), (y : Amb d)⟫_ℝ =
    ⟪fderiv ℝ φ (e y) (e y), e y⟫_ℝ
  rw [← (Unitary.linearIsometryEquiv ν).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Joint measurability of `g(ν⁻¹ x)`. -/
theorem measurable_inv_smul_comp {β : Type*} [MeasurableSpace β] {g : Sph d → β}
    (hg : Measurable g) : Measurable fun q : Rot d × Sph d ↦ g (q.1⁻¹ • q.2) :=
  hg.comp continuous_inv_smul.measurable

/-- Joint integrability of `g(ν⁻¹ x)`. -/
theorem integrable_prod_inv_smul {E : Type*} [NormedAddCommGroup E] {g : Sph d → E}
    (hg : Integrable g (normSphereMeasure d)) (hgm : StronglyMeasurable g) (n : ℕ) :
    Integrable (fun q : Rot d × Sph d ↦ g (q.1⁻¹ • q.2))
      ((rotLaw d n).prod (normSphereMeasure d)) := by
  have hm : StronglyMeasurable fun q : Rot d × Sph d ↦ g (q.1⁻¹ • q.2) :=
    hgm.comp_measurable continuous_inv_smul.measurable
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change ∫⁻ q, ‖g (q.1⁻¹ • q.2)‖ₑ ∂(rotLaw d n).prod (normSphereMeasure d) < ⊤
  rw [lintegral_prod _ hm.eNorm.aemeasurable]
  have h : ∀ ν : Rot d, ∫⁻ x, ‖g (ν⁻¹ • x)‖ₑ ∂normSphereMeasure d =
      ∫⁻ x, ‖g x‖ₑ ∂normSphereMeasure d := fun ν ↦
    lintegral_comp_rot ν⁻¹ hgm.eNorm
  simp only [h, lintegral_const, measure_univ, mul_one]
  exact hg.2

/-- Joint integrability of `g(ν⁻¹ x) div φ(x)`. -/
theorem integrable_prod_mul_sphereDiv {g : Sph d → ℝ}
    (hg : Integrable g (normSphereMeasure d)) (hgm : StronglyMeasurable g) (n : ℕ)
    {φ : Amb d → Amb d} (hφ : ContDiff ℝ ∞ φ) :
    Integrable (fun q : Rot d × Sph d ↦ g (q.1⁻¹ • q.2) * sphereDiv φ q.2)
      ((rotLaw d n).prod (normSphereMeasure d)) := by
  have hc := continuous_sphereDiv (d := d) (hφ.of_le (m := 1) (by exact_mod_cast le_top))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact (integrable_prod_inv_smul hg hgm n).mul_bdd
    (hc.comp continuous_snd).aestronglyMeasurable
    (Eventually.of_forall fun q ↦ hC q.2 (mem_univ _))

/-- The integral of the regularization against a divergence. -/
theorem integral_sphereRegularize_mul_sphereDiv {g : Sph d → ℝ}
    (hg : Integrable g (normSphereMeasure d)) (hgm : StronglyMeasurable g) (n : ℕ)
    {φ : Amb d → Amb d} (hφ : ContDiff ℝ ∞ φ) :
    ∫ x, sphereRegularize g n x * sphereDiv φ x ∂normSphereMeasure d =
      ∫ ν : Rot d, ∫ y, g y * sphereDiv (conjField ν φ) y ∂normSphereMeasure d ∂rotLaw d n := by
  have h := integrable_prod_mul_sphereDiv hg hgm n hφ
  simp only [sphereRegularize_eq, ← integral_mul_const]
  rw [← integral_integral_swap h]
  refine integral_congr_ae (Eventually.of_forall fun ν ↦ ?_)
  refine (integral_comp_rot ν (fun x ↦ g (ν⁻¹ • x) * sphereDiv φ x)).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [inv_smul_smul_rot, sphereDiv_conjField ν hφ]

end LinearStatistics
