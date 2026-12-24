/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.SphereGeometry
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Calculus on the sphere: the extension of degree `0`

The functions of class `C¹` on the sphere and their gradient, defined through the extension
`f(z/|z|)`, and the facts that `LinearStatistics.SphereCalculus` needs: the integral over the sphere
of the divergence of a field homogeneous of degree `0` and normal to the radius vanishes, the radial
projection, and the tangent part of a field.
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

/-- On the sphere the extension is the function. -/
theorem homExt_coe (f : Sph d → ℝ) (x : Sph d) : homExt f x = f x := by
  have hx : ‖(x : Amb d)‖ = 1 := by simp
  have h0 : (x : Amb d) ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)
  rw [homExt, dite_eq_right h0]
  congr 1
  exact Subtype.ext (by simp [hx])

/-- The extension is homogeneous of degree `0`. -/
theorem homExt_smul (f : Sph d → ℝ) {t : ℝ} (ht : 0 < t) (z : Amb d) :
    homExt f (t • z) = homExt f z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [homExt, homExt, dite_eq_right (smul_ne_zero ht.ne' hz), dite_eq_right hz]
  congr 1
  refine Subtype.ext ?_
  change ‖t • z‖⁻¹ • t • z = ‖z‖⁻¹ • z
  rw [norm_smul, Real.norm_of_nonneg ht.le, smul_smul]
  congr 1
  field_simp

/-- A `C¹` function has a differentiable extension. -/
theorem IsSphereC1.differentiableAt {f : Sph d → ℝ} (hf : IsSphereC1 f) {z : Amb d}
    (hz : z ≠ 0) : DifferentiableAt ℝ (homExt f) z :=
  (hf.differentiableOn one_ne_zero).differentiableAt (isOpen_compl_singleton.mem_nhds hz)

section Divergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The integral of the divergence of a `C¹` field with compact support vanishes. -/
theorem integral_divergence_eq_zero [MeasurableSpace E] [BorelSpace E] {Z : E → E}
    (hZ : ContDiff ℝ 1 Z) (hc : HasCompactSupport Z) : ∫ x, divergence Z x = 0 := by
  have h : Integrable (fderiv ℝ Z) :=
    (hZ.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hc.fderiv (𝕜 := ℝ))
  set T : (E →L[ℝ] E) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ))
  change ∫ x, T (fderiv ℝ Z x) = 0
  rw [T.integral_comp_comm h, TauCeti.integral_fderiv_eq_zero_of_hasCompactSupport hZ hc, map_zero]

/-- The divergence of a product. -/
theorem divergence_fun_smul {f : E → ℝ} {Y : E → E} {z : E} (hf : DifferentiableAt ℝ f z)
    (hY : DifferentiableAt ℝ Y z) :
    divergence (fun w ↦ f w • Y w) z = f z * divergence Y z + fderiv ℝ f z (Y z) := by
  unfold divergence
  rw [fderiv_fun_smul hf hY, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, smul_eq_mul]
  exact congrArg _ (LinearMap.trace_smulRight _ _)

/-- The divergence of a `C¹` field is continuous on an open set. -/
theorem continuousOn_divergence {Z : E → E} {s : Set E} (hs : IsOpen s)
    (hZ : ContDiffOn ℝ 1 Z s) : ContinuousOn (divergence Z) s :=
  (LinearMap.continuous_of_finiteDimensional
    ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ))).comp_continuousOn
      (hZ.continuousOn_fderiv_of_isOpen hs le_rfl)

/-- The divergence of a `C¹` field is continuous. -/
theorem continuous_divergence_of_contDiff {Z : E → E} (hZ : ContDiff ℝ 1 Z) :
    Continuous (divergence Z) :=
  continuousOn_univ.1 (continuousOn_divergence isOpen_univ hZ.contDiffOn)

end Divergence

/-- The divergence on the sphere of a `C¹` field is continuous. -/
theorem continuous_sphereDiv {φ : Amb d → Amb d} (hφ : ContDiff ℝ 1 φ) :
    Continuous (sphereDiv φ) := by
  have h1 : Continuous fun x : Sph d ↦ divergence φ x :=
    (continuousOn_divergence isOpen_univ hφ.contDiffOn).comp_continuous continuous_subtypeVal
      fun _ ↦ mem_univ _
  have h2 : Continuous fun x : Sph d ↦ fderiv ℝ φ x x :=
    ((hφ.continuous_fderiv one_ne_zero).comp continuous_subtypeVal).clm_apply
      continuous_subtypeVal
  exact h1.sub (h2.inner continuous_subtypeVal)

/-- Continuous functions on the sphere are integrable. -/
theorem integrable_sph {E : Type*} [NormedAddCommGroup E] {u : Sph d → E}
    (hu : Continuous u) : Integrable u (normSphereMeasure d) :=
  hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace u)

/-- The radial projection `z ↦ z / |z|`. -/
def radial (z : Amb d) : Amb d := ‖z‖⁻¹ • z

/-- The radial projection fixes the sphere. -/
theorem radial_coe (x : Sph d) : radial (x : Amb d) = x := by
  simp [radial]

/-- The radial projection is homogeneous of degree `0`. -/
theorem radial_smul {t : ℝ} (ht : 0 < t) (z : Amb d) : radial (t • z) = radial z := by
  rw [radial, radial, norm_smul, Real.norm_of_nonneg ht.le, smul_smul]
  congr 1
  rw [mul_inv, mul_right_comm, inv_mul_cancel₀ ht.ne', one_mul]

/-- The radial projection takes values in the sphere. -/
theorem radial_mem {z : Amb d} (hz : z ≠ 0) : radial z ∈ Metric.sphere (0 : Amb d) 1 := by
  simp [radial, norm_smul, hz]

/-- The radial projection is smooth away from the origin. -/
theorem contDiffAt_radial {n : ℕ∞ω} {z : Amb d} (hz : z ≠ 0) :
    ContDiffAt ℝ n radial z :=
  ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.2 hz)).smul contDiffAt_id

/-- The derivative of the radial projection at a point of the sphere. -/
theorem hasFDerivAt_radial (x : Sph d) :
    HasFDerivAt radial (ContinuousLinearMap.id ℝ (Amb d) -
      (innerSL ℝ (x : Amb d)).smulRight (x : Amb d)) x := by
  have h1 : HasFDerivAt (fun z : Amb d ↦ ‖z‖) (innerSL ℝ (x : Amb d)) x := by
    have h := (hasStrictFDerivAt_norm_sq (x : Amb d)).hasFDerivAt.sqrt
      (by rw [norm_eq_of_mem_sphere]; norm_num)
    simp only [Real.sqrt_sq (norm_nonneg _), norm_eq_of_mem_sphere] at h
    refine h.congr_fderiv ?_
    ext v
    simp
  have h2 : HasFDerivAt (fun z : Amb d ↦ ‖z‖⁻¹) (-innerSL ℝ (x : Amb d)) x := by
    have h := (hasDerivAt_inv (x := ‖(x : Amb d)‖)
      (by rw [norm_eq_of_mem_sphere]; exact one_ne_zero)).comp_hasFDerivAt (x : Amb d) h1
    refine h.congr_fderiv ?_
    simp
  refine (h2.smul (hasFDerivAt_id (x : Amb d))).congr_fderiv ?_
  ext v : 1
  simp [sub_eq_add_neg]

/-- A positive multiple of the surface measure gives the normalized one. -/
theorem integral_normSphere_eq_zero {u : Sph d → ℝ}
    (h : ∫ x, u x ∂sphereMeasure d = 0) : ∫ x, u x ∂normSphereMeasure d = 0 := by
  rw [normSphereMeasure, integral_smul_measure, h, smul_zero]

/-- A field that is homogeneous of degree `0` has a divergence homogeneous of degree `-1`. -/
private theorem divergence_smul_of_homogeneous {W : Amb d → Amb d}
    (hhom : ∀ t : ℝ, 0 < t → ∀ z, W (t • z) = W z) {t : ℝ} (ht : 0 < t) (z : Amb d) :
    divergence W (t • z) = t⁻¹ * divergence W z := by
  have h1 : (fun y ↦ W (t • y)) = W := funext (hhom t ht)
  have h2 : fderiv ℝ W z = t • fderiv ℝ W (t • z) := by
    conv_lhs => rw [← h1]
    exact fderiv_comp_smul t
  rw [divergence, divergence, h2, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul,
    inv_mul_cancel_left₀ ht.ne']

/-- A radial factor commutes with the divergence of a field normal to the radius. -/
private theorem divergence_comp_norm_sq_smul {χ : ℝ → ℝ} {W : Amb d → Amb d} {z : Amb d}
    (hχ : DifferentiableAt ℝ χ (‖z‖ ^ 2)) (hW : DifferentiableAt ℝ W z)
    (hperp : ⟪z, W z⟫_ℝ = 0) :
    divergence (fun y ↦ χ (‖y‖ ^ 2) • W y) z = χ (‖z‖ ^ 2) * divergence W z := by
  have hβ : HasFDerivAt (fun y : Amb d ↦ χ (‖y‖ ^ 2)) _ z :=
    hχ.hasDerivAt.comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  rw [divergence_fun_smul hβ.differentiableAt hW, hβ.fderiv]
  simp [hperp]

/-- The radial integral of a bump of `r²` about `r = 1` is positive. -/
private theorem integral_Ioi_pow_mul_bump_sq_pos (n : ℕ) (χ : ContDiffBump (1 : ℝ))
    (hχ : χ.rOut = 1 / 2) : 0 < ∫ r in Ioi (0 : ℝ), r ^ n * χ (r ^ 2) := by
  have hc : Continuous fun r : ℝ ↦ r ^ n * χ (r ^ 2) :=
    (continuous_pow _).mul (χ.continuous.comp (continuous_pow 2))
  have hsupp : HasCompactSupport fun r : ℝ ↦ r ^ n * χ (r ^ 2) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun r hr ↦ ?_
    have h4 : (4 : ℝ) ≤ r ^ 2 := by
      rw [mem_Icc, ← abs_le, not_le] at hr
      nlinarith [sq_abs r]
    have : χ (r ^ 2) = 0 := by
      refine χ.zero_of_le_dist ?_
      rw [Real.dist_eq, abs_of_nonneg (by linarith), hχ]
      linarith
    simp [this]
  rw [setIntegral_pos_iff_support_of_nonneg_ae _
    (hc.integrable_of_hasCompactSupport hsupp).integrableOn]
  · refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo (9 / 10 : ℝ) (11 / 10)) ?_)
    · rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.2 (by norm_num)
    intro r hr
    have hr0 : (0 : ℝ) < r := lt_trans (by norm_num) hr.1
    refine ⟨mul_ne_zero (pow_ne_zero _ hr0.ne') (χ.pos_of_mem_ball ?_).ne', hr0⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt, hχ]
    constructor <;> nlinarith [hr.1, hr.2]
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r (hr : 0 < r) ↦ ?_)
    exact mul_nonneg (pow_nonneg hr.le _) χ.nonneg

/-- The integral over the sphere of the divergence of a field homogeneous of degree `0` and
normal to the radius vanishes. -/
theorem integral_divergence_sphere_eq_zero {W : Amb d → Amb d} (hd : 1 ≤ d)
    (hW : ContDiffOn ℝ 1 W {0}ᶜ) (hhom : ∀ t : ℝ, 0 < t → ∀ z, W (t • z) = W z)
    (hperp : ∀ z, ⟪z, W z⟫_ℝ = 0) :
    ∫ x : Sph d, divergence W x ∂sphereMeasure d = 0 := by
  let χ : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  set β : Amb d → ℝ := fun z ↦ χ (‖z‖ ^ 2) with hβ
  have hβs : ContDiff ℝ 1 β := χ.contDiff.comp (contDiff_norm_sq ℝ)
  have hβ0 : β =ᶠ[𝓝 0] 0 := by
    have h : ∀ᶠ z : Amb d in 𝓝 0, ‖z‖ ^ 2 < 1 / 2 :=
      (continuous_norm.pow 2).continuousAt.eventually_lt continuousAt_const (by simp)
    filter_upwards [h] with z hz
    refine χ.zero_of_le_dist ?_
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
    change (1 / 2 : ℝ) ≤ 1 - ‖z‖ ^ 2
    linarith
  set Z : Amb d → Amb d := fun z ↦ β z • W z with hZdef
  have hZ : ContDiff ℝ 1 Z := by
    refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    by_cases hz : z = 0
    · subst hz
      refine (contDiffAt_const (c := (0 : Amb d))).congr_of_eventuallyEq ?_
      filter_upwards [hβ0] with y hy
      simp [hZdef, hy]
    · exact hβs.contDiffAt.smul (hW.contDiffAt (isOpen_compl_singleton.mem_nhds hz))
  have hZc : HasCompactSupport Z := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Amb d) 2) fun z hz ↦ ?_
    have h2 : 2 < ‖z‖ := by simpa using hz
    have : β z = 0 := by
      refine χ.zero_of_le_dist ?_
      have : (4 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      change (1 / 2 : ℝ) ≤ ‖z‖ ^ 2 - 1
      linarith
    simp [hZdef, this]
  have hdivZ : ∀ z, divergence Z z = β z * divergence W z := by
    intro z
    by_cases hz : z = 0
    · subst hz
      have h0 : Z =ᶠ[𝓝 0] fun _ ↦ 0 := by
        filter_upwards [hβ0] with y hy
        simp [hZdef, hy]
      rw [divergence, h0.fderiv_eq, hβ0.self_of_nhds]
      simp
    exact divergence_comp_norm_sq_smul
      ((χ.contDiff (n := 1)).differentiable one_ne_zero _)
      ((hW.differentiableOn one_ne_zero).differentiableAt (isOpen_compl_singleton.mem_nhds hz))
      (hperp z)
  have hZint : Integrable (divergence Z) := by
    refine (continuous_divergence_of_contDiff hZ).integrable_of_hasCompactSupport ?_
    refine (hZc.fderiv ℝ).comp_left (g := fun L : Amb d →L[ℝ] Amb d ↦
      LinearMap.trace ℝ (Amb d) (L : Amb d →ₗ[ℝ] Amb d)) ?_
    simp
  have h0 := integral_divergence_eq_zero hZ hZc
  rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hZint] at h0
  set k : ℕ := Module.finrank ℝ (Amb d) - 1 with hk
  have hkd : k = d := by simp [hk]
  set ρ : ℝ → ℝ := fun r ↦ r ^ k * (χ (r ^ 2) * r⁻¹) with hρ
  have hin : ∀ u : Sph d, (∫ r in Ioi (0 : ℝ), r ^ k • divergence Z (r • (u : Amb d))) =
      (∫ r in Ioi (0 : ℝ), ρ r) * divergence W u := by
    intro u
    rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [hdivZ, divergence_smul_of_homogeneous hhom hr, smul_eq_mul]
    have : β (r • (u : Amb d)) = χ (r ^ 2) := by
      simp [hβ, norm_smul]
    rw [this, hρ]
    ring
  simp only [hin] at h0
  rw [integral_const_mul] at h0
  have hρeq : EqOn ρ (fun r ↦ r ^ (k - 1) * χ (r ^ 2)) (Ioi 0) := by
    intro r (hr : 0 < r)
    have : r ^ k = r ^ (k - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    simp only [hρ, this]
    field_simp
  have hpos : 0 < ∫ r in Ioi (0 : ℝ), ρ r := by
    rw [setIntegral_congr_fun measurableSet_Ioi hρeq]
    exact integral_Ioi_pow_mul_bump_sq_pos _ χ rfl
  exact (mul_eq_zero.1 h0).resolve_left hpos.ne'

/-- The tangent part `|z|² v - ⟨v, z⟩ z` of a vector. -/
def tangentPart (u : Amb d → Amb d) (z : Amb d) : Amb d :=
  ‖z‖ ^ 2 • u z - ⟪u z, z⟫_ℝ • z

/-- The tangent part of a smooth field is smooth. -/
theorem contDiff_tangentPart {u : Amb d → Amb d} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (tangentPart u) :=
  ((contDiff_norm_sq ℝ).smul hu).sub ((hu.inner ℝ contDiff_id).smul contDiff_id)

/-- The tangent part at a point of the sphere. -/
theorem tangentPart_coe (u : Amb d → Amb d) (x : Sph d) :
    tangentPart u x = u x - ⟪u x, (x : Amb d)⟫_ℝ • (x : Amb d) := by
  simp [tangentPart]

/-- The tangent part is tangent. -/
theorem isTangent_tangentPart (u : Amb d → Amb d) : IsTangent (tangentPart u) := by
  intro x
  rw [tangentPart_coe, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere]
  ring

/-- A tangent vector does not see the normal part. -/
theorem inner_tangentPart {u : Amb d → Amb d} {w : Amb d} {x : Sph d}
    (hw : ⟪w, (x : Amb d)⟫_ℝ = 0) : ⟪w, tangentPart u x⟫_ℝ = ⟪w, u x⟫_ℝ := by
  rw [tangentPart_coe, inner_sub_right, real_inner_smul_right, hw, mul_zero, sub_zero]

/-- The inclusion of the sphere is a measurable embedding. -/
theorem measurableEmbedding_coe_sph :
    MeasurableEmbedding (Subtype.val : Sph d → Amb d) :=
  MeasurableEmbedding.subtypeVal Metric.isClosed_sphere.measurableSet

/-- The product of an integrable and a continuous field is integrable. -/
theorem integrable_inner_of_continuous {G : Sph d → Amb d}
    (hG : Integrable G (normSphereMeasure d)) {v : Sph d → Amb d} (hv : Continuous v) :
    Integrable (fun x ↦ ⟪G x, v x⟫_ℝ) (normSphereMeasure d) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  refine (hG.norm.mul_const C).mono'
    (hG.aestronglyMeasurable.inner hv.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hC x (mem_univ x)) (norm_nonneg _))

/-- The retraction `v ↦ 2v / (1 + |v|²)` onto the unit ball; it fixes the unit sphere. -/
def ballRetraction (v : Amb d) : Amb d := (2 / (1 + ‖v‖ ^ 2)) • v

/-- The retraction is smooth. -/
theorem contDiff_ballRetraction : ContDiff ℝ ∞ (ballRetraction (d := d)) :=
  (contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ))
    fun v ↦ (by positivity : (0 : ℝ) < 1 + ‖v‖ ^ 2).ne').smul contDiff_id

/-- The retraction takes values in the unit ball. -/
theorem norm_ballRetraction_le (v : Amb d) : ‖ballRetraction v‖ ≤ 1 := by
  have h : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
  rw [ballRetraction, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    div_le_one h]
  nlinarith [sq_nonneg (‖v‖ - 1)]

/-- The tangent part does not increase the norm. -/
theorem norm_tangentPart_le {u : Amb d → Amb d} (x : Sph d) :
    ‖tangentPart u x‖ ≤ ‖u x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [tangentPart_coe, norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_eq_of_mem_sphere,
    mul_one,
    Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg ⟪u x, (x : Amb d)⟫_ℝ]

end LinearStatistics
