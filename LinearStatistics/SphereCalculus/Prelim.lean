/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.SphereGeometry

/-!
# Calculus on the sphere: the extension of degree `0`

The definitions of the functions of class `C¹` on the sphere and of their gradient, and the
auxiliary facts for `LinearStatistics.SphereCalculus`: the vanishing of the integral of the
divergence, the radial projection, the tangent part of a field.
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

/-- The points of the sphere have norm one. -/
theorem norm_coe_sph (x : Sph d) : ‖(x : Amb d)‖ = 1 := by simp

/-- The points of the sphere are not zero. -/
theorem coe_sph_ne_zero (x : Sph d) : (x : Amb d) ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [norm_coe_sph]; exact one_ne_zero)

/-- The inner product with the gradient is the derivative. -/
theorem inner_gradient_eq (F : Amb d → ℝ) (x v : Amb d) :
    ⟪gradient F x, v⟫_ℝ = fderiv ℝ F x v :=
  InnerProductSpace.toDual_symm_apply

/-- The point of the geodesic, for `1 ≤ d`. -/
theorem coe_circlePoint (hd : 1 ≤ d) (r : ℝ) :
    (circlePoint d r : Amb d) =
      Real.cos r • EuclideanSpace.single 0 1 + Real.sin r • EuclideanSpace.single 1 1 := by
  have h : ¬ (0 : Fin (d + 1)) = 1 := by
    rw [Fin.ext_iff, Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    exact zero_ne_one
  rw [circlePoint, dite_eq_right h]

/-- A `C¹` function has a differentiable extension. -/
theorem IsSphereC1.differentiableAt {f : Sph d → ℝ} (hf : IsSphereC1 f) {z : Amb d}
    (hz : z ≠ 0) : DifferentiableAt ℝ (homExt f) z :=
  (hf.differentiableOn one_ne_zero).differentiableAt (isOpen_compl_singleton.mem_nhds hz)

/-- The integral of the divergence of a `C¹` field with compact support vanishes. -/
theorem integral_divergence_eq_zero {Z : Amb d → Amb d} (hZ : ContDiff ℝ 1 Z)
    (hc : HasCompactSupport Z) : ∫ x, divergence Z x = 0 := by
  set b := stdOrthonormalBasis ℝ (Amb d)
  set g : Fin (Module.finrank ℝ (Amb d)) → Amb d → ℝ := fun i z ↦ ⟪b i, Z z⟫_ℝ
  have hg1 : ∀ i, ContDiff ℝ 1 (g i) := fun i ↦ contDiff_const.inner ℝ hZ
  have hgc : ∀ i, HasCompactSupport (g i) := fun i ↦
    hc.comp_left (g := fun v ↦ ⟪b i, v⟫_ℝ) (inner_zero_right _)
  have hcont : ∀ i, Continuous fun x ↦ fderiv ℝ (g i) x (b i) := fun i ↦
    ((hg1 i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint : ∀ i, Integrable fun x ↦ fderiv ℝ (g i) x (b i) := fun i ↦
    (hcont i).integrable_of_hasCompactSupport ((hgc i).fderiv_apply ℝ (b i))
  have hdiv : ∀ x, divergence Z x = ∑ i, fderiv ℝ (g i) x (b i) := by
    intro x
    rw [divergence, LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := (innerSL ℝ (b i)).hasFDerivAt.comp x
      ((hZ.differentiable one_ne_zero x).hasFDerivAt)
    have h' : HasFDerivAt (g i) ((innerSL ℝ (b i)).comp (fderiv ℝ Z x)) x := h
    rw [h'.fderiv]
    rfl
  simp only [hdiv]
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := fun _ ↦ (1 : ℝ))
    (g := g i) (v := b i) (by simp) (by simpa using hint i)
    (by simpa using (hg1 i).continuous.integrable_of_hasCompactSupport (hgc i))
    (fun _ _ ↦ differentiableAt_const _)
    (fun x _ ↦ (hg1 i).differentiable one_ne_zero x)
  simpa using h

/-- The trace of an operator of rank one. -/
theorem trace_clm_smulRight (c : Amb d →L[ℝ] ℝ) (v : Amb d) :
    LinearMap.trace ℝ (Amb d) (c.smulRight v : Amb d →ₗ[ℝ] Amb d) = c v :=
  LinearMap.trace_smulRight (c : Amb d →ₗ[ℝ] ℝ) v

/-- The divergence of a `C¹` field is continuous. -/
theorem continuousOn_divergence {Z : Amb d → Amb d} {s : Set (Amb d)} (hs : IsOpen s)
    (hZ : ContDiffOn ℝ 1 Z s) : ContinuousOn (divergence Z) s := by
  have h := hZ.continuousOn_fderiv_of_isOpen hs le_rfl
  have ht : Continuous fun L : Amb d →L[ℝ] Amb d ↦
      LinearMap.trace ℝ (Amb d) (L : Amb d →ₗ[ℝ] Amb d) :=
    LinearMap.continuous_of_finiteDimensional
      ((LinearMap.trace ℝ (Amb d)).comp (ContinuousLinearMap.coeLM ℝ))
  exact ht.comp_continuousOn h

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
      (by rw [norm_coe_sph]; norm_num)
    simp only [Real.sqrt_sq (norm_nonneg _), norm_coe_sph] at h
    refine h.congr_fderiv ?_
    ext v
    simp
  have h2 : HasFDerivAt (fun z : Amb d ↦ ‖z‖⁻¹) (-innerSL ℝ (x : Amb d)) x := by
    have h := (hasDerivAt_inv (x := ‖(x : Amb d)‖)
      (by rw [norm_coe_sph]; exact one_ne_zero)).comp_hasFDerivAt (x : Amb d) h1
    refine h.congr_fderiv ?_
    simp
  refine (h2.smul (hasFDerivAt_id (x : Amb d))).congr_fderiv ?_
  ext v : 1
  simp [sub_eq_add_neg]

/-- A positive multiple of the surface measure gives the normalized one. -/
theorem integral_normSphere_eq_zero {u : Sph d → ℝ}
    (h : ∫ x, u x ∂sphereMeasure d = 0) : ∫ x, u x ∂normSphereMeasure d = 0 := by
  rw [normSphereMeasure, integral_smul_measure, h, smul_zero]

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
    have hWz : DifferentiableAt ℝ W z :=
      (hW.differentiableOn one_ne_zero).differentiableAt (isOpen_compl_singleton.mem_nhds hz)
    have hχ : HasDerivAt χ (deriv χ (‖z‖ ^ 2)) (‖z‖ ^ 2) :=
      ((χ.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    have hβ' := hχ.comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    have hZ' : HasFDerivAt Z _ z := hβ'.smul hWz.hasFDerivAt
    rw [divergence, hZ'.fderiv, divergence]
    simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
      map_add, map_smul, trace_clm_smulRight, smul_eq_mul]
    simp [hperp z, hβ]
  have hhdiv : ∀ t : ℝ, 0 < t → ∀ z, divergence W (t • z) = t⁻¹ * divergence W z := by
    intro t ht z
    have h1 : (fun y ↦ W (t • y)) = W := funext (hhom t ht)
    have h2 : fderiv ℝ W z = t • fderiv ℝ W (t • z) := by
      conv_lhs => rw [← h1]
      exact fderiv_comp_smul t
    rw [divergence, divergence, h2, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul,
      inv_mul_cancel_left₀ ht.ne']
  have hZint : Integrable (divergence Z) := by
    refine (continuousOn_univ.1
      (continuousOn_divergence isOpen_univ hZ.contDiffOn)).integrable_of_hasCompactSupport ?_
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
    rw [hdivZ, hhdiv r hr, smul_eq_mul]
    have : β (r • (u : Amb d)) = χ (r ^ 2) := by
      simp [hβ, norm_smul]
    rw [this, hρ]
    ring
  simp only [hin] at h0
  rw [integral_const_mul] at h0
  have hρc : Continuous fun r : ℝ ↦ r ^ (k - 1) * χ (r ^ 2) :=
    (continuous_pow _).mul (χ.continuous.comp (continuous_pow 2))
  have hρeq : EqOn ρ (fun r ↦ r ^ (k - 1) * χ (r ^ 2)) (Ioi 0) := by
    intro r (hr : 0 < r)
    have : r ^ k = r ^ (k - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    simp only [hρ, this]
    field_simp
  have hpos : 0 < ∫ r in Ioi (0 : ℝ), ρ r := by
    rw [setIntegral_congr_fun measurableSet_Ioi hρeq]
    have hsupp : HasCompactSupport fun r : ℝ ↦ r ^ (k - 1) * χ (r ^ 2) := by
      refine HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun r hr ↦ ?_
      have h4 : (4 : ℝ) ≤ r ^ 2 := by
        rw [mem_Icc, ← abs_le, not_le] at hr
        nlinarith [sq_abs r]
      have : χ (r ^ 2) = 0 := by
        refine χ.zero_of_le_dist ?_
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        change (1 / 2 : ℝ) ≤ r ^ 2 - 1
        linarith
      simp [this]
    rw [setIntegral_pos_iff_support_of_nonneg_ae _
      (hρc.integrable_of_hasCompactSupport hsupp).integrableOn]
    · refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo (9 / 10 : ℝ) (11 / 10)) ?_)
      · rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.2 (by norm_num)
      intro r hr
      have hr0 : (0 : ℝ) < r := lt_trans (by norm_num) hr.1
      refine ⟨mul_ne_zero (pow_ne_zero _ hr0.ne') (χ.pos_of_mem_ball ?_).ne', hr0⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      change -(1 / 2 : ℝ) < r ^ 2 - 1 ∧ r ^ 2 - 1 < 1 / 2
      constructor <;> nlinarith [hr.1, hr.2]
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r (hr : 0 < r) ↦ ?_)
      exact mul_nonneg (pow_nonneg hr.le _) χ.nonneg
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
    norm_coe_sph]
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
  rw [tangentPart_coe, norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_coe_sph, mul_one,
    Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg ⟪u x, (x : Amb d)⟫_ℝ]

end LinearStatistics
