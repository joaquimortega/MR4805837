/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.SphereCalculus.Rotations
import TauCeti.MeasureTheory.Function.Lp.Dual

/-!
# Calculus and regularization on the sphere

The gradient of a function of class `C¹` on the sphere, by means of its extension homogeneous of
degree `0`; the integration by parts (`IsSphereC1.isSphereWeakGradient`); the uniqueness of weak
gradients; and the regularization by an average over rotations near the identity, which converges in
`L¹`, does not increase the energy, the total variation or the interaction of Proposition 2.15 of
the paper, and gives the lower semicontinuity of the energy. For the choice of the weight of the
average see item 1.15 of `NOTEBOOK.md`.

## Implementation notes

* The definitions `homExt`, `IsSphereC1`, `sphereGrad` are in `SphereCalculus.Prelim`, and
  `rotBump`, `sphereRegularize` in `SphereCalculus.Rotations`.
* In the integration by parts the cut-off is `χ(|z|²)`, smooth at the origin, and
  `div (χ(|z|²) W) = χ(|z|²) div W` as `W` is normal to the radius.
* In `sphereTotalVar_eq` the retraction `v ↦ 2v / (1 + |v|²)` keeps the norm of the smooth
  approximations at most `1` and fixes the values `0` and the unit vectors of `-G/|G|`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace LinearStatistics

variable {d : ℕ}

/-- The trace of a continuous operator of rank one. -/
private theorem trace_clm_smulRight (c : Amb d →L[ℝ] ℝ) (v : Amb d) :
    LinearMap.trace ℝ (Amb d) (c.smulRight v : Amb d →ₗ[ℝ] Amb d) = c v :=
  LinearMap.trace_smulRight (c : Amb d →ₗ[ℝ] ℝ) v

/-- The gradient is tangent. -/
theorem inner_sphereGrad_self (f : Sph d → ℝ) (x : Sph d) :
    ⟪sphereGrad f x, (x : Amb d)⟫_ℝ = 0 := by
  by_cases h : DifferentiableAt ℝ (homExt f) x
  · rw [sphereGrad, inner_gradient_left]
    have h1 : HasDerivAt (fun s : ℝ ↦ homExt f (s • (x : Amb d)))
        (fderiv ℝ (homExt f) x x) 1 := by
      have hl : HasDerivAt (fun s : ℝ ↦ s • (x : Amb d)) (x : Amb d) 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const (x : Amb d)
      have h' : HasFDerivAt (homExt f) (fderiv ℝ (homExt f) x) ((1 : ℝ) • (x : Amb d)) := by
        rw [one_smul]
        exact h.hasFDerivAt
      exact h'.comp_hasDerivAt 1 hl
    have h2 : HasDerivAt (fun s : ℝ ↦ homExt f (s • (x : Amb d))) 0 1 := by
      refine (hasDerivAt_const (1 : ℝ) (homExt f (x : Amb d))).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds zero_lt_one] with s hs
      exact homExt_smul f hs _
    exact h1.unique h2
  · rw [sphereGrad, gradient_eq_zero_of_not_differentiableAt h, inner_zero_left]

/-- A `C¹` function is continuous. -/
theorem IsSphereC1.continuous {f : Sph d → ℝ} (hf : IsSphereC1 f) : Continuous f := by
  have h : Continuous fun x : Sph d ↦ homExt f x :=
    hf.continuousOn.comp_continuous continuous_subtypeVal ne_zero_of_mem_unit_sphere
  simpa only [homExt_coe] using h

/-- The gradient of a `C¹` function is continuous. -/
theorem IsSphereC1.continuous_sphereGrad {f : Sph d → ℝ} (hf : IsSphereC1 f) :
    Continuous (sphereGrad f) := by
  have h : ContinuousOn (fderiv ℝ (homExt f)) {0}ᶜ :=
    hf.continuousOn_fderiv_of_isOpen isOpen_compl_singleton le_rfl
  exact (InnerProductSpace.toDual ℝ (Amb d)).symm.continuous.comp
    (h.comp_continuous continuous_subtypeVal ne_zero_of_mem_unit_sphere)

/-- The derivative along the geodesic `t ↦ g γ(t)`. -/
theorem IsSphereC1.hasDerivAt_geodesic (hd : 1 ≤ d) {f : Sph d → ℝ} (hf : IsSphereC1 f) (g : Rot d)
    (t : ℝ) :
    HasDerivAt (fun s ↦ f (g • circlePoint d s))
      ⟪sphereGrad f (g • circlePoint d t), (g : Amb d →L[ℝ] Amb d) (circleTangent d t)⟫_ℝ t := by
  set A : Amb d →L[ℝ] Amb d := (g : Amb d →L[ℝ] Amb d)
  have h1 : HasDerivAt (fun s : ℝ ↦ (circlePoint d s : Amb d)) (circleTangent d t) t := by
    simp only [coe_circlePoint hd, circleTangent]
    exact ((Real.hasDerivAt_cos t).smul_const _).add ((Real.hasDerivAt_sin t).smul_const _)
  have h2 : HasDerivAt (fun s : ℝ ↦ A (circlePoint d s)) (A (circleTangent d t)) t :=
    A.hasFDerivAt.comp_hasDerivAt t h1
  have h3 : HasFDerivAt (homExt f) (fderiv ℝ (homExt f) (g • circlePoint d t : Sph d))
      (A (circlePoint d t)) :=
    (hf.differentiableAt (ne_zero_of_mem_unit_sphere (g • circlePoint d t))).hasFDerivAt
  rw [sphereGrad, inner_gradient_left]
  refine (h3.comp_hasDerivAt t h2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  exact (homExt_coe f (g • circlePoint d s)).symm

/-- The gradient of a `C¹` function is its weak gradient. -/
theorem IsSphereC1.isSphereWeakGradient (hd : 1 ≤ d) {f : Sph d → ℝ} (hf : IsSphereC1 f) :
    IsSphereWeakGradient f (sphereGrad f) := by
  refine ⟨integrable_sph hf.continuous, integrable_sph hf.continuous_sphereGrad,
    inner_sphereGrad_self f, fun φ hφ ht ↦ ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  set W : Amb d → Amb d := fun z ↦ homExt f z • φ (radial z) with hWdef
  have hW : ContDiffOn ℝ 1 W {0}ᶜ :=
    hf.smul fun z hz ↦ (hφ1.contDiffAt.comp z (contDiffAt_radial hz)).contDiffWithinAt
  have hhom : ∀ t : ℝ, 0 < t → ∀ z, W (t • z) = W z := fun t ht' z ↦ by
    simp only [hWdef, homExt_smul f ht', radial_smul ht']
  have hperp : ∀ z, ⟪z, W z⟫_ℝ = 0 := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    have h := ht ⟨radial z, radial_mem hz⟩
    change ⟪φ (radial z), radial z⟫_ℝ = 0 at h
    rw [radial, inner_smul_right, mul_eq_zero, inv_eq_zero, norm_eq_zero] at h
    have h' := h.resolve_left hz
    rw [← radial] at h'
    simp only [hWdef, inner_smul_right]
    rw [real_inner_comm, h', mul_zero]
  have hdivW : ∀ x : Sph d, divergence W x =
      f x * sphereDiv φ x + ⟪sphereGrad f x, φ x⟫_ℝ := by
    intro x
    have hF := (hf.differentiableAt (ne_zero_of_mem_unit_sphere x)).hasFDerivAt
    have hφ' : HasFDerivAt φ (fderiv ℝ φ x) (radial (x : Amb d)) := by
      rw [radial_coe]
      exact (hφ1.differentiable one_ne_zero _).hasFDerivAt
    have hW' : HasFDerivAt W _ (x : Amb d) := hF.smul (hφ'.comp _ (hasFDerivAt_radial x))
    have hc : (fderiv ℝ φ x).comp ((innerSL ℝ (x : Amb d)).smulRight (x : Amb d)) =
        (innerSL ℝ (x : Amb d)).smulRight (fderiv ℝ φ x x) := by
      ext v : 1
      simp
    rw [sphereDiv, sphereGrad, inner_gradient_left]
    simp only [divergence]
    rw [hW'.fderiv, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, hc]
    simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.toLinearMap_sub, map_add, map_sub, map_smul, trace_clm_smulRight,
      smul_eq_mul, homExt_coe, radial_coe, innerSL_apply_apply, real_inner_comm (x : Amb d)]
  have h0 := integral_normSphere_eq_zero
    (integral_divergence_sphere_eq_zero hd hW hhom hperp)
  simp only [hdivW] at h0
  have h1 : Integrable (fun x : Sph d ↦ f x * sphereDiv φ x) (normSphereMeasure d) :=
    integrable_sph (hf.continuous.mul (continuous_sphereDiv hφ1))
  have h2 : Integrable (fun x : Sph d ↦ ⟪sphereGrad f x, φ x⟫_ℝ) (normSphereMeasure d) :=
    integrable_sph (hf.continuous_sphereGrad.inner
      (hφ1.continuous.comp continuous_subtypeVal))
  rw [integral_add h1 h2] at h0
  linarith

/-- Weak gradients are unique. -/
theorem IsSphereWeakGradient.ae_eq {f : Sph d → ℝ} {G G' : Sph d → Amb d}
    (h : IsSphereWeakGradient f G) (h' : IsSphereWeakGradient f G') :
    G =ᵐ[normSphereMeasure d] G' := by
  set μ : Measure (Amb d) := (normSphereMeasure d).map Subtype.val with hμ
  have hcomp : ∀ v : Amb d, ∀ᵐ x ∂normSphereMeasure d, ⟪G x - G' x, v⟫_ℝ = 0 := by
    intro v
    set k : Amb d → ℝ := Function.extend Subtype.val (fun x : Sph d ↦ ⟪G x - G' x, v⟫_ℝ) 0
    have hkv : ∀ x : Sph d, k x = ⟪G x - G' x, v⟫_ℝ := fun x ↦
      Subtype.val_injective.extend_apply _ _ x
    have hkint : Integrable k μ := by
      rw [hμ, measurableEmbedding_coe_sph.integrable_map_iff]
      have : k ∘ Subtype.val = fun x : Sph d ↦ ⟪G x - G' x, v⟫_ℝ := funext hkv
      rw [this]
      exact (h.integrable_gradient.sub h'.integrable_gradient).inner_const v
    have h0 : ∀ᵐ z ∂μ, k z = 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hkint.locallyIntegrable
        fun ψ hψ _ ↦ ?_
      set φ : Amb d → Amb d := tangentPart fun z ↦ ψ z • v with hφ
      have hφs : ContDiff ℝ ∞ φ := contDiff_tangentPart (hψ.smul contDiff_const)
      have htan : IsTangent φ := isTangent_tangentPart _
      have hφc : Continuous fun x : Sph d ↦ φ x := hφs.continuous.comp continuous_subtypeVal
      have e := h.integral_mul_sphereDiv φ hφs htan
      have e' := h'.integral_mul_sphereDiv φ hφs htan
      have hsub : ∫ x, ⟪G x - G' x, φ x⟫_ℝ ∂normSphereMeasure d = 0 := by
        simp only [inner_sub_left]
        rw [integral_sub (integrable_inner_of_continuous h.integrable_gradient hφc)
          (integrable_inner_of_continuous h'.integrable_gradient hφc)]
        linarith
      rw [hμ, measurableEmbedding_coe_sph.integral_map, ← hsub]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have htx : ⟪G x - G' x, (x : Amb d)⟫_ℝ = 0 := by
        rw [inner_sub_left, h.inner_eq_zero, h'.inner_eq_zero, sub_zero]
      simp only [hkv, hφ, inner_tangentPart htx, real_inner_smul_right, smul_eq_mul]
    rw [hμ, measurableEmbedding_coe_sph.ae_map_iff] at h0
    filter_upwards [h0] with x hx
    rwa [hkv] at hx
  have hall := ae_all_iff.2 fun i : Fin (d + 1) ↦ hcomp (EuclideanSpace.single i 1)
  filter_upwards [hall] with x hx
  rw [← sub_eq_zero]
  ext i
  simpa [EuclideanSpace.inner_single_right] using hx i

/-- The energy of a function with weak gradient `G` is `∫ |G|^p`. -/
theorem IsSphereWeakGradient.sphereGradEnergy_eq {f : Sph d → ℝ} {G : Sph d → Amb d}
    (h : IsSphereWeakGradient f G) (p : ℝ) :
    sphereGradEnergy p f = ∫⁻ x, ‖G x‖ₑ ^ p ∂normSphereMeasure d := by
  refine le_antisymm (iInf₂_le G h) (le_iInf₂ fun G' h' ↦ le_of_eq ?_)
  refine lintegral_congr_ae ?_
  filter_upwards [h.ae_eq h'] with x hx
  rw [hx]

/-- `-∫ ⟨G, φ⟩ ≤ ∫ |G|` if `|φ| ≤ 1` on the sphere. -/
private theorem ofReal_neg_integral_inner_le {G : Sph d → Amb d}
    (hG : Integrable G (normSphereMeasure d)) {φ : Amb d → Amb d}
    (h1 : ∀ x : Sph d, ‖φ x‖ ≤ 1) :
    ENNReal.ofReal (-∫ x, ⟪G x, φ x⟫_ℝ ∂normSphereMeasure d) ≤
      ∫⁻ x, ‖G x‖ₑ ∂normSphereMeasure d := by
  refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ofReal_integral_norm_eq_lintegral_eNorm hG)
  refine (neg_le_abs _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hG.norm (Eventually.of_forall fun x ↦ ?_)
  exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (h1 x))

/-- Smooth tangent fields of norm at most `1` approximate `-G/|G|` for an integrable tangent field
`G`. -/
private theorem exists_tendsto_integral_inner_neg_norm {G : Sph d → Amb d}
    (hG : Integrable G (normSphereMeasure d)) (ht : ∀ x : Sph d, ⟪G x, (x : Amb d)⟫_ℝ = 0) :
    ∃ φ : ℕ → Amb d → Amb d, (∀ k, ContDiff ℝ ∞ (φ k)) ∧ (∀ k, IsTangent (φ k)) ∧
      (∀ k (x : Sph d), ‖φ k x‖ ≤ 1) ∧
      Tendsto (fun k ↦ ∫ x, ⟪G x, φ k x⟫_ℝ ∂normSphereMeasure d) atTop
        (𝓝 (∫ x, -‖G x‖ ∂normSphereMeasure d)) := by
  set u : Sph d → Amb d := fun x ↦ -(‖G x‖⁻¹ • G x) with hu
  set μ : Measure (Amb d) := (normSphereMeasure d).map Subtype.val with hμ
  set U : Amb d → Amb d := Function.extend Subtype.val u 0
  have hUu : ∀ x : Sph d, U x = u x := fun x ↦ Subtype.val_injective.extend_apply _ _ x
  have hUcomp : U ∘ Subtype.val = u := funext hUu
  have hu1 : ∀ x, ‖u x‖ ≤ 1 := fun x ↦ by
    rw [hu]
    simp only [norm_neg, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have hum : AEStronglyMeasurable u (normSphereMeasure d) :=
    (hG.aestronglyMeasurable.norm.aemeasurable.inv.aestronglyMeasurable.smul
      hG.aestronglyMeasurable).neg
  have hUm : MemLp U 1 μ := by
    refine memLp_one_iff_integrable.2 ?_
    rw [hμ, measurableEmbedding_coe_sph.integrable_map_iff, hUcomp]
    exact (integrable_const (1 : ℝ)).mono' hum (Eventually.of_forall hu1)
  have happ : ∀ n : ℕ, ∃ g : Amb d → Amb d, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
      eLpNorm (U - g) 1 μ ≤ ENNReal.ofReal (1 / (n + 1)) := fun n ↦
    hUm.exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl (by positivity)
  choose g _ hgs hge using happ
  have h0 : Tendsto (fun n ↦ eLpNorm (g n - U) 1 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n : ℕ ↦ ENNReal.ofReal (1 / (n + 1))) ?_ (fun _ ↦ zero_le) fun n ↦ ?_
    · simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · rw [eLpNorm_sub_comm]
      exact hge n
  obtain ⟨ns, _, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero h0).exists_seq_tendsto_ae
  rw [hμ, measurableEmbedding_coe_sph.ae_map_iff] at hae
  set φ : ℕ → Amb d → Amb d := fun k ↦ tangentPart (ballRetraction ∘ g (ns k))
  have hφs : ∀ k, ContDiff ℝ ∞ (φ k) := fun k ↦
    contDiff_tangentPart (contDiff_ballRetraction.comp (hgs _))
  have htan : ∀ k, IsTangent (φ k) := fun k ↦ isTangent_tangentPart _
  have hφ1 : ∀ k (x : Sph d), ‖φ k x‖ ≤ 1 := fun k x ↦
    (norm_tangentPart_le x).trans (norm_ballRetraction_le _)
  refine ⟨φ, hφs, htan, hφ1, ?_⟩
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖G x‖)
    (fun k ↦ hG.aestronglyMeasurable.inner
      ((hφs k).continuous.comp continuous_subtypeVal).aestronglyMeasurable) hG.norm
    (fun k ↦ Eventually.of_forall fun x ↦ (norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hφ1 k x))) ?_
  filter_upwards [hae] with x hx
  have hr : ballRetraction (u x) = u x := by
    by_cases hGx : G x = 0
    · simp [ballRetraction, hu, hGx]
    have : ‖u x‖ = 1 := by
      simp only [hu, norm_neg, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hGx)
    rw [ballRetraction, this]
    norm_num
  have hr' : Tendsto (fun k ↦ ballRetraction (g (ns k) x)) atTop (𝓝 (u x)) := by
    rw [← hr, ← hUu x]
    exact (contDiff_ballRetraction.continuous.tendsto _).comp hx
  have hval : -‖G x‖ = ⟪G x, u x⟫_ℝ := by
    rw [hu]
    simp only [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    by_cases hGx : G x = 0
    · simp [hGx]
    have : ‖G x‖ ≠ 0 := norm_ne_zero_iff.2 hGx
    field_simp
  rw [hval]
  have : ∀ k, ⟪G x, φ k x⟫_ℝ = ⟪G x, ballRetraction (g (ns k) x)⟫_ℝ := fun k ↦
    inner_tangentPart (ht x)
  simp only [this]
  exact tendsto_const_nhds.inner hr'

/-- If `f` has a weak gradient, then `[f]_{BV} = ∫ |∇f|`. -/
theorem IsSphereWeakGradient.sphereTotalVar_eq {f : Sph d → ℝ} {G : Sph d → Amb d}
    (h : IsSphereWeakGradient f G) :
    sphereTotalVar f = ∫⁻ x, ‖G x‖ₑ ∂normSphereMeasure d := by
  have hG := h.integrable_gradient
  refine le_antisymm (iSup_le fun φ ↦ iSup_le fun hφ ↦ iSup_le fun ht ↦ iSup_le fun h1 ↦ ?_) ?_
  · rw [h.integral_mul_sphereDiv φ hφ ht]
    exact ofReal_neg_integral_inner_le hG h1
  obtain ⟨φ, hφs, htan, hφ1, hlim⟩ := exists_tendsto_integral_inner_neg_norm hG h.inner_eq_zero
  have hlim' : Tendsto (fun k ↦ ENNReal.ofReal
      (∫ x, f x * sphereDiv (φ k) x ∂normSphereMeasure d)) atTop
      (𝓝 (ENNReal.ofReal (∫ x, ‖G x‖ ∂normSphereMeasure d))) := by
    refine ENNReal.tendsto_ofReal ?_
    have := hlim.neg
    rw [integral_neg, neg_neg] at this
    exact this.congr fun k ↦ (h.integral_mul_sphereDiv (φ k) (hφs k) (htan k)).symm
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hG]
  exact le_of_tendsto' hlim' fun k ↦
    le_iSup_of_le (φ k) <| le_iSup_of_le (hφs k) <| le_iSup_of_le (htan k) <|
      le_iSup_of_le (hφ1 k) le_rfl

/-- The regularizations are of class `C¹`. -/
theorem isSphereC1_sphereRegularize {f : Sph d → ℝ} (hf : Integrable f (normSphereMeasure d))
    (n : ℕ) : IsSphereC1 (sphereRegularize f n) := by
  intro z₀ hz₀
  refine ContDiffAt.contDiffWithinAt ?_
  set x₀ : Sph d := ⟨radial z₀, radial_mem hz₀⟩
  set k : Rot d → ℝ := fun μ ↦ f (μ⁻¹ • x₀) with hk
  have hkint : Integrable k (haarRot d) := integrable_inv_smul hf x₀
  set q : Amb d → Amb d := fun z ↦ radial z + radial z₀
  have hq0 : q z₀ ≠ 0 := by
    have : q z₀ = (2 : ℝ) • (x₀ : Amb d) := by
      rw [two_smul]
    rw [this]
    exact smul_ne_zero two_ne_zero (ne_zero_of_mem_unit_sphere x₀)
  have hqs : ContDiffAt ℝ 1 q z₀ := (contDiffAt_radial hz₀).add contDiffAt_const
  have hH := (contDiff_integral_rotBump n hkint).contDiffAt.comp z₀
    (contDiffAt_lineReflection hqs hq0)
  refine (contDiffAt_const (c := (∫ ν : Rot d, rotBump d n (ν : Amb d →L[ℝ] Amb d)
    ∂haarRot d)⁻¹)).mul hH |>.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hz₀, hqs.continuousAt.eventually_ne hq0]
    with z hz hqz
  have hz' : z ≠ 0 := hz
  set x : Sph d := ⟨radial z, radial_mem hz'⟩
  have hhom : homExt (sphereRegularize f n) z = sphereRegularize f n x := by
    rw [homExt, dite_eq_right hz']
    rfl
  rw [hhom, sphereRegularize]
  congr 1
  set Rz : Rot d := Unitary.linearIsometryEquiv.symm (ℝ ∙ q z).reflection
  have hRc : lineReflection (q z) = (Rz : Amb d →L[ℝ] Amb d) := lineReflection_eq _
  have hRx : Rz • x₀ = x := by
    refine Subtype.ext ?_
    change (Rz : Amb d →L[ℝ] Amb d) (radial z₀) = radial z
    rw [← hRc]
    exact lineReflection_add (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere x₀) hqz
  rw [← integral_mul_left_eq_self _ Rz, Function.comp_apply, hRc]
  refine integral_congr_ae (Eventually.of_forall fun μ ↦ ?_)
  have h1 : (Rz * μ)⁻¹ • x = μ⁻¹ • x₀ := by
    rw [mul_inv_rev, mul_smul, ← hRx, inv_smul_smul_rot]
  simp only [h1, hk]
  rfl

/-- The regularizations converge in `L¹`. -/
theorem tendsto_lintegral_sphereRegularize_sub {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) :
    Tendsto (fun n ↦ ∫⁻ x, ‖sphereRegularize f n x - f x‖ₑ ∂normSphereMeasure d) atTop (𝓝 0) := by
  obtain ⟨g, hgm, hfg⟩ : ∃ g : Sph d → ℝ, Measurable g ∧ f =ᵐ[normSphereMeasure d] g :=
    ⟨_, hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      hf.aestronglyMeasurable.ae_eq_mk⟩
  have hg : Integrable g (normSphereMeasure d) := hf.congr hfg
  have heq : ∀ n, ∫⁻ x, ‖sphereRegularize f n x - f x‖ₑ ∂normSphereMeasure d =
      ∫⁻ x, ‖sphereRegularize g n x - g x‖ₑ ∂normSphereMeasure d := fun n ↦ by
    refine lintegral_congr_ae ?_
    filter_upwards [hfg] with x hx
    rw [hx, sphereRegularize_congr hfg]
  simp only [heq]
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, h⟩ := exists_forall_lintegral_inv_smul_sub_le hg hgm hε.ne'
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hδ]
    with n hn
  have hm : Measurable fun q : Rot d × Sph d ↦ ‖g (q.1⁻¹ • q.2) - g q.2‖ₑ :=
    ((hgm.comp continuous_inv_smul.measurable).sub (hgm.comp measurable_snd)).eNorm
  calc ∫⁻ x, ‖sphereRegularize g n x - g x‖ₑ ∂normSphereMeasure d
      ≤ ∫⁻ x, ∫⁻ ν, ‖g (ν⁻¹ • x) - g x‖ₑ ∂rotLaw d n ∂normSphereMeasure d := by
        refine lintegral_mono fun x ↦ ?_
        have hi : Integrable (fun ν : Rot d ↦ g (ν⁻¹ • x)) (rotLaw d n) :=
          integrable_rotLaw (integrable_inv_smul hg x) n
        have e : sphereRegularize g n x - g x = ∫ ν, (g (ν⁻¹ • x) - g x) ∂rotLaw d n := by
          rw [integral_sub hi (integrable_const _), sphereRegularize_eq]
          simp
        rw [e]
        exact eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ ν, ∫⁻ x, ‖g (ν⁻¹ • x) - g x‖ₑ ∂normSphereMeasure d ∂rotLaw d n :=
        lintegral_lintegral_swap (hm.comp measurable_swap).aemeasurable
    _ ≤ ∫⁻ _, ε ∂rotLaw d n := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_rotLaw_norm_sub_one_lt d n] with ν hν
        exact h ν (hν.trans hn)
    _ = ε := by simp

/-- A weak gradient may be taken measurable and tangent everywhere. -/
private theorem exists_measurable_isSphereWeakGradient {f : Sph d → ℝ} {G : Sph d → Amb d}
    (h : IsSphereWeakGradient f G) :
    ∃ G₀ : Sph d → Amb d, StronglyMeasurable G₀ ∧ G =ᵐ[normSphereMeasure d] G₀ ∧
      IsSphereWeakGradient f G₀ := by
  have hGm := h.integrable_gradient.aestronglyMeasurable
  set M := hGm.mk G with hM
  set G₀ : Sph d → Amb d := fun x ↦ M x - ⟪M x, (x : Amb d)⟫_ℝ • (x : Amb d) with hG₀
  have hm : StronglyMeasurable G₀ := by
    have h1 : Measurable M := hGm.stronglyMeasurable_mk.measurable
    have h2 : Measurable fun x : Sph d ↦ ⟪M x, (x : Amb d)⟫_ℝ :=
      h1.inner (𝕜 := ℝ) measurable_subtypeVal
    exact (h1.sub (h2.smul measurable_subtypeVal)).stronglyMeasurable
  have hae : G =ᵐ[normSphereMeasure d] G₀ := by
    filter_upwards [hGm.ae_eq_mk] with x hx
    rw [← hM] at hx
    simp only [hG₀, ← hx, h.inner_eq_zero, zero_smul, sub_zero]
  refine ⟨G₀, hm, hae, h.integrable, h.integrable_gradient.congr hae, fun x ↦ ?_,
    fun φ hφ ht ↦ ?_⟩
  · simp only [hG₀, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere]
    ring
  · rw [h.integral_mul_sphereDiv φ hφ ht]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]

/-- The regularization of the gradient: `H(x) = 𝔼 ν G(ν⁻¹ x)`. -/
private def regGradient (G : Sph d → Amb d) (n : ℕ) (x : Sph d) : Amb d :=
  ∫ ν : Rot d, Unitary.linearIsometryEquiv ν (G (ν⁻¹ • x)) ∂rotLaw d n

private theorem stronglyMeasurable_rot_apply {G : Sph d → Amb d} (hG : StronglyMeasurable G) :
    StronglyMeasurable fun q : Rot d × Sph d ↦
      Unitary.linearIsometryEquiv q.1 (G (q.1⁻¹ • q.2)) := by
  have h : Continuous fun q : (Amb d →L[ℝ] Amb d) × Amb d ↦ q.1 q.2 :=
    continuous_fst.clm_apply continuous_snd
  exact h.comp_stronglyMeasurable
    ((continuous_subtypeVal.comp continuous_fst).stronglyMeasurable.prodMk
      (hG.comp_measurable continuous_inv_smul.measurable))

private theorem integrable_prod_rot_apply {G : Sph d → Amb d}
    (hG : Integrable G (normSphereMeasure d)) (hGm : StronglyMeasurable G) (n : ℕ) :
    Integrable (fun q : Rot d × Sph d ↦ Unitary.linearIsometryEquiv q.1 (G (q.1⁻¹ • q.2)))
      ((rotLaw d n).prod (normSphereMeasure d)) :=
  (integrable_prod_inv_smul hG hGm n).congr'
    (stronglyMeasurable_rot_apply hGm).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ (LinearIsometryEquiv.norm_map _ _).symm)

private theorem isSphereWeakGradient_sphereRegularize {g : Sph d → ℝ} {G : Sph d → Amb d}
    (h : IsSphereWeakGradient g G) (hgm : StronglyMeasurable g) (hGm : StronglyMeasurable G)
    (n : ℕ) : IsSphereWeakGradient (sphereRegularize g n) (regGradient G n) := by
  have hH := integrable_prod_rot_apply h.integrable_gradient hGm n
  have hHi : Integrable (regGradient G n) (normSphereMeasure d) := hH.integral_prod_right
  refine ⟨integrable_sph (isSphereC1_sphereRegularize h.integrable n).continuous, hHi,
    fun x ↦ ?_, fun φ hφ ht ↦ ?_⟩
  · have hbad : ∀ y : Sph d, Integrable (fun ν : Rot d ↦
        Unitary.linearIsometryEquiv ν (G (ν⁻¹ • y))) (rotLaw d n) →
        ⟪regGradient G n y, (y : Amb d)⟫_ℝ = 0 := by
      intro y hy
      rw [regGradient, real_inner_comm, ← integral_inner hy]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun ν ↦ ?_)
      have e : (y : Amb d) = Unitary.linearIsometryEquiv ν (ν⁻¹ • y : Sph d) := by
        rw [← coe_smul_rot, smul_inv_smul_rot]
      change ⟪(y : Amb d), _⟫_ℝ = 0
      conv_lhs => arg 2; rw [e]
      rw [LinearIsometryEquiv.inner_map_map, real_inner_comm]
      exact h.inner_eq_zero _
    by_cases hx : Integrable (fun ν : Rot d ↦
        Unitary.linearIsometryEquiv ν (G (ν⁻¹ • x))) (rotLaw d n)
    · exact hbad x hx
    · rw [regGradient, integral_undef hx, inner_zero_left]
  · have hφc : Continuous fun x : Sph d ↦ φ x := hφ.continuous.comp continuous_subtypeVal
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφc.continuousOn
    have hprod : Integrable (fun q : Rot d × Sph d ↦
        ⟪Unitary.linearIsometryEquiv q.1 (G (q.1⁻¹ • q.2)), φ q.2⟫_ℝ)
        ((rotLaw d n).prod (normSphereMeasure d)) := by
      refine (hH.norm.mul_const C).mono'
        (hH.aestronglyMeasurable.inner (hφc.comp continuous_snd).aestronglyMeasurable)
        (Eventually.of_forall fun q ↦ ?_)
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hC q.2 (mem_univ _)) (norm_nonneg _))
    have h1 : ∀ ν : Rot d, ∫ y, g y * sphereDiv (conjField ν φ) y ∂normSphereMeasure d =
        -∫ x, ⟪Unitary.linearIsometryEquiv ν (G (ν⁻¹ • x)), φ x⟫_ℝ ∂normSphereMeasure d := by
      intro ν
      rw [h.integral_mul_sphereDiv _ (contDiff_conjField ν hφ) (isTangent_conjField ν ht)]
      congr 1
      refine Eq.trans ?_ (integral_comp_rot ν
        (fun x ↦ ⟪Unitary.linearIsometryEquiv ν (G (ν⁻¹ • x)), φ x⟫_ℝ))
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [inv_smul_smul_rot, inner_conjField]
    rw [integral_sphereRegularize_mul_sphereDiv h.integrable hgm n hφ]
    simp only [h1]
    rw [integral_neg, integral_integral_swap hprod]
    congr 1
    have hae := hH.prod_left_ae
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [regGradient, real_inner_comm, ← integral_inner hx]
    simp only [real_inner_comm]

private theorem lintegral_eNorm_regGradient_rpow_le {G : Sph d → Amb d}
    (hGm : StronglyMeasurable G) (n : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x, ‖regGradient G n x‖ₑ ^ p ∂normSphereMeasure d ≤
      ∫⁻ x, ‖G x‖ₑ ^ p ∂normSphereMeasure d := by
  have hm' : Measurable fun q : Rot d × Sph d ↦ ‖G (q.1⁻¹ • q.2)‖ₑ ^ p :=
    (measurable_inv_smul_comp hGm.eNorm).pow_const p
  calc ∫⁻ x, ‖regGradient G n x‖ₑ ^ p ∂normSphereMeasure d
      ≤ ∫⁻ x, ∫⁻ ν, ‖G (ν⁻¹ • x)‖ₑ ^ p ∂rotLaw d n ∂normSphereMeasure d := by
        refine lintegral_mono fun x ↦ ?_
        refine (eNorm_integral_rpow_le _ hp).trans_eq ?_
        refine lintegral_congr fun ν ↦ ?_
        rw [← ofReal_norm, ← ofReal_norm]
        simp only [LinearIsometryEquiv.norm_map]
    _ = ∫⁻ ν, ∫⁻ x, ‖G (ν⁻¹ • x)‖ₑ ^ p ∂normSphereMeasure d ∂rotLaw d n :=
        lintegral_lintegral_swap (hm'.comp measurable_swap).aemeasurable
    _ = ∫⁻ x, ‖G x‖ₑ ^ p ∂normSphereMeasure d := by
        have h : ∀ ν : Rot d, ∫⁻ x, ‖G (ν⁻¹ • x)‖ₑ ^ p ∂normSphereMeasure d =
            ∫⁻ x, ‖G x‖ₑ ^ p ∂normSphereMeasure d := fun ν ↦
          lintegral_comp_rot ν⁻¹ (hGm.eNorm.pow_const p)
        simp only [h, lintegral_const, measure_univ, mul_one]

/-- The regularization does not increase the energy. -/
theorem lintegral_sphereGrad_sphereRegularize_le (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    ∫⁻ x, ‖sphereGrad (sphereRegularize f n) x‖ₑ ^ p ∂normSphereMeasure d ≤
      sphereGradEnergy p f := by
  refine le_iInf₂ fun G hG ↦ ?_
  obtain ⟨g, hgm, hfg⟩ : ∃ g : Sph d → ℝ, StronglyMeasurable g ∧ f =ᵐ[normSphereMeasure d] g :=
    ⟨_, hf.aestronglyMeasurable.stronglyMeasurable_mk, hf.aestronglyMeasurable.ae_eq_mk⟩
  obtain ⟨G₀, hGm, hGG, hG₀⟩ := exists_measurable_isSphereWeakGradient hG
  have hg : IsSphereWeakGradient g G₀ := by
    refine ⟨hf.congr hfg, hG₀.integrable_gradient, hG₀.inner_eq_zero, fun φ hφ ht ↦ ?_⟩
    rw [← hG₀.integral_mul_sphereDiv φ hφ ht]
    refine integral_congr_ae ?_
    filter_upwards [hfg] with x hx
    rw [hx]
  have hreg := isSphereWeakGradient_sphereRegularize hg hgm hGm n
  have hC := isSphereC1_sphereRegularize hg.integrable n
  have hae := (hC.isSphereWeakGradient hd).ae_eq hreg
  rw [sphereRegularize_congr hfg]
  have e1 : ∫⁻ x, ‖sphereGrad (sphereRegularize g n) x‖ₑ ^ p ∂normSphereMeasure d =
      ∫⁻ x, ‖regGradient G₀ n x‖ₑ ^ p ∂normSphereMeasure d := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  have e2 : ∫⁻ x, ‖G x‖ₑ ^ p ∂normSphereMeasure d =
      ∫⁻ x, ‖G₀ x‖ₑ ^ p ∂normSphereMeasure d := by
    refine lintegral_congr_ae ?_
    filter_upwards [hGG] with x hx
    rw [hx]
  rw [e1, e2]
  exact lintegral_eNorm_regGradient_rpow_le hGm n hp

/-- The regularization does not increase the total variation. -/
theorem lintegral_sphereGrad_sphereRegularize_le_sphereTotalVar (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) (n : ℕ) :
    ∫⁻ x, ‖sphereGrad (sphereRegularize f n) x‖ₑ ∂normSphereMeasure d ≤ sphereTotalVar f := by
  obtain ⟨g, hgm, hfg⟩ : ∃ g : Sph d → ℝ, StronglyMeasurable g ∧ f =ᵐ[normSphereMeasure d] g :=
    ⟨_, hf.aestronglyMeasurable.stronglyMeasurable_mk, hf.aestronglyMeasurable.ae_eq_mk⟩
  have hg : Integrable g (normSphereMeasure d) := hf.congr hfg
  have hC := isSphereC1_sphereRegularize hg n
  rw [sphereRegularize_congr hfg,
    ← (hC.isSphereWeakGradient hd).sphereTotalVar_eq]
  refine iSup_le fun φ ↦ iSup_le fun hφ ↦ iSup_le fun ht ↦ iSup_le fun h1 ↦ ?_
  by_cases htop : sphereTotalVar f = ⊤
  · simp [htop]
  refine ENNReal.ofReal_le_of_le_toReal ?_
  rw [integral_sphereRegularize_mul_sphereDiv hg hgm n hφ]
  have hint : Integrable (fun ν : Rot d ↦
      ∫ y, g y * sphereDiv (conjField ν φ) y ∂normSphereMeasure d) (rotLaw d n) := by
    refine (integrable_prod_mul_sphereDiv hg hgm n hφ).integral_prod_left.congr
      (Eventually.of_forall fun ν ↦ ?_)
    refine (integral_comp_rot ν (fun x ↦ g (ν⁻¹ • x) * sphereDiv φ x)).symm.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [inv_smul_smul_rot, sphereDiv_conjField ν hφ]
  refine (integral_mono hint (integrable_const (sphereTotalVar f).toReal) fun ν ↦ ?_).trans_eq
    (by simp)
  have e : ∫ y, g y * sphereDiv (conjField ν φ) y ∂normSphereMeasure d =
      ∫ y, f y * sphereDiv (conjField ν φ) y ∂normSphereMeasure d := by
    refine integral_congr_ae ?_
    filter_upwards [hfg] with x hx
    rw [hx]
  have hle : ENNReal.ofReal (∫ y, f y * sphereDiv (conjField ν φ) y ∂normSphereMeasure d) ≤
      sphereTotalVar f :=
    le_iSup_of_le (conjField ν φ) <| le_iSup_of_le (contDiff_conjField ν hφ) <|
      le_iSup_of_le (isTangent_conjField ν ht) <|
        le_iSup_of_le (norm_conjField_le ν h1) le_rfl
  change ∫ y, g y * sphereDiv (conjField ν φ) y ∂normSphereMeasure d ≤ _
  rw [e]
  exact (ENNReal.ofReal_le_iff_le_toReal htop).1 hle

/-- The product of an integrable function and the divergence of a smooth field is integrable. -/
private theorem integrable_mul_sphereDiv {u : Sph d → ℝ} (hu : Integrable u (normSphereMeasure d))
    {φ : Amb d → Amb d} (hφ : ContDiff ℝ ∞ φ) :
    Integrable (fun x ↦ u x * sphereDiv φ x) (normSphereMeasure d) := by
  have hDc := continuous_sphereDiv (d := d) (hφ.of_le (m := 1) (by exact_mod_cast le_top))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hDc.continuousOn
  exact hu.mul_bdd hDc.aestronglyMeasurable (Eventually.of_forall fun x ↦ hC x (mem_univ x))

/-- The integrals against a divergence pass to the limit along the regularizations. -/
private theorem tendsto_integral_sphereRegularize_mul_sphereDiv {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) {φ : Amb d → Amb d} (hφ : ContDiff ℝ ∞ φ) :
    Tendsto (fun n ↦ ∫ x, sphereRegularize f n x * sphereDiv φ x ∂normSphereMeasure d)
      atTop (𝓝 (∫ x, f x * sphereDiv φ x ∂normSphereMeasure d)) := by
  have hDc := continuous_sphereDiv (d := d) (hφ.of_le (m := 1) (by exact_mod_cast le_top))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hDc.continuousOn
  refine tendsto_integral_of_L1 _ (integrable_mul_sphereDiv hf hφ).aestronglyMeasurable
    (Eventually.of_forall fun n ↦ integrable_mul_sphereDiv
      (integrable_sph (isSphereC1_sphereRegularize hf n).continuous) hφ) ?_
  have h0 : Tendsto (fun n ↦ (∫⁻ x, ‖sphereRegularize f n x - f x‖ₑ ∂normSphereMeasure d) *
      ENNReal.ofReal C) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (tendsto_lintegral_sphereRegularize_sub hf)
      (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
    fun n ↦ ?_
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  rw [← sub_mul, eNorm_mul]
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC x (mem_univ x))

/-- Lower semicontinuity of the total variation. -/
theorem sphereTotalVar_le_liminf_sphereRegularize (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) :
    sphereTotalVar f ≤
      liminf (fun n ↦ ∫⁻ x, ‖sphereGrad (sphereRegularize f n) x‖ₑ ∂normSphereMeasure d)
        atTop := by
  refine iSup_le fun φ ↦ iSup_le fun hφ ↦ iSup_le fun ht ↦ iSup_le fun h1 ↦ ?_
  refine le_of_eq_of_le (ENNReal.tendsto_ofReal
    (tendsto_integral_sphereRegularize_mul_sphereDiv hf hφ)).liminf_eq.symm
    (liminf_le_liminf (Eventually.of_forall fun n ↦ ?_))
  have hw := (isSphereC1_sphereRegularize hf n).isSphereWeakGradient hd
  rw [hw.integral_mul_sphereDiv φ hφ ht]
  exact ofReal_neg_integral_inner_le hw.integrable_gradient h1

/-- Weak compactness: if the gradients of a subsequence of the regularizations are bounded in
`L^p`, `p > 1`, then `f` has a weak gradient with the same bound. -/
private theorem exists_isSphereWeakGradient_of_forall_le (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) {p : ℝ} (hp : 1 < p) {ns : ℕ → ℕ}
    (hns : StrictMono ns) {c : ℝ≥0∞} (hctop : c ≠ ⊤)
    (hle : ∀ k, ∫⁻ x, ‖sphereGrad (sphereRegularize f (ns k)) x‖ₑ ^ p ∂normSphereMeasure d ≤ c) :
    ∃ G, IsSphereWeakGradient f G ∧ ∫⁻ x, ‖G x‖ₑ ^ p ∂normSphereMeasure d ≤ c := by
  have hreg := fun n ↦ isSphereC1_sphereRegularize hf n
  have hw := fun n ↦ (hreg n).isSphereWeakGradient hd
  have hp0 : 0 < p := zero_lt_one.trans hp
  set u : ℕ → Sph d → Amb d := fun k ↦ sphereGrad (sphereRegularize f (ns k))
  set P : ℝ≥0∞ := ENNReal.ofReal p
  set Q : ℝ≥0∞ := ENNReal.ofReal p.conjExponent
  have hpq := Real.HolderConjugate.conjExponent hp
  have : ENNReal.HolderConjugate P Q := hpq.ennrealOfReal
  have : Fact (1 ≤ Q) := ⟨ENNReal.one_le_ofReal.2 hpq.symm.lt.le⟩
  have : Fact (1 ≤ P) := ⟨ENNReal.one_le_ofReal.2 hp.le⟩
  have hP0 : P ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hPr : P.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hnorm : ∀ v : Sph d → Amb d, AEStronglyMeasurable v (normSphereMeasure d) →
      eLpNorm v P (normSphereMeasure d) =
        (∫⁻ x, ‖v x‖ₑ ^ p ∂normSphereMeasure d) ^ (1 / p) := fun v hv ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 ENNReal.ofReal_ne_top hv, hPr]
  set C : ℝ≥0 := (c ^ (1 / p)).toNNReal
  have hCc : (C : ℝ≥0∞) = c ^ (1 / p) :=
    ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hctop)
  have hbound : ∀ k, eLpNorm (u k) P (normSphereMeasure d) ≤ C := fun k ↦ by
    rw [hnorm _ (hreg (ns k)).continuous_sphereGrad.aestronglyMeasurable, hCc]
    exact ENNReal.rpow_le_rpow (hle k) (by positivity)
  obtain ⟨H, hHm, hHC, ψ, hψ, hlim⟩ :=
    MeasureTheory.Lp.exists_strictMono_tendsto_integral_inner_of_eLpNorm_le (p := P) (q := Q)
      (μ := normSphereMeasure d) ENNReal.ofReal_ne_top C hbound
  have hHi : Integrable H (normSphereMeasure d) :=
    hHm.integrable (ENNReal.one_le_ofReal.2 hp.le)
  -- the weak limit of the tangent gradients, projected on the tangent spaces
  set G : Sph d → Amb d := fun x ↦ H x - ⟪H x, (x : Amb d)⟫_ℝ • (x : Amb d) with hG
  have hGH : ∀ x, ‖G x‖ ≤ ‖H x‖ := fun x ↦ by
    have := norm_tangentPart_le (u := fun _ ↦ H x) x
    rwa [tangentPart_coe] at this
  have hGi : Integrable G (normSphereMeasure d) :=
    hHi.mono (hHi.aestronglyMeasurable.sub ((hHi.aestronglyMeasurable.inner (𝕜 := ℝ)
      continuous_subtypeVal.aestronglyMeasurable).smul continuous_subtypeVal.aestronglyMeasurable))
      (Eventually.of_forall hGH)
  have htan : ∀ x : Sph d, ⟪G x, (x : Amb d)⟫_ℝ = 0 := fun x ↦ by
    simp only [hG, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere]
    ring
  refine ⟨G, ⟨hf, hGi, htan, fun φ hφ ht ↦ ?_⟩, ?_⟩
  · have hφc : Continuous fun x : Sph d ↦ φ x := hφ.continuous.comp continuous_subtypeVal
    have hφm : MemLp (fun x : Sph d ↦ φ x) Q (normSphereMeasure d) :=
      hφc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hGHφ : ∫ x, ⟪G x, φ x⟫_ℝ ∂normSphereMeasure d =
        ∫ x, ⟪H x, φ x⟫_ℝ ∂normSphereMeasure d := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have h1 : ⟪(x : Amb d), φ x⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact ht x
      simp only [hG, inner_sub_left, real_inner_smul_left, h1, mul_zero, sub_zero]
    have hlim1 : Tendsto (fun k ↦ ∫ x, ⟪u (ψ k) x, φ x⟫_ℝ ∂normSphereMeasure d) atTop
        (𝓝 (∫ x, ⟪H x, φ x⟫_ℝ ∂normSphereMeasure d)) := by
      have key : ∀ v : Sph d → Amb d,
          ∫ x, ⟪v x, hφm.toLp _ x⟫_ℝ ∂normSphereMeasure d =
            ∫ x, ⟪v x, φ x⟫_ℝ ∂normSphereMeasure d := fun v ↦ by
        refine integral_congr_ae ?_
        filter_upwards [hφm.coeFn_toLp] with x hx
        rw [hx]
      simpa only [key] using hlim (hφm.toLp _)
    have hlim2 := ((tendsto_integral_sphereRegularize_mul_sphereDiv hf hφ).comp
      (hns.comp hψ).tendsto_atTop).neg
    have heq : ∀ k, -∫ x, sphereRegularize f (ns (ψ k)) x * sphereDiv φ x ∂normSphereMeasure d =
        ∫ x, ⟪u (ψ k) x, φ x⟫_ℝ ∂normSphereMeasure d := fun k ↦ by
      rw [(hw (ns (ψ k))).integral_mul_sphereDiv φ hφ ht, neg_neg]
    rw [hGHφ, ← tendsto_nhds_unique (hlim2.congr heq) hlim1, neg_neg]
  · have h1 : ∫⁻ x, ‖G x‖ₑ ^ p ∂normSphereMeasure d ≤
        ∫⁻ x, ‖H x‖ₑ ^ p ∂normSphereMeasure d := by
      refine lintegral_mono fun x ↦ ENNReal.rpow_le_rpow ?_ hp0.le
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hGH x)
    refine h1.trans ?_
    rw [hnorm _ hHm.aestronglyMeasurable, hCc] at hHC
    exact (ENNReal.rpow_le_rpow_iff (one_div_pos.2 hp0)).1 hHC

/-- Lower semicontinuity of the energy, for `p > 1`. -/
theorem sphereGradEnergy_le_liminf_sphereRegularize (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) {p : ℝ} (hp : 1 < p) :
    sphereGradEnergy p f ≤
      liminf (fun n ↦ ∫⁻ x, ‖sphereGrad (sphereRegularize f n) x‖ₑ ^ p ∂normSphereMeasure d)
        atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  by_cases hctop : c = ⊤
  · simp [hctop]
  obtain ⟨ns, hns, hle⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt
    (h := hc))
  obtain ⟨G, hG, hGc⟩ :=
    exists_isSphereWeakGradient_of_forall_le hd hf hp hns hctop fun k ↦ (hle k).le
  exact (iInf₂_le G hG).trans hGc

private theorem sphereInteraction_congr {f g : Sph d → ℝ} (h : f =ᵐ[normSphereMeasure d] g)
    {p : ℝ} {ϱ : ℝ → ℝ≥0∞} : sphereInteraction p ϱ f = sphereInteraction p ϱ g := by
  unfold sphereInteraction
  refine lintegral_congr_ae ?_
  filter_upwards [h] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hx, hy]

/-- The regularization does not increase the interaction. -/
theorem sphereInteraction_sphereRegularize_le {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) {p : ℝ} (hp : 1 ≤ p) {ϱ : ℝ → ℝ≥0∞}
    (hϱ : Measurable ϱ) (n : ℕ) :
    sphereInteraction p ϱ (sphereRegularize f n) ≤ sphereInteraction p ϱ f := by
  obtain ⟨g, hgm, hfg⟩ : ∃ g : Sph d → ℝ, Measurable g ∧ f =ᵐ[normSphereMeasure d] g :=
    ⟨_, hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      hf.aestronglyMeasurable.ae_eq_mk⟩
  have hg : Integrable g (normSphereMeasure d) := hf.congr hfg
  rw [sphereRegularize_congr hfg, sphereInteraction_congr hfg]
  unfold sphereInteraction
  set w : Sph d → Sph d → ℝ≥0∞ := fun x y ↦
    (ENNReal.ofReal (geoDist x y) ^ p)⁻¹ * ϱ (geoDist x y) with hw
  have hrw : ∀ (a : ℝ≥0∞) (x y : Sph d),
      a / ENNReal.ofReal (geoDist x y) ^ p * ϱ (geoDist x y) = a * w x y := fun a x y ↦ by
    rw [hw, div_eq_mul_inv, mul_assoc]
  simp only [hrw]
  have hgeo : Measurable fun q : Sph d × Sph d ↦ geoDist q.1 q.2 :=
    continuous_geoDist_prod.measurable
  have hwm : Measurable fun q : Sph d × Sph d ↦ w q.1 q.2 :=
    (hgeo.ennreal_ofReal.pow_const p).inv.mul (hϱ.comp hgeo)
  have hwinv : ∀ (ν : Rot d) (x y : Sph d), w (ν • x) (ν • y) = w x y := fun ν x y ↦ by
    have : geoDist (ν • x) (ν • y) = geoDist x y := by
      rw [geoDist, geoDist, coe_smul_rot, coe_smul_rot, LinearIsometryEquiv.inner_map_map]
    simp only [hw, this]
  -- the integrand after a rotation
  set F : Rot d → Sph d × Sph d → ℝ≥0∞ := fun ν q ↦
    ‖g (ν⁻¹ • q.1) - g (ν⁻¹ • q.2)‖ₑ ^ p * w q.1 q.2 with hF
  have hFm : Measurable fun t : Rot d × (Sph d × Sph d) ↦ F t.1 t.2 := by
    have h1 : Measurable fun t : Rot d × (Sph d × Sph d) ↦ g (t.1⁻¹ • t.2.1) :=
      (measurable_inv_smul_comp hgm).comp (measurable_fst.prodMk measurable_snd.fst)
    have h2 : Measurable fun t : Rot d × (Sph d × Sph d) ↦ g (t.1⁻¹ • t.2.2) :=
      (measurable_inv_smul_comp hgm).comp (measurable_fst.prodMk measurable_snd.snd)
    exact ((h1.sub h2).eNorm.pow_const p).mul (hwm.comp measurable_snd)
  have hbase : Measurable fun q : Sph d × Sph d ↦ ‖g q.1 - g q.2‖ₑ ^ p * w q.1 q.2 :=
    (((hgm.comp measurable_fst).sub (hgm.comp measurable_snd)).eNorm.pow_const p).mul hwm
  have hinv : ∀ ν : Rot d, ∫⁻ q, F ν q ∂(normSphereMeasure d).prod (normSphereMeasure d) =
      ∫⁻ q, ‖g q.1 - g q.2‖ₑ ^ p * w q.1 q.2
        ∂(normSphereMeasure d).prod (normSphereMeasure d) := by
    intro ν
    have h := ((measurePreserving_smul (d := d) ν⁻¹).prod
      (measurePreserving_smul (d := d) ν⁻¹)).lintegral_comp hbase
    refine Eq.trans (lintegral_congr fun q ↦ ?_) h
    simp only [hF, Prod.map_fst, Prod.map_snd, hwinv]
  rw [lintegral_lintegral (f := fun x y ↦ ‖sphereRegularize g n x - sphereRegularize g n y‖ₑ ^ p *
      w x y), lintegral_lintegral (f := fun x y ↦ ‖g x - g y‖ₑ ^ p * w x y)
    hbase.aemeasurable]
  swap
  · have hc := (isSphereC1_sphereRegularize hg n).continuous
    exact ((((hc.comp continuous_fst).sub
      (hc.comp continuous_snd)).measurable.eNorm.pow_const p).mul hwm).aemeasurable
  calc ∫⁻ q, ‖sphereRegularize g n q.1 - sphereRegularize g n q.2‖ₑ ^ p * w q.1 q.2
        ∂(normSphereMeasure d).prod (normSphereMeasure d)
      ≤ ∫⁻ q, ∫⁻ ν, F ν q ∂rotLaw d n ∂(normSphereMeasure d).prod (normSphereMeasure d) := by
        refine lintegral_mono fun q ↦ ?_
        have hi : ∀ x, Integrable (fun ν : Rot d ↦ g (ν⁻¹ • x)) (rotLaw d n) := fun x ↦
          integrable_rotLaw (integrable_inv_smul hg x) n
        have e : sphereRegularize g n q.1 - sphereRegularize g n q.2 =
            ∫ ν, (g (ν⁻¹ • q.1) - g (ν⁻¹ • q.2)) ∂rotLaw d n := by
          rw [integral_sub (hi _) (hi _), sphereRegularize_eq, sphereRegularize_eq]
        have hm : Measurable fun ν : Rot d ↦ ‖g (ν⁻¹ • q.1) - g (ν⁻¹ • q.2)‖ₑ ^ p :=
          ((((measurable_inv_smul_comp hgm).comp (measurable_id.prodMk measurable_const)).sub
            ((measurable_inv_smul_comp hgm).comp
              (measurable_id.prodMk measurable_const))).eNorm.pow_const p)
        simp only [hF]
        rw [lintegral_mul_const _ hm, e]
        gcongr
        exact eNorm_integral_rpow_le _ hp
    _ = ∫⁻ ν, ∫⁻ q, F ν q ∂(normSphereMeasure d).prod (normSphereMeasure d) ∂rotLaw d n :=
        lintegral_lintegral_swap (hFm.comp measurable_swap).aemeasurable
    _ = ∫⁻ q, ‖g q.1 - g q.2‖ₑ ^ p * w q.1 q.2
          ∂(normSphereMeasure d).prod (normSphereMeasure d) := by
        simp only [hinv, lintegral_const, measure_univ, mul_one]

/-- If all the regularizations satisfy a bound for the interaction, the function satisfies it. -/
theorem sphereInteraction_le_of_sphereRegularize {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) {p : ℝ} {ϱ : ℝ → ℝ≥0∞}
    (hϱ : Measurable ϱ) {B : ℝ≥0∞} (hB : ∀ n, sphereInteraction p ϱ (sphereRegularize f n) ≤ B) :
    sphereInteraction p ϱ f ≤ B := by
  obtain ⟨g, hgm, hfg⟩ : ∃ g : Sph d → ℝ, Measurable g ∧ f =ᵐ[normSphereMeasure d] g :=
    ⟨_, hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      hf.aestronglyMeasurable.ae_eq_mk⟩
  have hg : Integrable g (normSphereMeasure d) := hf.congr hfg
  have hreg := fun n ↦ isSphereC1_sphereRegularize hg n
  have hBg : ∀ n, sphereInteraction p ϱ (sphereRegularize g n) ≤ B := fun n ↦ by
    rw [← sphereRegularize_congr hfg]
    exact hB n
  rw [sphereInteraction_congr hfg]
  have h1 : Tendsto (fun n ↦ eLpNorm (sphereRegularize g n - g) 1 (normSphereMeasure d))
      atTop (𝓝 0) := by
    refine (tendsto_lintegral_sphereRegularize_sub hg).congr fun n ↦ ?_
    rw [eLpNorm_one_eq_lintegral_eNorm
      ((hreg n).continuous.aestronglyMeasurable.sub hgm.aestronglyMeasurable)]
    rfl
  obtain ⟨ns, -, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero h1).exists_seq_tendsto_ae
  have hgeo : Measurable fun q : Sph d × Sph d ↦ geoDist q.1 q.2 :=
    continuous_geoDist_prod.measurable
  set I : ℕ → Sph d → Sph d → ℝ≥0∞ := fun k x y ↦
    ‖sphereRegularize g (ns k) x - sphereRegularize g (ns k) y‖ₑ ^ p /
      ENNReal.ofReal (geoDist x y) ^ p * ϱ (geoDist x y) with hI
  have hIm : ∀ k, Measurable (Function.uncurry (I k)) := fun k ↦ by
    have hc := (hreg (ns k)).continuous
    exact (((((hc.comp continuous_fst).sub (hc.comp continuous_snd)).measurable.eNorm.pow_const
      p).div (hgeo.ennreal_ofReal.pow_const p)).mul (hϱ.comp hgeo))
  have hpt : sphereInteraction p ϱ g ≤
      ∫⁻ x, ∫⁻ y, liminf (fun k ↦ I k x y) atTop ∂normSphereMeasure d ∂normSphereMeasure d := by
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with x hx
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with y hy
    have hlim : Tendsto (fun k ↦ ‖sphereRegularize g (ns k) x - sphereRegularize g (ns k) y‖ₑ ^ p)
        atTop (𝓝 (‖g x - g y‖ₑ ^ p)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp (hx.sub hy).eNorm
    set c : ℝ≥0∞ := (ENNReal.ofReal (geoDist x y) ^ p)⁻¹ * ϱ (geoDist x y) with hc
    have hrw : ∀ a : ℝ≥0∞,
        a / ENNReal.ofReal (geoDist x y) ^ p * ϱ (geoDist x y) = a * c := fun a ↦ by
      rw [hc, div_eq_mul_inv, mul_assoc]
    simp only [hI, hrw]
    by_cases hb : ‖g x - g y‖ₑ ^ p = 0
    · rw [hb, zero_mul]
      exact zero_le
    exact (ENNReal.Tendsto.mul_const hlim (Or.inl hb)).liminf_eq.symm.le
  refine hpt.trans ?_
  have hin : ∀ x, ∫⁻ y, liminf (fun k ↦ I k x y) atTop ∂normSphereMeasure d ≤
      liminf (fun k ↦ ∫⁻ y, I k x y ∂normSphereMeasure d) atTop := fun x ↦
    lintegral_liminf_le fun k ↦ (hIm k).of_uncurry_left
  refine (lintegral_mono hin).trans ?_
  refine (lintegral_liminf_le fun k ↦ (hIm k).lintegral_prod_right').trans ?_
  exact liminf_le_of_le (h := fun b hb ↦ by
    obtain ⟨k, hk⟩ := (hb.and (Eventually.of_forall fun k ↦ hBg (ns k))).exists
    exact hk.1.trans hk.2)

end LinearStatistics
