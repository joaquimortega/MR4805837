/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.SphereBoundary.Stereo
public import TauCeti.Analysis.BoundedVariation.Weighted.ReducedBoundary

/-!
# Pull back of tangent vector fields by the inverse stereographic projection

A tangent field `Φ` of the sphere gives the field `Y = λ^{d-1} (Φ' - Φ₀ z)` of `ℝ^d`, with
`div Y = λ^d (div Φ) ∘ φ` and `|Y| = λ^{d-1} |Φ ∘ φ|`, and every field bounded by `λ^{d-1}` is
obtained in this way.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace LinearStatistics

variable {d : ℕ}

private theorem contDiff_coe_invStereo {n : WithTop ℕ∞} :
    ContDiff ℝ n fun z ↦ (invStereo d z : Amb d) := by
  have h : ∀ z : EuclideanSpace ℝ (Fin d), (1 : ℝ) + ‖z‖ ^ 2 ≠ 0 := fun z ↦
    (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne'
  refine (contDiff_piLp 2).2 fun i ↦ ?_
  cases i using Fin.cases with
  | zero =>
    exact (contDiff_const.sub (contDiff_norm_sq ℝ)).div
      (contDiff_const.add (contDiff_norm_sq ℝ)) h
  | succ i =>
    exact (contDiff_const.mul (contDiff_piLp_apply 2)).div
      (contDiff_const.add (contDiff_norm_sq ℝ)) h

/-- The derivative of the inverse projection, applied to the pull back of a tangent vector. -/
private theorem fderiv_coe_invStereo_apply (z : EuclideanSpace ℝ (Fin d)) {V : Amb d}
    (hV : ⟪V, (invStereo d z : Amb d)⟫_ℝ = 0) :
    fderiv ℝ (fun w ↦ (invStereo d w : Amb d)) z
      ((confFactor z)⁻¹ • (tailCLM d V - V 0 • z)) = V := by
  set l := confFactor z with hl
  have hl0 : 0 < l := confFactor_pos z
  set h := l⁻¹ • (tailCLM d V - V 0 • z) with hh
  have hzz : ‖z‖ ^ 2 = 2 / l - 1 := by
    have : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
    rw [hl, confFactor]
    field_simp
    ring
  have htan : V 0 * (l - 1) + l * ⟪z, tailCLM d V⟫_ℝ = 0 := by
    rw [inner_eq_zero_add_tail, invStereo_zero, tail_invStereo, real_inner_smul_right,
      real_inner_comm, ← hl] at hV
    exact hV
  have hzh : ⟪z, h⟫_ℝ = -V 0 / l ^ 2 := by
    rw [hh, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hzz]
    field_simp
    linear_combination htan
  have hD : HasFDerivAt (confFactor : EuclideanSpace ℝ (Fin d) → ℝ)
      (-(l ^ 2) • innerSL ℝ z) z := by
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖w‖ ^ 2)
        (2 • innerSL ℝ z) z := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1
    have h2 := ((hasDerivAt_inv (by positivity : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0)).comp_hasFDerivAt z
      h1).const_mul 2
    refine h2.congr_fderiv ?_
    ext v
    simp only [hl, confFactor, _root_.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      div_pow]
    ring
  have hΦ : DifferentiableAt ℝ (fun w ↦ (invStereo d w : Amb d)) z :=
    (contDiff_coe_invStereo (n := 1)).differentiable one_ne_zero z
  have h0 : (fderiv ℝ (fun w ↦ (invStereo d w : Amb d)) z h) 0 = V 0 := by
    have h1 := (PiLp.proj 2 (fun _ : Fin (d + 1) ↦ ℝ) 0).hasFDerivAt.comp z hΦ.hasFDerivAt
    have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ confFactor w - 1)
        (-(l ^ 2) • innerSL ℝ z) z := hD.sub_const 1
    have h3 := h1.unique (h2.congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ invStereo_zero w))
    have h4 := DFunLike.congr_fun h3 h
    simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, _root_.smul_apply,
      innerSL_apply_apply, smul_eq_mul, hzh] at h4
    rw [h4]
    field_simp
  have ht : tailCLM d (fderiv ℝ (fun w ↦ (invStereo d w : Amb d)) z h) = tailCLM d V := by
    have h1 := (tailCLM d).hasFDerivAt.comp z hΦ.hasFDerivAt
    have h2 := hD.fun_smul (hasFDerivAt_id z)
    have h3 := h1.unique (h2.congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ tail_invStereo w))
    have h4 := DFunLike.congr_fun h3 h
    simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
      smul_eq_mul, hzh, id_eq, ← hl] at h4
    rw [h4, hh, smul_smul, mul_inv_cancel₀ hl0.ne', one_smul,
      show -l ^ 2 * (-V 0 / l ^ 2) = V 0 by field_simp, sub_add_cancel]
  refine PiLp.ext fun i ↦ ?_
  cases i using Fin.cases with
  | zero => exact h0
  | succ i => exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) ht

/-- The extension of `g ∘ (stereographic projection)` to `ℝ^{d+1}`, homogeneous of degree `0`, and
zero on the half line through the south pole. -/
private def northExt {M : Type*} [Zero M] (g : EuclideanSpace ℝ (Fin d) → M) (v : Amb d) : M :=
  if 0 < 1 + (‖v‖⁻¹ • v) 0 then g ((1 + (‖v‖⁻¹ • v) 0)⁻¹ • tailCLM d (‖v‖⁻¹ • v)) else 0

private theorem northExt_of_norm_eq_one {M : Type*} [Zero M] (g : EuclideanSpace ℝ (Fin d) → M)
    (x : Sph d) : northExt g (x : Amb d) =
      if 0 < 1 + (x : Amb d) 0 then g (stereoProj d x) else 0 := by
  rw [northExt, norm_eq_of_mem_sphere x, inv_one, one_smul]
  rfl

private theorem northExt_invStereo {M : Type*} [Zero M] (g : EuclideanSpace ℝ (Fin d) → M)
    (z : EuclideanSpace ℝ (Fin d)) : northExt g (invStereo d z : Amb d) = g z := by
  rw [northExt_of_norm_eq_one, one_add_invStereo_zero, ite_eq_left (confFactor_pos z),
    stereoProj_invStereo]

private theorem contDiffOn_northExt {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {n : WithTop ℕ∞} {g : EuclideanSpace ℝ (Fin d) → M} (hg : ContDiff ℝ n g)
    (hc : HasCompactSupport g) : ContDiffOn ℝ n (northExt g) {0}ᶜ := by
  intro v (hv : v ≠ 0)
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ⟨R, hR0, hR⟩ := hc.isBounded.exists_pos_norm_le
  have hu : ContDiffAt ℝ n (fun w : Amb d ↦ ‖w‖⁻¹ • w) v :=
    ((contDiffAt_norm ℝ hv).inv (norm_ne_zero_iff.2 hv)).smul contDiffAt_id
  have ht : ContDiffAt ℝ n (fun w : Amb d ↦ 1 + (‖w‖⁻¹ • w) 0) v :=
    contDiffAt_const.add ((contDiff_piLp_apply 2).contDiffAt.comp v hu)
  by_cases hpos : 0 < 1 + (‖v‖⁻¹ • v) 0
  · have h : ContDiffAt ℝ n (fun w : Amb d ↦
        g ((1 + (‖w‖⁻¹ • w) 0)⁻¹ • tailCLM d (‖w‖⁻¹ • w))) v :=
      hg.contDiffAt.comp v ((ht.inv hpos.ne').smul ((tailCLM d).contDiff.contDiffAt.comp v hu))
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [ht.continuousAt.eventually_const_lt hpos] with w hw
    exact ite_eq_left hw
  · refine (contDiffAt_const (c := (0 : M))).congr_of_eventuallyEq ?_
    have hsmall : 1 + (‖v‖⁻¹ • v) 0 < 2 / (1 + R ^ 2) :=
      (not_lt.1 hpos).trans_lt (by positivity)
    filter_upwards [ht.continuousAt.eventually_lt_const hsmall, isOpen_ne.mem_nhds hv]
      with w hw hw0
    unfold northExt
    split_ifs with h
    · refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
      have h1 := hR _ hmem
      set u := ‖w‖⁻¹ • w with huw
      have hun : ‖u‖ = 1 := norm_smul_inv_norm hw0
      have hn := norm_sq_eq_zero_add_tail u
      rw [hun] at hn
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h, inv_mul_le_iff₀ h] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [lt_div_iff₀ (by positivity)] at hw
      nlinarith
    · rfl

/-- The field `λ^{d-1} (Φ' - Φ₀ z)` of `ℝ^d`, pull back of the tangent field `Φ`. -/
def pullField (Φ : Amb d → Amb d) (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  confFactor z ^ (d - 1) • (tailCLM d (Φ (invStereo d z)) - Φ (invStereo d z) 0 • z)

private theorem contDiff_pullField {n : WithTop ℕ∞} {Φ : Amb d → Amb d} (hΦ : ContDiff ℝ n Φ) :
    ContDiff ℝ n (pullField Φ) := by
  have h : ContDiff ℝ n fun z ↦ Φ (invStereo d z) := hΦ.comp contDiff_coe_invStereo
  exact (contDiff_confFactor.pow _).smul (((tailCLM d).contDiff.comp h).sub
    (((contDiff_piLp_apply 2).comp h).smul contDiff_id))

/-- `|Φ' - Φ₀ z| = |Φ|` for a vector tangent at `φ(z)`. -/
private theorem norm_tail_sub_eq (z : EuclideanSpace ℝ (Fin d)) {V : Amb d}
    (hV : ⟪V, (invStereo d z : Amb d)⟫_ℝ = 0) : ‖tailCLM d V - V 0 • z‖ = ‖V‖ := by
  set l := confFactor z with hl
  have hl0 : 0 < l := confFactor_pos z
  have hzz : ‖z‖ ^ 2 = 2 / l - 1 := by
    have : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
    rw [hl, confFactor]
    field_simp
    ring
  have htan : ⟪tailCLM d V, z⟫_ℝ = -(V 0 * (l - 1)) / l := by
    rw [inner_eq_zero_add_tail, invStereo_zero, tail_invStereo, real_inner_smul_right,
      ← hl] at hV
    rw [eq_div_iff hl0.ne']
    linear_combination hV
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, norm_sub_sq_real,
    norm_sq_eq_zero_add_tail V, real_inner_smul_right, htan, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, hzz]
  field_simp
  ring

private theorem norm_pullField {Φ : Amb d → Amb d} (ht : IsTangent Φ)
    (z : EuclideanSpace ℝ (Fin d)) :
    ‖pullField Φ z‖ = confFactor z ^ (d - 1) * ‖Φ (invStereo d z)‖ := by
  rw [pullField, norm_smul, Real.norm_of_nonneg (pow_nonneg (confFactor_pos z).le _),
    norm_tail_sub_eq z (ht _)]

/-- The divergence of a product. -/
private theorem divergence_fun_smul {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {z : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f z) (hY : DifferentiableAt ℝ Y z) :
    divergence (fun w ↦ f w • Y w) z = f z * divergence Y z + fderiv ℝ f z (Y z) := by
  unfold divergence
  rw [fderiv_fun_smul hf hY, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, smul_eq_mul]
  exact congrArg _ (LinearMap.trace_smulRight _ _)

private theorem continuous_divergence {Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hY : ContDiff ℝ 1 Y) : Continuous (divergence Y) :=
  (LinearMap.continuous_of_finiteDimensional
    ((LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))).comp
      (ContinuousLinearMap.coeLM ℝ))).comp (hY.continuous_fderiv one_ne_zero)

private theorem continuous_sphereDiv {Φ : Amb d → Amb d} (hΦ : ContDiff ℝ 1 Φ) :
    Continuous fun x : Sph d ↦ sphereDiv Φ x := by
  have h := (hΦ.continuous_fderiv one_ne_zero).comp (continuous_subtypeVal (p := fun x : Amb d ↦
    x ∈ Metric.sphere (0 : Amb d) 1))
  have htr : Continuous fun L : Amb d →L[ℝ] Amb d ↦ LinearMap.trace ℝ (Amb d) L :=
    LinearMap.continuous_of_finiteDimensional
      ((LinearMap.trace ℝ (Amb d)).comp (ContinuousLinearMap.coeLM ℝ))
  exact (htr.comp h).sub ((h.clm_apply continuous_subtypeVal).inner continuous_subtypeVal)

/-- The change of variables for real integrals. -/
theorem integral_normSphereMeasure (hd : 1 ≤ d) (F : Sph d → ℝ) :
    ∫ x, F x ∂normSphereMeasure d = (sphereArea d)⁻¹ *
      ∫ z : EuclideanSpace ℝ (Fin d), confFactor z ^ d * F (invStereo d z) := by
  have hpos : 0 ≤ sphereArea d := by
    unfold sphereArea
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((d : ℝ) + 1) / 2 by positivity)
    positivity
  rw [normSphereMeasure_eq_map hd, integral_smul_measure,
    measurableEmbedding_invStereo.integral_map,
    integral_withDensity_eq_integral_toReal_smul
      (by exact (continuous_confFactor.pow d).measurable.ennreal_ofReal)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ENNReal.toReal_ofReal (inv_nonneg.2 hpos), smul_eq_mul]
  refine congrArg _ (integral_congr_ae (Eventually.of_forall fun z ↦ ?_))
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (pow_nonneg (confFactor_pos z).le d)]

/-- `div Y = λ^d (div_{𝕊^d} Φ) ∘ φ` for the pull back `Y` of the tangent field `Φ`. -/
theorem divergence_pullField (hd : 2 ≤ d) {Φ : Amb d → Amb d} (hΦ : ContDiff ℝ ∞ Φ)
    (ht : IsTangent Φ) (z : EuclideanSpace ℝ (Fin d)) :
    divergence (pullField Φ) z = confFactor z ^ d * sphereDiv Φ (invStereo d z) := by
  have hd1 : 1 ≤ d := by omega
  have h1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hY : ContDiff ℝ 1 (pullField Φ) := contDiff_pullField (hΦ.of_le h1)
  have hc1 : Continuous (divergence (pullField Φ)) := continuous_divergence hY
  have hc2 : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦
      confFactor z ^ d * sphereDiv Φ (invStereo d z) :=
    (continuous_confFactor.pow d).mul
      ((continuous_sphereDiv (hΦ.of_le h1)).comp continuous_invStereo)
  refine congrFun ((Continuous.ae_eq_iff_eq volume hc1 hc2).1
    (ae_eq_of_integral_contDiff_smul_eq hc1.locallyIntegrable hc2.locallyIntegrable
      fun ψ hψ hψc ↦ ?_)) z
  simp only [smul_eq_mul]
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le h1
  set F : Sph d → ℝ := fun x ↦ northExt ψ (x : Amb d) with hF
  have hext : ∀ v : Amb d, v ≠ 0 → homExt F v = northExt ψ v := by
    intro v hv
    rw [homExt, dite_eq_right hv]
    simp only [hF, northExt, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv), inv_one, one_smul]
  have hFC : IsSphereC1 F :=
    (contDiffOn_northExt hψ1 hψc).congr fun v hv ↦ hext v hv
  -- the gradient of `F` along `Φ`
  have hgrad (w : EuclideanSpace ℝ (Fin d)) :
      confFactor w ^ d * ⟪sphereGrad F (invStereo d w), Φ (invStereo d w)⟫_ℝ =
        fderiv ℝ ψ w (pullField Φ w) := by
    have hne : (invStereo d w : Amb d) ≠ 0 :=
      ne_zero_of_mem_unit_sphere (invStereo d w)
    have hdF : DifferentiableAt ℝ (homExt F) (invStereo d w) :=
      (hFC.contDiffAt (isOpen_compl_singleton.mem_nhds hne)).differentiableAt one_ne_zero
    have hcomp : (homExt F ∘ fun w ↦ (invStereo d w : Amb d)) = ψ := by
      funext y
      rw [Function.comp_apply, hext _ (ne_zero_of_mem_unit_sphere _), northExt_invStereo]
    have hchain := fderiv_comp w hdF
      ((contDiff_coe_invStereo (n := 1)).differentiable one_ne_zero w)
    rw [hcomp] at hchain
    have hgr : ⟪sphereGrad F (invStereo d w), Φ (invStereo d w)⟫_ℝ =
        fderiv ℝ (homExt F) (invStereo d w) (Φ (invStereo d w)) := by
      rw [sphereGrad, gradient, InnerProductSpace.toDual_symm_apply]
    have hl0 := (confFactor_pos w).ne'
    have hp : pullField Φ w = confFactor w ^ d •
        ((confFactor w)⁻¹ • (tailCLM d (Φ (invStereo d w)) - Φ (invStereo d w) 0 • w)) := by
      rw [pullField, smul_smul, ← pow_sub_one_mul (by omega : d ≠ 0) (confFactor w),
        mul_inv_cancel_right₀ hl0]
    rw [hgr, hp, map_smul, smul_eq_mul, hchain, ContinuousLinearMap.comp_apply,
      fderiv_coe_invStereo_apply w (ht _)]
  -- the left side
  have hL : ∫ w, ψ w * divergence (pullField Φ) w = -∫ w, fderiv ℝ ψ w (pullField Φ w) := by
    have h0 := TauCeti.integral_trace_fderiv_sub_fderiv_mul_exp_neg_eq_zero
      (W := fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) contDiff_const (hψ1.smul hY)
      hψc.smul_right
    have h0' : ∫ w, (ψ w * divergence (pullField Φ) w + fderiv ℝ ψ w (pullField Φ w)) = 0 := by
      rw [← h0]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      have := divergence_fun_smul (hψ1.differentiable one_ne_zero w)
        (hY.differentiable one_ne_zero w)
      simp only [fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, sub_zero, neg_zero,
        Real.exp_zero, mul_one]
      exact this.symm
    have hi1 : Integrable fun w ↦ ψ w * divergence (pullField Φ) w :=
      (hψ1.continuous.mul hc1).integrable_of_hasCompactSupport hψc.mul_right
    have hi2 : Integrable fun w ↦ fderiv ℝ ψ w (pullField Φ w) := by
      refine ((hψ1.continuous_fderiv one_ne_zero).clm_apply
        hY.continuous).integrable_of_hasCompactSupport ?_
      refine (hψc.fderiv (𝕜 := ℝ)).mono' fun w hw ↦ subset_tsupport _ fun h ↦ hw ?_
      simp [h]
    rw [integral_add hi1 hi2] at h0'
    linarith
  -- the right side
  have hω : sphereArea d ≠ 0 := by
    unfold sphereArea
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((d : ℝ) + 1) / 2 by positivity)
    positivity
  have hR : ∫ w, ψ w * (confFactor w ^ d * sphereDiv Φ (invStereo d w)) =
      -∫ w, fderiv ℝ ψ w (pullField Φ w) := by
    have h0 := (hFC.isSphereWeakGradient hd1).integral_mul_sphereDiv Φ hΦ ht
    rw [integral_normSphereMeasure hd1, integral_normSphereMeasure hd1, ← mul_neg] at h0
    have h2 := mul_left_cancel₀ (inv_ne_zero hω) h0
    simp only [hgrad] at h2
    rw [← h2]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp only [hF, northExt_invStereo]
    ring
  rw [hL, hR]

private theorem integrable_rpow_neg {r : ℝ} (hr : (d : ℝ) < r) :
    Integrable fun z : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖z‖ ^ 2) ^ (-r / 2) :=
  integrable_rpow_neg_one_add_norm_sq (by rwa [finrank_euclideanSpace_fin])

private theorem confFactor_pow_eq (z : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    confFactor z ^ n = 2 ^ n * (1 + ‖z‖ ^ 2) ^ (-(n : ℝ)) := by
  rw [confFactor, div_pow, Real.rpow_neg (by positivity), Real.rpow_natCast, div_eq_mul_inv]

private theorem integrable_confFactor_pow (hd : 1 ≤ d) :
    Integrable fun z : EuclideanSpace ℝ (Fin d) ↦ confFactor z ^ d := by
  have h := (integrable_rpow_neg (d := d) (r := 2 * d)
    (by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        linarith)).const_mul (2 ^ d)
  refine h.congr (Eventually.of_forall fun z ↦ ?_)
  simp only [confFactor_pow_eq]
  congr 2
  ring

/-- The pull back of a tangent field of norm at most `1` can be cut off. -/
theorem ofReal_integral_divergence_pullField_le (hd : 2 ≤ d) {Φ : Amb d → Amb d}
    (hΦ : ContDiff ℝ ∞ Φ) (ht : IsTangent Φ) (h1 : ∀ x : Sph d, ‖Φ x‖ ≤ 1)
    {W : EuclideanSpace ℝ (Fin d) → ℝ} (hW : ContDiff ℝ 1 W)
    (hexp : ∀ z, Real.exp (-W z) = confFactor z ^ (d - 1))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : LocallyIntegrableOn u
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))))
    (hum : AEStronglyMeasurable u) (hu1 : ∀ z, ‖u z‖ ≤ 1) :
    ENNReal.ofReal (∫ z, divergence (pullField Φ) z * u z) ≤
      TauCeti.weightedVariation W ⊤ u := by
  have hd1 : 1 ≤ d := by omega
  have hle : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hY : ContDiff ℝ 1 (pullField Φ) := contDiff_pullField (hΦ.of_le hle)
  set χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ1 : ContDiff ℝ 1 χ := χ.contDiff
  set R : ℕ → ℝ := fun n ↦ (n : ℝ) + 1 with hR
  have hR0 (n : ℕ) : 0 < R n := Nat.cast_add_one_pos n
  set χn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n z ↦ χ ((R n)⁻¹ • z)
  have hχn1 (n : ℕ) : ContDiff ℝ 1 (χn n) := hχ1.comp (contDiff_const_smul _)
  have hχnc (n : ℕ) : HasCompactSupport (χn n) :=
    χ.hasCompactSupport.comp_smul (inv_ne_zero (hR0 n).ne')
  have hle_n (n : ℕ) : ENNReal.ofReal (∫ z, divergence (fun w ↦ χn n w • pullField Φ w) z * u z) ≤
      TauCeti.weightedVariation W ⊤ u := by
    refine TauCeti.ofReal_integral_trace_fderiv_mul_le_weightedVariation hW hu
      ((hχn1 n).smul hY) (hχnc n).smul_right (subset_univ _) fun z ↦ ?_
    rw [norm_smul, hexp, Real.norm_of_nonneg χ.nonneg, norm_pullField ht]
    calc χn n z * (confFactor z ^ (d - 1) * ‖Φ (invStereo d z)‖)
        ≤ 1 * (confFactor z ^ (d - 1) * 1) := by
          have := (confFactor_pos z).le
          gcongr
          · exact χ.le_one
          · exact h1 _
      _ = confFactor z ^ (d - 1) := by ring
  refine le_of_tendsto' (x := atTop) (ENNReal.tendsto_ofReal ?_) hle_n
  -- dominated convergence
  obtain ⟨C, hC⟩ := (hχ1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (χ.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_sphereDiv (hΦ.of_le hle)).continuousOn
  have hdiv (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
      divergence (fun w ↦ χn n w • pullField Φ w) z =
        χn n z * divergence (pullField Φ) z + fderiv ℝ (χn n) z (pullField Φ z) :=
    divergence_fun_smul ((hχn1 n).differentiable one_ne_zero z)
      (hY.differentiable one_ne_zero z)
  have hbound (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
      ‖fderiv ℝ (χn n) z (pullField Φ z)‖ ≤
        C * √5 * 2 ^ (d - 1) * (1 + ‖z‖ ^ 2) ^ (-(2 * (d : ℝ) - 1) / 2) := by
    have hfd : fderiv ℝ (χn n) z = (R n)⁻¹ • fderiv ℝ χ ((R n)⁻¹ • z) :=
      fderiv_comp_smul (f := (χ : EuclideanSpace ℝ (Fin d) → ℝ)) (R n)⁻¹
    rw [hfd]
    by_cases hz : fderiv ℝ χ ((R n)⁻¹ • z) = 0
    · rw [hz, smul_zero, _root_.zero_apply, norm_zero]
      positivity
    have hzR : ‖z‖ ≤ 2 * R n := by
      have h := support_fderiv_subset ℝ (f := (χ : EuclideanSpace ℝ (Fin d) → ℝ)) hz
      rw [χ.tsupport_eq, mem_closedBall_zero_iff, norm_smul, norm_inv,
        Real.norm_of_nonneg (hR0 n).le, inv_mul_le_iff₀ (hR0 n)] at h
      change ‖z‖ ≤ R n * 2 at h
      linarith
    set s := 1 + ‖z‖ ^ 2
    have hs0 : 0 < s := by positivity
    have hinv : (R n)⁻¹ ≤ √5 * s ^ (-(1 / 2) : ℝ) := by
      have h1R : 1 ≤ R n := by simp [hR]
      have h5 : √s ≤ √5 * R n := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]
        nlinarith [norm_nonneg z]
      rw [Real.rpow_neg hs0.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ (hR0 n) (Real.sqrt_pos.2 hs0), one_mul]
      exact h5
    have hYn : ‖pullField Φ z‖ ≤ 2 ^ (d - 1) * s ^ (-((d - 1 : ℕ) : ℝ)) := by
      rw [norm_pullField ht, ← confFactor_pow_eq]
      exact mul_le_of_le_one_right (pow_nonneg (confFactor_pos z).le _) (h1 _)
    calc ‖((R n)⁻¹ • fderiv ℝ χ ((R n)⁻¹ • z)) (pullField Φ z)‖
        ≤ (R n)⁻¹ * C * ‖pullField Φ z‖ := by
          refine ContinuousLinearMap.le_of_opNorm_le _ ?_ _
          rw [norm_smul, norm_inv, Real.norm_of_nonneg (hR0 n).le]
          exact mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.2 (hR0 n).le)
      _ ≤ (√5 * s ^ (-(1 / 2) : ℝ)) * C * (2 ^ (d - 1) * s ^ (-((d - 1 : ℕ) : ℝ))) := by
          gcongr
      _ = C * √5 * 2 ^ (d - 1) * s ^ (-(2 * (d : ℝ) - 1) / 2) := by
          rw [show -(2 * (d : ℝ) - 1) / 2 = -(1 / 2) + -((d - 1 : ℕ) : ℝ) by
            rw [Nat.cast_sub hd1]; push_cast; ring, Real.rpow_add hs0]
          ring
  refine tendsto_integral_of_dominated_convergence
    (fun z ↦ M * confFactor z ^ d +
      C * √5 * 2 ^ (d - 1) * (1 + ‖z‖ ^ 2) ^ (-(2 * (d : ℝ) - 1) / 2))
    (fun n ↦ ?_) ?_ (fun n ↦ Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun z ↦ ?_)
  · exact (continuous_divergence ((hχn1 n).smul hY)).aestronglyMeasurable.mul hum
  · refine ((integrable_confFactor_pow hd1).const_mul M).add
      ((integrable_rpow_neg ?_).const_mul _)
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  · rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hu1 z)).trans ?_
    rw [hdiv]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hbound n z))
    rw [norm_mul, divergence_pullField hd hΦ ht, norm_mul,
      Real.norm_of_nonneg (pow_nonneg (confFactor_pos z).le d),
      Real.norm_of_nonneg (show 0 ≤ χn n z from χ.nonneg), mul_comm M]
    refine (mul_le_of_le_one_left (mul_nonneg (pow_nonneg (confFactor_pos z).le d)
      (norm_nonneg _)) χ.le_one).trans ?_
    exact mul_le_mul_of_nonneg_left (hM _ (mem_univ _)) (pow_nonneg (confFactor_pos z).le d)
  · refine tendsto_const_nhds.congr' ?_
    have hbig : ∀ᶠ n : ℕ in atTop, ‖z‖ < R n :=
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).eventually_gt_atTop _
    filter_upwards [hbig] with n hn
    have hone : χn n =ᶠ[𝓝 z] fun _ ↦ 1 := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const hn] with w hw
      refine χ.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hR0 n).le,
        inv_mul_le_iff₀ (hR0 n)]
      change ‖w‖ ≤ R n * 1
      linarith
    rw [hdiv, hone.fderiv_eq, hone.eq_of_nhds, fderiv_fun_const, Pi.zero_apply,
      _root_.zero_apply, add_zero, one_mul]

/-- Every field of `ℝ^d` bounded by `λ^{d-1}` is the pull back of a tangent field of norm at most
`1`. -/
theorem exists_pullField_eq {Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hY : ContDiff ℝ ∞ Y) (hYc : HasCompactSupport Y)
    (hYb : ∀ z, ‖Y z‖ ≤ confFactor z ^ (d - 1)) :
    ∃ Φ : Amb d → Amb d, ContDiff ℝ ∞ Φ ∧ IsTangent Φ ∧ (∀ x : Sph d, ‖Φ x‖ ≤ 1) ∧
      pullField Φ = Y := by
  set Z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ (confFactor z ^ (d - 1))⁻¹ • Y z with hZ
  set a : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ -confFactor z * ⟪z, Z z⟫_ℝ with ha
  set g : EuclideanSpace ℝ (Fin d) → Amb d :=
    fun z ↦ WithLp.toLp 2 (Fin.cons (a z) fun i ↦ Z z i + a z * z i) with hg
  have hZs : ContDiff ℝ ∞ Z :=
    ((contDiff_confFactor.pow _).inv fun z ↦ (pow_pos (confFactor_pos z) _).ne').smul hY
  have has : ContDiff ℝ ∞ a := contDiff_confFactor.neg.mul (contDiff_id.inner ℝ hZs)
  have hgs : ContDiff ℝ ∞ g := by
    refine (contDiff_piLp 2).2 fun i ↦ ?_
    cases i using Fin.cases with
    | zero => exact has
    | succ i =>
      exact ((contDiff_piLp_apply 2).comp hZs).add (has.mul (contDiff_piLp_apply 2))
  have hgc : HasCompactSupport g := by
    refine hYc.mono' fun z hz ↦ subset_tsupport _ fun h ↦ hz ?_
    have hZ0 : Z z = 0 := by simp only [hZ, h, smul_zero]
    have ha0 : a z = 0 := by simp only [ha, hZ0, inner_zero_right, mul_zero]
    refine PiLp.ext fun i ↦ ?_
    cases i using Fin.cases with
    | zero => exact ha0
    | succ i => simp [hg, ha0, hZ0]
  have hg0 (z : EuclideanSpace ℝ (Fin d)) : g z 0 = a z := rfl
  have hgt (z : EuclideanSpace ℝ (Fin d)) : tailCLM d (g z) = Z z + a z • z := rfl
  have htan (z : EuclideanSpace ℝ (Fin d)) : ⟪g z, (invStereo d z : Amb d)⟫_ℝ = 0 := by
    rw [inner_eq_zero_add_tail, hg0, hgt, invStereo_zero, tail_invStereo, real_inner_smul_right,
      inner_add_left, real_inner_smul_left z z (a z), real_inner_self_eq_norm_sq,
      real_inner_comm z (Z z)]
    have h : confFactor z * (1 + ‖z‖ ^ 2) = 2 :=
      div_mul_cancel₀ _ (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne'
    have h' : a z = -confFactor z * ⟪z, Z z⟫_ℝ := rfl
    linear_combination a z * h - h'
  set β : Amb d → ℝ := fun v ↦ Real.smoothTransition (4 * ‖v‖ ^ 2 - 1)
  have hβs : ContDiff ℝ ∞ β :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub
      contDiff_const)
  set Φ : Amb d → Amb d := fun v ↦ β v • northExt g v with hΦ
  have hΦx (x : Sph d) : Φ x = northExt g (x : Amb d) := by
    have h : β x = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      rw [norm_eq_of_mem_sphere x]; norm_num
    simp only [hΦ, h, one_smul]
  have hΦφ (z : EuclideanSpace ℝ (Fin d)) : Φ (invStereo d z) = g z := by
    rw [hΦx, northExt_invStereo]
  -- the values on the sphere
  have hval (x : Sph d) : Φ x = 0 ∨ ∃ z, x = invStereo d z := by
    by_cases h : 0 < 1 + (x : Amb d) 0
    · exact Or.inr ⟨_, (invStereo_stereoProj h.ne').symm⟩
    · exact Or.inl (by rw [hΦx, northExt_of_norm_eq_one, ite_eq_right h])
  refine ⟨Φ, ?_, fun x ↦ ?_, fun x ↦ ?_, funext fun z ↦ ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun v ↦ ?_
    by_cases hv : v = 0
    · refine (contDiffAt_const (c := (0 : Amb d))).congr_of_eventuallyEq ?_
      have h : ∀ᶠ w : Amb d in 𝓝 v, ‖w‖ < 1 / 2 := by
        refine continuous_norm.continuousAt.eventually_lt_const ?_
        simp [hv]
      filter_upwards [h] with w hw
      have : β w = 0 := by
        refine Real.smoothTransition.zero_of_nonpos ?_
        nlinarith [norm_nonneg w]
      simp only [hΦ, this, zero_smul]
    · exact hβs.contDiffAt.smul
        ((contDiffOn_northExt hgs hgc).contDiffAt (isOpen_compl_singleton.mem_nhds hv))
  · rcases hval x with h | ⟨z, rfl⟩
    · rw [h, inner_zero_left]
    · rw [hΦφ, htan]
  · rcases hval x with h | ⟨z, rfl⟩
    · rw [h, norm_zero]; exact zero_le_one
    · have hp := pow_pos (confFactor_pos z) (d - 1)
      rw [hΦφ, ← norm_tail_sub_eq z (htan z), hg0, hgt, add_sub_cancel_right]
      simp only [hZ]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_le_iff₀ hp, mul_one]
      exact hYb z
  · rw [pullField, hΦφ, hg0, hgt, add_sub_cancel_right]
    simp only [hZ]
    rw [smul_inv_smul₀ (pow_pos (confFactor_pos z) _).ne']

/-- The weight `-(d-1) log λ` is of class `C¹`. -/
theorem contDiff_confWeight : ContDiff ℝ 1
    fun z : EuclideanSpace ℝ (Fin d) ↦ -((d : ℝ) - 1) * Real.log (confFactor z) :=
  contDiff_const.mul (contDiff_confFactor.log fun z ↦ (confFactor_pos z).ne')

/-- The density of the weight `-(d-1) log λ` is `λ^{d-1}`. -/
theorem exp_neg_confWeight (hd : 1 ≤ d) (z : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-(-((d : ℝ) - 1) * Real.log (confFactor z))) = confFactor z ^ (d - 1) := by
  rw [neg_mul, neg_neg, show (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) by
    rw [Nat.cast_sub hd, Nat.cast_one], Real.exp_natCast_mul, Real.exp_log (confFactor_pos z)]

end LinearStatistics
