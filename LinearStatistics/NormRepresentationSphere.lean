/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.SphereCalculus

/-!
# Norm representations on the sphere

Proposition 2.15 and Theorem 2.4 of the paper.

## Implementation notes

* The instance `l.IsCountablyGenerated` is not needed: the lower bound has no Fatou lemma in the
  index of the mollifiers, so every filter is allowed. It is kept because the statements are
  frozen; for this reason the linter `unusedSectionVars` reports it.
* SIMPLIFICATION: the lower bound for `C¹` functions uses the uniform continuity of the derivative
  along the geodesics, `(g, t) ↦ ⟨∇f(gγ(t)), gγ'(t)⟩` on `O(d+1)` near `t = 0`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace LinearStatistics

variable {d : ℕ}

/-- The mass `Q(ϱ) = (ω_{d-1}/ω_d) ∫₀^π ϱ(r) sin^{d-1}(r) dr` of Proposition 2.15. -/
def sphereMass (d : ℕ) (ϱ : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (sphereArea (d - 1) / sphereArea d) *
    ∫⁻ r in Ioo 0 Real.pi, ϱ r * ENNReal.ofReal (Real.sin r ^ (d - 1))

/-! ### The average along the geodesics -/

private theorem continuous_circlePoint_normRep (hd : 1 ≤ d) : Continuous (circlePoint d) := by
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def, coe_circlePoint hd]
  fun_prop

/-- The derivative of `t ↦ f (g γ(t))`. -/
private def geodesicDeriv (f : Sph d → ℝ) (g : Rot d) (t : ℝ) : ℝ :=
  ⟪sphereGrad f (g • circlePoint d t), (g : Amb d →L[ℝ] Amb d) (circleTangent d t)⟫_ℝ

private theorem continuous_geodesicDeriv (hd : 1 ≤ d) {f : Sph d → ℝ} (hf : IsSphereC1 f) :
    Continuous fun q : Rot d × ℝ ↦ geodesicDeriv f q.1 q.2 := by
  have h1 : Continuous fun q : Rot d × ℝ ↦ q.1 • circlePoint d q.2 :=
    continuous_smul.comp (continuous_fst.prodMk
      ((continuous_circlePoint_normRep hd).comp continuous_snd))
  have h2 : Continuous fun q : Rot d × ℝ ↦ (q.1 : Amb d →L[ℝ] Amb d) (circleTangent d q.2) := by
    have hc : Continuous (circleTangent d) := by
      unfold circleTangent
      fun_prop
    exact (continuous_subtypeVal.comp continuous_fst).clm_apply (hc.comp continuous_snd)
  exact (hf.continuous_sphereGrad.comp h1).inner h2

private theorem integral_geodesicDeriv (hd : 1 ≤ d) {f : Sph d → ℝ} (hf : IsSphereC1 f)
    (g : Rot d) (r : ℝ) :
    ∫ t in (0 : ℝ)..r, geodesicDeriv f g t =
      f (g • circlePoint d r) - f (g • circlePoint d 0) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ f (g • circlePoint d s))
    (fun t _ ↦ hf.hasDerivAt_geodesic hd g t)
    (((continuous_geodesicDeriv hd hf).comp (Continuous.prodMk_right g)).intervalIntegrable _ _)

/-- Formula (1): the interaction as an average over the geodesics. -/
private theorem sphereInteraction_eq_haarRot (hd : 1 ≤ d) {f : Sph d → ℝ} (hf : Continuous f)
    (p : ℝ) {ϱ : ℝ → ℝ≥0∞} (hϱ : Measurable ϱ) :
    sphereInteraction p ϱ f =
      ENNReal.ofReal (sphereArea (d - 1) / sphereArea d) *
        ∫⁻ r in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin r ^ (d - 1)) *
          ((∫⁻ g, ‖f (g • circlePoint d 0) - f (g • circlePoint d r)‖ₑ ^ p ∂haarRot d) *
            (ENNReal.ofReal r ^ p)⁻¹ * ϱ r) := by
  have hgeo : Measurable fun q : Sph d × Sph d ↦ geoDist q.1 q.2 :=
    (Real.continuous_arccos.comp (by fun_prop)).measurable
  have hF : Measurable (Function.uncurry fun x y : Sph d ↦
      ‖f x - f y‖ₑ ^ p / ENNReal.ofReal (geoDist x y) ^ p * ϱ (geoDist x y)) :=
    ((((hf.comp continuous_fst).sub (hf.comp continuous_snd)).measurable.eNorm.pow_const p).div
      (hgeo.ennreal_ofReal.pow_const p)).mul (hϱ.comp hgeo)
  rw [sphereInteraction, lintegral_lintegral_sphere hd hF]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hdist (g : Rot d) : geoDist (g • circlePoint d 0) (g • circlePoint d r) = r := by
    have h : |(0 : ℝ) - r| = r := by rw [zero_sub, abs_neg, abs_of_pos hr.1]
    rw [geoDist_smul_circlePoint hd g (h.le.trans hr.2.le), h]
  have hm : Measurable fun g : Rot d ↦
      ‖f (g • circlePoint d 0) - f (g • circlePoint d r)‖ₑ ^ p := by
    have h (s : ℝ) : Continuous fun g : Rot d ↦ f (g • circlePoint d s) :=
      hf.comp (by fun_prop)
    exact ((h 0).sub (h r)).measurable.eNorm.pow_const p
  simp only [hdist, div_eq_mul_inv]
  rw [lintegral_mul_const _ (hm.mul_const _), lintegral_mul_const _ hm]

/-- Jensen's inequality along the geodesics. -/
private theorem lintegral_haarRot_sub_rpow_le (hd : 1 ≤ d) {f : Sph d → ℝ} (hf : IsSphereC1 f)
    {p : ℝ} (hp : 1 ≤ p) {r : ℝ} (hr : 0 < r) :
    ∫⁻ g, ‖f (g • circlePoint d 0) - f (g • circlePoint d r)‖ₑ ^ p ∂haarRot d ≤
      ENNReal.ofReal r ^ p * (ENNReal.ofReal (bbmConst d p) *
        ∫⁻ x, ‖sphereGrad f x‖ₑ ^ p ∂normSphereMeasure d) := by
  set R := ENNReal.ofReal r with hR
  have hR0 : R ≠ 0 := by simpa [hR] using hr
  have hRt : R ≠ ⊤ := ENNReal.ofReal_ne_top
  set κ : Measure ℝ := R⁻¹ • volume.restrict (Ioc 0 r)
  have : IsProbabilityMeasure κ := ⟨by
    simp only [κ, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      smul_eq_mul, ← hR]
    exact ENNReal.inv_mul_cancel hR0 hRt⟩
  have hDm : Measurable fun q : Rot d × ℝ ↦ ‖geodesicDeriv f q.1 q.2‖ₑ ^ p :=
    (continuous_geodesicDeriv hd hf).measurable.eNorm.pow_const p
  -- Jensen for a fixed rotation
  have hJ (g : Rot d) : ‖f (g • circlePoint d 0) - f (g • circlePoint d r)‖ₑ ^ p ≤
      R ^ p * R⁻¹ * ∫⁻ t in Ioc 0 r, ‖geodesicDeriv f g t‖ₑ ^ p := by
    have hm : Measurable fun t ↦ ‖geodesicDeriv f g t‖ₑ :=
      ((continuous_geodesicDeriv hd hf).comp (Continuous.prodMk_right g)).measurable.eNorm
    have h1 : ‖f (g • circlePoint d 0) - f (g • circlePoint d r)‖ₑ ≤
        R * ∫⁻ t, ‖geodesicDeriv f g t‖ₑ ∂κ := by
      rw [eNorm_sub_rev, ← integral_geodesicDeriv hd hf, intervalIntegral.integral_of_le hr.le]
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
      simp only [κ, lintegral_smul_measure, smul_eq_mul]
      rw [← mul_assoc, ENNReal.mul_inv_cancel hR0 hRt, one_mul]
    refine (ENNReal.rpow_le_rpow h1 (zero_le_one.trans hp)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hp), mul_assoc]
    gcongr
    refine (rpow_lintegral_le hm.aemeasurable hp).trans_eq ?_
    simp only [κ, lintegral_smul_measure, smul_eq_mul]
  -- the average over the rotations does not depend on the time
  have hflow (t : ℝ) : ∫⁻ g, ‖geodesicDeriv f g t‖ₑ ^ p ∂haarRot d =
      ENNReal.ofReal (bbmConst d p) * ∫⁻ x, ‖sphereGrad f x‖ₑ ^ p ∂normSphereMeasure d := by
    rw [← lintegral_haarRot_inner hd (zero_lt_one.trans_le hp)
      hf.continuous_sphereGrad.measurable (inner_sphereGrad_self f)]
    exact lintegral_haarRot_flow hd t 0
      (fun q ↦ ‖⟪sphereGrad f q.1, q.2.2⟫_ℝ‖ₑ ^ p)
  refine (lintegral_mono hJ).trans_eq ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hp) hRt) (ENNReal.inv_ne_top.2 hR0)),
    lintegral_lintegral_swap hDm.aemeasurable]
  simp only [hflow, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ← hR]
  rw [mul_assoc, mul_comm _ R, ← mul_assoc R⁻¹, ENNReal.inv_mul_cancel hR0 hRt, one_mul]

/-- **Proposition 2.15** for a `C¹` function. -/
private theorem sphereInteraction_le_of_isSphereC1 (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : IsSphereC1 f) {p : ℝ} (hp : 1 ≤ p) {ϱ : ℝ → ℝ≥0∞} (hϱ : Measurable ϱ) :
    sphereInteraction p ϱ f ≤ ENNReal.ofReal (bbmConst d p) * sphereMass d ϱ *
      ∫⁻ x, ‖sphereGrad f x‖ₑ ^ p ∂normSphereMeasure d := by
  set E := ∫⁻ x, ‖sphereGrad f x‖ₑ ^ p ∂normSphereMeasure d
  set K := ENNReal.ofReal (bbmConst d p)
  have hm : Measurable fun r ↦ ϱ r * ENNReal.ofReal (Real.sin r ^ (d - 1)) := by fun_prop
  have h : ∫⁻ r in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin r ^ (d - 1)) *
        ((∫⁻ g, ‖f (g • circlePoint d 0) - f (g • circlePoint d r)‖ₑ ^ p ∂haarRot d) *
          (ENNReal.ofReal r ^ p)⁻¹ * ϱ r) ≤
      ∫⁻ r in Ioo 0 Real.pi, (K * E) * (ϱ r * ENNReal.ofReal (Real.sin r ^ (d - 1))) := by
    refine setLIntegral_mono (hm.const_mul _) fun r hr ↦ ?_
    have hR0 : ENNReal.ofReal r ^ p ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hr.1) ENNReal.ofReal_ne_top).ne'
    have hRt : ENNReal.ofReal r ^ p ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hp) ENNReal.ofReal_ne_top
    have h1 : (∫⁻ g, ‖f (g • circlePoint d 0) - f (g • circlePoint d r)‖ₑ ^ p ∂haarRot d) *
        (ENNReal.ofReal r ^ p)⁻¹ ≤ K * E := by
      refine (mul_le_mul_left (lintegral_haarRot_sub_rpow_le hd hf hp hr.1) _).trans_eq ?_
      rw [mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel hR0 hRt, one_mul]
    refine (mul_le_mul_right (mul_le_mul_left h1 _) _).trans_eq ?_
    ring
  rw [sphereInteraction_eq_haarRot hd hf.continuous p hϱ, sphereMass]
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [lintegral_const_mul _ hm]
  ring

/-- **Proposition 2.15**: `I_{d,p}(ϱ, f) ≤ K_{d,p} Q(ϱ) ∫ |∇f|^p dσ`. -/
theorem sphereInteraction_le (hd : 1 ≤ d) {f : Sph d → ℝ} (hf : Integrable f (normSphereMeasure d))
    {p : ℝ} (hp : 1 ≤ p) {ϱ : ℝ → ℝ≥0∞} (hϱ : Measurable ϱ) :
    sphereInteraction p ϱ f ≤
      ENNReal.ofReal (bbmConst d p) * sphereMass d ϱ * sphereGradEnergy p f := by
  refine sphereInteraction_le_of_sphereRegularize hf hϱ fun n ↦ ?_
  refine (sphereInteraction_le_of_isSphereC1 hd (isSphereC1_sphereRegularize hf n) hp hϱ).trans ?_
  gcongr
  exact lintegral_sphereGrad_sphereRegularize_le hd hf hp n

/-- **Proposition 2.15**, for functions of bounded variation:
`I_{d,1}(ϱ, f) ≤ K_d Q(ϱ) [f]_{BV}`. -/
theorem sphereInteraction_one_le (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) {ϱ : ℝ → ℝ≥0∞} (hϱ : Measurable ϱ) :
    sphereInteraction 1 ϱ f ≤
      ENNReal.ofReal (bbmConst d 1) * sphereMass d ϱ * sphereTotalVar f := by
  refine sphereInteraction_le_of_sphereRegularize hf hϱ fun n ↦ ?_
  refine (sphereInteraction_le_of_isSphereC1 hd (isSphereC1_sphereRegularize hf n) le_rfl
    hϱ).trans ?_
  gcongr
  simpa only [ENNReal.rpow_one] using
    lintegral_sphereGrad_sphereRegularize_le_sphereTotalVar hd hf n

/-! ### The lower bound -/

/-- Uniform differentiability along all the geodesics at once. -/
private theorem exists_forall_le_abs_sub_geodesic (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : IsSphereC1 f) {η : ℝ} (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ δ ≤ Real.pi ∧ ∀ g : Rot d, ∀ r ∈ Ioo 0 δ,
      r * (|geodesicDeriv f g 0| - η) ≤ |f (g • circlePoint d 0) - f (g • circlePoint d r)| := by
  have hc := continuous_geodesicDeriv hd hf
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ g ∈ (univ : Set (Rot d)),
      |geodesicDeriv f g t - geodesicDeriv f g 0| < η := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun g _ ↦ ?_
    have h1 : Continuous fun q : ℝ × Rot d ↦
        |geodesicDeriv f q.2 q.1 - geodesicDeriv f q.2 0| :=
      ((hc.comp continuous_swap).sub
        (hc.comp (continuous_snd.prodMk continuous_const))).abs
    exact (h1.tendsto (0, g)).eventually_lt_const (by simpa using hη)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨min ε Real.pi, lt_min hε Real.pi_pos, min_le_right _ _, fun g r hr ↦ ?_⟩
  have hr0 : 0 < r := hr.1
  have hint : IntervalIntegrable (geodesicDeriv f g) volume 0 r :=
    (hc.comp (Continuous.prodMk_right g)).intervalIntegrable _ _
  have hle : ‖∫ t in (0 : ℝ)..r, (geodesicDeriv f g t - geodesicDeriv f g 0)‖ ≤
      η * |r - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [uIoc_of_le hr0.le] at ht
    refine (hball ?_ g (mem_univ g)).le
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2.trans_lt (hr.2.trans_le (min_le_left _ _))
  rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
    integral_geodesicDeriv hd hf, intervalIntegral.integral_const, sub_zero, abs_of_pos hr0,
    smul_eq_mul, Real.norm_eq_abs] at hle
  have h2 := abs_sub_abs_le_abs_sub (r * geodesicDeriv f g 0)
    (f (g • circlePoint d r) - f (g • circlePoint d 0))
  rw [abs_mul, abs_of_pos hr0, abs_sub_comm (r * geodesicDeriv f g 0)] at h2
  rw [abs_sub_comm (f (g • circlePoint d 0))]
  linarith

/-- The mass of `ϱ` in the cap of radius `δ` about a point. -/
private theorem setLIntegral_cap_eq (hd : 1 ≤ d) (y : Sph d) {ϱ : ℝ → ℝ≥0∞} (hϱ : Measurable ϱ)
    {δ : ℝ} (hδ : δ ≤ Real.pi) :
    ∫⁻ x in {x | δ ≤ geoDist x y}ᶜ, ϱ (geoDist x y) ∂normSphereMeasure d =
      ENNReal.ofReal (sphereArea (d - 1) / sphereArea d) *
        ∫⁻ r in Ioo 0 δ, ϱ r * ENNReal.ofReal (Real.sin r ^ (d - 1)) := by
  have hgeo : Measurable fun x : Sph d ↦ geoDist x y :=
    (Real.continuous_arccos.comp (by fun_prop)).measurable
  have hS : MeasurableSet {x : Sph d | δ ≤ geoDist x y} := hgeo measurableSet_Ici
  have h1 : ∫⁻ x in {x | δ ≤ geoDist x y}ᶜ, ϱ (geoDist x y) ∂normSphereMeasure d =
      ∫⁻ x, (Iio δ).indicator ϱ (geoDist x y) ∂normSphereMeasure d := by
    rw [← lintegral_indicator hS.compl]
    refine lintegral_congr fun x ↦ ?_
    by_cases h : δ ≤ geoDist x y <;> simp [indicator, h, ← not_le]
  have h2 : (fun r ↦ (Iio δ).indicator ϱ r * ENNReal.ofReal (Real.sin r ^ (d - 1))) =
      (Iio δ).indicator fun r ↦ ϱ r * ENNReal.ofReal (Real.sin r ^ (d - 1)) := by
    ext r
    exact (indicator_mul_left (Iio δ) ϱ fun r ↦ ENNReal.ofReal (Real.sin r ^ (d - 1))).symm
  rw [h1, lintegral_comp_geoDist hd y (hϱ.indicator measurableSet_Iio), h2,
    setLIntegral_indicator measurableSet_Iio, inter_comm, Ioo_inter_Iio, min_eq_right hδ]

/-- The mass of a mollifier concentrates in every cap. -/
private theorem tendsto_cap_mass (hd : 1 ≤ d) {ι : Type*} {l : Filter ι} {ϱ : ι → ℝ → ℝ≥0∞}
    (hϱ : IsSphereMollifier d l ϱ) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) :
    Tendsto (fun i ↦ ENNReal.ofReal (sphereArea (d - 1) / sphereArea d) *
      ∫⁻ r in Ioo 0 δ, ϱ i r * ENNReal.ofReal (Real.sin r ^ (d - 1))) l (𝓝 1) := by
  set y := circlePoint d 0
  have hgeo : Measurable fun x : Sph d ↦ geoDist x y :=
    (Real.continuous_arccos.comp (by fun_prop)).measurable
  have hS : MeasurableSet {x : Sph d | δ ≤ geoDist x y} := hgeo measurableSet_Ici
  have h0 := hϱ.tendsto_compl_cap y δ hδ
  have h := ENNReal.Tendsto.sub (hϱ.tendsto_lintegral y) h0 (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at h
  refine h.congr' ?_
  filter_upwards [h0.eventually_lt_const zero_lt_one] with i hi
  rw [← setLIntegral_cap_eq hd y (hϱ.measurable i) hδπ, ← lintegral_add_compl _ hS]
  exact ENNReal.add_sub_cancel_left (ne_top_of_lt hi)

/-- The lower bound with a loss `η` in the derivative. -/
private theorem lintegral_sub_le_liminf_sphereInteraction (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : IsSphereC1 f) {p : ℝ} (hp : 1 ≤ p) {ι : Type*} {l : Filter ι} {ϱ : ι → ℝ → ℝ≥0∞}
    (hϱ : IsSphereMollifier d l ϱ) {η : ℝ} (hη : 0 < η) :
    ∫⁻ g, ENNReal.ofReal (|geodesicDeriv f g 0| - η) ^ p ∂haarRot d ≤
      liminf (fun i ↦ sphereInteraction p (ϱ i) f) l := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  obtain ⟨δ, hδ, hδπ, h⟩ := exists_forall_le_abs_sub_geodesic hd hf hη
  set c := ∫⁻ g, ENNReal.ofReal (|geodesicDeriv f g 0| - η) ^ p ∂haarRot d with hc
  set C := ENNReal.ofReal (sphereArea (d - 1) / sphereArea d)
  have hle (i : ι) : c * (C * ∫⁻ r in Ioo 0 δ, ϱ i r * ENNReal.ofReal (Real.sin r ^ (d - 1))) ≤
      sphereInteraction p (ϱ i) f := by
    have hm : Measurable fun r ↦ ϱ i r * ENNReal.ofReal (Real.sin r ^ (d - 1)) := by
      have := hϱ.measurable i
      fun_prop
    rw [sphereInteraction_eq_haarRot hd hf.continuous p (hϱ.measurable i), mul_left_comm,
      ← lintegral_const_mul _ hm]
    refine mul_le_mul_right ((setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_).trans
      (lintegral_mono_set (Ioo_subset_Ioo_right hδπ))) _
    have hr0 : 0 < r := hr.1
    have hR0 : ENNReal.ofReal r ^ p ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hr0) ENNReal.ofReal_ne_top).ne'
    have hRt : ENNReal.ofReal r ^ p ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.ofReal_ne_top
    have h1 : ENNReal.ofReal r ^ p * c ≤
        ∫⁻ g, ‖f (g • circlePoint d 0) - f (g • circlePoint d r)‖ₑ ^ p ∂haarRot d := by
      rw [hc, ← lintegral_const_mul' _ _ hRt]
      refine lintegral_mono fun g ↦ ?_
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0, ← ENNReal.ofReal_mul hr0.le,
        Real.eNorm_eq_ofReal_abs]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (h g r hr)) hp0
    have h2 : c ≤ (∫⁻ g, ‖f (g • circlePoint d 0) - f (g • circlePoint d r)‖ₑ ^ p ∂haarRot d) *
        (ENNReal.ofReal r ^ p)⁻¹ := by
      refine le_of_eq_of_le ?_ (mul_le_mul_left h1 _)
      rw [mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel hR0 hRt, one_mul]
    refine le_of_eq_of_le ?_ (mul_le_mul_right (mul_le_mul_left h2 _) _)
    ring
  rcases l.eq_or_neBot with rfl | _
  · simp
  have hlim : Tendsto (fun i ↦ c *
      (C * ∫⁻ r in Ioo 0 δ, ϱ i r * ENNReal.ofReal (Real.sin r ^ (d - 1)))) l (𝓝 c) := by
    have h' := ENNReal.Tendsto.const_mul (a := c) (tendsto_cap_mass hd hϱ hδ hδπ)
      (Or.inl one_ne_zero)
    rwa [mul_one] at h'
  exact hlim.liminf_eq.symm.le.trans (liminf_le_liminf (Eventually.of_forall hle))

/-- The lower bound for a `C¹` function, for any filter. -/
private theorem lintegral_sub_le_of_isSphereC1 (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : IsSphereC1 f) {p : ℝ} (hp : 1 ≤ p) {ι : Type*} {l : Filter ι} {ϱ : ι → ℝ → ℝ≥0∞}
    (hϱ : IsSphereMollifier d l ϱ) :
    ENNReal.ofReal (bbmConst d p) * ∫⁻ x, ‖sphereGrad f x‖ₑ ^ p ∂normSphereMeasure d ≤
      liminf (fun i ↦ sphereInteraction p (ϱ i) f) l := by
  refine (le_liminf_lintegral_haarRot_inner hd (zero_lt_one.trans_le hp)
    hf.continuous_sphereGrad.measurable (inner_sphereGrad_self f)).trans ?_
  refine liminf_le_of_le (h := fun b hb ↦ ?_)
  obtain ⟨η, hη, hη0⟩ := (hb.and self_mem_nhdsWithin).exists
  exact hη.trans (lintegral_sub_le_liminf_sphereInteraction hd hf hp hϱ hη0)

/-- The two bounds give the norm representation. -/
private theorem tendsto_sphereInteraction_aux (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) {p : ℝ} (hp : 1 ≤ p) {ι : Type*} {l : Filter ι}
    {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsSphereMollifier d l ϱ) {E : ℝ≥0∞}
    (hup : ∀ i, sphereInteraction p (ϱ i) f ≤
      ENNReal.ofReal (bbmConst d p) * sphereMass d (ϱ i) * E)
    (hE : E ≤ liminf (fun n ↦
      ∫⁻ x, ‖sphereGrad (sphereRegularize f n) x‖ₑ ^ p ∂normSphereMeasure d) atTop) :
    Tendsto (fun i ↦ sphereInteraction p (ϱ i) f) l
      (𝓝 (ENNReal.ofReal (bbmConst d p) * E)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  set K := ENNReal.ofReal (bbmConst d p) with hK
  have hK0 : K ≠ 0 := by
    have h1 : (0 : ℝ) < d := by exact_mod_cast hd
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < d / 2 by positivity)
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (p + 1) / 2 by linarith)
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (d + p) / 2 by linarith)
    have h5 : 0 < bbmConst d p := by
      unfold bbmConst
      positivity
    simpa [hK] using h5
  have hKt : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmass : Tendsto (fun i ↦ sphereMass d (ϱ i)) l (𝓝 1) :=
    (hϱ.tendsto_lintegral (circlePoint d 0)).congr fun i ↦
      lintegral_comp_geoDist hd _ (hϱ.measurable i)
  have hU : Tendsto (fun i ↦ K * sphereMass d (ϱ i) * E) l (𝓝 (K * E)) := by
    have h1 := ENNReal.Tendsto.const_mul (a := K) hmass (Or.inr hKt)
    rw [mul_one] at h1
    exact ENNReal.Tendsto.mul_const h1 (Or.inl hK0)
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · set L := liminf (fun i ↦ sphereInteraction p (ϱ i) f) l
    have hn (n : ℕ) :
        K * ∫⁻ x, ‖sphereGrad (sphereRegularize f n) x‖ₑ ^ p ∂normSphereMeasure d ≤ L := by
      refine (lintegral_sub_le_of_isSphereC1 hd (isSphereC1_sphereRegularize hf n) hp hϱ).trans
        (liminf_le_liminf (Eventually.of_forall fun i ↦ ?_))
      exact sphereInteraction_sphereRegularize_le hf hp (hϱ.measurable i) n
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hK0) (Or.inl hKt)]
    refine hE.trans (liminf_le_of_le (h := fun b hb ↦ ?_))
    obtain ⟨n, hbn⟩ := hb.exists
    refine hbn.trans ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hK0) (Or.inl hKt), mul_comm]
    exact hn n
  · exact (limsup_le_limsup (Eventually.of_forall hup)).trans_eq hU.limsup_eq

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ϱ : ι → ℝ → ℝ≥0∞}

/-- The lower bound for a `C¹` function. -/
theorem lintegral_sphereGrad_le_liminf_sphereInteraction (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : IsSphereC1 f) {p : ℝ} (hp : 1 ≤ p) (hϱ : IsSphereMollifier d l ϱ) :
    ENNReal.ofReal (bbmConst d p) * ∫⁻ x, ‖sphereGrad f x‖ₑ ^ p ∂normSphereMeasure d ≤
      liminf (fun i ↦ sphereInteraction p (ϱ i) f) l :=
  lintegral_sub_le_of_isSphereC1 hd hf hp hϱ

/-- **Theorem 2.4**, `1 < p < ∞`; the limit is `∞` if `f` is not in `W^{1,p}`. The paper assumes
that `f ∈ L^p`. -/
theorem tendsto_sphereInteraction (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) {p : ℝ} (hp : 1 < p)
    (hϱ : IsSphereMollifier d l ϱ) :
    Tendsto (fun i ↦ sphereInteraction p (ϱ i) f) l
      (𝓝 (ENNReal.ofReal (bbmConst d p) * sphereGradEnergy p f)) :=
  tendsto_sphereInteraction_aux hd hf hp.le hϱ
    (fun i ↦ sphereInteraction_le hd hf hp.le (hϱ.measurable i))
    (sphereGradEnergy_le_liminf_sphereRegularize hd hf hp)

/-- **Theorem 2.4**, `p = 1`: the limit is `K_d [f]_{BV}`. -/
theorem tendsto_sphereInteraction_one (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) (hϱ : IsSphereMollifier d l ϱ) :
    Tendsto (fun i ↦ sphereInteraction 1 (ϱ i) f) l
      (𝓝 (ENNReal.ofReal (bbmConst d 1) * sphereTotalVar f)) := by
  refine tendsto_sphereInteraction_aux hd hf le_rfl hϱ
    (fun i ↦ sphereInteraction_one_le hd hf (hϱ.measurable i)) ?_
  simpa only [ENNReal.rpow_one] using sphereTotalVar_le_liminf_sphereRegularize hd hf

/-- **Theorem 2.4**, `p = 1` and `f ∈ W^{1,1}`: the limit is `K_d ∫ |∇f|`. -/
theorem tendsto_sphereInteraction_one_of_isSphereWeakGradient (hd : 1 ≤ d) {f : Sph d → ℝ}
    {G : Sph d → Amb d} (hG : IsSphereWeakGradient f G) (hϱ : IsSphereMollifier d l ϱ) :
    Tendsto (fun i ↦ sphereInteraction 1 (ϱ i) f) l
      (𝓝 (ENNReal.ofReal (bbmConst d 1) * sphereGradEnergy 1 f)) := by
  have h : sphereTotalVar f = sphereGradEnergy 1 f := by
    simp only [hG.sphereTotalVar_eq, hG.sphereGradEnergy_eq, ENNReal.rpow_one]
  rw [← h]
  exact tendsto_sphereInteraction_one hd hG.integrable hϱ

end LinearStatistics
