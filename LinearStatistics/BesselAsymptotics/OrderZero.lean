/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.BesselAsymptotics.Wave
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The asymptotics of `J₀`

`√r J₀(r) - √(2/π) cos (r - π/4) → 0` as `r → ∞`, from Bessel's integral and the Fresnel integral
`∫₀^∞ e^{-ix²} dx = (√π/2) e^{-iπ/4}`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Complex intervalIntegral

namespace LinearStatistics

/-- The integrand `e^{-s x²}` of the Fresnel integral. -/
private def fresnelFun (s : ℂ) (x : ℝ) : ℂ := Complex.exp (-s * (x : ℂ) ^ 2)

private lemma norm_fresnelFun_le {s : ℂ} (hs : 0 ≤ s.re) (x : ℝ) : ‖fresnelFun s x‖ ≤ 1 := by
  rw [fresnelFun, Complex.norm_exp, Real.exp_le_one_iff, ← ofReal_pow, mul_comm, re_ofReal_mul,
    neg_re]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (neg_nonpos.2 hs)

/-- The error of the truncated integral, uniformly in the damping `ε`. -/
private lemma norm_fresnel_sub_le {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    ‖(∫ x in Ioc 0 T, fresnelFun (ε + I) x) -
      (Real.pi / (ε + I)) ^ (1 / 2 : ℂ) / 2‖ ≤ T⁻¹ := by
  set s : ℂ := ε + I with hs
  have hsre0 : 0 < s.re := by simpa [hs] using hε
  have hs1 : 1 ≤ ‖s‖ := by
    refine le_trans ?_ (abs_im_le_norm s)
    simp [hs]
  have hs0 : s ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hs1)
  have hint : Integrable (fresnelFun s) := integrable_cexp_neg_mul_sq hsre0
  have hsplit : ∫ x in Ioi (0 : ℝ), fresnelFun s x =
      (∫ x in Ioc 0 T, fresnelFun s x) + ∫ x in Ioi T, fresnelFun s x := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn
      hint.integrableOn, Ioc_union_Ioi_eq_Ioi hT.le]
  have htot : ∫ x in Ioi (0 : ℝ), fresnelFun s x = (Real.pi / s) ^ (1 / 2 : ℂ) / 2 :=
    integral_gaussian_complex_Ioi hsre0
  rw [← htot, hsplit, sub_add_cancel_left, norm_neg]
  -- integration by parts on the tail
  set q : ℝ → ℂ := fun x ↦ fresnelFun s x * (((x ^ (-2 : ℝ) : ℝ)) : ℂ) / (2 * s) with hq
  set G : ℝ → ℂ := fun x ↦ -(fresnelFun s x / (2 * s * x)) with hG
  have hbq : ∀ x, 0 < x → ‖q x‖ ≤ x ^ (-2 : ℝ) / 2 := by
    intro x hx
    rw [hq]
    dsimp only
    rw [norm_div, norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), norm_mul,
      Complex.norm_two]
    gcongr
    · exact mul_le_of_le_one_left (Real.rpow_nonneg hx.le _) (norm_fresnelFun_le hsre0.le x)
    · linarith
  have hg : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ) / 2) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hT).div_const _
  have hqi : IntegrableOn q (Ioi T) := by
    refine hg.mono' (by unfold q fresnelFun; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : T < x)
    exact hbq x (hT.trans hx)
  have hGb : ∀ x, 0 < x → ‖G x‖ ≤ x⁻¹ / 2 := by
    intro x hx
    rw [hG]
    dsimp only
    rw [norm_neg, norm_div, norm_mul, norm_mul, Complex.norm_two, norm_real,
      Real.norm_of_nonneg hx.le, show x⁻¹ / 2 = 1 / (2 * 1 * x) by ring]
    gcongr
    exact norm_fresnelFun_le hsre0.le x
  have hGlim : Tendsto G atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ x⁻¹ / 2) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.div_const (2 : ℝ)
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_gt_atTop 0] with x hx using hGb x hx
  have hGd : ∀ x ∈ Ici T, HasDerivAt G (fresnelFun s x + q x) x := by
    intro x (hx : T ≤ x)
    have hx0 : 0 < x := hT.trans_le hx
    have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx0.ne'
    have h1 : HasDerivAt (fresnelFun s) (fresnelFun s x * (-s * (2 * x))) x := by
      have h := ((hasDerivAt_id x).ofReal_comp.pow 2).const_mul (-s)
      exact h.cexp.congr_deriv (by simp [fresnelFun])
    have h2 : HasDerivAt (fun y : ℝ ↦ 2 * s * (y : ℂ)) (2 * s) x := by
      simpa using (hasDerivAt_id x).ofReal_comp.const_mul (2 * s)
    refine (h1.div h2 (mul_ne_zero (mul_ne_zero two_ne_zero hs0) hxc)).neg.congr_deriv ?_
    rw [hq]
    dsimp only
    rw [Real.rpow_neg hx0.le, Real.rpow_two]
    push_cast
    field_simp
    ring
  have key : ∫ x in Ioi T, (fresnelFun s x + q x) = 0 - G T :=
    integral_Ioi_of_hasDerivAt_of_tendsto' hGd (hint.integrableOn.add hqi) hGlim
  rw [integral_add hint.integrableOn hqi, zero_sub] at key
  rw [eq_sub_of_add_eq key]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖-G T‖ ≤ T⁻¹ / 2 := by
    rw [norm_neg]
    exact hGb T hT
  have h2 : ‖∫ x in Ioi T, q x‖ ≤ T⁻¹ / 2 := by
    refine (MeasureTheory.norm_integral_le_of_norm_le hg ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : T < x)
      exact hbq x (hT.trans hx)
    · rw [MeasureTheory.integral_div, integral_Ioi_rpow_of_lt (by norm_num) hT,
        show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
      ring
  linarith

/-- The Fresnel integral. -/
private lemma tendsto_fresnel : Tendsto (fun T : ℝ ↦ ∫ x in Ioc 0 T, fresnelFun I x) atTop
    (𝓝 (((√Real.pi / 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi / 4 : ℝ) * I))) := by
  have hπ := Real.pi_pos
  have hdiv : (Real.pi : ℂ) / I = (Real.pi : ℂ) * -I := by rw [div_eq_mul_inv, inv_I]
  have hne : (Real.pi : ℂ) * -I ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 hπ.ne') (neg_ne_zero.2 I_ne_zero)
  have hval : (Real.pi / I : ℂ) ^ (1 / 2 : ℂ) / 2 =
      ((√Real.pi / 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi / 4 : ℝ) * I) := by
    have h1 : ((√Real.pi : ℝ) : ℂ) = Complex.exp ((Real.log Real.pi / 2 : ℝ) : ℂ) := by
      rw [← ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hπ, mul_one_div]
    rw [hdiv, cpow_def_of_ne_zero hne, log_ofReal_mul hπ (neg_ne_zero.2 I_ne_zero), log_neg_I,
      ofReal_div, ofReal_ofNat, h1, div_mul_eq_mul_div, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [← hval, tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ T : ℝ, 0 < T → ‖(∫ x in Ioc 0 T, fresnelFun I x) -
      (Real.pi / I : ℂ) ^ (1 / 2 : ℂ) / 2‖ ≤ T⁻¹ := by
    intro T hT
    have h1 : Tendsto (fun ε : ℝ ↦ ∫ x in Ioc 0 T, fresnelFun (ε + I) x) (𝓝[>] 0)
        (𝓝 (∫ x in Ioc 0 T, fresnelFun I x)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
        (Eventually.of_forall fun ε ↦ by unfold fresnelFun; fun_prop) ?_
        (integrable_const _) (ae_of_all _ fun x ↦ ?_)
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact ae_of_all _ fun x ↦ norm_fresnelFun_le (by simpa using hε.le) x
      · have : Continuous fun ε : ℝ ↦ fresnelFun (ε + I) x := by unfold fresnelFun; fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε : ℝ ↦ (Real.pi / ((ε : ℂ) + I)) ^ (1 / 2 : ℂ) / 2)
        (𝓝[>] 0) (𝓝 ((Real.pi / I : ℂ) ^ (1 / 2 : ℂ) / 2)) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ (Real.pi / ((ε : ℂ) + I)) ^ (1 / 2 : ℂ)) 0 := by
        refine ContinuousAt.cpow (continuousAt_const.div (by fun_prop) (by simp))
          continuousAt_const (mem_slitPlane_iff.2 (Or.inr ?_))
        rw [ofReal_zero, zero_add, hdiv]
        simp [hπ.ne']
      have := hc.tendsto
      simp only [ofReal_zero, zero_add] at this
      exact (this.mono_left nhdsWithin_le_nhds).div_const _
    refine le_of_tendsto (h1.sub h2).norm ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact norm_fresnel_sub_le hε hT
  refine squeeze_zero' (Eventually.of_forall fun T ↦ norm_nonneg _) ?_ tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop 0] with T hT
  exact hbound T hT

/-- The substitution `v = x²` and `y = √t x` in the principal part. -/
private lemma sqrt_mul_integral_inv_sqrt {t : ℝ} (ht : 0 < t) :
    (√t : ℂ) * (∫ v in Ioo (0 : ℝ) 1, (((√v)⁻¹ : ℝ) : ℂ) * Complex.exp (-(t * v * I))) =
      2 * ∫ y in Ioc 0 √t, fresnelFun I y := by
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have himg : (fun x : ℝ ↦ x ^ 2) '' Ioo 0 1 = Ioo 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨pow_pos hx.1 2, pow_lt_one₀ hx.1.le hx.2 two_ne_zero⟩
    · have h := intermediate_value_Ioo (f := fun x : ℝ ↦ x ^ 2) (zero_le_one' ℝ) (by fun_prop)
      simpa using h
  have hinj : InjOn (fun x : ℝ ↦ x ^ 2) (Ioo 0 1) := fun x hx y hy h ↦
    (sq_eq_sq₀ hx.1.le hy.1.le).1 h
  have h1 : ∫ v in Ioo (0 : ℝ) 1, (((√v)⁻¹ : ℝ) : ℂ) * Complex.exp (-(t * v * I)) =
      2 * ∫ x in (0 : ℝ)..1, fresnelFun I (√t * x) := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (f' := fun x : ℝ ↦ 2 * x) (fun x _ ↦ by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt)
      hinj, integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.1.ne'
    have htc : (√t : ℂ) ^ 2 = t := by rw [← ofReal_pow, Real.sq_sqrt ht.le]
    rw [Real.sqrt_sq hx.1.le, abs_of_pos (mul_pos two_pos hx.1), real_smul, fresnelFun,
      ofReal_mul (√t), mul_pow, htc]
    push_cast
    field_simp
  have h2 := integral_comp_mul_left (a := 0) (b := 1) (fresnelFun I) hst.ne'
  rw [mul_zero, mul_one, integral_of_le hst.le, real_smul] at h2
  rw [h1, h2, ofReal_inv]
  have : (√t : ℂ) ≠ 0 := ofReal_ne_zero.2 hst.ne'
  field_simp

/-- The smooth part of `(2 - v)^{-1/2}`: `(2 - v)^{-1/2} = 2^{-1/2} + v m(v)`. -/
private def zeroRest (v : ℝ) : ℝ := (√2 * (√2 * √(2 - v) + (2 - v)))⁻¹

private lemma continuousOn_sqrt_mul_zeroRest :
    ContinuousOn (fun v ↦ √v * zeroRest v) (Icc 0 1) := by
  refine Real.continuous_sqrt.continuousOn.mul (ContinuousOn.inv₀ (by fun_prop) fun v hv ↦ ?_)
  have : (0 : ℝ) < 2 - v := by linarith [hv.2]
  positivity

private lemma exists_hasDerivAt_sqrt_mul_zeroRest {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    ∃ d : ℝ, HasDerivAt (fun v ↦ √v * zeroRest v) d v ∧ 0 ≤ d := by
  have h2 : (0 : ℝ) < 2 - v := by linarith [hv.2]
  have hd : HasDerivAt (fun v : ℝ ↦ √2 * (√2 * √(2 - v) + (2 - v)))
      (√2 * (√2 * (-1 / (2 * √(2 - v))) + -1)) v :=
    (((((hasDerivAt_id v).const_sub 2).sqrt h2.ne').const_mul √2).add
      ((hasDerivAt_id v).const_sub 2)).const_mul √2
  have hpos : 0 < √2 * (√2 * √(2 - v) + (2 - v)) := by positivity
  refine ⟨_, (Real.hasDerivAt_sqrt hv.1.ne').mul (hd.inv hpos.ne'), ?_⟩
  have hneg : √2 * (√2 * (-1 / (2 * √(2 - v))) + -1) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (add_nonpos ?_ (by norm_num))
    exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  refine add_nonneg (mul_nonneg (by positivity) (inv_nonneg.2 hpos.le))
    (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (neg_nonneg.2 hneg) (sq_nonneg _)))

/-- The remainder integral is `O(1/t)`. -/
private lemma norm_integral_zeroRest_le {t : ℝ} (ht : 0 < t) :
    ‖∫ v in (0 : ℝ)..1, ((√v * zeroRest v : ℝ) : ℂ) * Complex.exp (-(t * v * I))‖ ≤
      2 * zeroRest 1 / t := by
  set h : ℝ → ℝ := fun v ↦ √v * zeroRest v with hh
  have hcont : ContinuousOn h (Icc 0 1) := continuousOn_sqrt_mul_zeroRest
  choose! h' hd hpos using fun v (hv : v ∈ Ioo (0 : ℝ) 1) ↦ exists_hasDerivAt_sqrt_mul_zeroRest hv
  have hint : IntervalIntegrable h' volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      (integrableOn_deriv_of_nonneg hcont hd hpos)
  have hh0 : h 0 = 0 := by simp [hh]
  have hh1 : h 1 = zeroRest 1 := by simp [hh]
  have hint' : ∫ v in (0 : ℝ)..1, h' v = zeroRest 1 := by
    rw [integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hd hint, hh0, hh1, sub_zero]
  set e : ℝ → ℂ := fun v ↦ Complex.exp (-(t * v * I)) with he
  have hec : Continuous e := by fun_prop
  have hed : ∀ v : ℝ, HasDerivAt e (e v * -(t * I)) v := by
    intro v
    have h1 : HasDerivAt (fun v : ℝ ↦ -((t : ℂ) * v * I)) (-(t * I)) v := by
      have h2 := (((hasDerivAt_id v).const_mul t).ofReal_comp.mul_const I).neg
      simp only [id_eq, mul_one, ofReal_mul] at h2
      exact h2
    exact h1.cexp
  have hne : ∀ v, ‖e v‖ = 1 := fun v ↦ by
    rw [he]
    simp [Complex.norm_exp]
  have hi1 : IntervalIntegrable (fun v ↦ (h v : ℂ) * e v) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact (continuous_ofReal.comp_continuousOn hcont).mul hec.continuousOn
  have hi2 : IntervalIntegrable (fun v ↦ (h' v : ℂ) * e v / -(t * I)) volume 0 1 := by
    refine IntervalIntegrable.div_const (IntervalIntegrable.mul_continuousOn ?_ hec.continuousOn) _
    exact ⟨hint.1.ofReal, hint.2.ofReal⟩
  have key : ∫ v in (0 : ℝ)..1, ((h' v : ℂ) * e v / -(t * I) + (h v : ℂ) * e v) =
      (h 1 : ℂ) * e 1 / -(t * I) - (h 0 : ℂ) * e 0 / -(t * I) := by
    refine integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (f := fun v ↦ (h v : ℂ) * e v / -(t * I)) ?_ (fun v hv ↦ ?_) (hi2.add hi1)
    · exact ((continuous_ofReal.comp_continuousOn hcont).mul hec.continuousOn).div_const _
    · refine (((hd v hv).ofReal_comp.mul (hed v)).div_const _).congr_deriv ?_
      field_simp
      simp only [hh]
      ring
  rw [intervalIntegral.integral_add hi2 hi1, hh0, ofReal_zero, zero_mul, zero_div, sub_zero,
    ← eq_sub_iff_add_eq'] at key
  have hnw : ‖(-(t * I) : ℂ)‖ = t := by simp [abs_of_pos ht]
  change ‖∫ v in (0 : ℝ)..1, (h v : ℂ) * e v‖ ≤ _
  rw [key, two_mul, add_div]
  refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [norm_div, norm_mul, hne, mul_one, hnw, hh1, norm_real, Real.norm_of_nonneg]
    exact inv_nonneg.2 (by positivity)
  · rw [intervalIntegral.integral_div, norm_div, hnw]
    gcongr
    rw [← hint']
    refine norm_integral_le_of_norm_le zero_le_one ?_ hint
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with v hv1 hv
    have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, lt_of_le_of_ne hv.2 hv1⟩
    rw [norm_mul, hne, mul_one, norm_real, Real.norm_of_nonneg (hpos v hv')]

/-- The substitution `v = 1 - cos θ`. -/
private lemma integral_exp_one_sub_cos (t : ℝ) :
    ∫ θ in Ioo (0 : ℝ) (Real.pi / 2), Complex.exp (-(t * (1 - Real.cos θ : ℝ) * I)) =
      ∫ v in Ioo (0 : ℝ) 1, ((((√v)⁻¹ * (√(2 - v))⁻¹ : ℝ)) : ℂ) *
        Complex.exp (-(t * v * I)) := by
  have hπ := Real.pi_pos
  have hcos : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), θ ∈ Icc (0 : ℝ) Real.pi := fun θ hθ ↦
    ⟨hθ.1, hθ.2.trans (by linarith)⟩
  have hinj : InjOn (fun θ ↦ 1 - Real.cos θ) (Ioo 0 (Real.pi / 2)) := by
    intro x hx y hy h
    exact Real.injOn_cos (hcos x (Ioo_subset_Icc_self hx)) (hcos y (Ioo_subset_Icc_self hy))
      (sub_right_injective h)
  have himg : (fun θ ↦ 1 - Real.cos θ) '' Ioo 0 (Real.pi / 2) = Ioo 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨θ, hθ, rfl⟩
      have h1 : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
      have h2 : Real.cos θ < 1 := by
        have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hθ.2.le hθ.1
        rwa [Real.cos_zero] at this
      exact ⟨by linarith, by linarith⟩
    · have h := intermediate_value_Ioo (f := fun θ ↦ 1 - Real.cos θ)
        (show (0 : ℝ) ≤ Real.pi / 2 by positivity) (by fun_prop)
      simpa using h
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (f' := fun θ ↦ Real.sin θ)
    (fun θ _ ↦ by simpa using ((Real.hasDerivAt_cos θ).const_sub 1).hasDerivWithinAt) hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
  have h1 : √(1 - Real.cos θ) * √(2 - (1 - Real.cos θ)) = Real.sin θ := by
    rw [← Real.sqrt_mul (by linarith [Real.cos_le_one θ]),
      show (1 - Real.cos θ) * (2 - (1 - Real.cos θ)) = Real.sin θ ^ 2 by
        rw [Real.sin_sq]; ring, Real.sqrt_sq hs.le]
  rw [abs_of_pos hs, ← mul_inv, h1, real_smul, ofReal_inv, mul_inv_cancel_left₀]
  exact_mod_cast hs.ne'

/-- `J₀(t) = (2/π) ∫₀^{π/2} cos (t cos θ) dθ`. -/
private lemma besselStar_zero_eq_integral (t : ℝ) (ht : 0 < t) :
    besselStar 0 t = 2 / Real.pi * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (t * Real.cos θ) := by
  set f : ℝ → ℝ := fun θ ↦ Real.cos (t * Real.cos θ) with hf
  have hfi : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦
    (by fun_prop : Continuous f).intervalIntegrable a b
  have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ = 4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ := by
    have ha : ∫ θ in Real.pi..(2 * Real.pi), f θ = ∫ θ in (0 : ℝ)..Real.pi, f θ := by
      have h := integral_comp_add_right (a := 0) (b := Real.pi) f Real.pi
      rw [zero_add, ← two_mul] at h
      rw [← h]
      refine integral_congr fun θ _ ↦ ?_
      simp [hf, Real.cos_add_pi]
    have hb : ∫ θ in (Real.pi / 2)..Real.pi, f θ = ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ := by
      have h := integral_comp_sub_left (a := 0) (b := Real.pi / 2) f Real.pi
      rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h
      rw [← h]
      refine integral_congr fun θ _ ↦ ?_
      simp [hf, Real.cos_pi_sub]
    rw [← integral_add_adjacent_intervals (hfi 0 Real.pi) (hfi _ _), ha,
      ← integral_add_adjacent_intervals (hfi 0 (Real.pi / 2)) (hfi _ Real.pi), hb]
    ring
  have h1 := besselJ_zero_left_eq_integral (t : ℂ)
  have h3 := besselJ_eq_rpow_mul_besselStar 0 ht
  rw [ofReal_zero, Real.rpow_zero, one_mul, h1] at h3
  have h4 := congrArg Complex.re h3
  rw [ofReal_re, show (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    re_ofReal_mul] at h4
  have h5 : (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((t : ℂ) * Real.cos θ * I)).re =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
    rw [← reCLM_apply, ← reCLM.intervalIntegral_comp_comm
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine integral_congr fun θ _ ↦ ?_
    rw [reCLM_apply, ← ofReal_mul, exp_ofReal_mul_I_re]
  rw [← h4, h5, h2]
  ring

/-- The integral `∫₀¹ e^{-itv} v^{-1/2} (2 - v)^{-1/2} dv` of the representation of `J₀(t)`. -/
private def besselZeroIntegral (t : ℝ) : ℂ :=
  ∫ v in Ioo (0 : ℝ) 1, ((((√v)⁻¹ * (√(2 - v))⁻¹ : ℝ)) : ℂ) * Complex.exp (-(t * v * I))

/-- The limit of `√t` times `besselZeroIntegral t`. -/
private def besselZeroLimit : ℂ :=
  ((√2)⁻¹ : ℝ) * (√Real.pi * Complex.exp (-(Real.pi / 4 : ℝ) * I))

/-- The splitting `(2 - v)^{-1/2} = 2^{-1/2} + v m(v)` of the integral. -/
private lemma besselZeroIntegral_eq_add (t : ℝ) :
    besselZeroIntegral t = (((√2)⁻¹ : ℝ) : ℂ) * (∫ v in (0 : ℝ)..1, (((√v)⁻¹ : ℝ) : ℂ) *
      Complex.exp (-(t * v * I))) + ∫ v in (0 : ℝ)..1, ((√v * zeroRest v : ℝ) : ℂ) *
        Complex.exp (-(t * v * I)) := by
  have hi1 : IntervalIntegrable (fun v : ℝ ↦ (((√v)⁻¹ : ℝ) : ℂ) *
      Complex.exp (-(t * v * I))) volume 0 1 := by
    have h0 : IntervalIntegrable (fun v : ℝ ↦ (√v)⁻¹) volume 0 1 := by
      refine (intervalIntegrable_rpow' (r := -(1 / 2)) (by norm_num)).congr fun v hv ↦ ?_
      rw [uIoc_of_le zero_le_one] at hv
      rw [Real.rpow_neg hv.1.le, ← Real.sqrt_eq_rpow]
    exact IntervalIntegrable.mul_continuousOn ⟨h0.1.ofReal, h0.2.ofReal⟩ (by fun_prop)
  have hi2 : IntervalIntegrable (fun v : ℝ ↦ ((√v * zeroRest v : ℝ) : ℂ) *
      Complex.exp (-(t * v * I))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.mul
      (continuous_ofReal.comp_continuousOn ?_) (by fun_prop))
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_sqrt_mul_zeroRest
  rw [besselZeroIntegral, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi1.const_mul _) hi2, integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
  have h2 : (0 : ℝ) < 2 - v := by linarith [hv.2]
  have hv0 : √v ≠ 0 := (Real.sqrt_pos.2 hv.1).ne'
  have e : (√v)⁻¹ * (√(2 - v))⁻¹ = (√2)⁻¹ * (√v)⁻¹ + √v * zeroRest v := by
    have ha : √2 ≠ 0 := by positivity
    have hb : √(2 - v) ≠ 0 := (Real.sqrt_pos.2 h2).ne'
    have hva : √v ^ 2 = v := Real.sq_sqrt hv.1.le
    have hba : √(2 - v) ^ 2 = 2 - v := Real.sq_sqrt h2.le
    have haa : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    unfold zeroRest
    field_simp
    linear_combination √(2 - v) * haa - √2 * hba - √(2 - v) * hva
  rw [e]
  push_cast
  ring

/-- `√t ∫₀¹ e^{-itv} v^{-1/2} (2 - v)^{-1/2} dv → 2^{-1/2} √π e^{-iπ/4}`. -/
private lemma tendsto_sqrt_mul_besselZeroIntegral :
    Tendsto (fun t : ℝ ↦ (√t : ℂ) * besselZeroIntegral t) atTop (𝓝 besselZeroLimit) := by
  have hrest : Tendsto (fun t : ℝ ↦ (√t : ℂ) *
      ∫ v in (0 : ℝ)..1, ((√v * zeroRest v : ℝ) : ℂ) * Complex.exp (-(t * v * I)))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ 2 * zeroRest 1 * t ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
        (2 * zeroRest 1)
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (norm_integral_zeroRest_le ht)
      (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
    have h1 : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
    field_simp
    rw [Real.sq_sqrt ht.le]
    ring
  have h := ((tendsto_fresnel.comp Real.tendsto_sqrt_atTop).const_mul
    (((√2)⁻¹ : ℝ) * 2 : ℂ)).add hrest
  have hL : (((√2)⁻¹ : ℝ) * 2 : ℂ) *
      (((√Real.pi / 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi / 4 : ℝ) * I)) + 0 =
        besselZeroLimit := by
    rw [besselZeroLimit]
    push_cast
    ring
  rw [hL] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hmain : (√t : ℂ) * (∫ v in (0 : ℝ)..1, (((√v)⁻¹ : ℝ) : ℂ) *
      Complex.exp (-(t * v * I))) = 2 * ∫ y in Ioc 0 √t, fresnelFun I y := by
    rw [integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact sqrt_mul_integral_inv_sqrt ht
  simp only [Function.comp_apply]
  rw [besselZeroIntegral_eq_add, mul_add, mul_left_comm (√t : ℂ), hmain]
  ring

/-- `u_0(t) = (2/π) Re (e^{it} √t ∫₀¹ e^{-itv} v^{-1/2} (2 - v)^{-1/2} dv)`. -/
private lemma besselWave_zero_eq_re {t : ℝ} (ht : 0 < t) : besselWave 0 t =
    2 / Real.pi * (Complex.exp ((t : ℂ) * I) * ((√t : ℂ) * besselZeroIntegral t)).re := by
  have h1 : ∫ θ in Ioo (0 : ℝ) (Real.pi / 2), Complex.exp (-(t * (1 - Real.cos θ : ℝ) * I)) =
      besselZeroIntegral t := integral_exp_one_sub_cos t
  have h2 : (Complex.exp ((t : ℂ) * I) * besselZeroIntegral t).re =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (t * Real.cos θ) := by
    rw [← h1, integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_const_mul, ← reCLM_apply, ← reCLM.integral_comp_comm]
    · refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      rw [reCLM_apply, ← Complex.exp_add,
        show (t : ℂ) * I + -(t * ((1 - Real.cos θ : ℝ) : ℂ) * I) =
          ((t * Real.cos θ : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_re]
    · exact ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self)
  rw [besselWave, besselStar_zero_eq_integral t ht, ← h2, mul_left_comm (Complex.exp _),
    re_ofReal_mul, zero_add, ← Real.sqrt_eq_rpow]
  ring

/-- The main term `√(2/π) cos (t - π/4)` in the form of `besselWave_zero_eq_re`. -/
private lemma sqrt_mul_cos_eq_re (t : ℝ) : √(2 / Real.pi) * Real.cos (t - Real.pi / 4) =
    2 / Real.pi * (Complex.exp ((t : ℂ) * I) * besselZeroLimit).re := by
  have e : Complex.exp ((t : ℂ) * I) * besselZeroLimit =
      (((√2)⁻¹ * √Real.pi : ℝ) : ℂ) * Complex.exp (((t - Real.pi / 4 : ℝ) : ℂ) * I) := by
    rw [besselZeroLimit, show (((t - Real.pi / 4 : ℝ) : ℂ) * I) =
      (t : ℂ) * I + -(Real.pi / 4 : ℝ) * I by push_cast; ring, Complex.exp_add]
    push_cast
    ring
  have c : √(2 / Real.pi) = 2 / Real.pi * ((√2)⁻¹ * √Real.pi) := by
    have ha : √2 ≠ 0 := by positivity
    have hb : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    have haa : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hbb : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    rw [Real.sqrt_div zero_le_two]
    field_simp
    rw [haa, hbb]
    ring
  rw [e, re_ofReal_mul, exp_ofReal_mul_I_re, c]
  ring

/-- `√r J₀(r) = √(2/π) cos (r - π/4) + o(1)`. -/
lemma tendsto_besselWave_zero :
    Tendsto (fun r ↦ besselWave 0 r - √(2 / Real.pi) * Real.cos (r - Real.pi / 4)) atTop
      (𝓝 0) := by
  have h := ((tendsto_const_nhds (x := besselZeroLimit)).sub
    tendsto_sqrt_mul_besselZeroIntegral).norm
  rw [sub_self, norm_zero] at h
  have h' := h.const_mul (2 / Real.pi)
  rw [mul_zero] at h'
  refine squeeze_zero_norm' ?_ h'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Real.norm_eq_abs, besselWave_zero_eq_re ht, sqrt_mul_cos_eq_re, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi), abs_sub_comm, ← sub_re, ← mul_sub]
  gcongr
  refine (abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]

end LinearStatistics
