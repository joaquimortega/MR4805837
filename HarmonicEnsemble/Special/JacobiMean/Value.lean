/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Special.JacobiMean.Energy

/-!
# The value `E₀` of the energy at `π/2`

The norm of `u` is at most `1/(2L)`, and it is `E₀ π / 2` up to `E₀ O(log L / L)`, hence
`E₀ ≤ (1 + C log L / L) / (π L)`.
-/

public section

open Set MeasureTheory intervalIntegral

namespace HarmonicEnsemble.JacobiMean

variable {d L : ℕ} {t : ℝ}

/-- `∫₀^π u² ≤ 1/(2L)`, by the log-convexity of `Γ`. -/
private lemma integral_jacobiU_sq_le (hd : 1 ≤ d) (hL : 1 ≤ L) :
    ∫ θ in (0 : ℝ)..Real.pi, jacobiU d L θ ^ 2 ≤ 1 / (2 * L) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hLd : (0 : ℝ) < L + d := by linarith
  have h1 := Real.Gamma_pos_of_pos hL0
  have h2 := Real.Gamma_pos_of_pos hLd
  have h3 := Real.Gamma_pos_of_pos (show (0 : ℝ) < L + (d : ℝ) / 2 by positivity)
  have hfac : (L.factorial : ℝ) = L * Real.Gamma L := by
    rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hL0.ne']
  have hconv : Real.Gamma (L + (d : ℝ) / 2) ^ 2 ≤ Real.Gamma L * Real.Gamma (L + d) := by
    have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := (L : ℝ))
      (t := (L : ℝ) + d) (a := 1 / 2) (b := 1 / 2) hL0 hLd one_half_pos one_half_pos
      (add_halves 1)
    rw [show 1 / 2 * (L : ℝ) + 1 / 2 * (L + d) = L + d / 2 by ring] at h
    refine (pow_le_pow_left₀ h3.le h 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast h1.le, ← Real.rpow_mul_natCast h2.le]
    norm_num
  rw [integral_jacobiU_sq hd, Real.Gamma_add_one (by positivity), hfac]
  have e : (L + (d : ℝ) / 2) * Real.Gamma (L + (d : ℝ) / 2) * Real.Gamma (L + (d : ℝ) / 2) /
      ((2 * L + d) * (L * Real.Gamma L * Real.Gamma (L + d))) =
      Real.Gamma (L + (d : ℝ) / 2) ^ 2 / (Real.Gamma L * Real.Gamma (L + d)) / (2 * L) := by
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right ((div_le_one (mul_pos h1 h2)).2 hconv) (by positivity)

/-- `∫_{1/L}^{π-1/L} h(m(t)) dt = 2 ∫_{1/L}^{π/2} h`. -/
private lemma integral_comp_meanDist (hL : 2 ≤ L) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc (1 / (L : ℝ)) (Real.pi / 2))) :
    ∫ t in (1 / (L : ℝ))..(Real.pi - 1 / L), h (meanDist t) =
      2 * ∫ t in (1 / (L : ℝ))..(Real.pi / 2), h t := by
  have hpi := Real.pi_gt_three
  obtain ⟨_, h2⟩ := one_div_natCast_mem hL
  have hab : 1 / (L : ℝ) ≤ Real.pi / 2 := by linarith
  have hint : IntervalIntegrable h volume (1 / (L : ℝ)) (Real.pi / 2) :=
    hh.intervalIntegrable_of_Icc hab
  have e1 : EqOn (fun t => h (meanDist t)) h (uIcc (1 / (L : ℝ)) (Real.pi / 2)) := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact congrArg h (min_eq_left (by linarith [ht.2]))
  have e2 : EqOn (fun t => h (meanDist t)) (fun t => h (Real.pi - t))
      (uIcc (Real.pi / 2) (Real.pi - 1 / L)) := by
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    exact congrArg h (min_eq_right (by linarith [ht.1]))
  have hint' : IntervalIntegrable (fun t => h (Real.pi - t)) volume (Real.pi / 2)
      (Real.pi - 1 / L) := by
    have h' := (hint.comp_sub_left Real.pi).symm
    rwa [sub_half] at h'
  have hi1 : IntervalIntegrable (fun t => h (meanDist t)) volume (1 / (L : ℝ)) (Real.pi / 2) :=
    hint.congr (e1.symm.mono uIoc_subset_uIcc)
  have hi2 : IntervalIntegrable (fun t => h (meanDist t)) volume (Real.pi / 2)
      (Real.pi - 1 / L) :=
    hint'.congr (e2.symm.mono uIoc_subset_uIcc)
  rw [← integral_add_adjacent_intervals hi1 hi2, integral_congr e1, integral_congr e2,
    integral_comp_sub_left h, sub_sub_cancel, sub_half, two_mul]

/-- `log (π L / 2) ≤ 2 log L` for `L ≥ 2`. -/
lemma log_pi_div_two_mul_le (hL : 2 ≤ L) : Real.log (Real.pi / 2 * L) ≤ 2 * Real.log L := by
  have hpi4 := Real.pi_le_four
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have h : Real.log (Real.pi / 2 * L) ≤ Real.log ((L : ℝ) ^ 2) := by
    refine Real.log_le_log (by positivity) ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rwa [Real.log_pow, Nat.cast_ofNat] at h

/-- `∫_I 1/m ≤ 4 log L`. -/
private lemma integral_inv_meanDist_le (hL : 2 ≤ L) :
    ∫ t in (1 / (L : ℝ))..(Real.pi - 1 / L), (meanDist t)⁻¹ ≤ 4 * Real.log L := by
  obtain ⟨h1, _⟩ := one_div_natCast_mem hL
  rw [integral_comp_meanDist hL (h := fun t => t⁻¹)
      (continuousOn_inv₀.mono fun t ht => (h1.trans_le ht.1).ne'),
    integral_inv_of_pos h1 (by positivity), div_div_eq_mul_div, div_one]
  linarith [log_pi_div_two_mul_le hL]

/-- `∫_I 1/m² ≤ 2 L`. -/
private lemma integral_inv_meanDist_sq_le (hL : 2 ≤ L) :
    ∫ t in (1 / (L : ℝ))..(Real.pi - 1 / L), (meanDist t ^ 2)⁻¹ ≤ 2 * L := by
  have hpi := Real.pi_gt_three
  obtain ⟨h1, h2⟩ := one_div_natCast_mem hL
  have hab : 1 / (L : ℝ) ≤ Real.pi / 2 := by linarith
  have hc : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Icc (1 / (L : ℝ)) (Real.pi / 2)) :=
    (continuousOn_pow 2).inv₀ fun t ht => pow_ne_zero 2 (h1.trans_le ht.1).ne'
  have hd : ∀ t ∈ uIcc (1 / (L : ℝ)) (Real.pi / 2),
      HasDerivAt (fun t : ℝ => -t⁻¹) (t ^ 2)⁻¹ t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact (hasDerivAt_inv (h1.trans_le ht.1).ne').neg.congr_deriv (neg_neg _)
  rw [integral_comp_meanDist hL (h := fun t => (t ^ 2)⁻¹) hc,
    integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hab), one_div, inv_inv]
  have : 0 ≤ (Real.pi / 2)⁻¹ := by positivity
  linarith

/-- The functions of the energy argument are continuous inside `(0, π)`. -/
lemma continuousOn_mean (hd : 1 ≤ d) {s : Set ℝ} (hs : ∀ t ∈ s, 0 < t ∧ t < Real.pi) :
    ContinuousOn (meanE d L) s ∧ ContinuousOn (meanQ d) s ∧
      ContinuousOn (fun t => meanG d t * meanV d L t ^ 2) s ∧
      ContinuousOn (fun t => meanG d t * meanV d L t * meanZ d L t) s ∧
      ContinuousOn (fun t => meanG d t * (meanZ d L t ^ 2 -
        (meanN d L ^ 2 + meanQ d t) * meanV d L t ^ 2)) s := by
  have h : ∀ t ∈ s, Real.sin (t / 2) ≠ 0 ∧ Real.cos (t / 2) ≠ 0 := fun t ht =>
    ⟨(sin_cos_half_pos (hs t ht).1 (hs t ht).2).1.ne',
      (sin_cos_half_pos (hs t ht).1 (hs t ht).2).2.ne'⟩
  have hG : ContinuousOn (meanG d) s := fun t ht =>
    (hasDerivAt_meanG hd (h t ht).1 (h t ht).2).continuousAt.continuousWithinAt
  have hV : ContinuousOn (meanV d L) s := fun t _ =>
    hasDerivAt_meanV.continuousAt.continuousWithinAt
  have hZ : ContinuousOn (meanZ d L) s := fun t ht =>
    (hasDerivAt_meanZ (h t ht).1 (h t ht).2).continuousAt.continuousWithinAt
  have hQ : ContinuousOn (meanQ d) s := by
    refine (continuousOn_const.div (Continuous.continuousOn (by fun_prop))
      fun t ht => ?_).add (continuousOn_const.div (Continuous.continuousOn (by fun_prop))
      fun t ht => ?_)
    · exact mul_ne_zero four_ne_zero (pow_ne_zero 2 (h t ht).1)
    · exact mul_ne_zero four_ne_zero (pow_ne_zero 2 (h t ht).2)
  refine ⟨fun t ht => (hasDerivAt_meanE hd (h t ht).1 (h t ht).2).continuousAt.continuousWithinAt,
    hQ, hG.mul (hV.pow 2), (hG.mul hV).mul hZ,
    hG.mul ((hZ.pow 2).sub ((continuousOn_const.add hQ).mul (hV.pow 2)))⟩

/-- `m` is continuous. -/
lemma continuous_meanDist : Continuous meanDist :=
  continuous_id.min (continuous_const.sub continuous_id)

/-- `∫_I u² = ½ ∫_I E - ([u u']_I + ∫_I q u²) / (2 N²)`. -/
private lemma integral_meanG_mul_sq (hd : 1 ≤ d) {a b : ℝ} (hab : a ≤ b) (ha : 0 < a)
    (hb : b < Real.pi) :
    ∫ t in a..b, meanG d t * meanV d L t ^ 2 = (∫ t in a..b, meanE d L t) / 2 -
      ((meanG d b * meanV d L b * meanZ d L b - meanG d a * meanV d L a * meanZ d L a) +
        ∫ t in a..b, meanQ d t * (meanG d t * meanV d L t ^ 2)) / (2 * meanN d L ^ 2) := by
  have hs : ∀ t ∈ Icc a b, 0 < t ∧ t < Real.pi := fun t ht =>
    ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  obtain ⟨hE, hQ, hU, _, hD⟩ := continuousOn_mean (L := L) hd hs
  have iE := hE.intervalIntegrable_of_Icc (μ := volume) hab
  have iD := hD.intervalIntegrable_of_Icc (μ := volume) hab
  have iQ : IntervalIntegrable (fun t => meanQ d t * (meanG d t * meanV d L t ^ 2))
      volume a b := (hQ.mul hU).intervalIntegrable_of_Icc hab
  have hF : ∫ t in a..b, meanG d t * (meanZ d L t ^ 2 -
      (meanN d L ^ 2 + meanQ d t) * meanV d L t ^ 2) =
      meanG d b * meanV d L b * meanZ d L b - meanG d a * meanV d L a * meanZ d L a := by
    refine integral_eq_sub_of_hasDerivAt
      (f := fun t => meanG d t * meanV d L t * meanZ d L t) (fun t ht => ?_) iD
    rw [uIcc_of_le hab] at ht
    obtain ⟨h1, h2⟩ := sin_cos_half_pos (hs t ht).1 (hs t ht).2
    exact hasDerivAt_meanGVZ hd h1.ne' h2.ne'
  have hN := (meanN_pos (L := L) hd).ne'
  rw [← hF, ← integral_add iD iQ, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_sub (iE.div_const _) ((iD.add iQ).div_const _)]
  refine integral_congr fun t _ => ?_
  simp only [meanE]
  field_simp
  ring

/-- The integral of the energy on `I` from below. -/
private lemma le_integral_meanE (hd : 1 ≤ d) (hL : 2 ≤ L) :
    meanE d L (Real.pi / 2) * (Real.pi - 1 / L - 1 / L) -
        meanE d L (Real.pi / 2) * meanBigQ d / L * (4 * Real.log L) ≤
      ∫ t in (1 / (L : ℝ))..(Real.pi - 1 / L), meanE d L t := by
  have hpi := Real.pi_gt_three
  obtain ⟨h1, h2⟩ := one_div_natCast_mem hL
  set a : ℝ := 1 / L
  set b : ℝ := Real.pi - 1 / L
  have hab : a ≤ b := by linarith
  have hbπ : b < Real.pi := by linarith
  set E₀ : ℝ := meanE d L (Real.pi / 2)
  set Q := meanBigQ d
  have hQ : 0 ≤ Q := meanBigQ_nonneg d
  have hE0 : 0 ≤ E₀ := meanE_pi_div_two_nonneg d L
  have hs : ∀ t ∈ Icc a b, 0 < t ∧ t < Real.pi := fun t ht =>
    ⟨h1.trans_le ht.1, ht.2.trans_lt hbπ⟩
  obtain ⟨hE, _, _, _, _⟩ := continuousOn_mean (L := L) hd hs
  have i1 : IntervalIntegrable (fun t => (meanDist t)⁻¹) volume a b :=
    (continuous_meanDist.continuousOn.inv₀ fun t ht =>
      (meanDist_pos (hs t ht).1 (hs t ht).2).ne').intervalIntegrable_of_Icc hab
  have h : ∫ t in a..b, (E₀ - E₀ * Q / L * (meanDist t)⁻¹) ≤ ∫ t in a..b, meanE d L t := by
    refine integral_mono_on hab (intervalIntegrable_const.sub (i1.const_mul _))
      (hE.intervalIntegrable_of_Icc hab) fun t ht => ?_
    refine le_of_eq_of_le ?_ (meanE_bounds hd hL ht).1
    ring
  rw [integral_sub intervalIntegrable_const (i1.const_mul _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, smul_eq_mul, mul_comm (b - a)] at h
  have h' := mul_le_mul_of_nonneg_left (integral_inv_meanDist_le hL)
    (show 0 ≤ E₀ * Q / L by positivity)
  linarith

/-- The term with `q`: `|∫_I q u²| ≤ 2 Q M E₀ L`. -/
private lemma abs_integral_meanQ_le (hd : 1 ≤ d) (hL : 2 ≤ L) :
    |∫ t in (1 / (L : ℝ))..(Real.pi - 1 / L), meanQ d t * (meanG d t * meanV d L t ^ 2)| ≤
      meanBigQ d * (meanBigM d * meanE d L (Real.pi / 2)) * (2 * L) := by
  have hpi := Real.pi_gt_three
  obtain ⟨h1, h2⟩ := one_div_natCast_mem hL
  set a : ℝ := 1 / L
  set b : ℝ := Real.pi - 1 / L
  have hab : a ≤ b := by linarith
  have hbπ : b < Real.pi := by linarith
  set E₀ : ℝ := meanE d L (Real.pi / 2)
  set Q := meanBigQ d
  set M := meanBigM d
  have hQ : 0 ≤ Q := meanBigQ_nonneg d
  have hM : 0 ≤ M := meanBigM_nonneg d
  have hE0 : 0 ≤ E₀ := meanE_pi_div_two_nonneg d L
  have hs : ∀ t ∈ Icc a b, 0 < t ∧ t < Real.pi := fun t ht =>
    ⟨h1.trans_le ht.1, ht.2.trans_lt hbπ⟩
  have i2 : IntervalIntegrable (fun t => (meanDist t ^ 2)⁻¹) volume a b :=
    ((continuous_meanDist.pow 2).continuousOn.inv₀ fun t ht =>
      pow_ne_zero 2 (meanDist_pos (hs t ht).1 (hs t ht).2).ne').intervalIntegrable_of_Icc hab
  have h : ‖∫ t in a..b, meanQ d t * (meanG d t * meanV d L t ^ 2)‖ ≤
      ∫ t in a..b, Q * (M * E₀) * (meanDist t ^ 2)⁻¹ := by
    refine norm_integral_le_of_norm_le hab (ae_of_all _ fun t ht => ?_) (i2.const_mul _)
    have ht' := Ioc_subset_Icc_self ht
    have hU0 : 0 ≤ meanG d t * meanV d L t ^ 2 :=
      mul_nonneg (meanG_nonneg d (hs t ht').1.le (hs t ht').2.le) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hU0]
    refine (mul_le_mul (abs_meanQ_le hd (hs t ht').1 (hs t ht').2)
      ((meanG_mul_sq_le_meanE (hs t ht').1.le (hs t ht').2.le).trans
        (meanE_bounds hd hL ht').2.2) hU0 (by positivity)).trans_eq ?_
    ring
  rw [intervalIntegral.integral_const_mul, Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (integral_inv_meanDist_sq_le hL) (by positivity))

/-- `∫_I u² ≤ 1/(2L)`. -/
private lemma integral_meanG_mul_sq_le (hd : 1 ≤ d) (hL : 2 ≤ L) :
    ∫ t in (1 / (L : ℝ))..(Real.pi - 1 / L), meanG d t * meanV d L t ^ 2 ≤ 1 / (2 * L) := by
  have hpi := Real.pi_gt_three
  obtain ⟨h1, h2⟩ := one_div_natCast_mem hL
  set a : ℝ := 1 / L
  set b : ℝ := Real.pi - 1 / L
  have hab : a ≤ b := by linarith
  have hbπ : b < Real.pi := by linarith
  refine le_trans ?_ (integral_jacobiU_sq_le hd (by omega))
  have e : ∫ t in a..b, meanG d t * meanV d L t ^ 2 = ∫ t in a..b, jacobiU d L t ^ 2 := by
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    exact (jacobiU_sq hd (h1.le.trans ht.1) (ht.2.trans hbπ.le)).symm
  rw [e]
  have hc : Continuous fun t => jacobiU d L t ^ 2 := by
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h₁ : Continuous fun t => Real.sin (t / 2) ^ (((d : ℝ) + 1) / 2) :=
      (by fun_prop : Continuous fun t : ℝ => Real.sin (t / 2)).rpow_const
        fun _ => Or.inr (by linarith)
    have h₂ : Continuous fun t => Real.cos (t / 2) ^ (((d : ℝ) - 1) / 2) :=
      (by fun_prop : Continuous fun t : ℝ => Real.cos (t / 2)).rpow_const
        fun _ => Or.inr (by linarith)
    exact ((h₁.mul h₂).mul ((jacobiPoly d L).continuous.comp Real.continuous_cos)).pow 2
  exact integral_mono_interval h1.le hab hbπ.le (ae_of_all _ fun t => sq_nonneg _)
    (hc.intervalIntegrable _ _)

/-- `E₀ (π - R log L / L) ≤ 1 / L`, with `R = 3 + 4 Q + 2 M (1 + 2 Q)`. -/
private lemma meanE_mul_le (hd : 1 ≤ d) (hL : 2 ≤ L) :
    meanE d L (Real.pi / 2) * (Real.pi -
      (3 + 4 * meanBigQ d + 2 * meanBigM d * (1 + 2 * meanBigQ d)) * Real.log L / L) ≤
      1 / L := by
  have hpi := Real.pi_gt_three
  obtain ⟨h1, h2⟩ := one_div_natCast_mem hL
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  set a : ℝ := 1 / L with ha
  set b : ℝ := Real.pi - 1 / L with hb
  have hab : a ≤ b := by linarith
  have hbπ : b < Real.pi := by linarith
  set E₀ : ℝ := meanE d L (Real.pi / 2)
  set Q := meanBigQ d
  set M := meanBigM d
  have hQ : 0 ≤ Q := meanBigQ_nonneg d
  have hM : 0 ≤ M := meanBigM_nonneg d
  have hE0 : 0 ≤ E₀ := meanE_pi_div_two_nonneg d L
  have hs : ∀ t ∈ Icc a b, 0 < t ∧ t < Real.pi := fun t ht =>
    ⟨h1.trans_le ht.1, ht.2.trans_lt hbπ⟩
  have hIE := le_integral_meanE (d := d) hd hL
  rw [← ha, ← hb] at hIE
  -- the boundary terms
  have hB : ∀ t ∈ Icc a b, |meanG d t * meanV d L t * meanZ d L t| ≤
      meanN d L * (M * E₀) / 2 := fun t ht => by
    refine (abs_meanGVZ_le hd (hs t ht).1.le (hs t ht).2.le).trans ?_
    have := meanN_pos (L := L) hd
    have := (meanE_bounds hd hL ht).2.2
    gcongr
  have hIQ := abs_integral_meanQ_le (d := d) hd hL
  have hU2 := integral_meanG_mul_sq_le (d := d) hd hL
  rw [← ha, ← hb] at hIQ hU2
  have hid := integral_meanG_mul_sq (L := L) hd hab h1 hbπ
  have hN := meanN_pos (L := L) hd
  have hNL := natCast_le_meanN d L
  have herr : ((meanG d b * meanV d L b * meanZ d L b - meanG d a * meanV d L a * meanZ d L a) +
      ∫ t in a..b, meanQ d t * (meanG d t * meanV d L t ^ 2)) / (2 * meanN d L ^ 2) ≤
      M * E₀ / (2 * L) + Q * (M * E₀) / L := by
    have h3 := (abs_le.1 (hB b (right_mem_Icc.2 hab))).2
    have h4 := (abs_le.1 (hB a (left_mem_Icc.2 hab))).1
    have h5 := (abs_le.1 hIQ).2
    rw [div_le_iff₀ (by positivity)]
    have h6 : meanN d L * (M * E₀) ≤ (M * E₀ / (2 * L)) * (2 * meanN d L ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hNL (show 0 ≤ 2 * meanN d L * (M * E₀) by positivity)
      linarith
    have h7 : Q * (M * E₀) * (2 * L) ≤ (Q * (M * E₀) / L) * (2 * meanN d L ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hL0]
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0.le hNL 2)
        (show 0 ≤ 2 * (Q * (M * E₀)) by positivity)
      linarith
    rw [add_mul (M * E₀ / (2 * L))]
    linarith
  have hlog : 1 / (L : ℝ) ≤ 3 / 2 * Real.log L / L := by
    refine div_le_div_of_nonneg_right ?_ hL0.le
    have := Real.log_le_log two_pos hL'
    have := Real.log_two_gt_d9
    linarith
  have hsum : E₀ * (Real.pi - (2 + M + 2 * Q * M) / L - 4 * Q * Real.log L / L) ≤ 1 / L := by
    have e : E₀ * (Real.pi - (2 + M + 2 * Q * M) / L - 4 * Q * Real.log L / L) =
        2 * ((E₀ * (b - a) - E₀ * Q / L * (4 * Real.log L)) / 2 -
          (M * E₀ / (2 * L) + Q * (M * E₀) / L)) := by
      rw [ha, hb]
      ring
    have e' : (1 : ℝ) / L = 2 * (1 / (2 * L)) := by field_simp
    rw [e, e']
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    linarith
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hE0) hsum
  have h := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 + M + 2 * Q * M by positivity)
  have h' : 0 ≤ M * Real.log L / L / 2 :=
    div_nonneg (div_nonneg (mul_nonneg hM (Real.log_nonneg (by linarith))) hL0.le) zero_le_two
  have h'' : 0 ≤ Q * M * Real.log L / L :=
    div_nonneg (mul_nonneg (mul_nonneg hQ hM) (Real.log_nonneg (by linarith))) hL0.le
  ring_nf at h h' h'' ⊢
  linarith

/-- `E₀ ≤ (1 + C₀ log L / L) / (π L)` for all `L ≥ 2`. -/
lemma exists_meanE_le (hd : 1 ≤ d) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ L : ℕ, 2 ≤ L →
    meanE d L (Real.pi / 2) ≤ 1 / (Real.pi * L) * (1 + C₀ * (Real.log L / L)) := by
  set R : ℝ := 3 + 4 * meanBigQ d + 2 * meanBigM d * (1 + 2 * meanBigQ d) with hR
  have hR0 : 0 ≤ R := by
    have := meanBigQ_nonneg d
    have := meanBigM_nonneg d
    positivity
  have hlim : Filter.Tendsto (fun L : ℕ => R * (Real.log L / L)) Filter.atTop (nhds (R * 0)) :=
    ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul R)
  rw [mul_zero] at hlim
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1
    (hlim.eventually_le_const (show 0 < Real.pi / 2 by positivity))
  set f : ℕ → ℝ := fun L =>
    |(Real.pi * L * meanE d L (Real.pi / 2) - 1) / (Real.log L / L)|
  have hsum : 0 ≤ ∑ L ∈ Finset.range L₀, f L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨2 * R / Real.pi + ∑ L ∈ Finset.range L₀, f L, by positivity, fun L hL => ?_⟩
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  set l : ℝ := Real.log L / L with hl
  have hl0 : 0 < l := div_pos (Real.log_pos (by linarith)) hL0
  set E₀ : ℝ := meanE d L (Real.pi / 2) with hE
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm E₀]
  have hRl : 0 ≤ 2 * R / Real.pi * l := by positivity
  rcases lt_or_ge L L₀ with h | h
  · have h1 : f L ≤ ∑ L ∈ Finset.range L₀, f L :=
      Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_range.2 h)
    have h2 := (le_abs_self _).trans h1
    rw [← hE, ← hl, div_le_iff₀ hl0] at h2
    rw [add_mul]
    linarith
  · have hx : R * l ≤ Real.pi / 2 := hL₀ L h
    have hx0 : 0 ≤ R * l := mul_nonneg hR0 hl0.le
    have h1 : E₀ * L * (Real.pi - R * l) ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_right (meanE_mul_le hd hL) hL0.le
      rw [one_div_mul_cancel hL0.ne', ← hR, mul_div_assoc, ← hl, ← hE] at h2
      linarith
    have h3 : Real.pi ≤ (Real.pi - R * l) * (1 + 2 * R / Real.pi * l) := by
      have e : (Real.pi - R * l) * (1 + 2 * R / Real.pi * l) =
          Real.pi + R * l * (Real.pi - 2 * (R * l)) / Real.pi := by
        field_simp
        ring
      rw [e]
      exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hx0 (by linarith)) Real.pi_pos.le)
    have hE0 : 0 ≤ E₀ := meanE_pi_div_two_nonneg d L
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hE0 hL0.le)
    have h5 := mul_le_mul_of_nonneg_right h1
      (show 0 ≤ 1 + 2 * R / Real.pi * l by positivity)
    have h6 := mul_nonneg hsum hl0.le
    rw [add_mul]
    linarith

end HarmonicEnsemble.JacobiMean
