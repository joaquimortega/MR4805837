/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# The weight `r / sin² (r/2)`

The integrals of the weight that the proof of Theorem 2.3 of the paper uses (formulas (35), (36)):
its logarithmic growth, computed with the explicit antiderivative `-2 r cot (r/2) + 4 log sin (r/2)`
(`roughPrim`), the bound of the oscillating part, by integration by parts against the whole weight,
and the bound of the error term. The file also has two elementary integrals that
`HarmonicKernel.lean` uses.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace LinearStatistics

/-! ### Two elementary integrals -/

/-- `∫_a^b r⁻² dr = a⁻¹ - b⁻¹` for `0 < a ≤ b`. -/
theorem integral_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun r : ℝ ↦ (r ^ 2)⁻¹) volume a b ∧
    ∫ r in a..b, (r ^ 2)⁻¹ = a⁻¹ - b⁻¹ := by
  have h0 : ∀ r ∈ uIcc a b, r ≠ 0 := fun r hr ↦ by
    rw [uIcc_of_le hab] at hr
    exact (ha.trans_le hr.1).ne'
  have hi : IntervalIntegrable (fun r : ℝ ↦ (r ^ 2)⁻¹) volume a b :=
    (ContinuousOn.inv₀ (by fun_prop) fun r hr ↦ pow_ne_zero 2 (h0 r hr)).intervalIntegrable
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r : ℝ ↦ -r⁻¹)
    (fun r hr ↦ (hasDerivAt_inv (h0 r hr)).neg.congr_deriv (neg_neg _)) hi]
  ring

/-- `∫_a^{π-a} (1/t + 1/(π - t)) dt = 2 log ((π - a) / a)`. -/
theorem integral_inv_add_inv_sub {a : ℝ} (ha : 0 < a) (hab : a ≤ Real.pi - a) :
    IntervalIntegrable (fun t : ℝ ↦ t⁻¹ + (Real.pi - t)⁻¹) volume a (Real.pi - a) ∧
    ∫ t in a..(Real.pi - a), (t⁻¹ + (Real.pi - t)⁻¹) = 2 * Real.log ((Real.pi - a) / a) := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume a (Real.pi - a) := by
    refine (continuousOn_inv₀.mono fun t ht ↦ ?_).intervalIntegrable
    rw [uIcc_of_le hab] at ht
    exact (ha.trans_le ht.1).ne'
  have h2 : IntervalIntegrable (fun t : ℝ ↦ (Real.pi - t)⁻¹) volume a (Real.pi - a) := by
    refine (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ?_).intervalIntegrable
    rw [uIcc_of_le hab] at ht
    exact (show 0 < Real.pi - t by linarith [ht.2]).ne'
  have e : ∫ t in a..(Real.pi - a), (Real.pi - t)⁻¹ = ∫ t in a..(Real.pi - a), t⁻¹ := by
    rw [intervalIntegral.integral_comp_sub_left (fun t ↦ t⁻¹), sub_sub_cancel]
  refine ⟨h1.add h2, ?_⟩
  rw [intervalIntegral.integral_add h1 h2, e, integral_inv_of_pos ha (ha.trans_le hab), two_mul]

/-! ### The weight `r / sin² (r/2)` -/

/-- The weight `r / sin² (r/2)`. -/
def roughWeight (r : ℝ) : ℝ := r / Real.sin (r / 2) ^ 2

/-- `sin (r/2) > 0` on `(0, π]`. -/
theorem sin_half_pos {r : ℝ} (h0 : 0 < r) (hπ : r ≤ Real.pi) : 0 < Real.sin (r / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])

/-- `r/π ≤ sin (r/2)` on `[0, π]`. -/
theorem div_pi_le_sin_half {r : ℝ} (h0 : 0 ≤ r) (hπ : r ≤ Real.pi) :
    r / Real.pi ≤ Real.sin (r / 2) := by
  have h := Real.mul_le_sin (x := r / 2) (by linarith) (by linarith)
  refine le_of_eq_of_le ?_ h
  ring

/-- The weight is nonnegative. -/
theorem roughWeight_nonneg {r : ℝ} (h0 : 0 ≤ r) : 0 ≤ roughWeight r :=
  div_nonneg h0 (sq_nonneg _)

/-- The weight is at most `π² / r`. -/
theorem roughWeight_le {r : ℝ} (h0 : 0 < r) (hπ : r ≤ Real.pi) :
    roughWeight r ≤ Real.pi ^ 2 / r := by
  have hs := sin_half_pos h0 hπ
  have h := pow_le_pow_left₀ (by positivity) (div_pi_le_sin_half h0.le hπ) 2
  rw [div_pow, div_le_iff₀ (by positivity)] at h
  unfold roughWeight
  rw [div_le_div_iff₀ (by positivity) h0]
  nlinarith

/-- The derivative of the weight. -/
theorem hasDerivAt_roughWeight {r : ℝ} (hs : Real.sin (r / 2) ≠ 0) :
    HasDerivAt roughWeight
      (1 / Real.sin (r / 2) ^ 2 - r * Real.cos (r / 2) / Real.sin (r / 2) ^ 3) r := by
  have h1 : HasDerivAt (fun r ↦ Real.sin (r / 2)) (Real.cos (r / 2) * (1 / 2)) r :=
    ((hasDerivAt_id r).div_const 2).sin
  refine ((hasDerivAt_id r).div (h1.pow 2) (pow_ne_zero 2 hs)).congr_deriv ?_
  simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp

/-- An antiderivative of `roughWeight`. -/
def roughPrim (r : ℝ) : ℝ :=
  -(2 * r * Real.cos (r / 2) / Real.sin (r / 2)) + 4 * Real.log (Real.sin (r / 2))

/-- `roughPrim` is an antiderivative of the weight. -/
theorem hasDerivAt_roughPrim {r : ℝ} (hs : Real.sin (r / 2) ≠ 0) :
    HasDerivAt roughPrim (roughWeight r) r := by
  have h1 : HasDerivAt (fun r ↦ Real.sin (r / 2)) (Real.cos (r / 2) * (1 / 2)) r :=
    ((hasDerivAt_id r).div_const 2).sin
  have h2 : HasDerivAt (fun r ↦ Real.cos (r / 2)) (-Real.sin (r / 2) * (1 / 2)) r :=
    ((hasDerivAt_id r).div_const 2).cos
  refine (((((hasDerivAt_id r).const_mul 2).mul h2).div h1 hs).neg.add
    ((h1.log hs).const_mul 4)).congr_deriv ?_
  simp only [Pi.mul_apply, id_eq]
  unfold roughWeight
  field_simp
  linear_combination 2 * r * Real.sin_sq_add_cos_sq (r / 2)

/-- The weight is continuous away from `0`. -/
theorem continuousOn_roughWeight {a b : ℝ} (ha : 0 < a) (hb : b ≤ Real.pi) :
    ContinuousOn roughWeight (Icc a b) := fun _ hr ↦
  (hasDerivAt_roughWeight (sin_half_pos (ha.trans_le hr.1) (hr.2.trans hb)).ne').continuousAt
    |>.continuousWithinAt

/-- `∫_{1/L}^{π-1/L} r / sin² (r/2) dr ∼ 4 log L`. -/
theorem tendsto_integral_roughWeight_div_log :
    Tendsto (fun L : ℕ ↦ (∫ r in (1 / (L : ℝ))..(Real.pi - 1 / L), roughWeight r) /
      Real.log L) atTop (𝓝 4) := by
  have hpi := Real.pi_gt_three
  have ha : Tendsto (fun L : ℕ ↦ 1 / (L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hlog : Tendsto (fun L : ℕ ↦ Real.log L) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun L : ℕ ↦ roughPrim (Real.pi - 1 / L)) atTop (𝓝 (roughPrim Real.pi)) := by
    have hc : ContinuousAt roughPrim Real.pi :=
      (hasDerivAt_roughPrim (sin_half_pos Real.pi_pos le_rfl).ne').continuousAt
    have h := (tendsto_const_nhds (x := Real.pi)).sub ha
    rw [sub_zero] at h
    exact hc.tendsto.comp h
  set G : ℝ → ℝ := fun x ↦ -4 * Real.cos x / Real.sinc x + 4 * Real.log (Real.sinc x) -
    4 * Real.log 2 with hG
  have hGc : ContinuousAt G 0 := by
    have h0 : Real.sinc 0 ≠ 0 := by simp
    have hs : ContinuousAt Real.sinc 0 := Real.continuous_sinc.continuousAt
    exact (((continuousAt_const.mul Real.continuous_cos.continuousAt).div hs h0).add
      (continuousAt_const.mul (hs.log h0))).sub continuousAt_const
  have h2 : Tendsto (fun L : ℕ ↦ G (1 / L / 2)) atTop (𝓝 (G 0)) := by
    have h := ha.div_const 2
    rw [zero_div] at h
    exact hGc.tendsto.comp h
  have h3 := ((h1.sub h2).div_atTop hlog).add (tendsto_const_nhds (x := (4 : ℝ)))
  rw [zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with L hL
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  set a : ℝ := 1 / L with haL
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hL'
  have hab : a ≤ Real.pi - a := by linarith
  have hI : ∫ r in a..(Real.pi - a), roughWeight r = roughPrim (Real.pi - a) - roughPrim a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr ↦ ?_)
      ((continuousOn_roughWeight ha0 (by linarith)).intervalIntegrable_of_Icc hab)
    rw [uIcc_of_le hab] at hr
    exact hasDerivAt_roughPrim
      (sin_half_pos (ha0.trans_le hr.1) (hr.2.trans (by linarith))).ne'
  have hx : a / 2 ≠ 0 := by positivity
  have hsin : 0 < Real.sin (a / 2) := sin_half_pos ha0 (by linarith)
  have hsinc : Real.sin (a / 2) = a / 2 * Real.sinc (a / 2) := by
    rw [Real.sinc_of_ne_zero hx]
    field_simp
  have hsinc0 : Real.sinc (a / 2) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hsinc
    exact hsin.ne' hsinc
  have hPa : roughPrim a = G (a / 2) - 4 * Real.log L := by
    have hlx : Real.log (a / 2) = -Real.log L - Real.log 2 := by
      rw [Real.log_div ha0.ne' two_ne_zero, haL, one_div, Real.log_inv]
    simp only [roughPrim, hG]
    rw [hsinc, Real.log_mul hx hsinc0, hlx]
    field_simp
    ring
  rw [hI, hPa]
  field_simp
  ring

/-- The derivative of the weight is at most `(π² + π³) / r²` on `(0, π]`. -/
private lemma abs_deriv_roughWeight_le {r : ℝ} (h0 : 0 < r) (hπ : r ≤ Real.pi) :
    |1 / Real.sin (r / 2) ^ 2 - r * Real.cos (r / 2) / Real.sin (r / 2) ^ 3| ≤
      (Real.pi ^ 2 + Real.pi ^ 3) / r ^ 2 := by
  have hs := sin_half_pos h0 hπ
  have hsl := div_pi_le_sin_half h0.le hπ
  have hr0 : 0 < r / Real.pi := by positivity
  have h1 : 1 / Real.sin (r / 2) ^ 2 ≤ Real.pi ^ 2 / r ^ 2 := by
    refine (one_div_le_one_div_of_le (pow_pos hr0 2)
      (pow_le_pow_left₀ hr0.le hsl 2)).trans_eq ?_
    rw [div_pow, one_div_div]
  have h2 : r * |Real.cos (r / 2)| / Real.sin (r / 2) ^ 3 ≤ Real.pi ^ 3 / r ^ 2 := by
    have h3 : r * |Real.cos (r / 2)| / Real.sin (r / 2) ^ 3 ≤ r / (r / Real.pi) ^ 3 :=
      div_le_div₀ h0.le (mul_le_of_le_one_right h0.le (Real.abs_cos_le_one _))
        (pow_pos hr0 3) (pow_le_pow_left₀ hr0.le hsl 3)
    refine h3.trans_eq ?_
    field_simp
  refine (abs_sub _ _).trans ?_
  rw [add_div, abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sin (r / 2) ^ 2), abs_div,
    abs_mul, abs_of_pos h0, abs_of_pos (pow_pos hs 3)]
  exact add_le_add h1 h2

/-- The oscillating part is bounded. -/
theorem abs_integral_roughWeight_mul_cos_le {L : ℕ} (hL : 2 ≤ L) {Λ φ : ℝ}
    (hΛ : 2 * (L : ℝ) ≤ Λ) :
    |∫ r in (1 / (L : ℝ))..(Real.pi - 1 / L), roughWeight r * Real.cos (Λ * r - φ)| ≤
      Real.pi ^ 2 + (Real.pi ^ 2 + Real.pi ^ 3) / 2 := by
  have hpi := Real.pi_gt_three
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  set a : ℝ := 1 / L with haL
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hL'
  have hab : a ≤ Real.pi - a := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have haΛ : 2 ≤ a * Λ := by
    rw [haL, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hΛ
  set w' : ℝ → ℝ := fun r ↦
    1 / Real.sin (r / 2) ^ 2 - r * Real.cos (r / 2) / Real.sin (r / 2) ^ 3
  set v : ℝ → ℝ := fun r ↦ Real.sin (Λ * r - φ) / Λ with hv
  have hmem : ∀ r ∈ Icc a (Real.pi - a), 0 < r ∧ r ≤ Real.pi ∧ 0 < Real.sin (r / 2) := by
    intro r hr
    have h0 := ha0.trans_le hr.1
    have hπ : r ≤ Real.pi := hr.2.trans (by linarith)
    exact ⟨h0, hπ, sin_half_pos h0 hπ⟩
  have hvd : ∀ r, HasDerivAt v (Real.cos (Λ * r - φ)) r := fun r ↦ by
    have h := (((hasDerivAt_id r).const_mul Λ).sub_const φ).sin.div_const Λ
    refine h.congr_deriv ?_
    simp only [id_eq, mul_one]
    field_simp
  have hw'c : ContinuousOn w' (Icc a (Real.pi - a)) := by
    refine ContinuousOn.sub (ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ ?_)
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ ?_)
    · exact pow_ne_zero 2 (hmem r hr).2.2.ne'
    · exact pow_ne_zero 3 (hmem r hr).2.2.ne'
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := roughWeight) (u' := w')
    (v := v) (v' := fun r ↦ Real.cos (Λ * r - φ)) (a := a) (b := Real.pi - a)
    (fun r hr ↦ by
      rw [uIcc_of_le hab] at hr
      exact hasDerivAt_roughWeight (hmem r hr).2.2.ne') (fun r _ ↦ hvd r)
    (hw'c.intervalIntegrable_of_Icc hab)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [hparts]
  have hwv : ∀ r ∈ Icc a (Real.pi - a), |roughWeight r * v r| ≤ Real.pi ^ 2 / 2 := by
    intro r hr
    obtain ⟨h0, hπ, _⟩ := hmem r hr
    have h1 : roughWeight r ≤ Real.pi ^ 2 / a :=
      (roughWeight_le h0 hπ).trans (div_le_div_of_nonneg_left (by positivity) ha0 hr.1)
    have h2 : |v r| ≤ 1 / Λ := by
      simp only [hv, abs_div, abs_of_pos hΛ0]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hΛ0.le
    rw [abs_mul, abs_of_nonneg (roughWeight_nonneg h0.le)]
    refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans ?_
    rw [div_mul_div_comm, mul_one]
    exact div_le_div_of_nonneg_left (by positivity) two_pos haΛ
  have hint : |∫ r in a..(Real.pi - a), w' r * v r| ≤ (Real.pi ^ 2 + Real.pi ^ 3) / 2 := by
    obtain ⟨hsq, hF⟩ := integral_inv_sq ha0 hab
    have h := intervalIntegral.norm_integral_le_of_norm_le hab (f := fun r ↦ w' r * v r)
      (g := fun r ↦ (Real.pi ^ 2 + Real.pi ^ 3) / Λ * (r ^ 2)⁻¹) (.of_forall fun r hr ↦ ?_)
      (hsq.const_mul _)
    · rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at h
      have hF' : ∫ r in a..(Real.pi - a), (r ^ 2)⁻¹ ≤ a⁻¹ := by
        rw [hF]
        exact sub_le_self _ (inv_nonneg.2 (by linarith))
      refine h.trans ((mul_le_mul_of_nonneg_left hF' (by positivity)).trans ?_)
      rw [← div_eq_mul_inv, div_div, mul_comm Λ]
      exact div_le_div_of_nonneg_left (by positivity) two_pos haΛ
    · obtain ⟨h0, hπ, _⟩ := hmem r (Ioc_subset_Icc_self hr)
      have h5 : |v r| ≤ 1 / Λ := by
        simp only [hv, abs_div, abs_of_pos hΛ0]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hΛ0.le
      rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_mul (abs_deriv_roughWeight_le h0 hπ) h5 (abs_nonneg _)
        (by positivity)).trans_eq ?_
      field_simp
  have h1 := hwv _ ⟨hab, le_rfl⟩
  have h2 := hwv _ ⟨le_rfl, hab⟩
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) hint)
  linarith

/-- The error term is bounded. -/
theorem integral_roughWeight_div_sin_le {L : ℕ} (hL : 2 ≤ L) :
    IntervalIntegrable (fun r ↦ roughWeight r / (L * Real.sin r)) volume
      (1 / (L : ℝ)) (Real.pi - 1 / L) ∧
    ∫ r in (1 / (L : ℝ))..(Real.pi - 1 / L), roughWeight r / (L * Real.sin r) ≤
      3 * Real.pi ^ 3 / 2 := by
  have hpi := Real.pi_gt_three
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  set a : ℝ := 1 / L with haL
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hL'
  have hab : a ≤ Real.pi - a := by linarith
  have hmem : ∀ r ∈ Icc a (Real.pi - a), 0 < r ∧ r < Real.pi ∧ 0 < Real.sin r := by
    intro r hr
    have h0 := ha0.trans_le hr.1
    have hπ : r < Real.pi := by linarith [hr.2]
    exact ⟨h0, hπ, Real.sin_pos_of_pos_of_lt_pi h0 hπ⟩
  have hi : IntervalIntegrable (fun r ↦ roughWeight r / (L * Real.sin r)) volume
      a (Real.pi - a) :=
    ((continuousOn_roughWeight ha0 (by linarith)).div (by fun_prop) fun r hr ↦
      mul_ne_zero hL0.ne' (hmem r hr).2.2.ne').intervalIntegrable_of_Icc hab
  refine ⟨hi, ?_⟩
  obtain ⟨hsqi, hsqv⟩ := integral_inv_sq ha0 hab
  obtain ⟨hsum, hsumv⟩ := integral_inv_add_inv_sub ha0 hab
  have h1 : ∫ r in a..(Real.pi - a), (r ^ 2)⁻¹ ≤ L := by
    have e : a⁻¹ = L := by rw [haL, one_div, inv_inv]
    have : 0 ≤ (Real.pi - a)⁻¹ := inv_nonneg.2 (by linarith)
    linarith
  have h2 : ∫ r in a..(Real.pi - a), (r⁻¹ + (Real.pi - r)⁻¹) ≤ 2 * (Real.pi * L) := by
    rw [hsumv]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    refine (Real.log_le_self (div_nonneg (by linarith) ha0.le)).trans ?_
    rw [haL, div_div_eq_mul_div, div_one]
    exact mul_le_mul_of_nonneg_right (by linarith) hL0.le
  have hpt : ∀ r ∈ Icc a (Real.pi - a), roughWeight r / (L * Real.sin r) ≤
      Real.pi ^ 3 / (2 * L) * ((r ^ 2)⁻¹ + Real.pi⁻¹ * (r⁻¹ + (Real.pi - r)⁻¹)) := by
    intro r hr
    obtain ⟨h0, hπ, hs⟩ := hmem r hr
    have hπr : 0 < Real.pi - r := sub_pos.2 hπ
    have hsin : (r⁻¹ + (Real.pi - r)⁻¹)⁻¹ * (2 / Real.pi) ≤ Real.sin r := by
      have hm : ∀ x : ℝ, 0 < x → x = r ∨ x = Real.pi - r →
          (r⁻¹ + (Real.pi - r)⁻¹)⁻¹ ≤ x := by
        intro x hx h
        refine inv_le_of_inv_le₀ hx ?_
        rcases h with rfl | rfl
        · exact le_add_of_nonneg_right (inv_nonneg.2 hπr.le)
        · exact le_add_of_nonneg_left (inv_nonneg.2 h0.le)
      rw [mul_comm]
      rcases le_total r (Real.pi / 2) with h | h
      · exact (mul_le_mul_of_nonneg_left (hm r h0 (Or.inl rfl)) (by positivity)).trans
          (Real.mul_le_sin h0.le h)
      · rw [← Real.sin_pi_sub r]
        exact (mul_le_mul_of_nonneg_left (hm _ hπr (Or.inr rfl)) (by positivity)).trans
          (Real.mul_le_sin hπr.le (by linarith))
    have : 0 < r⁻¹ + (Real.pi - r)⁻¹ := add_pos (inv_pos.2 h0) (inv_pos.2 hπr)
    have hw := roughWeight_le h0 hπ.le
    have h3 : roughWeight r / (L * Real.sin r) ≤
        Real.pi ^ 2 / r / (L * ((r⁻¹ + (Real.pi - r)⁻¹)⁻¹ * (2 / Real.pi))) :=
      div_le_div₀ (by positivity) hw (by positivity) (mul_le_mul_of_nonneg_left hsin hL0.le)
    refine h3.trans_eq ?_
    have hpi0 := Real.pi_ne_zero
    field_simp
    ring
  refine (intervalIntegral.integral_mono_on hab hi
    ((hsqi.add (hsum.const_mul _)).const_mul _) hpt).trans ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hsqi (hsum.const_mul _), intervalIntegral.integral_const_mul]
  have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 Real.pi_pos.le)
  have e : Real.pi⁻¹ * (2 * (Real.pi * L)) = 2 * L := by
    have := Real.pi_ne_zero
    field_simp
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 (h3.trans_eq e)) (by positivity)).trans_eq ?_
  field_simp
  ring

end LinearStatistics
