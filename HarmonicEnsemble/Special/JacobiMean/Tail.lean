/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Special.JacobiMean.Value

/-!
# The integral of `u² / sin²(t/2)` on `[θ, π - 1/L]`

With `g = sin^{-2}(t/2)`, from `u² = E/2 - ((u u')' + q u²) / (2 N²)` and an integration by parts
of `g (u u')'`.
-/

public section

open Set MeasureTheory intervalIntegral

namespace HarmonicEnsemble.JacobiMean

variable {d L : ℕ} {t θ : ℝ}

/-- `g = sin^{-2}(t/2)`. -/
@[expose] noncomputable def meanWeight (t : ℝ) : ℝ := (Real.sin (t / 2) ^ 2)⁻¹

/-- `g ≥ 0`. -/
private lemma meanWeight_nonneg (t : ℝ) : 0 ≤ meanWeight t := inv_nonneg.2 (sq_nonneg _)

/-- `g ≤ π² / t²` on `(0, π]`. -/
private lemma meanWeight_le (h0 : 0 < t) (hπ : t ≤ Real.pi) :
    meanWeight t ≤ Real.pi ^ 2 / t ^ 2 := by
  have h := (div_pi_le_sin_half_and_cos_half h0.le hπ).1
  have h' := pow_le_pow_left₀ (div_nonneg h0.le Real.pi_pos.le) h 2
  refine (inv_anti₀ (pow_pos (div_pos h0 Real.pi_pos) 2) h').trans_eq ?_
  rw [div_pow, inv_div]

/-- `g ≤ 2` on `[π/2, π]`. -/
private lemma meanWeight_le_two (h0 : Real.pi / 2 ≤ t) (hπ : t ≤ Real.pi) : meanWeight t ≤ 2 := by
  have hpi := Real.pi_pos
  have h : Real.sin (Real.pi / 4) ≤ Real.sin (t / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rw [Real.sin_pi_div_four] at h
  have h' := pow_le_pow_left₀ (by positivity) h 2
  rw [div_pow, Real.sq_sqrt zero_le_two] at h'
  refine (inv_anti₀ (by norm_num) h').trans_eq ?_
  norm_num

/-- `g' = -cos(t/2) / sin³(t/2)`. -/
private lemma hasDerivAt_meanWeight (hs : Real.sin (t / 2) ≠ 0) :
    HasDerivAt meanWeight (-(Real.cos (t / 2) / Real.sin (t / 2) ^ 3)) t := by
  refine (((hasDerivAt_sin_half t).pow 2).inv (pow_ne_zero 2 hs)).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp

/-- `|g'| ≤ π³ / t³` on `(0, π]`. -/
private lemma abs_deriv_meanWeight_le (h0 : 0 < t) (hπ : t ≤ Real.pi) :
    |(-(Real.cos (t / 2) / Real.sin (t / 2) ^ 3))| ≤ Real.pi ^ 3 * (t ^ 3)⁻¹ := by
  have h := (div_pi_le_sin_half_and_cos_half h0.le hπ).1
  have hst : 0 < Real.sin (t / 2) := (div_pos h0 Real.pi_pos).trans_le h
  have h' := pow_le_pow_left₀ (div_nonneg h0.le Real.pi_pos.le) h 3
  rw [abs_neg, abs_div, abs_of_pos (pow_pos hst 3)]
  refine (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (pow_pos hst 3).le).trans ?_
  refine (one_div_le_one_div_of_le (pow_pos (div_pos h0 Real.pi_pos) 3) h').trans_eq ?_
  rw [div_pow, one_div_div, div_eq_mul_inv]

/-- `∫_θ^b g ≤ 2 cot(θ/2)`. -/
private lemma integral_meanWeight_le {b : ℝ} (h0 : 0 < θ) (hθb : θ ≤ b) (hb : b < Real.pi) :
    ∫ t in θ..b, meanWeight t ≤ 2 * (Real.cos (θ / 2) / Real.sin (θ / 2)) := by
  have hs : ∀ t ∈ Icc θ b, 0 < Real.sin (t / 2) ∧ 0 < Real.cos (t / 2) := fun t ht =>
    sin_cos_half_pos (h0.trans_le ht.1) (ht.2.trans_lt hb)
  have hd : ∀ t ∈ uIcc θ b, HasDerivAt
      (fun t => -2 * (Real.cos (t / 2) / Real.sin (t / 2))) (meanWeight t) t := by
    intro t ht
    rw [uIcc_of_le hθb] at ht
    have hst := (hs t ht).1.ne'
    refine (((hasDerivAt_cos_half t).div (hasDerivAt_sin_half t) hst).const_mul
      (-2)).congr_deriv ?_
    have h1 := Real.sin_sq_add_cos_sq (t / 2)
    rw [meanWeight]
    field_simp
    linear_combination h1
  have hi : IntervalIntegrable meanWeight volume θ b := by
    refine ContinuousOn.intervalIntegrable_of_Icc hθb fun t ht => ?_
    exact (hasDerivAt_meanWeight (hs t ht).1.ne').continuousAt.continuousWithinAt
  rw [integral_eq_sub_of_hasDerivAt hd hi]
  obtain ⟨h1, h2⟩ := hs b (right_mem_Icc.2 hθb)
  have := div_pos h2 h1
  linarith

/-- `∫_θ^c t^{-(k+2)} ≤ θ^{-(k+1)} / (k+1)`. -/
private lemma integral_inv_pow_le (k : ℕ) {c : ℝ} (h0 : 0 < θ) (hθc : θ ≤ c) :
    ∫ t in θ..c, (t ^ (k + 2))⁻¹ ≤ (θ ^ (k + 1))⁻¹ / (k + 1) := by
  have hpos : ∀ t ∈ Icc θ c, 0 < t := fun t ht => h0.trans_le ht.1
  have hd : ∀ t ∈ uIcc θ c,
      HasDerivAt (fun t : ℝ => -(t ^ (k + 1))⁻¹ / (k + 1)) (t ^ (k + 2))⁻¹ t := by
    intro t ht
    rw [uIcc_of_le hθc] at ht
    have ht0 := (hpos t ht).ne'
    refine (((hasDerivAt_pow (k + 1) t).inv (pow_ne_zero _ ht0)).neg.div_const _).congr_deriv ?_
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  have hi : IntervalIntegrable (fun t : ℝ => (t ^ (k + 2))⁻¹) volume θ c :=
    ((continuousOn_pow _).inv₀ fun t ht => pow_ne_zero _
      (hpos t ht).ne').intervalIntegrable_of_Icc hθc
  rw [integral_eq_sub_of_hasDerivAt hd hi]
  have : 0 ≤ (c ^ (k + 1))⁻¹ / (k + 1) := by
    have := h0.trans_le hθc
    positivity
  rw [neg_div, neg_div]
  linarith

/-- An integral over `[θ, b]` of a nonnegative function, cut at `π/2`. -/
private lemma integral_le_of_split {f : ℝ → ℝ} {a b B₁ B₂ : ℝ} (hf : ContinuousOn f (Icc a b))
    (h0 : ∀ t ∈ Icc a b, 0 ≤ f t) (hθ : θ ∈ Icc a b) (ha : a ≤ Real.pi / 2)
    (hb : Real.pi / 2 ≤ b) (h1 : θ ≤ Real.pi / 2 → ∫ t in θ..(Real.pi / 2), f t ≤ B₁)
    (h2 : ∫ t in (Real.pi / 2)..b, f t ≤ B₂) (hB : 0 ≤ B₁) : ∫ t in θ..b, f t ≤ B₁ + B₂ := by
  have hi : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, IntervalIntegrable f volume x y := fun x hx y hy =>
    (hf.mono (ordConnected_Icc.uIcc_subset hx hy)).intervalIntegrable
  have hp : Real.pi / 2 ∈ Icc a b := ⟨ha, hb⟩
  have hbm : b ∈ Icc a b := right_mem_Icc.2 (ha.trans hb)
  rcases le_total θ (Real.pi / 2) with h | h
  · rw [← integral_add_adjacent_intervals (hi _ hθ _ hp) (hi _ hp _ hbm)]
    exact add_le_add (h1 h) h2
  · refine le_trans ?_ (h2.trans (le_add_of_nonneg_left hB))
    refine integral_mono_interval h hθ.2 le_rfl ?_ (hi _ hp _ hbm)
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
    exact h0 t ⟨ha.trans ht.1.le, ht.2⟩

/-- The integrand `g / m^k` is continuous on `I = [1/L, π - 1/L]`. -/
private lemma continuousOn_meanWeight_div (hL : 2 ≤ L) (k : ℕ) :
    ContinuousOn (fun t => meanWeight t / meanDist t ^ k)
      (Icc (1 / (L : ℝ)) (Real.pi - 1 / L)) := by
  refine ContinuousOn.div (fun t ht => ?_) (continuous_meanDist.pow k).continuousOn
    fun t ht => ?_
  · obtain ⟨h0, hπ, _⟩ := mem_Icc_facts hL ht
    exact (hasDerivAt_meanWeight (sin_cos_half_pos h0 hπ).1.ne').continuousAt.continuousWithinAt
  · obtain ⟨h0, hπ, _⟩ := mem_Icc_facts hL ht
    exact pow_ne_zero k (meanDist_pos h0 hπ).ne'

/-- `∫_θ^{π-1/L} g / m ≤ π² / (2 θ²) + 4 log L`. -/
private lemma integral_meanWeight_div_le (hL : 2 ≤ L)
    (hθ : θ ∈ Icc (1 / (L : ℝ)) (Real.pi - 1 / L)) :
    ∫ t in θ..(Real.pi - 1 / L), meanWeight t / meanDist t ^ 1 ≤
      Real.pi ^ 2 / (2 * θ ^ 2) + 4 * Real.log L := by
  have hpi := Real.pi_gt_three
  obtain ⟨h1, h2⟩ := one_div_natCast_mem hL
  obtain ⟨hθ0, _, _⟩ := mem_Icc_facts hL hθ
  have hc := continuousOn_meanWeight_div hL 1
  have ha : 1 / (L : ℝ) ≤ Real.pi / 2 := by linarith
  have hb : Real.pi / 2 ≤ Real.pi - 1 / L := by linarith
  refine integral_le_of_split hc (fun t ht => ?_) hθ ha hb (fun h => ?_) ?_ (by positivity)
  · obtain ⟨h0, hπ, _⟩ := mem_Icc_facts hL ht
    exact div_nonneg (meanWeight_nonneg _) (pow_nonneg (meanDist_pos h0 hπ).le _)
  · have hi : ContinuousOn (fun t : ℝ => Real.pi ^ 2 * (t ^ (1 + 2))⁻¹)
        (Icc θ (Real.pi / 2)) :=
      continuousOn_const.mul ((continuousOn_pow _).inv₀ fun t ht => pow_ne_zero _
        (hθ0.trans_le ht.1).ne')
    have hle : ∫ t in θ..(Real.pi / 2), meanWeight t / meanDist t ^ 1 ≤
        ∫ t in θ..(Real.pi / 2), Real.pi ^ 2 * (t ^ (1 + 2))⁻¹ := by
      refine integral_mono_on h ((hc.mono (Icc_subset_Icc hθ.1 hb)).intervalIntegrable_of_Icc h)
        (hi.intervalIntegrable_of_Icc h) fun t ht => ?_
      have ht0 : 0 < t := hθ0.trans_le ht.1
      have e : meanDist t = t := min_eq_left (by linarith [ht.2])
      rw [e, pow_one]
      refine (div_le_div_of_nonneg_right (meanWeight_le ht0 (by linarith [ht.2]))
        ht0.le).trans_eq ?_
      field_simp
    rw [intervalIntegral.integral_const_mul] at hle
    refine hle.trans ((mul_le_mul_of_nonneg_left (integral_inv_pow_le 1 hθ0 h)
      (sq_nonneg _)).trans_eq ?_)
    norm_num
    field_simp
  · have hi : ContinuousOn (fun t : ℝ => 2 * (Real.pi - t)⁻¹)
        (Icc (Real.pi / 2) (Real.pi - 1 / L)) :=
      continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀ fun t ht =>
        (show 0 < Real.pi - t by linarith [ht.2]).ne')
    have hle : ∫ t in (Real.pi / 2)..(Real.pi - 1 / L), meanWeight t / meanDist t ^ 1 ≤
        ∫ t in (Real.pi / 2)..(Real.pi - 1 / L), 2 * (Real.pi - t)⁻¹ := by
      refine integral_mono_on hb ((hc.mono (Icc_subset_Icc ha le_rfl)).intervalIntegrable_of_Icc
        hb) (hi.intervalIntegrable_of_Icc hb) fun t ht => ?_
      have ht0 : 0 < Real.pi - t := by linarith [ht.2]
      have e : meanDist t = Real.pi - t := min_eq_right (by linarith [ht.1])
      rw [e, pow_one, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (meanWeight_le_two ht.1 (by linarith))
        (inv_nonneg.2 ht0.le)
    rw [intervalIntegral.integral_const_mul,
      integral_comp_sub_left (fun x : ℝ => x⁻¹), sub_sub_cancel, sub_half,
      integral_inv_of_pos h1 (by positivity), div_div_eq_mul_div, div_one] at hle
    linarith [log_pi_div_two_mul_le hL]

/-- `∫_θ^{π-1/L} g / m² ≤ π² / (3 θ³) + 2 L`. -/
private lemma integral_meanWeight_div_sq_le (hL : 2 ≤ L)
    (hθ : θ ∈ Icc (1 / (L : ℝ)) (Real.pi - 1 / L)) :
    ∫ t in θ..(Real.pi - 1 / L), meanWeight t / meanDist t ^ 2 ≤
      Real.pi ^ 2 / (3 * θ ^ 3) + 2 * L := by
  have hpi := Real.pi_gt_three
  obtain ⟨h1, h2⟩ := one_div_natCast_mem hL
  obtain ⟨hθ0, _, _⟩ := mem_Icc_facts hL hθ
  have hc := continuousOn_meanWeight_div hL 2
  have ha : 1 / (L : ℝ) ≤ Real.pi / 2 := by linarith
  have hb : Real.pi / 2 ≤ Real.pi - 1 / L := by linarith
  refine integral_le_of_split hc (fun t _ => ?_) hθ ha hb (fun h => ?_) ?_ (by positivity)
  · exact div_nonneg (meanWeight_nonneg _) (sq_nonneg _)
  · have hi : ContinuousOn (fun t : ℝ => Real.pi ^ 2 * (t ^ (2 + 2))⁻¹)
        (Icc θ (Real.pi / 2)) :=
      continuousOn_const.mul ((continuousOn_pow _).inv₀ fun t ht => pow_ne_zero _
        (hθ0.trans_le ht.1).ne')
    have hle : ∫ t in θ..(Real.pi / 2), meanWeight t / meanDist t ^ 2 ≤
        ∫ t in θ..(Real.pi / 2), Real.pi ^ 2 * (t ^ (2 + 2))⁻¹ := by
      refine integral_mono_on h ((hc.mono (Icc_subset_Icc hθ.1 hb)).intervalIntegrable_of_Icc h)
        (hi.intervalIntegrable_of_Icc h) fun t ht => ?_
      have ht0 : 0 < t := hθ0.trans_le ht.1
      have e : meanDist t = t := min_eq_left (by linarith [ht.2])
      rw [e]
      refine (div_le_div_of_nonneg_right (meanWeight_le ht0 (by linarith [ht.2]))
        (sq_nonneg _)).trans_eq ?_
      field_simp
    rw [intervalIntegral.integral_const_mul] at hle
    refine hle.trans ((mul_le_mul_of_nonneg_left (integral_inv_pow_le 2 hθ0 h)
      (sq_nonneg _)).trans_eq ?_)
    norm_num
    field_simp
  · have hi : ContinuousOn (fun t : ℝ => 2 * ((Real.pi - t) ^ 2)⁻¹)
        (Icc (Real.pi / 2) (Real.pi - 1 / L)) :=
      continuousOn_const.mul (((continuousOn_const.sub continuousOn_id).pow 2).inv₀ fun t ht =>
        pow_ne_zero 2 (show 0 < Real.pi - t by linarith [ht.2]).ne')
    have hle : ∫ t in (Real.pi / 2)..(Real.pi - 1 / L), meanWeight t / meanDist t ^ 2 ≤
        ∫ t in (Real.pi / 2)..(Real.pi - 1 / L), 2 * ((Real.pi - t) ^ 2)⁻¹ := by
      refine integral_mono_on hb ((hc.mono (Icc_subset_Icc ha le_rfl)).intervalIntegrable_of_Icc
        hb) (hi.intervalIntegrable_of_Icc hb) fun t ht => ?_
      have e : meanDist t = Real.pi - t := min_eq_right (by linarith [ht.1])
      rw [e, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (meanWeight_le_two ht.1 (by linarith [ht.2]))
        (inv_nonneg.2 (sq_nonneg _))
    rw [intervalIntegral.integral_const_mul,
      integral_comp_sub_left (fun x : ℝ => (x ^ 2)⁻¹), sub_sub_cancel, sub_half] at hle
    have h := integral_inv_pow_le 0 h1 ha
    simp only [pow_one, one_div, inv_inv, Nat.cast_zero, zero_add, div_one]
      at h hle ⊢
    linarith

/-- The integration by parts: `∫ g u² = ½ ∫ g E - ([g u u'] - ∫ g' u u' + ∫ g q u²) / (2 N²)`. -/
private lemma integral_meanWeight_mul (hd : 1 ≤ d) {a b : ℝ} (hab : a ≤ b) (ha : 0 < a)
    (hb : b < Real.pi) :
    ∫ t in a..b, meanWeight t * (meanG d t * meanV d L t ^ 2) =
      (∫ t in a..b, meanWeight t * meanE d L t) / 2 -
      ((meanWeight b * (meanG d b * meanV d L b * meanZ d L b) -
          meanWeight a * (meanG d a * meanV d L a * meanZ d L a)) -
        (∫ t in a..b, -(Real.cos (t / 2) / Real.sin (t / 2) ^ 3) *
          (meanG d t * meanV d L t * meanZ d L t)) +
        ∫ t in a..b, meanWeight t * (meanQ d t * (meanG d t * meanV d L t ^ 2))) /
          (2 * meanN d L ^ 2) := by
  have hs : ∀ t ∈ Icc a b, 0 < t ∧ t < Real.pi := fun t ht =>
    ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hsc := fun t ht => sin_cos_half_pos (hs t ht).1 (hs t ht).2
  obtain ⟨hE, hQ, hU, hH, hD⟩ := continuousOn_mean (L := L) hd hs
  have hg : ContinuousOn meanWeight (Icc a b) := fun t ht =>
    (hasDerivAt_meanWeight (hsc t ht).1.ne').continuousAt.continuousWithinAt
  have hg' : ContinuousOn (fun t => -(Real.cos (t / 2) / Real.sin (t / 2) ^ 3)) (Icc a b) :=
    ((Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
      fun t ht => pow_ne_zero 3 (hsc t ht).1.ne').neg
  have iE : IntervalIntegrable (fun t => meanWeight t * meanE d L t) volume a b :=
    (hg.mul hE).intervalIntegrable_of_Icc hab
  have iD : IntervalIntegrable (fun t => meanWeight t * (meanG d t * (meanZ d L t ^ 2 -
      (meanN d L ^ 2 + meanQ d t) * meanV d L t ^ 2))) volume a b :=
    (hg.mul hD).intervalIntegrable_of_Icc hab
  have iH : IntervalIntegrable (fun t => -(Real.cos (t / 2) / Real.sin (t / 2) ^ 3) *
      (meanG d t * meanV d L t * meanZ d L t)) volume a b :=
    (hg'.mul hH).intervalIntegrable_of_Icc hab
  have iQ : IntervalIntegrable (fun t => meanWeight t *
      (meanQ d t * (meanG d t * meanV d L t ^ 2))) volume a b :=
    (hg.mul (hQ.mul hU)).intervalIntegrable_of_Icc hab
  have hF : (∫ t in a..b, -(Real.cos (t / 2) / Real.sin (t / 2) ^ 3) *
        (meanG d t * meanV d L t * meanZ d L t)) +
      (∫ t in a..b, meanWeight t * (meanG d t * (meanZ d L t ^ 2 -
        (meanN d L ^ 2 + meanQ d t) * meanV d L t ^ 2))) =
      meanWeight b * (meanG d b * meanV d L b * meanZ d L b) -
        meanWeight a * (meanG d a * meanV d L a * meanZ d L a) := by
    rw [← intervalIntegral.integral_add iH iD]
    refine integral_eq_sub_of_hasDerivAt
      (f := fun t => meanWeight t * (meanG d t * meanV d L t * meanZ d L t))
      (fun t ht => ?_) (iH.add iD)
    rw [uIcc_of_le hab] at ht
    exact (hasDerivAt_meanWeight (hsc t ht).1.ne').mul
      (hasDerivAt_meanGVZ hd (hsc t ht).1.ne' (hsc t ht).2.ne')
  have hN := (meanN_pos (L := L) hd).ne'
  rw [← hF, add_sub_cancel_left, ← intervalIntegral.integral_add iD iQ,
    ← intervalIntegral.integral_div, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_sub (iE.div_const _) ((iD.add iQ).div_const _)]
  refine integral_congr fun t _ => ?_
  simp only [meanE]
  field_simp
  ring

/-- The term with `E`: `½ ∫ g E ≤ E₀ cot(θ/2) + E₀ O(1/(L θ²) + log L / L)`. -/
private lemma integral_meanWeight_mul_meanE_le (hd : 1 ≤ d) (hL : 2 ≤ L)
    (hθ : θ ∈ Icc (1 / (L : ℝ)) (Real.pi - 1 / L)) :
    (∫ t in θ..(Real.pi - 1 / L), meanWeight t * meanE d L t) / 2 ≤
      meanE d L (Real.pi / 2) * (Real.cos (θ / 2) / Real.sin (θ / 2)) +
        meanE d L (Real.pi / 2) * (meanBigQ d * meanBigM d * Real.pi ^ 2 / 4 * (1 / (L * θ ^ 2)) +
          2 * (meanBigQ d * meanBigM d) * (Real.log L / L)) := by
  obtain ⟨h1, _⟩ := one_div_natCast_mem hL
  obtain ⟨hθ0, _, _⟩ := mem_Icc_facts hL hθ
  set b : ℝ := Real.pi - 1 / L
  have hθb : θ ≤ b := hθ.2
  have hbπ : b < Real.pi := by linarith
  have hsub : Icc θ b ⊆ Icc (1 / (L : ℝ)) (Real.pi - 1 / L) := Icc_subset_Icc_left hθ.1
  set E₀ : ℝ := meanE d L (Real.pi / 2)
  set Q := meanBigQ d
  set M := meanBigM d
  have hQ : 0 ≤ Q := meanBigQ_nonneg d
  have hM : 0 ≤ M := meanBigM_nonneg d
  have hE0 : 0 ≤ E₀ := meanE_pi_div_two_nonneg d L
  have hs : ∀ t ∈ Icc θ b, 0 < t ∧ t < Real.pi := fun t ht =>
    ⟨hθ0.trans_le ht.1, ht.2.trans_lt hbπ⟩
  obtain ⟨hE, _, _, _, _⟩ := continuousOn_mean (L := L) hd hs
  have hg : ContinuousOn meanWeight (Icc θ b) := fun t ht =>
    (hasDerivAt_meanWeight (sin_cos_half_pos (hs t ht).1
      (hs t ht).2).1.ne').continuousAt.continuousWithinAt
  have hw : IntervalIntegrable (fun t => meanWeight t / meanDist t ^ 1) volume θ b :=
    ((continuousOn_meanWeight_div hL 1).mono hsub).intervalIntegrable_of_Icc hθb
  have ig := hg.intervalIntegrable_of_Icc (μ := volume) hθb
  have hIE : ∫ t in θ..b, meanWeight t * meanE d L t ≤
      E₀ * (2 * (Real.cos (θ / 2) / Real.sin (θ / 2))) +
        E₀ * Q * M / L * (Real.pi ^ 2 / (2 * θ ^ 2) + 4 * Real.log L) := by
    have h : ∫ t in θ..b, meanWeight t * meanE d L t ≤
        ∫ t in θ..b, (E₀ * meanWeight t + E₀ * Q * M / L * (meanWeight t / meanDist t ^ 1)) := by
      have iEg : IntervalIntegrable (fun t => meanWeight t * meanE d L t) volume θ b :=
        (hg.mul hE).intervalIntegrable_of_Icc hθb
      refine integral_mono_on hθb iEg ((ig.const_mul _).add (hw.const_mul _)) fun t ht => ?_
      refine (mul_le_mul_of_nonneg_left (meanE_bounds hd hL (hsub ht)).2.1
        (meanWeight_nonneg _)).trans_eq ?_
      rw [pow_one]
      ring
    rw [intervalIntegral.integral_add (ig.const_mul _) (hw.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
    exact h.trans (add_le_add
      (mul_le_mul_of_nonneg_left (integral_meanWeight_le hθ0 hθb hbπ) hE0)
      (mul_le_mul_of_nonneg_left (integral_meanWeight_div_le hL hθ) (by positivity)))
  have e : E₀ * Q * M / L * (Real.pi ^ 2 / (2 * θ ^ 2) + 4 * Real.log L) =
      2 * (E₀ * (Q * M * Real.pi ^ 2 / 4 * (1 / (L * θ ^ 2)) +
        2 * (Q * M) * (Real.log L / L))) := by
    field_simp
    ring
  rw [e] at hIE
  linarith

/-- `1 ≤ π² / θ²` for `0 < θ ≤ π`. -/
private lemma one_le_pi_sq_div_sq (h0 : 0 < θ) (hπ : θ ≤ Real.pi) : 1 ≤ Real.pi ^ 2 / θ ^ 2 := by
  rw [le_div_iff₀ (by positivity), one_mul]
  exact pow_le_pow_left₀ h0.le hπ 2

/-- The boundary terms of the integration by parts and the integral with `g'`. -/
private lemma meanWeight_boundary_le (hd : 1 ≤ d) (hL : 2 ≤ L)
    (hθ : θ ∈ Icc (1 / (L : ℝ)) (Real.pi - 1 / L)) {b : ℝ} (hb : b = Real.pi - 1 / L) :
    -((meanWeight b * (meanG d b * meanV d L b * meanZ d L b) -
          meanWeight θ * (meanG d θ * meanV d L θ * meanZ d L θ)) -
        ∫ t in θ..b, -(Real.cos (t / 2) / Real.sin (t / 2) ^ 3) *
          (meanG d t * meanV d L t * meanZ d L t)) / (2 * meanN d L ^ 2) ≤
      meanE d L (Real.pi / 2) *
        (meanBigM d * (Real.pi ^ 2 + Real.pi ^ 3) * (1 / (L * θ ^ 2))) := by
  have hpi := Real.pi_gt_three
  obtain ⟨h1, h2⟩ := one_div_natCast_mem hL
  obtain ⟨hθ0, hθπ, _⟩ := mem_Icc_facts hL hθ
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hθb : θ ≤ b := by rw [hb]; exact hθ.2
  have hbπ : b < Real.pi := by linarith
  have hsub : Icc θ b ⊆ Icc (1 / (L : ℝ)) (Real.pi - 1 / L) := by
    rw [hb]
    exact Icc_subset_Icc_left hθ.1
  set E₀ : ℝ := meanE d L (Real.pi / 2)
  set M := meanBigM d
  set N := meanN d L
  have hM : 0 ≤ M := meanBigM_nonneg d
  have hE0 : 0 ≤ E₀ := meanE_pi_div_two_nonneg d L
  have hN : 0 < N := meanN_pos hd
  have hNL : (L : ℝ) ≤ N := natCast_le_meanN d L
  have hs : ∀ t ∈ Icc θ b, 0 < t ∧ t < Real.pi := fun t ht =>
    ⟨hθ0.trans_le ht.1, ht.2.trans_lt hbπ⟩
  have hH : ∀ t ∈ Icc θ b, |meanG d t * meanV d L t * meanZ d L t| ≤ N * (M * E₀) / 2 := by
    intro t ht
    refine (abs_meanGVZ_le hd (hs t ht).1.le (hs t ht).2.le).trans ?_
    have := (meanE_bounds hd hL (hsub ht)).2.2
    gcongr
  have hHθ : |meanWeight θ * (meanG d θ * meanV d L θ * meanZ d L θ)| ≤
      Real.pi ^ 2 / θ ^ 2 * (N * (M * E₀) / 2) := by
    rw [abs_mul, abs_of_nonneg (meanWeight_nonneg _)]
    exact mul_le_mul (meanWeight_le hθ0 hθπ.le) (hH θ (left_mem_Icc.2 hθb)) (abs_nonneg _)
      (by positivity)
  have hHb : |meanWeight b * (meanG d b * meanV d L b * meanZ d L b)| ≤
      2 * (N * (M * E₀) / 2) := by
    rw [abs_mul, abs_of_nonneg (meanWeight_nonneg _)]
    exact mul_le_mul (meanWeight_le_two (by linarith) hbπ.le) (hH b (right_mem_Icc.2 hθb))
      (abs_nonneg _) zero_le_two
  have hIH : |∫ t in θ..b, -(Real.cos (t / 2) / Real.sin (t / 2) ^ 3) *
      (meanG d t * meanV d L t * meanZ d L t)| ≤
      Real.pi ^ 3 * (N * (M * E₀) / 2) * (1 / (2 * θ ^ 2)) := by
    have hi : IntervalIntegrable (fun t : ℝ => (t ^ (1 + 2))⁻¹) volume θ b :=
      ((continuousOn_pow _).inv₀ fun t ht => pow_ne_zero _
        (hs t ht).1.ne').intervalIntegrable_of_Icc hθb
    have h : ‖∫ t in θ..b, -(Real.cos (t / 2) / Real.sin (t / 2) ^ 3) *
        (meanG d t * meanV d L t * meanZ d L t)‖ ≤
        ∫ t in θ..b, Real.pi ^ 3 * (N * (M * E₀) / 2) * (t ^ (1 + 2))⁻¹ := by
      refine norm_integral_le_of_norm_le hθb (ae_of_all _ fun t ht => ?_) (hi.const_mul _)
      have ht' := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_mul (abs_deriv_meanWeight_le (hs t ht').1 (hs t ht').2.le) (hH t ht')
        (abs_nonneg _) (mul_nonneg (by positivity)
          (inv_nonneg.2 (pow_nonneg (hs t ht').1.le _)))).trans_eq ?_
      ring
    rw [intervalIntegral.integral_const_mul, Real.norm_eq_abs] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (integral_inv_pow_le 1 hθ0 hθb).trans_eq ?_
    norm_num
    ring
  have hπθ := one_le_pi_sq_div_sq hθ0 hθπ.le
  rw [div_le_iff₀ (by positivity)]
  have h3 := (abs_le.1 hHθ).2
  have h4 := (abs_le.1 hHb).1
  have h5 := (abs_le.1 hIH).2
  have h6 : N * (M * E₀) * (Real.pi ^ 2 / θ ^ 2 + Real.pi ^ 3 / θ ^ 2) ≤
      E₀ * (M * (Real.pi ^ 2 + Real.pi ^ 3) * (1 / (L * θ ^ 2))) * (2 * N ^ 2) := by
    have e : E₀ * (M * (Real.pi ^ 2 + Real.pi ^ 3) * (1 / (L * θ ^ 2))) * (2 * N ^ 2) =
        N * (M * E₀) * (Real.pi ^ 2 / θ ^ 2 + Real.pi ^ 3 / θ ^ 2) * (2 * (N / L)) := by
      field_simp
    rw [e]
    refine le_mul_of_one_le_right (by positivity) ?_
    have := (one_le_div hL0).2 hNL
    linarith
  have h7 := mul_le_mul_of_nonneg_left hπθ (show 0 ≤ N * (M * E₀) by positivity)
  have h8 : 0 ≤ N * (M * E₀) * (Real.pi ^ 3 / θ ^ 2) := by positivity
  have : Real.pi ^ 2 / θ ^ 2 * (N * (M * E₀) / 2) =
      N * (M * E₀) * (Real.pi ^ 2 / θ ^ 2) / 2 := by ring
  have : Real.pi ^ 3 * (N * (M * E₀) / 2) * (1 / (2 * θ ^ 2)) =
      N * (M * E₀) * (Real.pi ^ 3 / θ ^ 2) / 4 := by ring
  have h9 : N * (M * E₀) * (Real.pi ^ 2 / θ ^ 2) ≤ N * (M * E₀) * (Real.pi ^ 3 / θ ^ 2) := by
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
      (by positivity)
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

/-- The term with `q`. -/
private lemma meanWeight_potential_le (hd : 1 ≤ d) (hL : 2 ≤ L)
    (hθ : θ ∈ Icc (1 / (L : ℝ)) (Real.pi - 1 / L)) :
    -(∫ t in θ..(Real.pi - 1 / L),
        meanWeight t * (meanQ d t * (meanG d t * meanV d L t ^ 2))) / (2 * meanN d L ^ 2) ≤
      meanE d L (Real.pi / 2) * (meanBigQ d * meanBigM d * (Real.pi ^ 2 + Real.pi ^ 2) *
        (1 / (L * θ ^ 2))) := by
  obtain ⟨h1, _⟩ := one_div_natCast_mem hL
  obtain ⟨hθ0, hθπ, hLθ⟩ := mem_Icc_facts hL hθ
  have hLθ' : 1 ≤ (L : ℝ) * θ :=
    hLθ.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) L.cast_nonneg)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set b : ℝ := Real.pi - 1 / L
  have hθb : θ ≤ b := hθ.2
  have hbπ : b < Real.pi := by linarith
  have hsub : Icc θ b ⊆ Icc (1 / (L : ℝ)) (Real.pi - 1 / L) := Icc_subset_Icc_left hθ.1
  set E₀ : ℝ := meanE d L (Real.pi / 2)
  set Q := meanBigQ d
  set M := meanBigM d
  set N := meanN d L
  have hQ : 0 ≤ Q := meanBigQ_nonneg d
  have hM : 0 ≤ M := meanBigM_nonneg d
  have hE0 : 0 ≤ E₀ := meanE_pi_div_two_nonneg d L
  have hN : 0 < N := meanN_pos hd
  have hNL : (L : ℝ) ≤ N := natCast_le_meanN d L
  have hs : ∀ t ∈ Icc θ b, 0 < t ∧ t < Real.pi := fun t ht =>
    ⟨hθ0.trans_le ht.1, ht.2.trans_lt hbπ⟩
  have hIQ : |∫ t in θ..b, meanWeight t * (meanQ d t * (meanG d t * meanV d L t ^ 2))| ≤
      Q * (M * E₀) * (Real.pi ^ 2 / (3 * θ ^ 3) + 2 * L) := by
    have h : ‖∫ t in θ..b, meanWeight t * (meanQ d t * (meanG d t * meanV d L t ^ 2))‖ ≤
        ∫ t in θ..b, Q * (M * E₀) * (meanWeight t / meanDist t ^ 2) := by
      have hw : IntervalIntegrable (fun t => meanWeight t / meanDist t ^ 2) volume θ b :=
        ((continuousOn_meanWeight_div hL 2).mono hsub).intervalIntegrable_of_Icc hθb
      refine norm_integral_le_of_norm_le hθb (ae_of_all _ fun t ht => ?_) (hw.const_mul _)
      have ht' := Ioc_subset_Icc_self ht
      have hU0 : 0 ≤ meanG d t * meanV d L t ^ 2 :=
        mul_nonneg (meanG_nonneg d (hs t ht').1.le (hs t ht').2.le) (sq_nonneg _)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hU0,
        abs_of_nonneg (meanWeight_nonneg _)]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul (abs_meanQ_le hd (hs t ht').1 (hs t ht').2)
        ((meanG_mul_sq_le_meanE (hs t ht').1.le (hs t ht').2.le).trans
          (meanE_bounds hd hL (hsub ht')).2.2) hU0 (by positivity))
        (meanWeight_nonneg _)).trans_eq ?_
      ring
    rw [intervalIntegral.integral_const_mul, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (integral_meanWeight_div_sq_le hL hθ)
      (by positivity))
  have hπθ := one_le_pi_sq_div_sq hθ0 hθπ.le
  rw [div_le_iff₀ (by positivity)]
  refine (neg_le_abs _).trans (hIQ.trans ?_)
  have h3 : Real.pi ^ 2 / (3 * θ ^ 3) ≤ Real.pi ^ 2 / θ ^ 2 * L := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hLθ' (show 0 ≤ Real.pi ^ 2 * θ ^ 2 by positivity)
    have : 0 ≤ Real.pi ^ 2 * θ ^ 2 * (L * θ) := by positivity
    linarith
  have h4 := mul_le_mul_of_nonneg_right hπθ hL0.le
  have h5 : Q * (M * E₀) * (Real.pi ^ 2 / (3 * θ ^ 3) + 2 * L) ≤
      Q * (M * E₀) * (3 * (Real.pi ^ 2 / θ ^ 2 * L)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine h5.trans ?_
  have e : E₀ * (Q * M * (Real.pi ^ 2 + Real.pi ^ 2) * (1 / (L * θ ^ 2))) * (2 * N ^ 2) =
      Q * (M * E₀) * (3 * (Real.pi ^ 2 / θ ^ 2 * L)) * (4 / 3 * (N / L) ^ 2) := by
    field_simp
    ring
  rw [e]
  refine le_mul_of_one_le_right (by positivity) ?_
  have := one_le_pow₀ (n := 2) ((one_le_div hL0).2 hNL)
  linarith

/-- The three terms of the integration by parts, bounded in terms of `E₀`. -/
lemma integral_meanWeight_le_energy (hd : 1 ≤ d) (hL : 2 ≤ L)
    (hθ : θ ∈ Icc (1 / (L : ℝ)) (Real.pi - 1 / L)) :
    ∫ t in θ..(Real.pi - 1 / L), meanWeight t * (meanG d t * meanV d L t ^ 2) ≤
      meanE d L (Real.pi / 2) * (Real.cos (θ / 2) / Real.sin (θ / 2)) +
      meanE d L (Real.pi / 2) *
        ((meanBigQ d * meanBigM d * (3 * Real.pi ^ 2 + 2) +
          meanBigM d * (Real.pi ^ 2 + Real.pi ^ 3)) *
          (1 / (L * θ ^ 2) + Real.log L / L)) := by
  obtain ⟨h1, _⟩ := one_div_natCast_mem hL
  obtain ⟨hθ0, _, _⟩ := mem_Icc_facts hL hθ
  have hbπ : Real.pi - 1 / (L : ℝ) < Real.pi := by linarith
  have hA := integral_meanWeight_mul_meanE_le hd hL hθ
  have hB := meanWeight_boundary_le hd hL hθ rfl
  have hC := meanWeight_potential_le hd hL hθ
  rw [integral_meanWeight_mul hd hθ.2 hθ0 hbπ, sub_eq_add_neg, ← neg_div, neg_add, add_div]
  set E₀ : ℝ := meanE d L (Real.pi / 2)
  set Q := meanBigQ d
  set M := meanBigM d
  have hQ : 0 ≤ Q := meanBigQ_nonneg d
  have hM : 0 ≤ M := meanBigM_nonneg d
  have hE0 : 0 ≤ E₀ := meanE_pi_div_two_nonneg d L
  set X : ℝ := 1 / (L * θ ^ 2)
  set Y : ℝ := Real.log L / L
  have key : E₀ * (Q * M * Real.pi ^ 2 / 4 * X + 2 * (Q * M) * Y) +
      E₀ * (M * (Real.pi ^ 2 + Real.pi ^ 3) * X) +
      E₀ * (Q * M * (Real.pi ^ 2 + Real.pi ^ 2) * X) ≤
      E₀ * ((Q * M * (3 * Real.pi ^ 2 + 2) + M * (Real.pi ^ 2 + Real.pi ^ 3)) * (X + Y)) := by
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hE0
    have : 0 ≤ Q * M * X := by positivity
    have : 0 ≤ Q * M * Real.pi ^ 2 * X := by positivity
    have : 0 ≤ Q * M * Real.pi ^ 2 * Y := by positivity
    have : 0 ≤ M * (Real.pi ^ 2 + Real.pi ^ 3) * Y := by positivity
    linarith
  linarith

/-- The arithmetic of the last step: insert `E₀ ≤ (1 + C₀ log L / L) / (π L)`. -/
lemma main_add_error_le {l θ E₀ C₀ K : ℝ} (hl : 2 ≤ l) (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K)
    (hE : E₀ ≤ 1 / (Real.pi * l) * (1 + C₀ * (Real.log l / l))) :
    E₀ * (Real.cos (θ / 2) / Real.sin (θ / 2)) +
        E₀ * (K * (1 / (l * θ ^ 2) + Real.log l / l)) ≤
      1 / (Real.pi * l) * (Real.cos (θ / 2) / Real.sin (θ / 2)) +
        ((1 + C₀) / Real.pi * K * (1 + Real.pi) + 2 * C₀ / Real.pi + 1) *
          (1 / (l * θ) ^ 2 + Real.log l / (l ^ 2 * θ)) := by
  have hl0 : 0 < l := by linarith
  set C₁ : ℝ := (1 + C₀) / Real.pi with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set cot : ℝ := Real.cos (θ / 2) / Real.sin (θ / 2) with hcot
  set r : ℝ := Real.log l / l with hr
  have hr0 : 0 ≤ r := div_nonneg (Real.log_nonneg (by linarith)) hl0.le
  have hr1 : r ≤ 1 := (div_le_one hl0).2 (Real.log_le_self hl0.le)
  have hE2 : E₀ ≤ C₁ / l := by
    refine hE.trans ?_
    have e : C₁ / l = 1 / (Real.pi * l) * (1 + C₀) := by
      rw [hC₁]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith [mul_le_of_le_one_right hC₀ hr1])
      (by positivity)
  obtain ⟨hs, hc⟩ := sin_cos_half_pos hθ0 hθπ
  have hcot0 : 0 ≤ cot := (div_pos hc hs).le
  have hcot2 : cot ≤ 2 / θ := by
    have h := Real.lt_tan (x := θ / 2) (by linarith) (by linarith)
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at h
    rw [hcot, div_le_div_iff₀ hs hθ0]
    linarith
  set X : ℝ := 1 / (l * θ) ^ 2 with hX
  set Y : ℝ := Real.log l / (l ^ 2 * θ) with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  have hmain : E₀ * cot ≤ 1 / (Real.pi * l) * cot + 2 * C₀ / Real.pi * Y := by
    refine (mul_le_mul_of_nonneg_right hE hcot0).trans ?_
    have h := mul_le_mul_of_nonneg_left hcot2 (show 0 ≤ C₀ * r / (Real.pi * l) by positivity)
    have e : C₀ * r / (Real.pi * l) * (2 / θ) = 2 * C₀ / Real.pi * Y := by
      rw [hr, hY]
      field_simp
    have e' : 1 / (Real.pi * l) * (1 + C₀ * r) * cot =
        1 / (Real.pi * l) * cot + C₀ * r / (Real.pi * l) * cot := by ring
    linarith
  have herr : E₀ * (K * (1 / (l * θ ^ 2) + r)) ≤ C₁ * K * X + C₁ * K * Real.pi * Y := by
    refine (mul_le_mul_of_nonneg_right hE2 (mul_nonneg hK (add_nonneg (by positivity) hr0))).trans
      ?_
    have e : C₁ / l * (K * (1 / (l * θ ^ 2) + r)) = C₁ * K * X + C₁ * K * (r / l) := by
      rw [hX]
      field_simp
    have h : r / l ≤ Real.pi * Y := by
      have e' : Real.pi * Y = r / l * (Real.pi / θ) := by
        rw [hr, hY]
        field_simp
      rw [e']
      exact le_mul_of_one_le_right (div_nonneg hr0 hl0.le) ((one_le_div hθ0).2 hθπ.le)
    have := mul_le_mul_of_nonneg_left h (mul_nonneg hC₁0 hK)
    linarith
  refine (add_le_add hmain herr).trans ?_
  have h1 : C₁ * K * X ≤ (C₁ * K * (1 + Real.pi) + 2 * C₀ / Real.pi + 1) * X := by
    refine mul_le_mul_of_nonneg_right ?_ hX0
    have : 0 ≤ C₁ * K * Real.pi := by positivity
    have : 0 ≤ 2 * C₀ / Real.pi := by positivity
    linarith
  have h2 : (2 * C₀ / Real.pi + C₁ * K * Real.pi) * Y ≤
      (C₁ * K * (1 + Real.pi) + 2 * C₀ / Real.pi + 1) * Y := by
    refine mul_le_mul_of_nonneg_right ?_ hY0
    have : 0 ≤ C₁ * K := by positivity
    linarith
  linarith

end HarmonicEnsemble.JacobiMean
