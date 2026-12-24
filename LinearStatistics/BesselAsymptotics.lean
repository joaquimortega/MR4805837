/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Kernels
public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
public import LinearStatistics.BesselAsymptotics.OrderZero
public import LinearStatistics.BesselAsymptotics.Ball
public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Basic

/-!
# Bessel functions of order `d/2`

The asymptotic formula `J_{d/2}(t) = √(2/(πt)) cos (t - (d+1)π/4) + O(t^{-3/2})`, the Bessel
kernel of the paper as the Fourier transform of a ball, and its properties: it is a projection
kernel, it is bounded by its diagonal, and far from the diagonal `|K_L|²` has an explicit main term.

The asymptotics are proved by induction on the order (see item 2.7 of `NOTEBOOK.md`): the order
`-1/2` is explicit, the order `0` is in `LinearStatistics.BesselAsymptotics.OrderZero`, and the
recurrence of `LinearStatistics.BesselAsymptotics.Wave` passes from the order `ν` to `ν + 1`,
since the coefficients of the limit at order `ν` are known. The same file gives the rate from the
differential equation of `√r J_ν(r)`. The Fourier transform of the ball, computed in
`LinearStatistics.BesselAsymptotics.Ball`, is used only for `x ≠ y`; at `x = y` both sides are the
volume. The projection property is Parseval's identity on `L¹ ∩ L²`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal InnerProductSpace Real FourierTransform

namespace LinearStatistics

/-- `J_{-1/2}(r) = √(2/(πr)) cos r`. -/
private lemma besselWave_neg_half {r : ℝ} (hr : 0 < r) :
    besselWave (-(1 / 2)) r = √(2 / Real.pi) * Real.cos r := by
  have h := TauCeti.cpow_mul_besselZonal_eq_gamma_mul_besselJ 1 1 r
  have e : ((1 : ℕ) : ℂ) / 2 - 1 = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
  have hr2 : (0 : ℝ) ≤ r / 2 := by positivity
  rw [TauCeti.besselZonal_one, one_mul, e,
    show (r : ℂ) / 2 = ((r / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hr2,
    Nat.cast_one, Complex.Gamma_one_half_eq, besselJ_eq_rpow_mul_besselStar _ hr,
    show (Real.pi : ℂ) ^ (1 / 2 : ℂ) = ((√Real.pi : ℝ) : ℂ) by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; push_cast; rfl,
    ← Complex.ofReal_cos, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj,
    Real.rpow_neg hr2, Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_div hr.le] at h
  rw [besselWave, neg_add_cancel, Real.rpow_zero, one_mul, Real.sqrt_div zero_le_two]
  have h1 : √r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  have h2 : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp at h ⊢
  linear_combination -h

/-- `√r J_{d/2}(r) = √(2/π) cos (r - (d+1)π/4) + o(1)`. -/
private lemma tendsto_besselWave (d : ℕ) :
    Tendsto (fun r ↦ besselWave ((d : ℝ) / 2) r -
      √(2 / Real.pi) * Real.cos (r - (d + 1) * Real.pi / 4)) atTop (𝓝 0) := by
  induction d using Nat.twoStepInduction with
  | zero => simpa using tendsto_besselWave_zero
  | one =>
    have h0 : Tendsto (fun r ↦ besselWave (-(1 / 2)) r - √(2 / Real.pi) * Real.cos (r - 0))
        atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with r hr
      rw [besselWave_neg_half hr, sub_zero, sub_self]
    have h := tendsto_besselWave_add_one h0
    have e1 : (-(1 / 2) : ℝ) + 1 = ((1 : ℕ) : ℝ) / 2 := by norm_num
    have e2 : 0 + Real.pi / 2 = (((1 : ℕ) : ℝ) + 1) * Real.pi / 4 := by push_cast; ring
    rwa [e1, e2] at h
  | more d ih _ =>
    have h := tendsto_besselWave_add_one ih
    have e1 : (d : ℝ) / 2 + 1 = ((d + 2 : ℕ) : ℝ) / 2 := by push_cast; ring
    have e2 : ((d : ℝ) + 1) * Real.pi / 4 + Real.pi / 2 =
        (((d + 2 : ℕ) : ℝ) + 1) * Real.pi / 4 := by push_cast; ring
    rwa [e1, e2] at h

/-- `J_{d/2}(t) = u_{d/2}(t) / √t`. -/
private lemma besselJ_natCast_half (d : ℕ) {t : ℝ} (ht : 0 < t) :
    Complex.besselJ ((d : ℂ) / 2) t = ((besselWave ((d : ℝ) / 2) t / √t : ℝ) : ℂ) := by
  rw [show (d : ℂ) / 2 = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
    besselJ_eq_rpow_mul_besselStar _ ht, besselWave, Real.rpow_add ht, ← Real.sqrt_eq_rpow]
  have : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  congr 1
  field_simp

/-- `J_{d/2}(t) = √(2/(πt)) cos (t - (d+1)π/4) + O(t^{-3/2})` for `t ≥ 1`. -/
theorem exists_norm_besselJ_sub_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      ‖Complex.besselJ ((d : ℂ) / 2) t -
        ((√(2 / (Real.pi * t)) * Real.cos (t - (d + 1) * Real.pi / 4) : ℝ) : ℂ)‖ ≤
        C * t ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C, hC⟩ := exists_besselWave_sub_le_of_tendsto (tendsto_besselWave d)
  refine ⟨|C| + 1, by positivity, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := by linarith
  have hs : 0 < √t := Real.sqrt_pos.2 ht0
  have e : √(2 / (Real.pi * t)) = √(2 / Real.pi) / √t := by
    rw [← div_div, Real.sqrt_div' _ ht0.le]
  have e' : t ^ (-(3 / 2) : ℝ) = (t * √t)⁻¹ := by
    rw [Real.rpow_neg ht0.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht0,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [besselJ_natCast_half d ht0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, e, e',
    div_mul_eq_mul_div, ← sub_div, abs_div, abs_of_pos hs, mul_inv, ← mul_assoc,
    ← div_eq_mul_inv (_ * _), ← div_eq_mul_inv (|C| + 1)]
  gcongr
  refine (hC t ht).1.trans ?_
  gcongr
  linarith [le_abs_self C]

variable {d : ℕ}

/-- The volume of the ball of radius `L/2` is the intensity of the Bessel process. -/
theorem volume_real_ball_half (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (L / 2)) = besselIntensity d L := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (d : ℝ) / 2 + 1)
  have hL2 : 0 ≤ L / 2 := by positivity
  rw [measureReal_def, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hL2, ENNReal.toReal_ofReal (by positivity),
    besselIntensity, Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.pi ^ (1 / 2 : ℝ)),
    ← Real.rpow_mul Real.pi_pos.le, one_div_mul_eq_div, div_pow]
  field_simp

/-- The Bessel kernel is the Fourier transform of the ball of radius `L/2`:
`K_L(x, y) = ∫_{|ξ| < L/2} e^{2πi ⟨ξ, x - y⟩} dξ`. -/
theorem besselKernel_eq_integral (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L)
    (x y : EuclideanSpace ℝ (Fin d)) :
    besselKernel d L x y =
      ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (L / 2),
        Complex.exp (2 * Real.pi * Complex.I * (⟪ξ, x - y⟫_ℝ : ℝ)) := by
  by_cases h : x = y
  · subst h
    rw [besselKernel, ite_eq_left rfl, ← volume_real_ball_half hd hL]
    simp
  have hξ : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have hL2 : 0 < L / 2 := by positivity
  have hr : 0 < dist x y := dist_pos.2 h
  have hn : ‖y - x‖ = dist x y := by rw [dist_comm, dist_eq_norm]
  have hF : ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (L / 2),
      Complex.exp (2 * Real.pi * Complex.I * (⟪ξ, x - y⟫_ℝ : ℝ)) =
      𝓕 ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (L / 2)).indicator
        (1 : EuclideanSpace ℝ (Fin d) → ℂ)) (y - x) := by
    rw [Real.fourier_eq', ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    by_cases hξ' : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (L / 2)
    · simp only [indicator_of_mem hξ', Pi.one_apply, smul_eq_mul, mul_one]
      congr 1
      rw [show x - y = -(y - x) by abel, inner_neg_right]
      push_cast
      ring
    · simp only [indicator_of_notMem hξ', smul_zero]
  rw [hF, fourier_indicator_ball hL2 hξ, besselKernel, ite_eq_right h, hn,
    ← Real.div_rpow hL2.le hr.le, div_div,
    show 2 * Real.pi * (L / 2) * dist x y = Real.pi * L * dist x y by ring]

/-- For `d = 1` the kernel is the sine kernel. -/
theorem besselKernel_one {L : ℝ} (hL : 0 < L) {x y : EuclideanSpace ℝ (Fin 1)} (h : x ≠ y) :
    besselKernel 1 L x y =
      ((Real.sin (Real.pi * L * (x 0 - y 0)) / (Real.pi * (x 0 - y 0)) : ℝ) : ℂ) := by
  have hr : 0 < dist x y := dist_pos.2 h
  set r := dist x y with hrdef
  have ht : 0 < Real.pi * L * r := by positivity
  -- `u_{1/2} = -u_{-1/2}'`
  have hu : ∀ t : ℝ, 0 < t → besselWave (((1 : ℕ) : ℝ) / 2) t = √(2 / Real.pi) * Real.sin t := by
    intro t ht
    have h1 : HasDerivAt (besselWave (-(1 / 2))) (√(2 / Real.pi) * -Real.sin t) t := by
      refine ((Real.hasDerivAt_cos t).const_mul _).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht] with s hs using besselWave_neg_half hs
    have h2 := h1.unique (hasDerivAt_besselWave _ ht)
    rw [show (((1 : ℕ) : ℝ) / 2) = -(1 / 2) + 1 by norm_num, besselWave_add_one _ ht, ← h2,
      neg_add_cancel, zero_div, zero_mul]
    ring
  have hd : r = |x 0 - y 0| := by
    rw [hrdef, EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg, Real.dist_eq]
  have hsin : Real.sin (Real.pi * L * (x 0 - y 0)) / (Real.pi * (x 0 - y 0)) =
      Real.sin (Real.pi * L * r) / (Real.pi * r) := by
    rcases abs_choice (x 0 - y 0) with h' | h'
    · rw [hd, h']
    · rw [hd, h', mul_neg, Real.sin_neg, mul_neg, neg_div_neg_eq]
  rw [besselKernel, ite_eq_right h, ← hrdef, besselJ_natCast_half 1 ht, hu _ ht, hsin,
    ← Complex.ofReal_mul, Complex.ofReal_inj, Nat.cast_one, ← Real.sqrt_eq_rpow]
  have e : √(L / (2 * r)) * √(2 / Real.pi) / √(Real.pi * L * r) = (Real.pi * r)⁻¹ := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity),
      show L / (2 * r) * (2 / Real.pi) / (Real.pi * L * r) = ((Real.pi * r)⁻¹) ^ 2 by
        field_simp,
      Real.sqrt_sq (by positivity)]
  rw [div_eq_inv_mul (Real.sin _), ← e]
  ring

/-- The Bessel kernel is symmetric. -/
private lemma besselKernel_comm (L : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    besselKernel d L x y = besselKernel d L y x := by
  simp only [besselKernel, dist_comm x y, eq_comm (a := x)]

/-- The Bessel kernel is Hermitian. -/
private lemma conj_besselKernel (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L)
    (x y : EuclideanSpace ℝ (Fin d)) :
    (starRingEnd ℂ) (besselKernel d L x y) = besselKernel d L y x := by
  rw [besselKernel_eq_integral hd hL, besselKernel_eq_integral hd hL, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [← Complex.exp_conj, show y - x = -(x - y) by abel, inner_neg_right]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_neg]
  ring

/-- The character `ξ ↦ e^{2πi⟨ξ, x⟩}`, cut to the ball of radius `L/2`. -/
private def ballChar (L : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) → ℂ :=
  (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (L / 2)).indicator
    fun ξ ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪ξ, x⟫_ℝ : ℝ))

private lemma memLp_ballChar (L : ℝ) (x : EuclideanSpace ℝ (Fin d)) (p : ℝ≥0∞) :
    MemLp (ballChar L x) p volume := by
  have : IsFiniteMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Metric.ball 0 (L / 2))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩
  unfold ballChar
  refine (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2
    (MemLp.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1 (ae_of_all _ fun ξ ↦ ?_))
  simp [Complex.norm_exp]

/-- `K_L(·, x)` is the Fourier transform of `ballChar L x`. -/
private lemma fourier_ballChar (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L)
    (x z : EuclideanSpace ℝ (Fin d)) : 𝓕 (ballChar L x) z = besselKernel d L z x := by
  rw [besselKernel_eq_integral hd hL, Real.fourier_eq', ← integral_indicator measurableSet_ball,
    ← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  have hm : -ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (L / 2) ↔
      ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (L / 2) := by simp
  by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (L / 2)
  · simp only [ballChar, indicator_of_mem (hm.2 hξ), indicator_of_mem hξ, smul_eq_mul,
      ← Complex.exp_add]
    congr 1
    rw [inner_neg_left, inner_neg_left, inner_sub_right]
    push_cast
    ring
  · simp only [ballChar, indicator_of_notMem (mt hm.1 hξ), indicator_of_notMem hξ, smul_zero]

/-- The Bessel kernel is a projection kernel for the Lebesgue measure. -/
theorem isProjectionKernel_besselKernel (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) :
    IsProjectionKernel (volume : Measure (EuclideanSpace ℝ (Fin d))) (besselKernel d L) := by
  have hi : ∀ x : EuclideanSpace ℝ (Fin d), Integrable (ballChar L x) volume := fun x ↦
    memLp_one_iff_integrable.1 (memLp_ballChar L x 1)
  have hF : ∀ x : EuclideanSpace ℝ (Fin d), 𝓕 (ballChar L x) = fun z ↦ besselKernel d L z x :=
    fun x ↦ funext (fourier_ballChar hd hL x)
  refine ⟨?_, fun x ↦ ?_, conj_besselKernel hd hL, fun x y ↦ ?_⟩
  · have hc : Continuous (𝓕 (ballChar L (0 : EuclideanSpace ℝ (Fin d)))) :=
      (hi 0).continuous_fourier
    have e : Function.uncurry (besselKernel d L) =
        fun p ↦ 𝓕 (ballChar L (0 : EuclideanSpace ℝ (Fin d))) (p.1 - p.2) := by
      funext p
      rw [hF 0, Function.uncurry]
      dsimp only
      rw [besselKernel_eq_integral hd hL, besselKernel_eq_integral hd hL, sub_zero]
    rw [e]
    exact (hc.comp (continuous_fst.sub continuous_snd)).measurable
  · have h := (hi x).memLp_fourier_two (memLp_ballChar L x 2)
    rw [hF x] at h
    exact h.ae_eq (ae_of_all _ fun z ↦ besselKernel_comm L z x)
  · have h := (hi x).integral_inner_fourier_fourier (memLp_ballChar L x 2) (hi y)
      (memLp_ballChar L y 2)
    rw [hF x, hF y] at h
    have e1 : ∫ z, besselKernel d L x z * besselKernel d L z y =
        ∫ z, inner ℂ (besselKernel d L z x) (besselKernel d L z y) := by
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_besselKernel hd hL, mul_comm]
    rw [e1, h, besselKernel_comm L x y, besselKernel_eq_integral hd hL,
      ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (L / 2)
    · simp only [ballChar, indicator_of_mem hξ, RCLike.inner_apply, ← Complex.exp_conj,
        ← Complex.exp_add]
      congr 1
      rw [inner_sub_right]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_sub]
      ring
    · simp only [ballChar, indicator_of_notMem hξ, inner_zero_left]

/-- `|K_L(x, y)| ≤ K_L(x, x)`. -/
theorem norm_besselKernel_le (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖besselKernel d L x y‖ ≤ besselIntensity d L := by
  rw [besselKernel_eq_integral hd hL, ← volume_real_ball_half hd hL]
  refine (norm_setIntegral_le_of_norm_le_const (C := 1) measure_ball_lt_top
    fun ξ _ ↦ ?_).trans_eq (one_mul _)
  simp [Complex.norm_exp]

/-- The size of the kernel far from the diagonal: with `r = |x - y|`,
`| |K_L|² r^{d+1} / L^{d-1} - (1 + cos (2πLr - (d+1)π/2)) / (2^d π²) | ≤ C / (L r)` if `L r ≥ 1`. -/
theorem exists_abs_norm_besselKernel_sq_sub_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → ∀ x y : EuclideanSpace ℝ (Fin d), 1 ≤ L * dist x y →
      |‖besselKernel d L x y‖ ^ 2 * dist x y ^ (d + 1) / L ^ (d - 1) -
        (1 + Real.cos (2 * Real.pi * L * dist x y - (d + 1) * Real.pi / 2)) /
          (2 ^ d * Real.pi ^ 2)| ≤ C / (L * dist x y) := by
  obtain ⟨C, hC⟩ := exists_besselWave_sub_le_of_tendsto (tendsto_besselWave d)
  set A := √(2 / Real.pi) with hA
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  refine ⟨|C| * (2 * A + |C|) + 1, by positivity, fun L hL x y h1 ↦ ?_⟩
  set r := dist x y with hrdef
  have hr : 0 < r := pos_of_mul_pos_right (one_pos.trans_le h1) hL.le
  have hxy : x ≠ y := dist_pos.1 hr
  have hπ := Real.pi_gt_three
  have htL : L * r ≤ Real.pi * L * r := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  set t := Real.pi * L * r with ht
  have ht1 : 1 ≤ t := h1.trans htL
  have ht0 : 0 < t := by linarith
  set u := besselWave ((d : ℝ) / 2) t with hu
  set φ := t - (d + 1) * Real.pi / 4 with hφ
  -- the kernel in terms of `u`
  have hK : ‖besselKernel d L x y‖ ^ 2 * r ^ (d + 1) / L ^ (d - 1) = u ^ 2 / (2 ^ d * Real.pi) := by
    have hp : ((L / (2 * r)) ^ ((d : ℝ) / 2)) ^ 2 = (L / (2 * r)) ^ d := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast _ d]
      congr 1
      push_cast
      ring
    have hL1 : L ^ d = L ^ (d - 1) * L := by rw [← pow_succ, Nat.sub_add_cancel hd]
    rw [besselKernel, ite_eq_right hxy, ← hrdef, ← ht, besselJ_natCast_half d ht0,
      ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← hu, mul_pow, hp,
      div_pow (u), Real.sq_sqrt ht0.le, div_pow, mul_pow, pow_succ, hL1, ht]
    field_simp
    ring
  have hmain : (1 + Real.cos (2 * Real.pi * L * r - (d + 1) * Real.pi / 2)) /
      (2 ^ d * Real.pi ^ 2) = (A * Real.cos φ) ^ 2 / (2 ^ d * Real.pi) := by
    have e : 2 * Real.pi * L * r - (d + 1) * Real.pi / 2 = 2 * φ := by rw [hφ, ht]; ring
    rw [e, Real.cos_two_mul, mul_pow, hA, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [hK, hmain, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ d * Real.pi)]
  refine (div_le_self (abs_nonneg _)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (by linarith))).trans ?_
  have he : |u - A * Real.cos φ| ≤ |C| / t :=
    (hC t ht1).1.trans (div_le_div_of_nonneg_right (le_abs_self C) ht0.le)
  have he' : |u - A * Real.cos φ| ≤ |C| := he.trans (div_le_self (abs_nonneg C) ht1)
  have hc : |A * Real.cos φ| ≤ A := by
    rw [abs_mul, abs_of_nonneg hA0]
    exact mul_le_of_le_one_right hA0 (Real.abs_cos_le_one _)
  have hsum : |u + A * Real.cos φ| ≤ 2 * A + |C| := by
    have := abs_add_le (u - A * Real.cos φ) (2 * (A * Real.cos φ))
    rw [show u - A * Real.cos φ + 2 * (A * Real.cos φ) = u + A * Real.cos φ by ring, abs_mul,
      abs_two] at this
    linarith
  rw [sq_sub_sq, abs_mul, mul_comm]
  refine (mul_le_mul he hsum (abs_nonneg _) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div]
  refine div_le_div₀ (by positivity) (by linarith) (by positivity) htL

end LinearStatistics
