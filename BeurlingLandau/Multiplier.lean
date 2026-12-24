/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.System

/-!
# Fourier representation of the multipliers

A multiplier `H` is written as `Φ₀(x)² ∫ g(t) cos (t x) dt`, where `Φ₀` is the Fourier transform of
an even smooth function supported in `[-1, 1]` (so that `Φ₀(√Δ / L)` has propagation of order `1/L`)
and `g` decays fast.

## Implementation notes

The smoothness, the decay and the inversion formula of the cosine transform all come from the
Fourier transform of a Schwartz function (`cosTransform`).
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

/-- The auxiliary function `Φ₀(x) = ∫_{-1}^{1} η(t) cos (t x) dt`. -/
structure IsLocalizer (η Φ : ℝ → ℝ) : Prop where
  continuous : Continuous η
  eq_zero : ∀ t, 1 ≤ |t| → η t = 0
  eq_integral : ∀ x, Φ x = ∫ t, η t * Real.cos (t * x)
  pos : ∀ x, |x| ≤ 1 → 0 < Φ x
  even : ∀ x, Φ (-x) = Φ x
  contDiff : ContDiff ℝ ∞ Φ
  decay : ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x, |Φ x| ≤ C / (1 + |x|) ^ N

/-- The real part of a rescaled Schwartz function decays fast. -/
private theorem exists_decay_schwartz_re (F : SchwartzMap ℝ ℂ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |(F (x / (2 * Real.pi))).re| ≤ C / (1 + |x|) ^ N := by
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by
    have := Real.pi_gt_three
    linarith
  have hpi0 : (0 : ℝ) < 2 * Real.pi := by positivity
  set D : ℝ := 2 ^ N * ((Finset.Iic (N, 0)).sup fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) F
  have : 0 ≤ D := mul_nonneg (by positivity) (apply_nonneg _ _)
  refine ⟨(2 * Real.pi) ^ N * D + 1, by positivity, fun x ↦ ?_⟩
  set y : ℝ := x / (2 * Real.pi) with hy
  have h1 : (1 + ‖y‖) ^ N * ‖F y‖ ≤ D := by
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) (k := N) (n := 0)
      le_rfl le_rfl F y
    simpa only [norm_iteratedFDeriv_zero] using this
  have h2 : 1 + |x| ≤ 2 * Real.pi * (1 + ‖y‖) := by
    have : 2 * Real.pi * ‖y‖ = |x| := by
      rw [hy, Real.norm_eq_abs, abs_div, abs_of_pos hpi0]
      field_simp
    linarith
  have h3 : |(F y).re| ≤ ‖F y‖ := Complex.abs_re_le_norm _
  rw [le_div_iff₀ (by positivity)]
  calc |(F y).re| * (1 + |x|) ^ N
      ≤ ‖F y‖ * (2 * Real.pi * (1 + ‖y‖)) ^ N :=
        mul_le_mul h3 (pow_le_pow_left₀ (by positivity) h2 _) (by positivity) (norm_nonneg _)
    _ = (2 * Real.pi) ^ N * ((1 + ‖y‖) ^ N * ‖F y‖) := by rw [mul_pow]; ring
    _ ≤ (2 * Real.pi) ^ N * D := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (2 * Real.pi) ^ N * D + 1 := by linarith

/-- The cosine transform of a smooth function with compact support is smooth and decays fast; if the
function is even, it is recovered from its transform. -/
private theorem cosTransform {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ContDiff ℝ ∞ (fun x ↦ ∫ t, g t * Real.cos (t * x)) ∧
    (∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x, |∫ t, g t * Real.cos (t * x)| ≤ C / (1 + |x|) ^ N) ∧
    ((∀ t, g (-t) = g t) → ∀ x,
      g x = (2 * Real.pi)⁻¹ * ∫ t, (∫ s, g s * Real.cos (s * t)) * Real.cos (t * x)) := by
  have hc' : HasCompactSupport (fun t ↦ (g t : ℂ)) := hc.comp_left Complex.ofReal_zero
  have hg' : ContDiff ℝ ∞ (fun t ↦ (g t : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
  set f : SchwartzMap ℝ ℂ := hc'.toSchwartzMap hg'
  set F : SchwartzMap ℝ ℂ := FourierTransform.fourier f with hF
  have hint : Integrable g := hg.continuous.integrable_of_hasCompactSupport hc
  have hFe : ∀ ξ : ℝ, F ξ = ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * g v := by
    intro ξ
    rw [hF, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    rfl
  have hFint : ∀ ξ : ℝ,
      Integrable (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * g v) := by
    intro ξ
    refine (hint.ofReal (𝕜 := ℂ)).bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun v ↦ ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have hre : ∀ x : ℝ, ∫ t, g t * Real.cos (t * x) = (F (x / (2 * Real.pi))).re := by
    intro x
    rw [hFe, ← RCLike.re_to_complex, ← integral_re (hFint _)]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    simp only [RCLike.re_to_complex, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
    have : -2 * Real.pi * v * (x / (2 * Real.pi)) = -(v * x) := by
      field_simp
    rw [this, Real.cos_neg, mul_comm]
  have hpi0 : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ (fun x : ℝ ↦ (F (x / (2 * Real.pi))).re) :=
      Complex.reCLM.contDiff.comp (F.smooth'.comp (contDiff_id.div_const _))
    simpa only [hre] using h1
  · intro N
    obtain ⟨C, hC, h⟩ := exists_decay_schwartz_re F N
    exact ⟨C, hC, fun x ↦ by rw [hre]; exact h x⟩
  · intro heven x
    have hFr : ∀ ξ : ℝ, F ξ = ((∫ s, g s * Real.cos (s * (2 * Real.pi * ξ)) : ℝ) : ℂ) := by
      intro ξ
      have e : 2 * Real.pi * ξ / (2 * Real.pi) = ξ := by field_simp
      refine Complex.ext ?_ ?_
      · rw [Complex.ofReal_re, hre, e]
      · rw [Complex.ofReal_im, hFe, ← RCLike.im_to_complex, ← integral_im (hFint _)]
        have him : ∀ v : ℝ,
            (Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * (g v : ℂ)).im
              = Real.sin (-2 * Real.pi * v * ξ) * g v := by
          intro v
          rw [Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_im]
        simp only [RCLike.im_to_complex, him]
        have h1 := integral_neg_eq_self
          (fun v : ℝ ↦ Real.sin (-2 * Real.pi * v * ξ) * g v) volume
        have h2 : ∀ v : ℝ, Real.sin (-2 * Real.pi * -v * ξ) * g (-v)
            = -(Real.sin (-2 * Real.pi * v * ξ) * g v) := by
          intro v
          rw [heven, show -2 * Real.pi * -v * ξ = -(-2 * Real.pi * v * ξ) by ring, Real.sin_neg,
            neg_mul]
        simp only [h2, integral_neg] at h1
        linarith
    set T : ℝ → ℝ := fun t ↦ ∫ s, g s * Real.cos (s * t)
    have hinv : f = FourierTransform.fourierInv F := by
      rw [hF, FourierTransform.fourierInv_fourier_eq]
    have h1 : (g x : ℂ)
        = ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * ξ * x) * Complex.I) * F ξ := by
      have : f x = (g x : ℂ) := rfl
      rw [← this]
      conv_lhs => rw [hinv]
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
      congr 3
      push_cast
      ring
    have hFi : Integrable (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ξ * x) * Complex.I) * F ξ) := by
      refine F.integrable.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun v ↦ ?_)
      rw [Complex.norm_exp_ofReal_mul_I]
    have h2 : g x = ∫ ξ : ℝ, T (2 * Real.pi * ξ) * Real.cos (2 * Real.pi * ξ * x) := by
      have := congrArg Complex.re h1
      rw [Complex.ofReal_re, ← RCLike.re_to_complex, ← integral_re hFi] at this
      rw [this]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      simp only [hFr, RCLike.re_to_complex, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
      rw [mul_comm]
    rw [h2, Measure.integral_comp_mul_left (fun t ↦ T t * Real.cos (t * x)) (2 * Real.pi),
      abs_of_pos (inv_pos.2 hpi0), smul_eq_mul]

/-- Localizers exist: the cosine transform of an even bump function. -/
theorem exists_isLocalizer : ∃ η Φ, IsLocalizer η Φ := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨h1, h2, -⟩ := cosTransform hb b.hasCompactSupport
  have hz : ∀ t : ℝ, 1 ≤ |t| → b t = 0 := by
    intro t ht
    refine b.zero_of_le_dist ?_
    rw [Real.dist_eq, sub_zero]
    exact le_trans (by norm_num [b]) ht
  refine ⟨b, fun x ↦ ∫ t, b t * Real.cos (t * x), hb.continuous, hz, fun x ↦ rfl, ?_, ?_, h1, h2⟩
  · intro x hx
    have hcos : ∀ t : ℝ, b t ≠ 0 → 0 < Real.cos (t * x) := by
      intro t ht
      have ht1 : |t| < 1 := not_le.1 fun h ↦ ht (hz t h)
      have h3 : |t * x| < 1 := by
        rw [abs_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) hx) ht1
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · linarith [Real.pi_gt_three, (abs_lt.1 h3).1]
      · linarith [Real.pi_gt_three, (abs_lt.1 h3).2]
    have hc : Continuous fun t ↦ b t * Real.cos (t * x) := hb.continuous.mul (by fun_prop)
    have hcs : HasCompactSupport fun t ↦ b t * Real.cos (t * x) :=
      b.hasCompactSupport.mul_right
    refine hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcs (fun t ↦ ?_) (x := 0) ?_
    · rcases eq_or_ne (b t) 0 with h | h
      · simp only [Pi.zero_apply, h, zero_mul, le_refl]
      · exact mul_nonneg b.nonneg (hcos t h).le
    · have : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
      simp only [this, zero_mul, Real.cos_zero, mul_one, ne_eq, one_ne_zero, not_false_eq_true]
  · intro x
    simp only [mul_neg, Real.cos_neg]

/-- The representation of a multiplier. -/
theorem IsMultiplier.exists_fourier {H : ℝ → ℝ} (hH : IsMultiplier H) {η Φ : ℝ → ℝ}
    (hΦ : IsLocalizer η Φ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t, |g t| ≤ C / (1 + |t|) ^ N) ∧
      ∀ x, H x = Φ x ^ 2 * ∫ t, g t * Real.cos (t * x) := by
  set G : ℝ → ℝ := fun x ↦ H x / Φ x ^ 2 with hG
  have hGz : ∀ x, 1 ≤ |x| → G x = 0 := fun x hx ↦ by
    simp only [hG, hH.eq_zero x hx, zero_div]
  have hGs : ContDiff ℝ ∞ G := by
    refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    rcases le_or_gt |x| 1 with hx | hx
    · exact hH.contDiff.contDiffAt.div (hΦ.contDiff.contDiffAt.pow 2)
        (pow_ne_zero _ (hΦ.pos x hx).ne')
    · have : G =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
        exact hGz y (le_of_lt hy)
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hGc : HasCompactSupport G := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx ↦ hGz x ?_
    by_contra hlt
    exact hx (abs_le.1 (not_le.1 hlt).le)
  have hGe : ∀ x, G (-x) = G x := fun x ↦ by simp only [hG, hH.even, hΦ.even]
  obtain ⟨h1, h2, h3⟩ := cosTransform hGs hGc
  refine ⟨fun t ↦ (2 * Real.pi)⁻¹ * ∫ s, G s * Real.cos (s * t), ?_, fun N ↦ ?_, fun x ↦ ?_⟩
  · exact continuous_const.mul h1.continuous
  · obtain ⟨C, hC, h⟩ := h2 N
    have hp : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
    refine ⟨(2 * Real.pi)⁻¹ * C, mul_pos hp hC, fun t ↦ ?_⟩
    rw [abs_mul, abs_of_pos hp, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h t) hp.le
  · have e : ∫ t, ((2 * Real.pi)⁻¹ * ∫ s, G s * Real.cos (s * t)) * Real.cos (t * x) = G x := by
      rw [h3 hGe x, ← integral_const_mul]
      simp only [mul_assoc]
    rw [e]
    rcases le_or_gt |x| 1 with hx | hx
    · have := (hΦ.pos x hx).ne'
      simp only [hG]
      field_simp
    · rw [hH.eq_zero x hx.le, hGz x hx.le, mul_zero]

end BL
