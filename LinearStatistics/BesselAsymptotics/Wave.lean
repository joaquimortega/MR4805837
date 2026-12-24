/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The function `√r J_ν(r)` for large `r`

The function `u_ν(r) = √r J_ν(r)` satisfies `u'' = -(1 - (ν² - 1/4) / r²) u`, hence
`u_ν(r) = a cos r + b sin r + O(1/r)`, and the recurrence `u_{ν+1} = (ν + 1/2) u_ν / r - u_ν'`
shifts the phase by `π/2`. The differential equation gives a function with derivative `O(r⁻²)`,
hence the limit with its rate. These are the tools for the asymptotics of the Bessel kernel of the
paper (`LinearStatistics.BesselAsymptotics`).

The differential equation and the Grönwall inequality are copied, with small changes, from
`PolyInterp/Fuglede/Bessel.lean` of the Lean project of MR4348905 (same author, Apache 2.0).
-/

@[expose] public noncomputable section

open Set Filter Topology Complex

namespace LinearStatistics

/-- The entire function `r^{-ν} J_ν(r)`, for real `ν` and `r`. -/
def besselStar (ν r : ℝ) : ℝ := (besselJEntire ν ((r : ℂ) ^ 2)).re

/-- `besselStar` is the value of the entire Bessel function, which is real here. -/
lemma ofReal_besselStar (ν r : ℝ) : (besselStar ν r : ℂ) = besselJEntire ν ((r : ℂ) ^ 2) := by
  have h := hasSum_besselJEntire ν ((r : ℂ) ^ 2)
  have e : ∀ k : ℕ, (-((r : ℂ) ^ 2) / 4) ^ k /
      (2 ^ (ν : ℂ) * k.factorial * Complex.Gamma (ν + k + 1)) =
      (((-(r ^ 2) / 4) ^ k / (2 ^ ν * k.factorial * Real.Gamma (ν + k + 1)) : ℝ) : ℂ) := by
    intro k
    rw [show (ν : ℂ) + k + 1 = ((ν + k + 1 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal]
    push_cast [ofReal_cpow zero_le_two]
    rfl
  simp only [e] at h
  have him := Complex.hasSum_im h
  simp only [ofReal_im] at him
  exact Complex.ext rfl (by simpa using hasSum_zero.unique him)

/-- `J_ν(r) = r^ν besselStar ν r` for `r > 0`. -/
lemma besselJ_eq_rpow_mul_besselStar (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    besselJ ν r = ((r ^ ν * besselStar ν r : ℝ) : ℂ) := by
  rw [besselJ_eq_cpow_mul_besselJEntire, ofReal_mul, ofReal_cpow hr.le, ofReal_besselStar]

/-- The derivative of `J*_ν` is `-r J*_{ν+1}`. -/
lemma hasDerivAt_besselStar (ν r : ℝ) :
    HasDerivAt (besselStar ν) (-r * besselStar (ν + 1) r) r := by
  have h1 : HasDerivAt (fun z : ℂ ↦ besselJEntire ν (z ^ 2))
      (-besselJEntire (ν + 1) ((r : ℂ) ^ 2) / 2 * (2 * (r : ℂ))) (r : ℂ) := by
    have h := (hasDerivAt_besselJEntire ν ((r : ℂ) ^ 2)).comp (r : ℂ)
      (hasDerivAt_pow 2 (r : ℂ))
    simpa [Function.comp_def] using h
  refine h1.real_of_complex.congr_deriv ?_
  rw [show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring, ← ofReal_besselStar,
    show -(besselStar (ν + 1) r : ℂ) / 2 * (2 * (r : ℂ)) =
      ((-r * besselStar (ν + 1) r : ℝ) : ℂ) by push_cast; ring, ofReal_re]

/-- The contiguous relation of `J*`. -/
lemma besselStar_contiguous (ν r : ℝ) :
    besselStar ν r = 2 * (ν + 1) * besselStar (ν + 1) r - r ^ 2 * besselStar (ν + 2) r := by
  have h := besselJEntire_eq_mul_sub_mul ν ((r : ℂ) ^ 2)
  rw [show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring,
    show (ν : ℂ) + 2 = ((ν + 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_besselStar, ← ofReal_besselStar, ← ofReal_besselStar] at h
  exact_mod_cast h

/-- `u_ν(r) = √r J_ν(r) = r^{ν+1/2} J*_ν(r)`. -/
def besselWave (ν r : ℝ) : ℝ := r ^ (ν + 1 / 2) * besselStar ν r

/-- The derivative of `besselWave ν`. -/
def besselWaveDeriv (ν r : ℝ) : ℝ :=
  (ν + 1 / 2) * r ^ (ν + 1 / 2 - 1) * besselStar ν r +
    r ^ (ν + 1 / 2) * (-r * besselStar (ν + 1) r)

/-- The derivative of `u_ν` on `(0, ∞)`. -/
lemma hasDerivAt_besselWave (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (besselWave ν) (besselWaveDeriv ν r) r :=
  (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).mul (hasDerivAt_besselStar ν r)

/-- The function `√r J_ν(r)` satisfies `f'' = -(1 - (ν² - 1/4) / r²) f`. -/
lemma hasDerivAt_besselWaveDeriv (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (besselWaveDeriv ν) (-(1 - (ν ^ 2 - 1 / 4) / r ^ 2) * besselWave ν r) r := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = ν + 1 / 2 := ⟨_, rfl⟩
  have hr0 : r ≠ 0 := hr.ne'
  have hg := hasDerivAt_besselStar ν r
  have hg1 := hasDerivAt_besselStar (ν + 1) r
  rw [show ν + 1 + 1 = ν + 2 by ring] at hg1
  have hpow : ∀ q : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ q) (q * r ^ (q - 1)) r := fun q ↦
    Real.hasDerivAt_rpow_const (Or.inl hr0)
  have h := (((hpow (p - 1)).const_mul p).mul hg).add ((hpow p).mul ((hasDerivAt_neg r).mul hg1))
  have hfun : besselWaveDeriv ν = fun s ↦ p * s ^ (p - 1) * besselStar ν s +
      s ^ p * (-s * besselStar (ν + 1) s) := by
    funext s
    rw [besselWaveDeriv, ← hp]
  rw [hfun]
  refine h.congr_deriv ?_
  have e1 : r ^ p = r ^ (p - 1 - 1) * r ^ 2 := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]; congr 1; push_cast; ring
  have e2 : r ^ (p - 1) = r ^ (p - 1 - 1) * r := by
    conv_rhs => arg 2; rw [← Real.rpow_one r]
    rw [← Real.rpow_add hr]; congr 1; ring
  have hq : ν ^ 2 - 1 / 4 = p * (p - 1) := by rw [hp]; ring
  have hν : ν = p - 1 / 2 := by rw [hp]; ring
  have hc := besselStar_contiguous ν r
  rw [besselWave, ← hp, hq, Pi.mul_apply, e1, e2]
  rw [hc, hν]
  field_simp
  ring

/-- The recurrence `u_{ν+1} = (ν + 1/2) u_ν / r - u_ν'`. -/
lemma besselWave_add_one (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    besselWave (ν + 1) r = (ν + 1 / 2) / r * besselWave ν r - besselWaveDeriv ν r := by
  unfold besselWave besselWaveDeriv
  rw [show ν + 1 + 1 / 2 = ν + 1 / 2 + 1 by ring, Real.rpow_add_one hr.ne',
    Real.rpow_sub_one hr.ne']
  field_simp
  ring

/-- Grönwall inequality for `‖F'‖ ≤ K r⁻² ‖F‖`. -/
private lemma norm_le_mul_exp_of_deriv_le {F F' : ℝ → ℂ} {K a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hF : ∀ r, 0 < r → HasDerivAt F (F' r) r)
    (hF' : ∀ r, 0 < r → ‖F' r‖ ≤ K / r ^ 2 * ‖F r‖) :
    ‖F b‖ ≤ ‖F a‖ * Real.exp (K / a - K / b) := by
  have key : ∀ r, 0 < r →
      ∃ d : ℝ, HasDerivAt (fun s ↦ ‖F s‖ ^ 2 * Real.exp (2 * K / s)) d r ∧ d ≤ 0 := by
    intro r hr
    have h1 := (hF r hr).norm_sq
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * K / s) (-(2 * K) / r ^ 2) r := by
      have := (hasDerivAt_inv hr.ne').const_mul (2 * K)
      simp only [← div_eq_mul_inv] at this
      exact this.congr_deriv (by ring)
    refine ⟨_, h1.mul h2.exp, ?_⟩
    have h4 : inner ℝ (F r) (F' r) ≤ K / r ^ 2 * ‖F r‖ ^ 2 := by
      refine (real_inner_le_norm _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (hF' r hr) (norm_nonneg _)).trans (le_of_eq (by ring))
    have h5 : 2 * inner ℝ (F r) (F' r) * Real.exp (2 * K / r) +
          ‖F r‖ ^ 2 * (Real.exp (2 * K / r) * (-(2 * K) / r ^ 2)) =
        2 * Real.exp (2 * K / r) * (inner ℝ (F r) (F' r) - K / r ^ 2 * ‖F r‖ ^ 2) := by ring
    rw [h5]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hpos : ∀ r ∈ Icc a b, 0 < r := fun r hr ↦ ha.trans_le hr.1
  choose! d hd hd0 using key
  have anti : AntitoneOn (fun s ↦ ‖F s‖ ^ 2 * Real.exp (2 * K / s)) (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Icc a b)
      (fun r hr ↦ (hd r (hpos r hr)).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hd r (hpos r (interior_subset hr))).hasDerivWithinAt)
      (fun r hr ↦ hd0 r (hpos r (interior_subset hr)))
  have h := anti (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have e1 : (‖F a‖ * Real.exp (K / a - K / b)) ^ 2 =
      ‖F a‖ ^ 2 * Real.exp (2 * K / a) * Real.exp (-(2 * K / b)) := by
    rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  have e2 : ‖F b‖ ^ 2 = ‖F b‖ ^ 2 * Real.exp (2 * K / b) * Real.exp (-(2 * K / b)) := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [e1, e2]
  gcongr

/-- A solution of `‖F'‖ ≤ K r⁻² ‖F‖` has a limit, with an error `O(1/r)`. -/
private lemma exists_limit_of_deriv_le {F F' : ℝ → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ r, 0 < r → HasDerivAt F (F' r) r)
    (hF' : ∀ r, 0 < r → ‖F' r‖ ≤ K / r ^ 2 * ‖F r‖) :
    ∃ (L : ℂ) (M : ℝ), ∀ r, 1 ≤ r → ‖F r - L‖ ≤ M / r := by
  set M := K * (‖F 1‖ * Real.exp K) with hM
  have hbd : ∀ t, 1 ≤ t → ‖F' t‖ ≤ M / t ^ 2 := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have h1 : ‖F t‖ ≤ ‖F 1‖ * Real.exp K := by
      refine (norm_le_mul_exp_of_deriv_le one_pos ht hF hF').trans ?_
      gcongr
      have : 0 ≤ K / t := div_nonneg hK ht0.le
      rw [div_one]
      linarith
    refine (hF' t ht0).trans ?_
    rw [hM, div_mul_eq_mul_div]
    gcongr
  have hM0 : 0 ≤ M := by positivity
  have hsub : ∀ r s, 1 ≤ r → r ≤ s → ‖F s - F r‖ ≤ M / r - M / s := by
    intro r s hr hrs
    have hpos : ∀ t ∈ Icc r s, 0 < t := fun t ht ↦ by linarith [ht.1]
    have hB : ∀ t ∈ Icc r s, HasDerivAt (fun t ↦ M / r - M / t) (M / t ^ 2) t := by
      intro t ht
      have h := ((hasDerivAt_inv (hpos t ht).ne').const_mul M).const_sub (M / r)
      simp only [← div_eq_mul_inv] at h
      exact h.congr_deriv (by ring)
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun t ↦ F t - F r)
      (f' := F') (B := fun t ↦ M / r - M / t) (B' := fun t ↦ M / t ^ 2)
      (fun t ht ↦ ((hF t (hpos t ht)).sub_const _).continuousAt.continuousWithinAt)
      (fun t ht ↦ ((hF t (hpos t (Ico_subset_Icc_self ht))).sub_const _).hasDerivWithinAt)
      (by simp) (fun t ht ↦ (hB t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hB t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht ↦ hbd t (hr.trans ht.1)) (right_mem_Icc.2 hrs)
  have hsub' : ∀ r s, 1 ≤ r → r ≤ s → ‖F s - F r‖ ≤ M / r := fun r s hr hrs ↦
    (hsub r s hr hrs).trans (sub_le_self _ (div_nonneg hM0 (by linarith)))
  have hC : CauchySeq (fun n : ℕ ↦ F (n + 1)) := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ ↦ 2 * (M / (N + 1))) (fun n m N hn hm ↦ ?_) ?_
    · have hN : (1 : ℝ) ≤ N + 1 := by simp
      have hn' : (N : ℝ) + 1 ≤ n + 1 := by gcongr
      have hm' : (N : ℝ) + 1 ≤ m + 1 := by gcongr
      refine (dist_triangle_right _ _ (F (N + 1))).trans ?_
      rw [dist_eq_norm, dist_eq_norm, two_mul]
      exact add_le_add (hsub' _ _ hN hn') (hsub' _ _ hN hm')
    · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * M)
      rw [mul_zero] at h
      exact h.congr fun n ↦ by ring
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨L, M, fun r hr ↦ ?_⟩
  have h := (hL.sub_const (F r)).norm
  rw [norm_sub_rev]
  refine le_of_tendsto h ?_
  have hev : ∀ᶠ n : ℕ in atTop, r ≤ n + 1 := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop r] with n hn
    linarith
  filter_upwards [hev] with n hn
  exact hsub' r _ hr hn

/-- `u_ν(r) = a cos r + b sin r + O(1/r)`, and the same for the derivative. -/
lemma exists_besselWave_limit (ν : ℝ) :
    ∃ a b C : ℝ, ∀ r, 1 ≤ r → |besselWave ν r - (a * Real.cos r + b * Real.sin r)| ≤ C / r ∧
      |besselWaveDeriv ν r - (b * Real.cos r - a * Real.sin r)| ≤ C / r := by
  set F : ℝ → ℂ := fun r ↦ Complex.exp (-(r : ℂ) * I) *
    ((besselWaveDeriv ν r : ℂ) + (besselWave ν r : ℂ) * I) with hF
  have hunit : ∀ r : ℝ, ‖Complex.exp (-(r : ℂ) * I)‖ = 1 := fun r ↦ by
    rw [← ofReal_neg, norm_exp_ofReal_mul_I]
  have hderiv : ∀ r : ℝ, 0 < r → HasDerivAt F (Complex.exp (-(r : ℂ) * I) *
      (((ν ^ 2 - 1 / 4) / r ^ 2 * besselWave ν r : ℝ) : ℂ)) r := by
    intro r hr
    have he : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(s : ℂ) * I))
        (Complex.exp (-(r : ℂ) * I) * (-1 * I)) r := by
      have h : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * I) (-1 * I) r :=
        ((hasDerivAt_id r).ofReal_comp.neg).mul_const I
      exact h.cexp
    have h2 := (hasDerivAt_besselWaveDeriv ν hr).ofReal_comp.add
      ((hasDerivAt_besselWave ν hr).ofReal_comp.mul_const I)
    refine (he.mul h2).congr_deriv ?_
    simp only [Pi.add_apply]
    push_cast
    linear_combination (-(Complex.exp (-(r : ℂ) * I)) * (besselWave ν r : ℂ)) * I_sq
  have hbound : ∀ r : ℝ, 0 < r → ‖Complex.exp (-(r : ℂ) * I) *
      (((ν ^ 2 - 1 / 4) / r ^ 2 * besselWave ν r : ℝ) : ℂ)‖ ≤ |ν ^ 2 - 1 / 4| / r ^ 2 * ‖F r‖ := by
    intro r hr
    have hf : |besselWave ν r| ≤
        ‖(besselWaveDeriv ν r : ℂ) + (besselWave ν r : ℂ) * I‖ := by
      refine le_trans (le_of_eq ?_) (abs_im_le_norm _)
      simp
    simp only [hF]
    rw [norm_mul, norm_mul, hunit, one_mul, one_mul, norm_real, Real.norm_eq_abs,
      abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < r ^ 2)]
    gcongr
  obtain ⟨L, M, hL⟩ := exists_limit_of_deriv_le (abs_nonneg _) hderiv hbound
  refine ⟨L.im, L.re, M, fun r hr ↦ ?_⟩
  have key : Complex.exp ((r : ℂ) * I) * (F r - L) =
      ((besselWaveDeriv ν r - (L.re * Real.cos r - L.im * Real.sin r) : ℝ) : ℂ) +
        ((besselWave ν r - (L.im * Real.cos r + L.re * Real.sin r) : ℝ) : ℂ) * I := by
    have h1 : Complex.exp ((r : ℂ) * I) * Complex.exp (-(r : ℂ) * I) = 1 := by
      rw [← Complex.exp_add, show (r : ℂ) * I + -(r : ℂ) * I = 0 by ring, Complex.exp_zero]
    rw [hF, mul_sub, ← mul_assoc, h1, one_mul, exp_mul_I]
    conv_lhs => rw [← re_add_im L]
    push_cast
    linear_combination (-(L.im : ℂ) * Complex.sin r) * I_sq
  have hn : ‖Complex.exp ((r : ℂ) * I) * (F r - L)‖ ≤ M / r := by
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
    exact hL r hr
  rw [key] at hn
  constructor
  · refine le_trans (le_trans (le_of_eq ?_) (abs_im_le_norm _)) hn
    simp [-ofReal_cos, -ofReal_sin]
  · refine le_trans (le_trans (le_of_eq ?_) (abs_re_le_norm _)) hn
    simp [-ofReal_cos, -ofReal_sin]

/-- A trigonometric polynomial of degree one that tends to zero vanishes. -/
private lemma eq_zero_of_tendsto_cos_sin {A B : ℝ}
    (h : Tendsto (fun r ↦ A * Real.cos r + B * Real.sin r) atTop (𝓝 0)) : A = 0 ∧ B = 0 := by
  have key : ∀ x : ℝ, A * Real.cos x + B * Real.sin x = 0 := by
    intro x
    have hx : Tendsto (fun n : ℕ ↦ x + n * (2 * Real.pi)) atTop atTop :=
      tendsto_atTop_add_const_left _ _
        (tendsto_natCast_atTop_atTop.atTop_mul_const Real.two_pi_pos)
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ ?_) (h.comp hx)
    simp [Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  exact ⟨by simpa using key 0, by simpa using key (Real.pi / 2)⟩

/-- If `u_ν(r) - A cos (r - θ) → 0`, then the error is `O(1/r)`, also for the derivative. -/
lemma exists_besselWave_sub_le_of_tendsto {ν A θ : ℝ}
    (h : Tendsto (fun r ↦ besselWave ν r - A * Real.cos (r - θ)) atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ r, 1 ≤ r → |besselWave ν r - A * Real.cos (r - θ)| ≤ C / r ∧
      |besselWaveDeriv ν r + A * Real.sin (r - θ)| ≤ C / r := by
  obtain ⟨a, b, C, hC⟩ := exists_besselWave_limit ν
  have h1 : Tendsto (fun r ↦ besselWave ν r - (a * Real.cos r + b * Real.sin r)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id : Tendsto
      (fun r : ℝ ↦ C / r) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop 1] with r hr
    exact (hC r hr).1
  have h2 : Tendsto (fun r ↦ (a - A * Real.cos θ) * Real.cos r +
      (b - A * Real.sin θ) * Real.sin r) atTop (𝓝 0) := by
    have := h.sub h1
    rw [sub_zero] at this
    refine this.congr fun r ↦ ?_
    rw [Real.cos_sub]
    ring
  obtain ⟨ha, hb⟩ := eq_zero_of_tendsto_cos_sin h2
  rw [sub_eq_zero] at ha hb
  refine ⟨C, fun r hr ↦ ?_⟩
  have e1 : A * Real.cos (r - θ) = a * Real.cos r + b * Real.sin r := by
    rw [ha, hb, Real.cos_sub]; ring
  have e2 : A * Real.sin (r - θ) = -(b * Real.cos r - a * Real.sin r) := by
    rw [ha, hb, Real.sin_sub]; ring
  rw [e1, e2, ← sub_eq_add_neg]
  exact hC r hr

/-- The recurrence shifts the phase of the asymptotics by `π/2`. -/
lemma tendsto_besselWave_add_one {ν A θ : ℝ}
    (h : Tendsto (fun r ↦ besselWave ν r - A * Real.cos (r - θ)) atTop (𝓝 0)) :
    Tendsto (fun r ↦ besselWave (ν + 1) r - A * Real.cos (r - (θ + Real.pi / 2))) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_besselWave_sub_le_of_tendsto h
  have hdiv : ∀ c : ℝ, Tendsto (fun r : ℝ ↦ c / r) atTop (𝓝 0) := fun c ↦
    tendsto_const_nhds.div_atTop tendsto_id
  have h1 : Tendsto (fun r ↦ besselWaveDeriv ν r + A * Real.sin (r - θ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hdiv C)
    filter_upwards [eventually_ge_atTop 1] with r hr
    exact (hC r hr).2
  have h2 : Tendsto (fun r ↦ (ν + 1 / 2) / r * besselWave ν r) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hdiv (|ν + 1 / 2| * (|A| + |C|)))
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hr0 : (0 : ℝ) < r := by linarith
    have hu : |besselWave ν r| ≤ |A| + |C| := by
      have h3 := (hC r hr).1
      have h4 : C / r ≤ |C| :=
        (div_le_div_of_nonneg_right (le_abs_self C) hr0.le).trans
          (div_le_self (abs_nonneg C) hr)
      have h5 : |A * Real.cos (r - θ)| ≤ |A| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      have h6 := abs_sub_abs_le_abs_sub (besselWave ν r) (A * Real.cos (r - θ))
      linarith
    rw [norm_mul, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hr0.le, Real.norm_eq_abs,
      div_mul_eq_mul_div]
    gcongr
  have h3 := h2.sub h1
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [besselWave_add_one ν hr, ← sub_sub r θ, Real.cos_sub_pi_div_two]
  ring

end LinearStatistics
