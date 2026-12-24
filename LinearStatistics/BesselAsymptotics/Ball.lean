/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Fourier

/-!
# The Fourier transform of the indicator of a ball

`𝓕 𝟙_{B(0, r)}(ξ) = r^{d/2} J_{d/2}(2πr|ξ|) / |ξ|^{d/2}` for `ξ ≠ 0`. It is the Fourier
transform of a radial function (`TauCeti.fourier_radial`), and the radial integral of
`J_{d/2-1}(aρ) ρ^{d/2}` has the primitive `ρ^{d/2} J_{d/2}(aρ) / a`. It gives the Bessel kernel
of the paper.

Copied, with `Complex.besselJ` instead of the real Bessel function, from
`PeriodicRiesz/Special/BallEnergy.lean` of the Lean project of MR3742810 (same author,
Apache 2.0).
-/

public section

open MeasureTheory Metric Set
open scoped Real FourierTransform

namespace LinearStatistics

variable {d : ℕ}

/-- `(ρ^d E_{d/2}(a²ρ²))' = ρ^{d-1} E_{d/2-1}(a²ρ²)` for the entire Bessel function `E_ν`. -/
private theorem hasDerivAt_pow_mul_besselJEntire (hd : 0 < d) (a : ℂ) (ρ : ℝ) :
    HasDerivAt
      (fun ρ : ℝ ↦ (ρ : ℂ) ^ d * Complex.besselJEntire ((d : ℂ) / 2) (a ^ 2 * (ρ : ℂ) ^ 2))
      ((ρ : ℂ) ^ (d - 1) * Complex.besselJEntire ((d : ℂ) / 2 - 1) (a ^ 2 * (ρ : ℂ) ^ 2)) ρ := by
  set ν : ℂ := (d : ℂ) / 2 with hν
  have h1 : HasDerivAt (fun z : ℂ ↦ z ^ d * Complex.besselJEntire ν (a ^ 2 * z ^ 2))
      ((ρ : ℂ) ^ (d - 1) * Complex.besselJEntire (ν - 1) (a ^ 2 * (ρ : ℂ) ^ 2)) (ρ : ℂ) := by
    have h2 := (Complex.hasDerivAt_besselJEntire ν (a ^ 2 * (ρ : ℂ) ^ 2)).comp (ρ : ℂ)
      ((hasDerivAt_pow 2 (ρ : ℂ)).const_mul (a ^ 2))
    refine ((hasDerivAt_pow d (ρ : ℂ)).mul h2).congr_deriv ?_
    have hrec := Complex.besselJEntire_eq_mul_sub_mul (ν - 1) (a ^ 2 * (ρ : ℂ) ^ 2)
    rw [show ν - 1 + 1 = ν by ring, show ν - 1 + 2 = ν + 1 by ring] at hrec
    have hpow : (ρ : ℂ) ^ d = (ρ : ℂ) ^ (d - 1) * ρ := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    have hdν : (d : ℂ) = 2 * ν := by
      rw [hν]
      ring
    simp only [hrec, Function.comp_def]
    rw [hpow, hdν]
    push_cast
    ring
  exact h1.comp_ofReal

/-- `∫_0^r J_{d/2-1}(aρ) ρ^{d/2} dρ = r^{d/2} J_{d/2}(ar) / a` for `a, r > 0` and `d > 0`. -/
private theorem integral_besselJ_mul_rpow_half (hd : 0 < d) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ ρ in (0 : ℝ)..r, Complex.besselJ ((d : ℂ) / 2 - 1) (a * ρ) * ((ρ ^ ((d : ℝ) / 2) : ℝ) : ℂ) =
      (a : ℂ)⁻¹ * ((r ^ ((d : ℝ) / 2) : ℝ) : ℂ) * Complex.besselJ ((d : ℂ) / 2) (a * r) := by
  set ν : ℝ := (d : ℝ) / 2 with hν
  have hνc : (d : ℂ) / 2 = (ν : ℂ) := by
    rw [hν]
    push_cast
    ring
  rw [hνc]
  -- the antiderivative `ρ^ν J_ν(aρ) / a`, written with the entire Bessel function
  set G : ℝ → ℂ := fun ρ ↦ (a : ℂ) ^ ((ν : ℂ) - 1) *
    ((ρ : ℂ) ^ d * Complex.besselJEntire ν ((a : ℂ) ^ 2 * (ρ : ℂ) ^ 2)) with hG
  set G' : ℝ → ℂ := fun ρ ↦ (a : ℂ) ^ ((ν : ℂ) - 1) *
    ((ρ : ℂ) ^ (d - 1) * Complex.besselJEntire ((ν : ℂ) - 1) ((a : ℂ) ^ 2 * (ρ : ℂ) ^ 2)) with hG'
  have hderiv : ∀ ρ : ℝ, HasDerivAt G (G' ρ) ρ := fun ρ ↦ by
    have h := (hasDerivAt_pow_mul_besselJEntire hd (a : ℂ) ρ).const_mul ((a : ℂ) ^ ((ν : ℂ) - 1))
    rwa [hνc] at h
  have hG'c : Continuous G' := by
    have := (Complex.differentiable_besselJEntire ((ν : ℂ) - 1)).continuous
    simp only [hG']
    fun_prop
  have hGG : ∀ ρ : ℝ, 0 < ρ →
      G' ρ = Complex.besselJ ((ν : ℂ) - 1) (a * ρ) * ((ρ ^ ν : ℝ) : ℂ) := by
    intro ρ hρ
    have h1 : ((ρ ^ ν : ℝ) : ℂ) = (ρ : ℂ) ^ (ν : ℂ) := Complex.ofReal_cpow hρ.le _
    have h2 : (ρ : ℂ) ^ ((ν : ℂ) - 1) * (ρ : ℂ) ^ (ν : ℂ) = (ρ : ℂ) ^ (d - 1) := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hρ.ne'), ← Complex.cpow_natCast,
        Nat.cast_sub hd, Nat.cast_one, ← show (ν : ℂ) - 1 + ν = (d : ℂ) - 1 by rw [← hνc]; ring]
    rw [Complex.besselJ_eq_cpow_mul_besselJEntire, Complex.ofReal_mul_cpow ha.le, mul_pow, h1]
    simp only [hG']
    rw [← h2]
    ring
  have hint : ∫ ρ in (0 : ℝ)..r, Complex.besselJ ((ν : ℂ) - 1) (a * ρ) * ((ρ ^ ν : ℝ) : ℂ) =
      ∫ ρ in (0 : ℝ)..r, G' ρ := by
    rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hr.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun ρ hρ ↦ (hGG ρ hρ.1).symm
  have hG0 : G 0 = 0 := by simp [hG, zero_pow hd.ne']
  rw [hint, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ _ ↦ hderiv ρ)
    (hG'c.intervalIntegrable _ _), hG0, sub_zero]
  have h1 : ((r ^ ν : ℝ) : ℂ) = (r : ℂ) ^ (ν : ℂ) := Complex.ofReal_cpow hr.le _
  have h2 : (r : ℂ) ^ (ν : ℂ) * (r : ℂ) ^ (ν : ℂ) = (r : ℂ) ^ d := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hr.ne'), ← Complex.cpow_natCast,
      ← show (ν : ℂ) + ν = (d : ℂ) by rw [← hνc]; ring]
  have h4 : (a : ℂ) ^ ((ν : ℂ) - 1) = (a : ℂ) ^ (ν : ℂ) * (a : ℂ)⁻¹ := by
    rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.2 ha.ne'), Complex.cpow_one, div_eq_mul_inv]
  rw [Complex.besselJ_eq_cpow_mul_besselJEntire, Complex.ofReal_mul_cpow ha.le, mul_pow, h1]
  simp only [hG]
  rw [← h2, h4]
  ring

/-- The Fourier transform of the indicator of a ball:
`𝓕 𝟙_{B(0, r)}(ξ) = r^{d/2} J_{d/2}(2πr|ξ|) / |ξ|^{d/2}`. -/
theorem fourier_indicator_ball {r : ℝ} (hr : 0 < r) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    𝓕 ((ball (0 : EuclideanSpace ℝ (Fin d)) r).indicator
        (1 : EuclideanSpace ℝ (Fin d) → ℂ)) ξ =
      ((r ^ ((d : ℝ) / 2) / ‖ξ‖ ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        Complex.besselJ ((d : ℂ) / 2) ((2 * π * r * ‖ξ‖ : ℝ) : ℂ) := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · exact absurd (Subsingleton.elim ξ 0) hξ
    · exact h
  set ν : ℝ := (d : ℝ) / 2 with hν
  set a : ℝ := 2 * π * ‖ξ‖ with ha
  have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have ha0 : 0 < a := by
    have := Real.pi_pos
    positivity
  set φ : ℝ → ℂ := (Iio r).indicator 1 with hφ
  have hball : (ball (0 : EuclideanSpace ℝ (Fin d)) r).indicator
      (1 : EuclideanSpace ℝ (Fin d) → ℂ) = fun x ↦ φ ‖x‖ := by
    funext x
    simp only [hφ, indicator, mem_ball, dist_zero_right, mem_Iio, Pi.one_apply]
  have hφi : IntegrableOn (fun ρ : ℝ ↦ φ ρ * (ρ : ℂ) ^ (d - 1)) (Ioi 0) := by
    have h : (fun ρ : ℝ ↦ φ ρ * (ρ : ℂ) ^ (d - 1)) =
        (Iio r).indicator fun ρ ↦ (ρ : ℂ) ^ (d - 1) := by
      funext ρ
      by_cases hρ : ρ < r <;> simp [hφ, hρ]
    rw [h, IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]
    exact ((by fun_prop : Continuous fun ρ : ℝ ↦ (ρ : ℂ) ^ (d - 1)).integrableOn_Icc
      (a := 0) (b := r)).mono_set Ioo_subset_Icc_self
  have haC : (a : ℂ) = 2 * π * ‖ξ‖ := by
    rw [ha]
    push_cast
    ring
  have hint : ∫ ρ in Ioi (0 : ℝ), φ ρ * Complex.besselJ ((d : ℂ) / 2 - 1) (2 * π * ‖ξ‖ * ρ) *
      ((ρ ^ ((d : ℝ) / 2) : ℝ) : ℂ) =
        (a : ℂ)⁻¹ * ((r ^ ν : ℝ) : ℂ) * Complex.besselJ ((d : ℂ) / 2) (a * r) := by
    have h1 : ∫ ρ in Ioi (0 : ℝ), φ ρ * Complex.besselJ ((d : ℂ) / 2 - 1) (2 * π * ‖ξ‖ * ρ) *
        ((ρ ^ ((d : ℝ) / 2) : ℝ) : ℂ) = ∫ ρ in Ioi (0 : ℝ), (Iio r).indicator
          (fun ρ : ℝ ↦ Complex.besselJ ((d : ℂ) / 2 - 1) (a * ρ) *
            ((ρ ^ ((d : ℝ) / 2) : ℝ) : ℂ)) ρ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
      by_cases h : ρ < r <;> simp [hφ, h, haC]
    rw [h1, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
      integral_besselJ_mul_rpow_half hd ha0 hr]
  rw [hball, TauCeti.fourier_radial φ hφi hξ, hint]
  have h4 : (a : ℂ) * (r : ℂ) = ((2 * π * r * ‖ξ‖ : ℝ) : ℂ) := by
    rw [ha]
    push_cast
    ring
  have h5 : ‖ξ‖ ^ (1 - (d : ℝ) / 2) = ‖ξ‖ * (‖ξ‖ ^ ν)⁻¹ := by
    rw [← hν, Real.rpow_sub hξ0, Real.rpow_one, div_eq_mul_inv]
  rw [h4, h5, haC]
  have h6 : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hξ0.ne'
  have h7 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

end LinearStatistics
