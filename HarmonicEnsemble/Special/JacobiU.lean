/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Sphere.Jacobi.Basic
import TauCeti.Analysis.SpecialFunctions.Jacobi.Orthogonality

/-!
# The function `u(θ) = sin(θ/2)^{(d+1)/2} cos(θ/2)^{(d-1)/2} P_L^{(1+λ,λ)}(cos θ)`

The definition of `u`, the signs of `sin (θ/2)` and `cos (θ/2)`, the form of `u²` with natural
powers, and the norm `∫₀^π u²`, from the norm of the Jacobi polynomials.
-/

public section

open MeasureTheory Set Polynomial

namespace HarmonicEnsemble

variable {d : ℕ}

/-- The function `u(θ) = sin(θ/2)^{(d+1)/2} cos(θ/2)^{(d-1)/2} P_L^{(1+λ,λ)}(cos θ)`. -/
@[expose] noncomputable def jacobiU (d L : ℕ) (θ : ℝ) : ℝ :=
  Real.sin (θ / 2) ^ (((d : ℝ) + 1) / 2) * Real.cos (θ / 2) ^ (((d : ℝ) - 1) / 2) *
    (jacobiPoly d L).eval (Real.cos θ)

/-- `sin (θ/2)` and `cos (θ/2)` are positive on `(0, π)`. -/
lemma sin_cos_half_pos {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    0 < Real.sin (θ / 2) ∧ 0 < Real.cos (θ / 2) :=
  ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩⟩

/-- `sin (θ/2)` and `cos (θ/2)` are nonnegative on `[0, π]`. -/
lemma sin_cos_half_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    0 ≤ Real.sin (θ / 2) ∧ 0 ≤ Real.cos (θ / 2) :=
  ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]),
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩⟩

/-- `u² = sin (θ/2)^{d+1} cos (θ/2)^{d-1} P_L(cos θ)²`, with natural powers only. -/
lemma jacobiU_sq (hd : 1 ≤ d) (L : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    jacobiU d L θ ^ 2 = Real.sin (θ / 2) ^ (d + 1) * Real.cos (θ / 2) ^ (d - 1) *
      (jacobiPoly d L).eval (Real.cos θ) ^ 2 := by
  obtain ⟨hs, hc⟩ := sin_cos_half_nonneg h0 hπ
  have e : ∀ x : ℝ, 0 ≤ x → ∀ k : ℕ, (x ^ ((k : ℝ) / 2)) ^ 2 = x ^ k := fun x hx k => by
    rw [← Real.rpow_mul_natCast hx, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero,
      Real.rpow_natCast]
  have e1 : ((d : ℝ) + 1) / 2 = ((d + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
  have e2 : ((d : ℝ) - 1) / 2 = ((d - 1 : ℕ) : ℝ) / 2 := by rw [Nat.cast_sub hd, Nat.cast_one]
  rw [jacobiU, mul_pow, mul_pow, e1, e2, e _ hs, e _ hc]

/-- The Jacobi weight times `sin θ` at `t = cos θ` is `2^d u² / P²`. -/
private lemma sin_mul_weight_cos (hd : 1 ≤ d) (L : ℕ) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    Real.sin θ * ((1 - Real.cos θ) ^ ((d : ℝ) / 2) * (1 + Real.cos θ) ^ ((d : ℝ) / 2 - 1) *
      ((jacobiPoly d L).eval (Real.cos θ) * (jacobiPoly d L).eval (Real.cos θ))) =
      2 ^ d * jacobiU d L θ ^ 2 := by
  set s := Real.sin (θ / 2) with hs
  set c := Real.cos (θ / 2) with hc
  obtain ⟨hs0, hc0⟩ : 0 < s ∧ 0 < c := sin_cos_half_pos h0 hπ
  have hsin : Real.sin θ = 2 * s * c := by
    rw [hs, hc, ← Real.sin_two_mul]
    ring_nf
  have h1 : 1 - Real.cos θ = 2 * s ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    rw [mul_div_cancel₀ θ two_ne_zero, ← hs, ← hc] at h
    have h' := Real.sin_sq_add_cos_sq (θ / 2)
    rw [← hs, ← hc] at h'
    linear_combination -h - h'
  have h2 : 1 + Real.cos θ = 2 * c ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [mul_div_cancel₀ θ two_ne_zero, ← hc] at h
    linear_combination h
  have key : ∀ x y : ℝ, 0 < x → (x ^ 2) ^ y = x ^ (2 * y) := fun x y hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, Nat.cast_ofNat]
  have hsd : (s ^ 2) ^ ((d : ℝ) / 2) = s ^ d := by
    rw [key s _ hs0, mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  have hcd : (c ^ 2) ^ ((d : ℝ) / 2 - 1) * c = c ^ (d - 1) := by
    rw [key c _ hc0, ← Real.rpow_add_one hc0.ne', ← Real.rpow_natCast, Nat.cast_sub hd]
    congr 1
    push_cast
    ring
  have h2d : (2 : ℝ) ^ ((d : ℝ) / 2) * 2 ^ ((d : ℝ) / 2 - 1) * 2 = 2 ^ d := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add_one two_ne_zero, ← Real.rpow_natCast]
    congr 1
    ring
  have hu : jacobiU d L θ ^ 2 = s ^ (d + 1) * c ^ (d - 1) *
      (jacobiPoly d L).eval (Real.cos θ) ^ 2 := jacobiU_sq hd L h0.le hπ.le
  rw [hu, h1, h2, hsin, Real.mul_rpow zero_le_two (sq_nonneg _),
    Real.mul_rpow zero_le_two (sq_nonneg _), hsd, ← hcd, ← h2d, pow_succ s d]
  ring

/-- `∫₀^π u² = 2^{-d} h_L`, with `h_L` the norm of `P_L^{(d/2, d/2-1)}`. -/
private lemma two_pow_mul_integral_jacobiU_sq (hd : 1 ≤ d) (L : ℕ) :
    2 ^ d * ∫ θ in (0 : ℝ)..Real.pi, jacobiU d L θ ^ 2 =
      jacobiNormSq ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) L := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h := integral_jacobi_mul_jacobi_jacobiMeasure (α := (d : ℝ) / 2)
    (β := (d : ℝ) / 2 - 1) (by linarith) (by linarith) L L
  rw [ite_eq_left rfl, integral_jacobiMeasure] at h
  rw [← h, ← integral_Ioc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioc,
    ← Real.bijOn_cos.image_eq,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
      (fun x _ => (Real.hasDerivAt_cos x).hasDerivWithinAt) Real.bijOn_cos.injOn,
    intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
    integral_Icc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le
  simp only [smul_eq_mul, abs_neg, abs_of_nonneg hs]
  exact (sin_mul_weight_cos hd L hθ.1 hθ.2).symm

/-- The norm of `P_L^{(1+λ,λ)}`: `∫₀^π u² = Γ(L+d/2+1) Γ(L+d/2) / ((2L+d) L! Γ(L+d))`. -/
theorem integral_jacobiU_sq (hd : 1 ≤ d) (L : ℕ) : ∫ θ in (0 : ℝ)..Real.pi, jacobiU d L θ ^ 2 =
    Real.Gamma (L + (d : ℝ) / 2 + 1) * Real.Gamma (L + (d : ℝ) / 2) /
      ((2 * L + d) * (L.factorial * Real.Gamma (L + d))) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h := two_pow_mul_integral_jacobiU_sq hd L
  have e : (d : ℝ) / 2 + ((d : ℝ) / 2 - 1) + 1 = d := by ring
  have e1 : 2 * (L : ℝ) + d / 2 + (d / 2 - 1) + 1 = 2 * L + d := by ring
  have e2 : (L : ℝ) + ((d : ℝ) / 2 - 1) + 1 = L + d / 2 := by ring
  have e3 : (L : ℝ) + d / 2 + (d / 2 - 1) + 1 = L + d := by ring
  rw [jacobiNormSq_eq_div (by rw [e1]; positivity), e, e1, e2, e3, Real.rpow_natCast] at h
  have hG : Real.Gamma ((L : ℝ) + d) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hN : 2 * (L : ℝ) + d ≠ 0 := by positivity
  refine mul_left_cancel₀ (pow_ne_zero d (two_ne_zero' ℝ)) (h.trans ?_)
  field_simp

end HarmonicEnsemble
