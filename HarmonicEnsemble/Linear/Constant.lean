/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

import HarmonicEnsemble.Kernel.Reproducing
import HarmonicEnsemble.Special.Gamma
public import HarmonicEnsemble.Sphere.Dimension

/-!
# The constants of the harmonic kernel

The exact values of `π_L`, `π_L / P_L(1)`, `κ = ω_{d-1} / ω_d` and `A_{d,L} = κ π_L / P_L(1)`,
used for the linear statistics, and the square of the modulus of `K_L`.
-/

public section

open MeasureTheory

namespace HarmonicEnsemble

variable {d : ℕ}

/-- `π_L = (2L+d) Γ(L+d) / (Γ(d+1) Γ(L+1))`. -/
theorem dimPoly_eq_Gamma (hd : 1 ≤ d) (L : ℕ) : (dimPoly d L : ℝ) =
    (2 * L + d) * Real.Gamma (L + d) / (Real.Gamma (d + 1) * Real.Gamma (L + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rw [dimPoly_eq hd, show m + 1 + L - 1 = L + m by omega, Nat.cast_add_choose,
    show (L : ℝ) + ((m + 1 : ℕ) : ℝ) = ((L + m : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Nat.factorial_succ m]
  have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (L.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- `π_L / P_L(1) = Γ(L+d) Γ(d/2) / (Γ(d) Γ(L+d/2))`. -/
theorem dimPoly_div_eval_one (hd : 1 ≤ d) (L : ℕ) :
    (dimPoly d L : ℝ) / (jacobiPoly d L).eval 1 =
      Real.Gamma (L + d) * Real.Gamma ((d : ℝ) / 2) /
        (Real.Gamma d * Real.Gamma (L + (d : ℝ) / 2)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (L : ℝ) + d / 2 ≠ 0 := by positivity
  have h2 : (d : ℝ) / 2 ≠ 0 := by positivity
  have h3 : (d : ℝ) ≠ 0 := by positivity
  have g1 : Real.Gamma d ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have g2 : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have g4 : Real.Gamma (L + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have g5 : Real.Gamma (L + d) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h4 : 2 * (L : ℝ) + d ≠ 0 := by positivity
  rw [dimPoly_eq_Gamma hd, eval_one_jacobiPoly_eq, Real.Gamma_add_one h1, Real.Gamma_add_one h2,
    Real.Gamma_add_one h3]
  field_simp

/-- `ω_{d-1} / ω_d = Γ(d) / (2^{d-1} Γ(d/2)²)`. -/
private theorem sphereArea_div_eq_Gamma (hd : 1 ≤ d) : sphereArea (d - 1) / sphereArea d =
    Real.Gamma d / (2 ^ (d - 1) * Real.Gamma ((d : ℝ) / 2) ^ 2) := by
  have g2 : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hs : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h := sqrt_pi_mul_Gamma (d : ℝ)
  have e : (2 : ℝ) ^ ((d : ℝ) - 1) = 2 ^ (d - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one]
  rw [e] at h
  rw [sphereArea_div hd, div_eq_div_iff (mul_ne_zero hs g2) (by positivity)]
  linear_combination -(Real.Gamma ((d : ℝ) / 2)) * h

/-- `A_{d,L} = κ π_L / P_L(1) = 2^{1-d} Γ(L+d) / (Γ(d/2) Γ(L+d/2))`. -/
theorem sphereArea_div_mul_dimPoly_div (hd : 1 ≤ d) (L : ℕ) :
    sphereArea (d - 1) / sphereArea d * ((dimPoly d L : ℝ) / (jacobiPoly d L).eval 1) =
      Real.Gamma (L + d) /
        (2 ^ (d - 1) * Real.Gamma ((d : ℝ) / 2) * Real.Gamma (L + (d : ℝ) / 2)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have g1 : Real.Gamma d ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have g2 : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [sphereArea_div_eq_Gamma hd, dimPoly_div_eval_one hd]
  field_simp

/-- `|K_L(x, y)|² = (π_L / P_L(1))² P_L(⟨x, y⟩)²`. -/
theorem norm_sq_harmonicKernel (d L : ℕ) (x y : Sph d) : ‖harmonicKernel d L x y‖ ^ 2 =
    ((dimPoly d L : ℝ) / (jacobiPoly d L).eval 1) ^ 2 *
      (jacobiPoly d L).eval (sphInner x y) ^ 2 := by
  rw [harmonicKernel, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]

/-- `|K_L(x, y)|²` is a continuous function of `(x, y)`. -/
theorem continuous_norm_sq_harmonicKernel (d L : ℕ) :
    Continuous fun p : Sph d × Sph d ↦ ‖harmonicKernel d L p.1 p.2‖ ^ 2 :=
  (continuous_harmonicKernel d L).norm.pow 2

end HarmonicEnsemble
