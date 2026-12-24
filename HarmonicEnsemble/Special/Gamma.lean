/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Defs
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# The Gamma and digamma functions

Quotients of values of `Γ`, the digamma function at the integers, and the duplication formula
(22) of Legendre in the forms that the paper uses.
-/

public section

open Set Filter Topology Asymptotics

namespace HarmonicEnsemble

/-- A bound for `ψ(x + u) - log x` for large `x`, uniform in `|u| ≤ M`. -/
private theorem abs_digamma_add_sub_log_le {M u x : ℝ} (hx : 2 * M + 1 ≤ x) (hu : |u| ≤ M) :
    |Real.digamma (x + u) - Real.log x| ≤ (2 + 2 * M) / x := by
  have hM : 0 ≤ M := (abs_nonneg u).trans hu
  have hx0 : 0 < x := by linarith
  have hu' := abs_le.1 hu
  have hxu0 : 0 < x + u := by linarith
  have h1 : |Real.digamma (x + u) - Real.log (x + u)| ≤ 2 / x := by
    refine (Real.abs_digamma_sub_log_le hxu0).trans ?_
    rw [div_le_div_iff₀ hxu0 hx0]
    linarith
  have h2 : |Real.log (x + u) - Real.log x| ≤ 2 * M / x := by
    rw [← Real.log_div hxu0.ne' hx0.ne', abs_le]
    constructor
    · have h := Real.one_sub_inv_le_log_of_pos (div_pos hxu0 hx0)
      rw [inv_div] at h
      refine le_trans ?_ h
      have : x / (x + u) - 1 ≤ 2 * M / x := by
        rw [div_sub_one hxu0.ne', div_le_div_iff₀ hxu0 hx0]
        nlinarith
      linarith
    · refine (Real.log_le_sub_one_of_pos (div_pos hxu0 hx0)).trans ?_
      rw [div_sub_one hx0.ne', div_le_div_iff_of_pos_right hx0]
      linarith
  calc |Real.digamma (x + u) - Real.log x|
      ≤ |Real.digamma (x + u) - Real.log (x + u)| + |Real.log (x + u) - Real.log x| :=
        abs_sub_le _ _ _
    _ ≤ 2 / x + 2 * M / x := add_le_add h1 h2
    _ = (2 + 2 * M) / x := by ring

/-- `Γ(x + a) / Γ(x + b) = x^{a-b} (1 + O(1/x))`. -/
theorem isBigO_Gamma_div_sub (a b : ℝ) :
    (fun x : ℝ ↦ Real.Gamma (x + a) / Real.Gamma (x + b) / x ^ (a - b) - 1) =O[atTop]
      fun x : ℝ ↦ x⁻¹ := by
  set M := |a| + |b|
  set C := (2 + 2 * M) * |a - b| with hC
  refine Asymptotics.IsBigO.of_bound (2 * C) ?_
  filter_upwards [eventually_ge_atTop (2 * M + 1), eventually_ge_atTop C] with x hx hxC
  have hM0 : 0 ≤ M := by positivity
  have hx0 : 0 < x := by linarith
  have hpos : ∀ u ∈ Set.uIcc b a, 0 < x + u ∧ |u| ≤ M := by
    intro u hu
    have h : |u| ≤ M := by
      have h1 := neg_abs_le a
      have h2 := neg_abs_le b
      have h3 := le_abs_self a
      have h4 := le_abs_self b
      rcases Set.mem_uIcc.1 hu with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;>
        exact abs_le.2 ⟨by linarith, by linarith⟩
    exact ⟨by linarith [(abs_le.1 h).1], h⟩
  set f : ℝ → ℝ := fun u ↦ Real.log (Real.Gamma (x + u)) - u * Real.log x with hf
  have hder : ∀ u ∈ Set.uIcc b a,
      HasDerivWithinAt f (Real.digamma (x + u) - Real.log x) (Set.uIcc b a) u := by
    intro u hu
    have h1 := (Real.hasDerivAt_log_Gamma
      (Real.ne_neg_natCast_of_pos (hpos u hu).1)).comp_const_add x u
    have h2 := (hasDerivAt_id u).mul_const (Real.log x)
    rw [one_mul] at h2
    exact (h1.sub h2).hasDerivWithinAt
  have hmv : ‖f a - f b‖ ≤ (2 + 2 * M) / x * ‖a - b‖ :=
    (convex_uIcc b a).norm_image_sub_le_of_norm_hasDerivWithin_le hder
      (fun u hu ↦ abs_digamma_add_sub_log_le hx (hpos u hu).2) Set.left_mem_uIcc
      Set.right_mem_uIcc
  have hg : |f a - f b| ≤ C / x := by
    rw [hC, mul_div_right_comm]
    exact hmv
  have hg1 : |f a - f b| ≤ 1 := hg.trans ((div_le_one hx0).2 hxC)
  have ha := Real.Gamma_pos_of_pos (hpos a Set.right_mem_uIcc).1
  have hb := Real.Gamma_pos_of_pos (hpos b Set.left_mem_uIcc).1
  have heq : Real.Gamma (x + a) / Real.Gamma (x + b) / x ^ (a - b) = Real.exp (f a - f b) := by
    rw [Real.rpow_def_of_pos hx0]
    have : f a - f b = Real.log (Real.Gamma (x + a)) - Real.log (Real.Gamma (x + b))
        - Real.log x * (a - b) := by simp only [hf]; ring
    rw [this, Real.exp_sub, Real.exp_sub, Real.exp_log ha, Real.exp_log hb]
  rw [heq, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hx0]
  calc |Real.exp (f a - f b) - 1| ≤ 2 * |f a - f b| := Real.abs_exp_sub_one_le hg1
    _ ≤ 2 * (C / x) := by linarith
    _ = 2 * C * x⁻¹ := by ring


/-- `Γ(L + a) / Γ(L + b) ∼ L^{a-b}`. -/
theorem tendsto_Gamma_div (a b : ℝ) :
    Tendsto (fun L : ℕ ↦ Real.Gamma (L + a) / Real.Gamma (L + b) / (L : ℝ) ^ (a - b)) atTop
      (𝓝 1) := by
  have h := ((isBigO_Gamma_div_sub a b).trans_tendsto tendsto_inv_atTop_zero).add_const 1
  simp only [sub_add_cancel, zero_add] at h
  exact h.comp tendsto_natCast_atTop_atTop


/-- `Γ(x + k) = (x)_k Γ(x)`, when `x` is not a pole. -/
theorem Gamma_add_natCast {x : ℝ} (hx : ∀ m : ℕ, x ≠ -(m : ℝ)) (k : ℕ) :
    Real.Gamma (x + k) = (ascPochhammer ℝ k).eval x * Real.Gamma x :=
  Real.Gamma_add_natCast_eq_ascPochhammer_eval_mul hx k


/-- The derivative of `Γ` is `Γ ψ₀`. -/
theorem hasDerivAt_Gamma_digamma {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.Gamma (Real.Gamma x * Real.digamma x) x := by
  have h := (Real.differentiableAt_Gamma (Real.ne_neg_natCast_of_pos hx)).hasDerivAt
  have e : Real.Gamma x * Real.digamma x = deriv Real.Gamma x := by
    rw [Real.digamma_def, logDeriv_apply,
      mul_div_cancel₀ _ (Real.Gamma_pos_of_pos hx).ne']
  rwa [e]

/-- `ψ₀(n + 1) = H_n - γ`. -/
theorem digamma_natCast_add_one (n : ℕ) :
    Real.digamma (n + 1) = harmonic n - Real.eulerMascheroniConstant := by
  rw [add_comm, Real.digamma_apply_add_nat (Real.ne_neg_natCast_of_pos one_pos),
    Real.digamma_one, harmonic]
  push_cast
  simp_rw [add_comm (1 : ℝ)]
  ring


/-- **Theorem 1**, last part: `C_{s,d}(L) ∼ L^s`. -/
theorem tendsto_constL_div (d : ℕ) (s : ℝ) :
    Tendsto (fun L : ℕ ↦ constL s d L / (L : ℝ) ^ s) atTop (𝓝 1) := by
  have h := ((tendsto_Gamma_div ((d : ℝ) / 2) 1).mul
    (tendsto_Gamma_div ((d : ℝ) / 2 + 1) 1)).mul (tendsto_Gamma_div (s / 2 + 1) (d - s / 2))
  rw [mul_one, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hs : (L : ℝ) ^ s = (L : ℝ) ^ ((d : ℝ) / 2 - 1) * (L : ℝ) ^ ((d : ℝ) / 2 + 1 - 1) *
      (L : ℝ) ^ (s / 2 + 1 - (d - s / 2)) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
    congr 1
    ring
  rw [constL, hs, show (L : ℝ) - s / 2 + d = L + (d - s / 2) by ring]
  simp only [add_assoc]
  ring


/-- The duplication formula (22). -/
theorem sqrt_pi_mul_Gamma (x : ℝ) : √Real.pi * Real.Gamma x =
    2 ^ (x - 1) * Real.Gamma ((x + 1) / 2) * Real.Gamma (x / 2) := by
  have h := Real.Gamma_mul_Gamma_add_half (x / 2)
  rw [show x / 2 + 1 / 2 = (x + 1) / 2 by ring, show 2 * (x / 2) = x by ring] at h
  have h2 : (2 : ℝ) ^ (x - 1) * 2 ^ (1 - x) = 1 := by
    rw [← Real.rpow_add two_pos, sub_add_sub_cancel, sub_self, Real.rpow_zero]
  linear_combination (-(2 : ℝ) ^ (x - 1)) * h - (Real.Gamma x * √Real.pi) * h2


end HarmonicEnsemble
