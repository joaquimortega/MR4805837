/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

import HarmonicEnsemble.Kernel.Reproducing
public import HarmonicEnsemble.Special.JacobiU
public import HarmonicEnsemble.Sphere.Jacobi.Sonin
import HarmonicEnsemble.Sphere.Jacobi
import HarmonicEnsemble.Special.JacobiMean.Tail

/-!
# Estimates of Jacobi polynomials

Lemma 4 of the paper, the bounds of Szegő, and the mean value of `P_L^{(1+λ,λ)}(cos θ)²`, which is
the part of the asymptotic formula (2) that the paper uses. The function `jacobiU` and its norm
`integral_jacobiU_sq` are in `HarmonicEnsemble.Special.JacobiU`, and the estimates of the mean value
are in `HarmonicEnsemble/Special/JacobiMean/`.

## Implementation notes

SIMPLIFICATION: the lower bound of Lemma 4 holds for all `s ∈ [0, 2]`, by the mean value theorem
and `|P_L'| ≤ P_L'(1)`; the paper compares consecutive terms of the expansion, for
`s ≤ (d+6)/((2L+d)L)`.
NOTEBOOK: the paper bounds `cos²` by `1` in the asymptotic formula (2), which gives twice the
constant of the variance printed; the constant printed needs the mean value `1/2` of `cos²`.
-/

public section

open MeasureTheory Set Filter Topology Polynomial Asymptotics

namespace HarmonicEnsemble

variable {d : ℕ}

/-- `P_L'(1) = L (L + d) / (d + 2) · P_L(1)`, from the differential equation. -/
private lemma eval_one_derivative_jacobiPoly (d L : ℕ) :
    (jacobiPoly d L).derivative.eval 1 = (L ^ 2 + L * d) / (d + 2) * (jacobiPoly d L).eval 1 := by
  have h := jacobiPoly_ode d L 1
  have hd : (d : ℝ) + 2 ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hd]
  linear_combination -h

/-- `|P_L'| ≤ P_L'(1)` on `[-1, 1]`: the derivative is a multiple of `P_{L-1}` for `d + 2`. -/
private lemma abs_eval_derivative_jacobiPoly_le (d L : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |(jacobiPoly d L).derivative.eval x| ≤ (jacobiPoly d L).derivative.eval 1 := by
  rcases L with _ | n
  · simp [jacobiPoly]
  obtain ⟨c, hc, h⟩ : ∃ c : ℝ, 0 ≤ c ∧
      (jacobiPoly d (n + 1)).derivative = Polynomial.C c * jacobiPoly (d + 2) n := by
    refine ⟨(n + d / 2 + (d / 2 - 1) + 2) / 2, ?_, ?_⟩
    · have : (0 : ℝ) ≤ n := n.cast_nonneg
      have : (0 : ℝ) ≤ d := d.cast_nonneg
      linarith
    have e1 : (((d + 2 : ℕ) : ℝ)) / 2 = d / 2 + 1 := by push_cast; ring
    rw [jacobiPoly, jacobiPoly, Polynomial.derivative_jacobi, e1,
      show (d : ℝ) / 2 + 1 - 1 = d / 2 - 1 + 1 by ring, ← algebraMap_smul ℝ ((1 : ℚ) / 2),
      smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    rw [map_div₀, map_one, map_ofNat]
    ring
  simp only [h, eval_mul, eval_C]
  rw [abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left
    (HarmonicEnsemble.abs_eval_jacobiPoly_le_eval_one (Nat.le_add_left 1 (d + 1)) n hx) hc

/-- `P_L(1) - P_L(1 - s) = P_L'(c) s` with `c ∈ (1 - s, 1)`. -/
private lemma exists_eval_one_sub_jacobiPoly (d L : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ c ∈ Ioo (1 - s) 1, (jacobiPoly d L).eval (1 - s) =
      (jacobiPoly d L).eval 1 - (jacobiPoly d L).derivative.eval c * s := by
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope (fun x => (jacobiPoly d L).eval x)
    (fun x => (jacobiPoly d L).derivative.eval x) (show 1 - s < 1 by linarith)
    (jacobiPoly d L).continuous.continuousOn (fun x _ => (jacobiPoly d L).hasDerivAt x)
  refine ⟨c, hc, ?_⟩
  rw [h, sub_sub_cancel, div_mul_cancel₀ _ hs.ne']
  ring

/-- **Lemma 4**, the lower bound. It holds for `0 ≤ s ≤ 2`. -/
theorem le_eval_one_sub_jacobiPoly (d L : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 2) :
    1 - (L ^ 2 + L * d) / (d + 2) * s ≤
      (jacobiPoly d L).eval (1 - s) / (jacobiPoly d L).eval 1 := by
  have hP := eval_one_jacobiPoly_pos d L
  rw [le_div_iff₀ hP, sub_mul, one_mul, mul_right_comm, ← eval_one_derivative_jacobiPoly]
  rcases hs.eq_or_lt with rfl | hs0
  · simp
  obtain ⟨c, hc, h⟩ := exists_eval_one_sub_jacobiPoly d L hs0
  have h' := abs_eval_derivative_jacobiPoly_le d L (x := c)
    ⟨by linarith [hc.1], hc.2.le⟩
  have := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h') hs
  linarith

/-- **Lemma 4**, the upper bound. The constant depends on `d` and `L`. -/
theorem eval_one_sub_jacobiPoly_le (hd : 1 ≤ d) (L : ℕ) : ∃ k₀ : ℝ, 0 < k₀ ∧
    ∀ s ∈ Icc (0 : ℝ) 2, (jacobiPoly d L).eval (1 - s) / (jacobiPoly d L).eval 1 ≤
      1 - (L ^ 2 + L * d) / (d + 2) * s + k₀ * s ^ 2 := by
  have hP := eval_one_jacobiPoly_pos d L
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (jacobiPoly d L).derivative.derivative.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 ⟨by norm_num, le_rfl⟩)
  refine ⟨M / (jacobiPoly d L).eval 1 + 1, by positivity, fun s hs => ?_⟩
  rcases hs.1.eq_or_lt with rfl | hs0
  · simp [hP.ne']
  obtain ⟨c, hc, h⟩ := exists_eval_one_sub_jacobiPoly d L hs0
  have hc1 : (-1 : ℝ) ≤ c := by linarith [hc.1, hs.2]
  have hlip := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (f := fun x => (jacobiPoly d L).derivative.eval x)
    (fun x _ => (jacobiPoly d L).derivative.differentiableAt)
    (fun x hx => by rw [Polynomial.deriv]; exact hM x hx)
    (x := c) (y := 1) ⟨hc1, hc.2.le⟩ ⟨by norm_num, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by linarith [hc.2] : (0 : ℝ) ≤ 1 - c)] at hlip
  have h1 : (jacobiPoly d L).derivative.eval 1 - (jacobiPoly d L).derivative.eval c ≤ M * s :=
    (le_abs_self _).trans (hlip.trans
      (mul_le_mul_of_nonneg_left (by linarith [hc.1]) hM0))
  have h2 := mul_le_mul_of_nonneg_right h1 hs.1
  rw [eval_one_derivative_jacobiPoly] at h2
  rw [div_le_iff₀ hP, h]
  have e : (1 - (L ^ 2 + L * d) / (d + 2) * s + (M / (jacobiPoly d L).eval 1 + 1) * s ^ 2) *
      (jacobiPoly d L).eval 1 = (jacobiPoly d L).eval 1 -
      (L ^ 2 + L * d) / (d + 2) * (jacobiPoly d L).eval 1 * s + M * s * s +
        (jacobiPoly d L).eval 1 * s ^ 2 := by
    field_simp
    ring
  rw [e]
  have := mul_nonneg hP.le (sq_nonneg s)
  linarith

/-- **Lemma 4**, last part, the upper bound. -/
theorem one_sub_sq_jacobiPoly_le (d L : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 2) :
    1 - (jacobiPoly d L).eval (1 - s) ^ 2 / (jacobiPoly d L).eval 1 ^ 2 ≤
      2 * (L ^ 2 + L * d) / (d + 2) * s := by
  have h1 := le_eval_one_sub_jacobiPoly d L hs hs2
  rw [← div_pow]
  set y := (jacobiPoly d L).eval (1 - s) / (jacobiPoly d L).eval 1
  rw [mul_div_assoc, mul_assoc]
  have := sq_nonneg (1 - y)
  linarith

/-- **Lemma 4**, last part, the lower bound. -/
theorem le_one_sub_sq_jacobiPoly (hd : 1 ≤ d) (L : ℕ) : ∃ k₀ : ℝ, 0 < k₀ ∧
    ∀ s ∈ Icc (0 : ℝ) 2, 2 * (L ^ 2 + L * d) / (d + 2) * s - k₀ * s ^ 2 ≤
      1 - (jacobiPoly d L).eval (1 - s) ^ 2 / (jacobiPoly d L).eval 1 ^ 2 := by
  have hP := eval_one_jacobiPoly_pos d L
  obtain ⟨k, hk, h⟩ := eval_one_sub_jacobiPoly_le hd L
  set m : ℝ := (L ^ 2 + L * d) / (d + 2) with hm
  refine ⟨2 * k + m ^ 2, by positivity, fun s hs => ?_⟩
  have h1 := le_eval_one_sub_jacobiPoly d L hs.1 hs.2
  have h2 := h s hs
  have h3 := HarmonicEnsemble.abs_eval_jacobiPoly_le_eval_one hd L (x := 1 - s)
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [← div_pow, mul_div_assoc, ← hm]
  rw [← hm] at h1
  set y := (jacobiPoly d L).eval (1 - s) / (jacobiPoly d L).eval 1 with hy
  have hy1 : y ≤ 1 := by
    rw [hy, div_le_one hP]
    exact (le_abs_self _).trans h3
  have h4 := pow_le_pow_left₀ (show 0 ≤ 1 - y by linarith) (show 1 - y ≤ m * s by linarith) 2
  linarith

/-- `|u| = sin(θ/2)^{(d+1)/2} cos(θ/2)^{(d-1)/2} |P_L(cos θ)|` on `[0, π]`. -/
private lemma abs_jacobiU_eq (d L : ℕ) {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    |jacobiU d L θ| = Real.sin (θ / 2) ^ (((d : ℝ) + 1) / 2) *
      Real.cos (θ / 2) ^ (((d : ℝ) - 1) / 2) * |(jacobiPoly d L).eval (Real.cos θ)| := by
  obtain ⟨hs0, hk0⟩ := sin_cos_half_nonneg hθ.1 hθ.2
  rw [jacobiU, abs_mul, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hs0 _)
    (Real.rpow_nonneg hk0 _))]

/-- `(c/(2L))^α K L^{α - 1/2} = (c/2)^α K L^{-1/2}`. -/
private lemma div_two_mul_rpow_mul {c L α β K : ℝ} (hc : 0 ≤ c) (hL : 0 < L)
    (h : β = α - 1 / 2) :
    (c / (2 * L)) ^ α * (K * L ^ β) = (c / 2) ^ α * K * L ^ (-(1 / 2) : ℝ) := by
  have e : L ^ β = L ^ α * L ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_add hL, h, sub_eq_add_neg]
  rw [← div_div, Real.div_rpow (by positivity) hL.le, e]
  have := (Real.rpow_pos_of_pos hL α).ne'
  field_simp

/-- Szegő's bound near `0`, `θ ≤ c/L`. -/
private lemma abs_jacobiU_le_near_zero (hd : 1 ≤ d) {L : ℕ} (hL : 1 ≤ L) {θ c C₁ : ℝ}
    (hθ : θ ∈ Icc 0 Real.pi) (hc : 0 ≤ c) (h1 : θ ≤ c / L)
    (hP1 : (jacobiPoly d L).eval 1 ≤ C₁ * (L : ℝ) ^ ((d : ℝ) / 2)) :
    |jacobiU d L θ| ≤ (c / 2) ^ (((d : ℝ) + 1) / 2) * C₁ * (L : ℝ) ^ (-(1 / 2) : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨hs0, hk0⟩ := sin_cos_half_nonneg hθ.1 hθ.2
  have hs : Real.sin (θ / 2) ≤ c / (2 * L) := by
    refine (Real.sin_le (by linarith [hθ.1])).trans ?_
    rw [mul_comm, ← div_div]
    linarith
  have hP := (HarmonicEnsemble.abs_eval_jacobiPoly_le_eval_one hd L
    ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).trans hP1
  rw [abs_jacobiU_eq d L hθ, ← div_two_mul_rpow_mul hc hL0
    (show (d : ℝ) / 2 = (d + 1) / 2 - 1 / 2 by ring)]
  refine mul_le_mul ?_ hP (abs_nonneg _) (by positivity)
  refine (mul_le_of_le_one_right (Real.rpow_nonneg hs0 _)
    (Real.rpow_le_one hk0 (Real.cos_le_one _) (by linarith))).trans ?_
  exact Real.rpow_le_rpow hs0 hs (by positivity)

/-- Szegő's bound near `π`, `θ ≥ π - c/L` and `θ ≥ π/2`. -/
private lemma abs_jacobiU_le_near_pi (hd : 1 ≤ d) {L : ℕ} (hL : 1 ≤ L) {θ c C₁ CB : ℝ}
    (hθ : θ ∈ Icc 0 Real.pi) (hc : 0 ≤ c) (h2 : Real.pi - c / L ≤ θ) (h3 : Real.pi / 2 ≤ θ)
    (hCB : 0 ≤ CB) (hP1 : (jacobiPoly d L).eval 1 ≤ C₁ * (L : ℝ) ^ ((d : ℝ) / 2))
    (hB : |(jacobiPoly d L).eval (Real.cos θ)| * (1 + L * θ) ≤ CB * (jacobiPoly d L).eval 1) :
    |jacobiU d L θ| ≤ (c / 2) ^ (((d : ℝ) - 1) / 2) * (2 * CB * C₁ / Real.pi) *
      (L : ℝ) ^ (-(1 / 2) : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨hs0, hk0⟩ := sin_cos_half_nonneg hθ.1 hθ.2
  have hk : Real.cos (θ / 2) ≤ c / (2 * L) := by
    rw [← Real.sin_pi_div_two_sub]
    refine (Real.sin_le (by linarith [hθ.2])).trans ?_
    rw [mul_comm, ← div_div]
    linarith
  have hP : |(jacobiPoly d L).eval (Real.cos θ)| ≤
      2 * CB * C₁ / Real.pi * (L : ℝ) ^ ((d : ℝ) / 2 - 1) := by
    have h4 : L * (Real.pi / 2) ≤ 1 + L * θ := by
      have := mul_le_mul_of_nonneg_left h3 hL0.le
      linarith
    have h5 := (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)).trans
      (hB.trans (mul_le_mul_of_nonneg_left hP1 hCB))
    rw [Real.rpow_sub hL0, Real.rpow_one]
    rw [← le_div_iff₀ (by positivity)] at h5
    refine h5.trans_eq ?_
    field_simp
  rw [abs_jacobiU_eq d L hθ, ← div_two_mul_rpow_mul hc hL0
    (show (d : ℝ) / 2 - 1 = (d - 1) / 2 - 1 / 2 by ring)]
  refine mul_le_mul ?_ hP (abs_nonneg _) (by positivity)
  refine (mul_le_of_le_one_left (Real.rpow_nonneg hk0 _)
    (Real.rpow_le_one hs0 (Real.sin_le_one _) (by positivity))).trans ?_
  exact Real.rpow_le_rpow hk0 hk (by linarith)

/-- Szegő's bound for bounded `L`, from the maximum at `1`. -/
private lemma abs_jacobiU_le_of_le (hd : 1 ≤ d) {L : ℕ} (hL : 1 ≤ L) {θ B C₁ : ℝ}
    (hθ : θ ∈ Icc 0 Real.pi) (hLB : (L : ℝ) ≤ B) (hC₁ : 0 ≤ C₁)
    (hP1 : (jacobiPoly d L).eval 1 ≤ C₁ * (L : ℝ) ^ ((d : ℝ) / 2)) :
    |jacobiU d L θ| ≤ C₁ * B ^ (((d : ℝ) + 1) / 2) * (L : ℝ) ^ (-(1 / 2) : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨hs0, hk0⟩ := sin_cos_half_nonneg hθ.1 hθ.2
  have hP := (HarmonicEnsemble.abs_eval_jacobiPoly_le_eval_one hd L
    ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).trans hP1
  have hu : |jacobiU d L θ| ≤ C₁ * (L : ℝ) ^ ((d : ℝ) / 2) := by
    rw [abs_jacobiU_eq d L hθ]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans hP
    exact (mul_le_of_le_one_right (Real.rpow_nonneg hs0 _)
      (Real.rpow_le_one hk0 (Real.cos_le_one _) (by linarith))).trans
        (Real.rpow_le_one hs0 (Real.sin_le_one _) (by positivity))
  have e : (L : ℝ) ^ ((d : ℝ) / 2) =
      (L : ℝ) ^ (((d : ℝ) + 1) / 2) * (L : ℝ) ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_add hL0]
    ring_nf
  refine hu.trans ?_
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL0.le hLB (by positivity)) hC₁)
    (Real.rpow_nonneg hL0.le _)

/-- Szegő's bound in the middle, from `exists_abs_eval_cos_jacobiPoly_le`. -/
private lemma abs_jacobiU_le_middle (d : ℕ) {L : ℕ} (hL : 1 ≤ L) {θ C₀ : ℝ}
    (h0 : 0 < θ) (hπ : θ < Real.pi)
    (h : |(jacobiPoly d L).eval (Real.cos θ)| ≤ C₀ * (L : ℝ) ^ (-(1 / 2) : ℝ) *
      Real.sin (θ / 2) ^ (-(((d : ℝ) + 1) / 2)) * Real.cos (θ / 2) ^ (-(((d : ℝ) - 1) / 2))) :
    |jacobiU d L θ| ≤ |C₀| * (L : ℝ) ^ (-(1 / 2) : ℝ) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨hs, hk⟩ := sin_cos_half_pos h0 hπ
  rw [Real.rpow_neg hs.le, Real.rpow_neg hk.le] at h
  have hs' := Real.rpow_pos_of_pos hs (((d : ℝ) + 1) / 2)
  have hk' := Real.rpow_pos_of_pos hk (((d : ℝ) - 1) / 2)
  rw [abs_jacobiU_eq d L ⟨h0.le, hπ.le⟩]
  refine (mul_le_mul_of_nonneg_left h (mul_pos hs' hk').le).trans ?_
  refine le_of_eq_of_le (b := C₀ * (L : ℝ) ^ (-(1 / 2) : ℝ)) ?_
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hL0.le _))
  field_simp

/-- The bound of Szegő: `|u| ≤ C / √L`. -/
theorem abs_jacobiU_le (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ θ ∈ Icc 0 Real.pi,
    |jacobiU d L θ| ≤ C / √L := by
  have hpi := Real.pi_pos
  obtain ⟨c₀, C₀, hc₀, hmid⟩ := exists_abs_eval_cos_jacobiPoly_le hd
  obtain ⟨CB, hB⟩ := exists_abs_eval_cos_jacobiPoly_mul_le hd
  obtain ⟨_, C₁, _, hC₁⟩ := exists_eval_one_jacobiPoly_bounds d
  set c : ℝ := max c₀ 1
  have hc1 : 1 ≤ c := le_max_right _ _
  have hC₁0 : 0 ≤ C₁ := by
    have h := (eval_one_jacobiPoly_pos d 1).le.trans (hC₁ 1 le_rfl).2
    simpa using h
  have hCB : 0 ≤ CB := by
    have h := hB 0 0 le_rfl hpi.le
    have hP := eval_one_jacobiPoly_pos d 0
    exact nonneg_of_mul_nonneg_left ((mul_nonneg (abs_nonneg _) (by simp)).trans h) hP
  set A : ℝ := (c / 2) ^ (((d : ℝ) + 1) / 2) * C₁
  set B : ℝ := (c / 2) ^ (((d : ℝ) - 1) / 2) * (2 * CB * C₁ / Real.pi)
  set D : ℝ := C₁ * (2 * c / Real.pi) ^ (((d : ℝ) + 1) / 2)
  have hA : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hD : 0 ≤ D := by positivity
  refine ⟨|C₀| + A + B + D + 1, by positivity, fun L hL θ hθ => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hsq : ∀ K : ℝ, K ≤ |C₀| + A + B + D + 1 → |jacobiU d L θ| ≤ K * (L : ℝ) ^ (-(1 / 2) : ℝ) →
      |jacobiU d L θ| ≤ (|C₀| + A + B + D + 1) / √L := by
    intro K hK h
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hL0.le]
    exact h.trans (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hL0.le _))
  have hP1 := (hC₁ L hL).2
  rcases le_or_gt θ (c / L) with h1 | h1
  · exact hsq A (by linarith [abs_nonneg C₀])
      (abs_jacobiU_le_near_zero hd hL hθ (by linarith) h1 hP1)
  rcases le_or_gt θ (Real.pi - c / L) with h2 | h2
  · refine hsq |C₀| (by linarith) ?_
    have hc₀c : c₀ / L ≤ c / L := div_le_div_of_nonneg_right (le_max_left _ _) hL0.le
    have hcL : 0 < c / L := div_pos (by linarith) hL0
    exact abs_jacobiU_le_middle d hL (by linarith) (by linarith)
      (hmid L hL θ (by linarith) (by linarith))
  rcases le_or_gt (Real.pi / 2) θ with h3 | h3
  · exact hsq B (by linarith [abs_nonneg C₀]) (abs_jacobiU_le_near_pi hd hL hθ (by linarith)
      h2.le h3 hCB hP1 (hB L θ hθ.1 hθ.2))
  · refine hsq D (by linarith [abs_nonneg C₀])
      (abs_jacobiU_le_of_le hd hL hθ ?_ hC₁0 hP1)
    have h4 : Real.pi / 2 < c / L := by linarith
    rw [lt_div_iff₀ hL0] at h4
    rw [le_div_iff₀ hpi]
    linarith

/-- Near `t = 1`: `|P_L(cos θ)| ≤ C L^{d/2}`. -/
theorem abs_eval_jacobiPoly_le (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
    ∀ t ∈ Icc (-1 : ℝ) 1, |(jacobiPoly d L).eval t| ≤ C * (L : ℝ) ^ ((d : ℝ) / 2) := by
  obtain ⟨_, C, _, hC⟩ := exists_eval_one_jacobiPoly_bounds d
  have h1 := (eval_one_jacobiPoly_pos d 1).trans_le (hC 1 le_rfl).2
  rw [Nat.cast_one, Real.one_rpow, mul_one] at h1
  exact ⟨C, h1, fun L hL t ht =>
    (HarmonicEnsemble.abs_eval_jacobiPoly_le_eval_one hd L ht).trans (hC L hL).2⟩

/-- The consequence of (2) that is used for the variance: the mean value of `u²` is `1/(2πL)`.
For `θ ∈ [1/L, π - 1/L]`,
`∫_θ^{π-1/L} u(t)² / sin²(t/2) dt ≤ (1/(πL)) cot(θ/2) + C (1/(Lθ)² + log L/(L² θ))`. -/
theorem integral_jacobiU_sq_div_sin_sq_le (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
    ∀ θ ∈ Icc (1 / (L : ℝ)) (Real.pi - 1 / L),
      ∫ t in θ..(Real.pi - 1 / L), jacobiU d L t ^ 2 / Real.sin (t / 2) ^ 2 ≤
        1 / (Real.pi * L) * (Real.cos (θ / 2) / Real.sin (θ / 2)) +
          C * (1 / (L * θ) ^ 2 + Real.log L / (L ^ 2 * θ)) := by
  obtain ⟨C₀, hC₀, hE⟩ := JacobiMean.exists_meanE_le hd
  set K : ℝ := JacobiMean.meanBigQ d * JacobiMean.meanBigM d * (3 * Real.pi ^ 2 + 2) +
    JacobiMean.meanBigM d * (Real.pi ^ 2 + Real.pi ^ 3) with hK
  have hK0 : 0 ≤ K := by
    have := JacobiMean.meanBigQ_nonneg d
    have : 0 ≤ JacobiMean.meanBigM d := (Real.exp_pos _).le
    positivity
  set C : ℝ := (1 + C₀) / Real.pi * K * (1 + Real.pi) + 2 * C₀ / Real.pi + 1
  refine ⟨C, by positivity, fun L hL θ hθ => ?_⟩
  obtain ⟨hθ0, hθπ, _⟩ := JacobiMean.mem_Icc_facts hL hθ
  have hint : ∫ t in θ..(Real.pi - 1 / L), jacobiU d L t ^ 2 / Real.sin (t / 2) ^ 2 =
      ∫ t in θ..(Real.pi - 1 / L), JacobiMean.meanWeight t *
        (JacobiMean.meanG d t * JacobiMean.meanV d L t ^ 2) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hθ.2] at ht
    have := (JacobiMean.one_div_natCast_mem hL).1
    rw [JacobiMean.jacobiU_sq hd (hθ0.le.trans ht.1) (by linarith [ht.2]), div_eq_inv_mul,
      JacobiMean.meanWeight]
  rw [hint]
  refine (JacobiMean.integral_meanWeight_le_energy hd hL hθ).trans ?_
  rw [← hK]
  exact JacobiMean.main_add_error_le (by exact_mod_cast hL) hθ0 hθπ
    hC₀ hK0 (hE L hL)

end HarmonicEnsemble
