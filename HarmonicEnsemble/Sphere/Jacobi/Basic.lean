/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Defs
public import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.RingTheory.Polynomial.Jacobi.Derivative

/-!
# `P_n^{(d/2, d/2-1)}`: values at `± 1` and maximum on `[-1, 1]` (M05)

The definition of the Jacobi polynomial used for the reproducing kernel of `Π_L`, its differential
equation, `P_n(1) ∼ n^{d/2}`, `|P_n(-1)| ≲ n^{d/2-1}`, and the two maximum theorems: `|P_n|` attains
its maximum on `[-1, 1]` at `1`, and on `[-1, -1/d]` at `-1`. These are the facts on the kernel
used in the proof of Proposition 2.1. The values at `± 1` are compared with powers of `n` through
Euler's limit formula for `1 / Γ`, and the maximum theorems follow from the monotonicity of
Sonin's function (Szegő, *Orthogonal polynomials*, §7.31).

## Implementation notes

SIMPLIFICATION: the sizes at `± 1` come from one lemma on `(a + 1)_n / n!`, `a > -1`, proved with
Euler's limit formula. Sonin's function is multiplied by `n (n + d)`, which avoids the division.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped Polynomial

namespace HarmonicEnsemble

variable {d : ℕ}

/-- `(a + 1)_n / n!`, the value at `1` of `P_n^{(a, b)}`. -/
private def pochRatio (a : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval (a + 1) / n.factorial

/-- `(a + 1)_n / n!` is positive for `a > -1`. -/
private lemma pochRatio_pos {a : ℝ} (ha : -1 < a) (n : ℕ) : 0 < pochRatio a n :=
  div_pos (ascPochhammer_pos _ _ (by linarith)) (by positivity)

/-- The recurrence in `n` of `(a + 1)_n / n!`. -/
private lemma pochRatio_succ (a : ℝ) (n : ℕ) :
    pochRatio a (n + 1) = pochRatio a n * ((a + 1 + n) / (n + 1)) := by
  rw [pochRatio, pochRatio, ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp

/-- `(a + 1)_n / n!` increases with `a > -1`. -/
private lemma pochRatio_mono {a b : ℝ} (hb : -1 < b) (hab : b ≤ a) (n : ℕ) :
    pochRatio b n ≤ pochRatio a n := by
  induction n with
  | zero => simp [pochRatio]
  | succ n ih =>
    rw [pochRatio_succ, pochRatio_succ]
    refine mul_le_mul ih ?_ (div_nonneg (by linarith) (by linarith))
      (pochRatio_pos (by linarith) n).le
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- Euler's limit formula for `1 / Γ`, in real form. -/
private lemma tendsto_pochRatio_div_rpow (a : ℝ) :
    Tendsto (fun n : ℕ => pochRatio a n / (n : ℝ) ^ a) atTop (𝓝 (Real.Gamma (a + 1))⁻¹) := by
  rw [← Filter.tendsto_ofReal_iff]
  have h := Complex.tendsto_ascPochhammer_eval_div_natCast_cpow_mul_factorial ((a + 1 : ℝ) : ℂ)
  rw [Complex.Gamma_ofReal, ← Complex.ofReal_inv] at h
  refine h.congr fun n => ?_
  have hp : (ascPochhammer ℂ n).eval ((a + 1 : ℝ) : ℂ) =
      (((ascPochhammer ℝ n).eval (a + 1) : ℝ) : ℂ) := by
    rw [← ascPochhammer_map Complex.ofRealHom]
    exact Polynomial.eval_map_apply (f := Complex.ofRealHom) _
  rw [hp, pochRatio, Complex.ofReal_add a 1, Complex.ofReal_one, add_sub_cancel_right,
    ← Complex.ofReal_natCast n, ← Complex.ofReal_cpow n.cast_nonneg,
    div_div, mul_comm (n.factorial : ℝ)]
  push_cast
  rfl

/-- `(a + 1)_n / n!` is comparable with `n ^ a` for `n ≥ 1`. -/
private lemma exists_pochRatio_bounds {a : ℝ} (ha : -1 < a) : ∃ c C : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (n : ℝ) ^ a ≤ pochRatio a n ∧ pochRatio a n ≤ C * (n : ℝ) ^ a := by
  have hG : (Real.Gamma (a + 1))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h := tendsto_pochRatio_div_rpow a
  obtain ⟨C, hC⟩ := h.bddAbove_range
  obtain ⟨B, hB⟩ := (h.inv₀ hG).bddAbove_range
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < pochRatio a n / (n : ℝ) ^ a := fun n hn =>
    div_pos (pochRatio_pos ha n) (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
  have hB0 : 0 < B := (inv_pos.2 (hpos 1 le_rfl)).trans_le (hB ⟨1, rfl⟩)
  refine ⟨B⁻¹, C, inv_pos.2 hB0, fun n hn => ?_⟩
  have hna : (0 : ℝ) < (n : ℝ) ^ a := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  refine ⟨(le_div_iff₀ hna).1 ?_, (div_le_iff₀ hna).1 (hC ⟨n, rfl⟩)⟩
  exact inv_le_of_inv_le₀ (hpos n hn) (hB ⟨n, rfl⟩)

/-- `P_n(1) = (d/2 + 1)_n / n!`. -/
private lemma eval_one_jacobiPoly (d n : ℕ) :
    (jacobiPoly d n).eval 1 = pochRatio ((d : ℝ) / 2) n := by
  rw [jacobiPoly, Polynomial.eval_one_jacobi, ← Polynomial.eval_eq_smeval, pochRatio,
    Rat.smul_def]
  push_cast
  ring

/-- `|P_n(-1)| = (d/2)_n / n!`. -/
private lemma abs_eval_neg_one_jacobiPoly (hd : 1 ≤ d) (n : ℕ) :
    |(jacobiPoly d n).eval (-1)| = pochRatio ((d : ℝ) / 2 - 1) n := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h : (jacobiPoly d n).eval (-1) = (-1) ^ n * pochRatio ((d : ℝ) / 2 - 1) n := by
    rw [jacobiPoly, Polynomial.eval_neg_one_jacobi, ← Polynomial.eval_eq_smeval, pochRatio,
      Rat.smul_def]
    push_cast
    ring
  rw [h, abs_mul, abs_neg_one_pow, one_mul, abs_of_pos (pochRatio_pos (by linarith) n)]

/-- Size at `1`: `P_n(1) ∼ n^{d/2}`. -/
theorem exists_eval_one_jacobiPoly_bounds (d : ℕ) : ∃ c C : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (n : ℝ) ^ ((d : ℝ) / 2) ≤ (jacobiPoly d n).eval 1 ∧
      (jacobiPoly d n).eval 1 ≤ C * (n : ℝ) ^ ((d : ℝ) / 2) := by
  have h : (-1 : ℝ) < (d : ℝ) / 2 := by
    have : (0 : ℝ) ≤ d := d.cast_nonneg
    linarith
  simpa only [eval_one_jacobiPoly] using exists_pochRatio_bounds h

/-- Size at `-1`: `|P_n(-1)| ≲ n^λ`. -/
theorem exists_abs_eval_neg_one_jacobiPoly_le (hd : 1 ≤ d) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    |(jacobiPoly d n).eval (-1)| ≤ C * (n : ℝ) ^ ((d : ℝ) / 2 - 1) := by
  have h : (-1 : ℝ) < (d : ℝ) / 2 - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨_, C, _, hC⟩ := exists_pochRatio_bounds h
  exact ⟨C, fun n hn => (abs_eval_neg_one_jacobiPoly hd n).trans_le (hC n hn).2⟩

/-- `P_n(1)` is positive. -/
lemma eval_one_jacobiPoly_pos (d n : ℕ) : 0 < (jacobiPoly d n).eval 1 := by
  rw [eval_one_jacobiPoly]
  refine pochRatio_pos ?_ n
  have : (0 : ℝ) ≤ d := d.cast_nonneg
  linarith

/-- `|P_n(-1)| ≤ P_n(1)`. -/
private lemma abs_eval_neg_one_le_eval_one (hd : 1 ≤ d) (n : ℕ) :
    |(jacobiPoly d n).eval (-1)| ≤ (jacobiPoly d n).eval 1 := by
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [abs_eval_neg_one_jacobiPoly hd, eval_one_jacobiPoly]
  exact pochRatio_mono (by linarith) (by linarith) n

/-- The differential equation of `P_n^{(d/2, d/2-1)}`, evaluated at a point. -/
lemma jacobiPoly_ode (d n : ℕ) (x : ℝ) :
    (1 - x ^ 2) * (jacobiPoly d n).derivative.derivative.eval x -
      (1 + (d + 1) * x) * (jacobiPoly d n).derivative.eval x +
      n * (n + d) * (jacobiPoly d n).eval x = 0 := by
  have h := congrArg (Polynomial.eval x) (Polynomial.one_sub_X_sq_mul_derivative_derivative_jacobi
    ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) n)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero] at h
  rw [jacobiPoly]
  linear_combination h

/-- Sonin's function, multiplied by `n (n + d)`. -/
def sonin (d n : ℕ) (x : ℝ) : ℝ :=
  n * (n + d) * (jacobiPoly d n).eval x ^ 2 +
    (1 - x ^ 2) * (jacobiPoly d n).derivative.eval x ^ 2

/-- The derivative of Sonin's function is `2 (1 + d x) P_n'(x)²`. -/
private lemma hasDerivAt_sonin (d n : ℕ) (x : ℝ) :
    HasDerivAt (sonin d n) (2 * (1 + d * x) * (jacobiPoly d n).derivative.eval x ^ 2) x := by
  have h0 := (jacobiPoly d n).hasDerivAt x
  have h1 := (jacobiPoly d n).derivative.hasDerivAt x
  have h := ((h0.pow 2).const_mul ((n : ℝ) * (n + d))).add
    ((((hasDerivAt_id x).pow 2).const_sub 1).mul (h1.pow 2))
  refine h.congr_deriv ?_
  simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, Pi.pow_apply]
  linear_combination (2 * (jacobiPoly d n).derivative.eval x) * jacobiPoly_ode d n x

/-- Sonin's function decreases on `[-1, -1/d]`. -/
lemma sonin_le_neg_one (hd : 1 ≤ d) (n : ℕ) {x : ℝ} (hx : -1 ≤ x) (hx' : x ≤ -1 / d) :
    sonin d n x ≤ sonin d n (-1) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h : AntitoneOn (sonin d n) (Icc (-1) (-1 / d)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun y _ => (hasDerivAt_sonin d n y).continuousAt.continuousWithinAt)
      (fun y _ => (hasDerivAt_sonin d n y).hasDerivWithinAt) fun y hy => ?_
    rw [interior_Icc] at hy
    have h1 := (lt_div_iff₀ hd').1 hy.2
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  exact h (left_mem_Icc.2 (hx.trans hx')) ⟨hx, hx'⟩ hx

/-- Sonin's function increases on `[-1/d, 1]`. -/
private lemma sonin_le_one (hd : 1 ≤ d) (n : ℕ) {x : ℝ} (hx : -1 / d ≤ x) (hx' : x ≤ 1) :
    sonin d n x ≤ sonin d n 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h : MonotoneOn (sonin d n) (Icc (-1 / d) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun y _ => (hasDerivAt_sonin d n y).continuousAt.continuousWithinAt)
      (fun y _ => (hasDerivAt_sonin d n y).hasDerivWithinAt) fun y hy => ?_
    rw [interior_Icc] at hy
    have h1 := (div_lt_iff₀ hd').1 hy.1
    exact mul_nonneg (by linarith) (sq_nonneg _)
  exact h ⟨hx, hx'⟩ (right_mem_Icc.2 (hx.trans hx')) hx'

/-- Sonin's function at `1`. -/
private lemma sonin_one (d n : ℕ) : sonin d n 1 = n * (n + d) * (jacobiPoly d n).eval 1 ^ 2 := by
  simp [sonin]

/-- Sonin's function at `-1`. -/
lemma sonin_neg_one (d n : ℕ) :
    sonin d n (-1) = n * (n + d) * (jacobiPoly d n).eval (-1) ^ 2 := by
  simp [sonin]

/-- Sonin's function on `[-1, 1]` is at most its value at `1`. -/
lemma sonin_le (hd : 1 ≤ d) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    sonin d n x ≤ n * (n + d) * (jacobiPoly d n).eval 1 ^ 2 := by
  rcases le_total x (-1 / d) with h | h
  · refine (sonin_le_neg_one hd n hx.1 h).trans ?_
    rw [sonin_neg_one]
    refine mul_le_mul_of_nonneg_left (sq_le_sq.2 ?_) (by positivity)
    exact (abs_eval_neg_one_le_eval_one hd n).trans (le_abs_self _)
  · exact (sonin_le_one hd n h hx.2).trans_eq (sonin_one d n)

/-- A bound for `P_n` and for `√(1 - x²) P_n'` from a bound for Sonin's function. -/
lemma bounds_of_sonin_le (d : ℕ) {n : ℕ} (hn : 1 ≤ n) {x M : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (h : sonin d n x ≤ n * (n + d) * M ^ 2) :
    |(jacobiPoly d n).eval x| ≤ |M| ∧
      (1 - x ^ 2) * (jacobiPoly d n).derivative.eval x ^ 2 ≤ n * (n + d) * M ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK : (0 : ℝ) < n * (n + d) := by positivity
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h2 := mul_nonneg h1 (sq_nonneg ((jacobiPoly d n).derivative.eval x))
  have h3 := mul_nonneg hK.le (sq_nonneg ((jacobiPoly d n).eval x))
  rw [sonin] at h
  exact ⟨sq_le_sq.1 (le_of_mul_le_mul_left (by linarith) hK), by linarith⟩

/-- `P_n` attains the maximum of its absolute value on `[-1, 1]` at `1`. -/
theorem abs_eval_jacobiPoly_le_eval_one (hd : 1 ≤ d) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |(jacobiPoly d n).eval x| ≤ (jacobiPoly d n).eval 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [jacobiPoly]
  exact (bounds_of_sonin_le d hn hx (sonin_le hd n hx)).1.trans_eq
    (abs_of_pos (eval_one_jacobiPoly_pos d n))

/-- On `[-1, -1/d]` the maximum of `|P_n|` is attained at `-1`. -/
theorem abs_eval_jacobiPoly_le_abs_eval_neg_one (hd : 1 ≤ d) (n : ℕ) {x : ℝ} (hx : -1 ≤ x)
    (hx' : x ≤ -1 / d) : |(jacobiPoly d n).eval x| ≤ |(jacobiPoly d n).eval (-1)| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [jacobiPoly]
  have h1 : x ≤ 1 := hx'.trans ((div_nonpos_of_nonpos_of_nonneg (by norm_num)
    d.cast_nonneg).trans zero_le_one)
  exact (bounds_of_sonin_le d hn ⟨hx, h1⟩
    ((sonin_le_neg_one hd n hx hx').trans_eq (sonin_neg_one d n))).1

end HarmonicEnsemble
