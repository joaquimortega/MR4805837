/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Sphere.Dimension

/-!
# The dimension of the space of spherical harmonics

Section 1.3 of the paper: `h_ℓ = dim ℋ_ℓ = (2ℓ+d-1)/(ℓ+d-1) binom(ℓ+d-1, ℓ)` and
`h_ℓ ∼ (2 / Γ(d)) ℓ^{d-1}`. The formula is obtained from `h_ℓ = π_ℓ - π_{ℓ-1}` and the formula for
`π_L`.
-/

public section

open MeasureTheory Set Filter Topology Module Polynomial

namespace HarmonicEnsemble

variable {d : ℕ}

/-- The dimension of the space of spherical harmonics of degree `ℓ`. For `d = 1`, `ℓ = 0` the
formula has no meaning. -/
theorem finrank_harmonicSpace_eq (hd : 1 ≤ d) (l : ℕ) (h : 2 ≤ d + l) :
    (finrank ℂ (harmonicSpace d l) : ℝ) =
      (2 * l + d - 1) / (l + d - 1) * ((l + d - 1).choose l : ℝ) := by
  cases l with
  | zero =>
    have h0 : finrank ℂ (harmonicSpace d 0) = 1 := by
      have := dimPoly_eq_sum hd 0
      rw [dimPoly_zero, Finset.sum_range_one] at this
      exact this.symm
    have : (d : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
      linarith
    simp [h0, this]
  | succ m =>
    have h1 := dimPoly_eq_sum hd (m + 1)
    rw [Finset.sum_range_succ, ← dimPoly_eq_sum hd m] at h1
    have h2 : (finrank ℂ (harmonicSpace d (m + 1)) : ℝ) = dimPoly d (m + 1) - dimPoly d m := by
      rw [h1]
      push_cast
      ring
    have e1 : d + (m + 1) - 1 = d + m := by omega
    have e2 : m + 1 + d - 1 = d + m := by omega
    have h3 := Nat.add_one_mul_choose_eq (d + m - 1) m
    rw [show d + m - 1 + 1 = d + m by omega] at h3
    have h4 : ((d + m).choose (m + 1) : ℝ) =
        (d + m) * (d + m - 1).choose m / (m + 1) := by
      rw [eq_div_iff (by positivity)]
      exact_mod_cast h3.symm
    rw [h2, dimPoly_eq hd, dimPoly_eq hd, e1, e2, h4]
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have : (d : ℝ) ≠ 0 := by positivity
    have : (m : ℝ) + 1 + d - 1 ≠ 0 := by
      have : (0 : ℝ) < m + 1 + d - 1 := by linarith
      positivity
    push_cast
    field_simp
    ring

/-- `h_ℓ = (2 / Γ(d)) ℓ^{d-1} + o(ℓ^{d-1})`. -/
theorem tendsto_finrank_harmonicSpace (hd : 1 ≤ d) :
    Tendsto (fun l : ℕ ↦ (finrank ℂ (harmonicSpace d l) : ℝ) / (l : ℝ) ^ (d - 1)) atTop
      (𝓝 (2 / Real.Gamma d)) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have h0 : ∀ a : ℝ, Tendsto (fun l : ℕ ↦ a / (l : ℝ)) atTop (𝓝 0) :=
    fun a ↦ tendsto_const_div_atTop_nhds_zero_nat a
  have h1 : Tendsto (fun l : ℕ ↦ (2 + (e : ℝ) / l) / (1 + (e : ℝ) / l)) atTop
      (𝓝 ((2 + 0) / (1 + 0))) :=
    ((h0 _).const_add 2).div ((h0 _).const_add 1) (by norm_num)
  have h2 : Tendsto (fun l : ℕ ↦ ∏ i ∈ Finset.range e, (1 + (1 + (i : ℝ)) / l)) atTop
      (𝓝 (∏ _i ∈ Finset.range e, (1 + 0))) :=
    tendsto_finsetProd _ fun i _ ↦ (h0 _).const_add 1
  have h3 := h1.mul (h2.div_const (e.factorial : ℝ))
  have h4 : (2 + 0) / (1 + 0) * ((∏ _i ∈ Finset.range e, (1 + (0 : ℝ))) / e.factorial) =
      2 / Real.Gamma ((e + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add_one, Real.Gamma_nat_eq_factorial]
    simp only [add_zero, div_one, Finset.prod_const_one, mul_one_div]
  rw [h4] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with l hl
  have hl' : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hl
  have hp : ∏ i ∈ Finset.range e, (1 + (1 + (i : ℝ)) / l) =
      (∏ i ∈ Finset.range e, ((l : ℝ) + 1 + i)) / (l : ℝ) ^ e := by
    have : (l : ℝ) ^ e = ∏ _i ∈ Finset.range e, (l : ℝ) := by simp
    rw [this, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    field_simp
    ring
  have hc : ∏ i ∈ Finset.range e, ((l : ℝ) + 1 + i) = e.factorial * (e + l).choose l := by
    have h : (l + 1).ascFactorial e = e.factorial * (e + l).choose l := by
      rw [Nat.ascFactorial_eq_factorial_mul_choose, add_comm l e, Nat.choose_symm_add]
    rw [Nat.ascFactorial_eq_prod_range] at h
    exact_mod_cast h
  rw [finrank_harmonicSpace_eq hd l (by omega), hp, hc, show l + (e + 1) - 1 = e + l by omega,
    Nat.add_sub_cancel]
  have : (l : ℝ) + e ≠ 0 := by positivity
  have : (l : ℝ) + ((e : ℝ) + 1) - 1 ≠ 0 := by
    rwa [show (l : ℝ) + ((e : ℝ) + 1) - 1 = l + e by ring]
  push_cast
  field_simp
  ring

end HarmonicEnsemble
