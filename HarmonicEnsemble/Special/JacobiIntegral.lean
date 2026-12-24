/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Kernel.Reproducing
public import HarmonicEnsemble.Zonal
public import HarmonicEnsemble.Special.Gamma
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Saalschutz
public import TauCeti.RingTheory.Polynomial.Jacobi.Derivative
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Integrals of products of Jacobi polynomials

The integral of [14, p. 288] of the tables, used in Lemma 2 and in Remark 3 of the paper: one factor
is expanded at `t = 1` and the other one is integrated with the formula of Saalschütz. Lemma 2
follows.
-/

public section

open MeasureTheory Set Filter Topology Polynomial

namespace HarmonicEnsemble

variable {d : ℕ}

/-- A terminating hypergeometric series is a finite sum. -/
theorem genHypergeometric_neg_natCast (n : ℕ) (a b : List ℝ) (z : ℝ) :
    genHypergeometric (-(n : ℝ) :: a) b z = ∑ k ∈ Finset.range (n + 1),
      ((-(n : ℝ) :: a).map fun x ↦ (ascPochhammer ℝ k).eval x).prod /
        (b.map fun x ↦ (ascPochhammer ℝ k).eval x).prod * z ^ k / k.factorial := by
  refine tsum_eq_sum fun k hk ↦ ?_
  have hnk : n < k := by
    rw [Finset.mem_range] at hk
    omega
  simp [ascPochhammer_eval_neg_natCast_of_lt hnk]


/-- The Taylor coefficient of a Jacobi polynomial at `1`, in hypergeometric form. -/
private theorem taylor_one_coeff_jacobi {α : ℝ} (hα : -1 < α) (β : ℝ) {n k : ℕ} (hk : k ≤ n) :
    (taylor 1 (jacobi α β n)).coeff k = (jacobi α β n).eval 1 *
      ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (n + α + β + 1) /
        ((ascPochhammer ℝ k).eval (α + 1) * k.factorial)) * (-(1 / 2)) ^ k := by
  have hh : hasseDeriv k (jacobi α β n) =
      ((1 : ℚ) / k.factorial) • derivative^[k] (jacobi α β n) := by
    rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      one_div_mul_cancel (by positivity), one_smul]
  have hsplit : (ascPochhammer ℝ n).eval (α + 1) =
      (ascPochhammer ℝ k).eval (α + 1) * (ascPochhammer ℝ (n - k)).eval (α + k + 1) := by
    conv_lhs => rw [← Nat.add_sub_cancel' hk, TauCeti.ascPochhammer_add_eval, add_right_comm]
  have hneg : (ascPochhammer ℝ k).eval (-(n : ℝ)) =
      (-1) ^ k * (n.factorial / (n - k).factorial) := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
      ← Nat.factorial_mul_descFactorial hk, Nat.cast_mul,
      mul_div_cancel_left₀ _ (by positivity)]
  have h0 : (ascPochhammer ℝ k).eval (α + 1) ≠ 0 :=
    (ascPochhammer_pos k (α + 1) (by linarith)).ne'
  rw [taylor_coeff, hh, iterate_derivative_jacobi α β hk, eval_smul, eval_smul, eval_mul, eval_C,
    eval_one_jacobi_eq_div, eval_one_jacobi_eq_div]
  simp only [← eval_eq_smeval, Rat.smul_def]
  rw [hsplit, hneg]
  push_cast
  rw [show (-(1 / 2) : ℝ) ^ k = (-1) ^ k / 2 ^ k by rw [← div_pow, neg_div]]
  have h1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  field_simp
  rw [h1]
  ring

/-- The expansion of a Jacobi polynomial in powers of `(1 - X) / 2`. -/
theorem jacobi_eq_sum {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) :
    jacobi α β n = C ((jacobi α β n).eval 1) * ∑ k ∈ Finset.range (n + 1),
      C ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (n + α + β + 1) /
        ((ascPochhammer ℝ k).eval (α + 1) * k.factorial)) * (C (1 / 2) * (1 - X)) ^ k := by
  have hdeg : (taylor 1 (jacobi α β n)).natDegree < n + 1 := by
    rw [natDegree_taylor]
    exact Nat.lt_succ_of_le (natDegree_jacobi_le α β n)
  conv_lhs => rw [← sum_taylor_eq (jacobi α β n) 1]
  rw [sum_over_range' _ (by simp) (n + 1) hdeg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [taylor_one_coeff_jacobi hα β (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
  have e : (C (1 / 2) * (1 - X) : ℝ[X]) = C (-(1 / 2)) * (X - C 1) := by
    rw [map_neg, map_one]
    ring
  rw [e, mul_pow, ← C_pow, C_mul, C_mul, mul_assoc, mul_assoc]


/-- The expansion of a Jacobi polynomial at `t = 1`. -/
private theorem eval_jacobi_eq_sum {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) (t : ℝ) :
    (jacobi α β n).eval t = (jacobi α β n).eval 1 * ∑ k ∈ Finset.range (n + 1),
      (ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (n + α + β + 1) /
        ((ascPochhammer ℝ k).eval (α + 1) * k.factorial) * ((1 - t) / 2) ^ k := by
  conv_lhs => rw [jacobi_eq_sum hα β n]
  rw [eval_mul, eval_C, eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_mul, eval_C, eval_sub, eval_one, eval_X]
  ring


/-- Integrability of the Jacobi weight times a continuous function. -/
private theorem integrableOn_weight_mul {ρ β : ℝ} (hρ : -1 < ρ) (hβ : -1 < β) {g : ℝ → ℝ}
    (hg : Continuous g) :
    IntegrableOn (fun t ↦ (1 - t) ^ ρ * (1 + t) ^ β * g t) (Ioo (-1) 1) :=
  (integrableOn_jacobiWeight_iff.2 ⟨hρ, hβ⟩).mul_continuousOn_of_subset hg.continuousOn
    measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self

/-- Expansion at `t = 1` of one factor of an integral against a Jacobi weight. -/
private theorem integral_weight_mul_jacobi_mul {γ ρ β : ℝ} (hγ : -1 < γ) (hρ : -1 < ρ)
    (hβ : -1 < β) (δ : ℝ) (m : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ t in Ioo (-1 : ℝ) 1, (1 - t) ^ ρ * (1 + t) ^ β * ((jacobi γ δ m).eval t * g t) =
      (jacobi γ δ m).eval 1 * ∑ k ∈ Finset.range (m + 1),
        (ascPochhammer ℝ k).eval (-(m : ℝ)) * (ascPochhammer ℝ k).eval (m + γ + δ + 1) /
          ((ascPochhammer ℝ k).eval (γ + 1) * k.factorial * 2 ^ k) *
        ∫ t in Ioo (-1 : ℝ) 1, (1 - t) ^ (ρ + k) * (1 + t) ^ β * g t := by
  set c : ℕ → ℝ := fun k ↦
    (ascPochhammer ℝ k).eval (-(m : ℝ)) * (ascPochhammer ℝ k).eval (m + γ + δ + 1) /
      ((ascPochhammer ℝ k).eval (γ + 1) * k.factorial * 2 ^ k) with hc
  have key : EqOn (fun t ↦ (1 - t) ^ ρ * (1 + t) ^ β * ((jacobi γ δ m).eval t * g t))
      (fun t ↦ (jacobi γ δ m).eval 1 * ∑ k ∈ Finset.range (m + 1),
        c k * ((1 - t) ^ (ρ + k) * (1 + t) ^ β * g t)) (Ioo (-1) 1) := by
    intro t ht
    have h1 : 1 - t ≠ 0 := by linarith [ht.2]
    have h2 : (1 - t) ^ ρ * (1 + t) ^ β * (((jacobi γ δ m).eval 1 * ∑ k ∈ Finset.range (m + 1),
          (ascPochhammer ℝ k).eval (-(m : ℝ)) * (ascPochhammer ℝ k).eval (m + γ + δ + 1) /
            ((ascPochhammer ℝ k).eval (γ + 1) * k.factorial) * ((1 - t) / 2) ^ k) * g t) =
        (jacobi γ δ m).eval 1 * ∑ k ∈ Finset.range (m + 1),
          c k * ((1 - t) ^ (ρ + k) * (1 + t) ^ β * g t) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [hc]
      rw [Real.rpow_add_natCast h1, div_pow]
      ring
    rw [← eval_jacobi_eq_sum hγ] at h2
    exact h2
  rw [setIntegral_congr_fun measurableSet_Ioo key, integral_const_mul, integral_finsetSum]
  · simp only [integral_const_mul]
    rfl
  · intro k _
    have hk : -1 < ρ + k := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact (integrableOn_weight_mul hk hβ hg).const_mul _

/-- The Beta integral with a shifted exponent. -/
private theorem beta_add_natCast {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    ProbabilityTheory.beta (a + k) b = ProbabilityTheory.beta a b *
      ((ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval (a + b)) := by
  have h1 := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  have h2 := (ascPochhammer_pos k (a + b) (add_pos ha hb)).ne'
  rw [ProbabilityTheory.beta, ProbabilityTheory.beta, add_right_comm a,
    Gamma_add_natCast (Real.ne_neg_natCast_of_pos ha),
    Gamma_add_natCast (Real.ne_neg_natCast_of_pos (add_pos ha hb))]
  field_simp

/-- The Saalschützian `₃F₂(1)` of the integral of a Jacobi polynomial. -/
private theorem sum_saalschutz_jacobi {α β ρ : ℝ} (hα : -1 < α) (hρ : -1 < ρ) (hβ : -1 < β)
    (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (n + α + β + 1) /
          ((ascPochhammer ℝ k).eval (α + 1) * k.factorial) *
            ((ascPochhammer ℝ k).eval (ρ + 1) / (ascPochhammer ℝ k).eval (ρ + β + 2)) =
      (ascPochhammer ℝ n).eval (α - ρ) * (ascPochhammer ℝ n).eval (β + 1) /
        ((ascPochhammer ℝ n).eval (α + 1) * (ascPochhammer ℝ n).eval (ρ + β + 2)) := by
  have h := List.terminatingSum_saalschutz n (n + α + β + 1) (ρ + 1) (α + 1) (ρ + β + 2)
    (by ring) (ascPochhammer_pos n (α + 1) (by linarith)).ne'
    (ascPochhammer_pos n (ρ + β + 2) (by linarith)).ne'
  have r1 : (ascPochhammer ℝ n).eval (α + 1 - (n + α + β + 1)) =
      (-1) ^ n * (ascPochhammer ℝ n).eval (β + 1) := by
    rw [show α + 1 - (n + α + β + 1) = -(β + 1) - n + 1 by ring,
      TauCeti.ascPochhammer_eval_neg_sub_add_one]
  have r2 : (ascPochhammer ℝ n).eval (α + 1 - (n + α + β + 1) - (ρ + 1)) =
      (-1) ^ n * (ascPochhammer ℝ n).eval (ρ + β + 2) := by
    rw [show α + 1 - (n + α + β + 1) - (ρ + 1) = -(ρ + β + 2) - n + 1 by ring,
      TauCeti.ascPochhammer_eval_neg_sub_add_one]
  rw [r1, r2, show α + 1 - (ρ + 1) = α - ρ by ring, List.terminatingSum_def] at h
  have h1 : ((-1 : ℝ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have e : (ascPochhammer ℝ n).eval (α - ρ) * (ascPochhammer ℝ n).eval (β + 1) /
        ((ascPochhammer ℝ n).eval (α + 1) * (ascPochhammer ℝ n).eval (ρ + β + 2)) =
      (-1) ^ n * (ascPochhammer ℝ n).eval (β + 1) * (ascPochhammer ℝ n).eval (α - ρ) /
        ((ascPochhammer ℝ n).eval (α + 1) * ((-1) ^ n * (ascPochhammer ℝ n).eval (ρ + β + 2))) := by
    rw [mul_left_comm ((ascPochhammer ℝ n).eval (α + 1)), mul_assoc ((-1 : ℝ) ^ n),
      mul_div_mul_left _ _ h1, mul_comm ((ascPochhammer ℝ n).eval (α - ρ))]
  rw [e, ← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  ring

/-- `∫ (1-t)^ρ (1+t)^β P_n^{(α,β)}(t) dt`. -/
theorem integral_one_sub_rpow_mul_jacobi {α β ρ : ℝ} (hα : -1 < α) (hρ : -1 < ρ) (hβ : -1 < β)
    (n : ℕ) :
    ∫ t in Ioo (-1 : ℝ) 1, (1 - t) ^ ρ * (1 + t) ^ β * (jacobi α β n).eval t =
      2 ^ (β + ρ + 1) * Real.Gamma (ρ + 1) * Real.Gamma (β + n + 1) /
        (n.factorial * Real.Gamma (β + ρ + n + 2)) * (ascPochhammer ℝ n).eval (α - ρ) := by
  have h := integral_weight_mul_jacobi_mul hα hρ hβ β n (g := fun _ ↦ 1) continuous_const
  simp only [mul_one] at h
  rw [h]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (n + α + β + 1) /
          ((ascPochhammer ℝ k).eval (α + 1) * k.factorial * 2 ^ k) *
        (∫ t in Ioo (-1 : ℝ) 1, (1 - t) ^ (ρ + k) * (1 + t) ^ β) =
      2 ^ (ρ + β + 1) * ProbabilityTheory.beta (ρ + 1) (β + 1) *
        ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (n + α + β + 1) /
          ((ascPochhammer ℝ k).eval (α + 1) * k.factorial) *
            ((ascPochhammer ℝ k).eval (ρ + 1) / (ascPochhammer ℝ k).eval (ρ + β + 2))) := by
    intro k _
    have hk : -1 < ρ + k := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [integral_jacobiWeight hk hβ, show ρ + k + β + 1 = ρ + β + 1 + k by ring,
      Real.rpow_add_natCast two_ne_zero, add_right_comm ρ (k : ℝ),
      beta_add_natCast (by linarith) (by linarith),
      show ρ + 1 + (β + 1) = ρ + β + 2 by ring]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_saalschutz_jacobi hα hρ hβ,
    eval_one_jacobi_eq_div, ProbabilityTheory.beta, show ρ + 1 + (β + 1) = ρ + β + 2 by ring,
    show β + n + 1 = β + 1 + n by ring, show β + ρ + n + 2 = ρ + β + 2 + n by ring,
    show β + ρ + 1 = ρ + β + 1 by ring,
    Gamma_add_natCast (Real.ne_neg_natCast_of_pos (by linarith : (0 : ℝ) < β + 1)),
    Gamma_add_natCast (Real.ne_neg_natCast_of_pos (by linarith : (0 : ℝ) < ρ + β + 2))]
  have h1 := (ascPochhammer_pos n (α + 1) (by linarith)).ne'
  have h2 := (ascPochhammer_pos n (ρ + β + 2) (by linarith)).ne'
  have h3 := (Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < ρ + β + 2)).ne'
  field_simp


/-- `∫ (1-t)^ρ (1+t)^β P_m^{(γ,δ)}(t) P_n^{(α,β)}(t) dt` as a finite sum. -/
theorem integral_one_sub_rpow_mul_jacobi_mul_jacobi (δ : ℝ) {α β γ ρ : ℝ} (hα : -1 < α)
    (hρ : -1 < ρ) (hβ : -1 < β) (hγ : -1 < γ) (m n : ℕ) :
    ∫ t in Ioo (-1 : ℝ) 1, (1 - t) ^ ρ * (1 + t) ^ β *
        ((jacobi γ δ m).eval t * (jacobi α β n).eval t) =
      (jacobi γ δ m).eval 1 * ∑ k ∈ Finset.range (m + 1),
        (ascPochhammer ℝ k).eval (-(m : ℝ)) * (ascPochhammer ℝ k).eval (m + γ + δ + 1) /
          ((ascPochhammer ℝ k).eval (γ + 1) * k.factorial * 2 ^ k) *
        (2 ^ (β + (ρ + k) + 1) * Real.Gamma (ρ + k + 1) * Real.Gamma (β + n + 1) /
          (n.factorial * Real.Gamma (β + (ρ + k) + n + 2)) *
            (ascPochhammer ℝ n).eval (α - (ρ + k))) := by
  rw [integral_weight_mul_jacobi_mul hγ hρ hβ δ m (g := fun t ↦ (jacobi α β n).eval t)
    (jacobi α β n).continuous]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : -1 < ρ + k := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [integral_one_sub_rpow_mul_jacobi hα hk hβ]


/-- `(x - k)_L = (x)_L (1 - x)_k / (1 - x - L)_k` for `x > 0` and `k ≤ L`. -/
private theorem ascPochhammer_eval_sub_natCast {x : ℝ} (hx : 0 < x) {k L : ℕ} (hk : k ≤ L) :
    (ascPochhammer ℝ L).eval (x - k) = (ascPochhammer ℝ L).eval x *
      (ascPochhammer ℝ k).eval (1 - x) / (ascPochhammer ℝ k).eval (1 - x - L) := by
  have h1 := TauCeti.ascPochhammer_add_eval (x - k) k L
  rw [add_comm k L, TauCeti.ascPochhammer_add_eval (x - k) L k, sub_add_cancel] at h1
  have r1 : (ascPochhammer ℝ k).eval (x - k) = (-1) ^ k * (ascPochhammer ℝ k).eval (1 - x) := by
    rw [show x - k = -(1 - x) - k + 1 by ring, TauCeti.ascPochhammer_eval_neg_sub_add_one]
  have r2 : (ascPochhammer ℝ k).eval (x - k + L) =
      (-1) ^ k * (ascPochhammer ℝ k).eval (1 - x - L) := by
    rw [show x - k + L = -(1 - x - L) - k + 1 by ring,
      TauCeti.ascPochhammer_eval_neg_sub_add_one]
  have hpos : 0 < (ascPochhammer ℝ k).eval (x - k + L) := by
    refine ascPochhammer_pos k _ ?_
    have : (k : ℝ) ≤ L := Nat.cast_le.2 hk
    linarith
  rw [r2] at hpos
  rw [eq_div_iff (right_ne_zero_of_mul hpos.ne')]
  rw [r1, r2] at h1
  refine mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)) ?_
  linear_combination h1

/-- **Lemma 2**, second equality, without the factor `ω_{d-1} / (2^{s/2} ω_d)`. It holds for
`-2 < s < d`. -/
theorem integral_jacobiPoly_sq (hd : 1 ≤ d) (L : ℕ) {s : ℝ} (hs : -2 < s) (hsd : s < d) :
    ∫ t in Ioo (-1 : ℝ) 1, (jacobiPoly d L).eval t ^ 2 * (1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) *
        (1 + t) ^ ((d : ℝ) / 2 - 1) =
      2 ^ (d - 1 - s / 2) * constL s d L * Real.Gamma ((d - s) / 2) /
        (Real.Gamma (1 + (d : ℝ) / 2) * Real.Gamma (1 + s / 2)) * hypF d L s := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hds : 0 < ((d : ℝ) - s) / 2 := by linarith
  have hds' : 0 < (d : ℝ) - s / 2 + L := by linarith
  have hs2 : 0 < 1 + s / 2 := by linarith
  have hreorder : ∀ t : ℝ, (jacobiPoly d L).eval t ^ 2 * (1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) *
      (1 + t) ^ ((d : ℝ) / 2 - 1) = (1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) *
        (1 + t) ^ ((d : ℝ) / 2 - 1) * ((jacobiPoly d L).eval t * (jacobiPoly d L).eval t) :=
    fun t ↦ by ring
  simp only [hreorder]
  unfold jacobiPoly hypF
  rw [integral_one_sub_rpow_mul_jacobi_mul_jacobi ((d : ℝ) / 2 - 1) (by linarith) (by linarith)
    (by linarith) (by linarith), genHypergeometric_neg_natCast, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkL : k ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have e1 : (L : ℝ) + (d : ℝ) / 2 + ((d : ℝ) / 2 - 1) + 1 = d + L := by ring
  have e2 : (d : ℝ) / 2 - 1 + ((d : ℝ) / 2 - 1 - s / 2 + k) + 1 = d - 1 - s / 2 + k := by ring
  have e3 : (d : ℝ) / 2 - 1 - s / 2 + k + 1 = (d - s) / 2 + k := by ring
  have e4 : (d : ℝ) / 2 - 1 + L + 1 = L + d / 2 := by ring
  have e5 : (d : ℝ) / 2 - 1 + ((d : ℝ) / 2 - 1 - s / 2 + k) + L + 2 = d - s / 2 + L + k := by ring
  have e6 : (d : ℝ) / 2 - ((d : ℝ) / 2 - 1 - s / 2 + k) = 1 + s / 2 - k := by ring
  rw [e1, e2, e3, e4, e5, e6, Real.rpow_add_natCast two_ne_zero,
    Gamma_add_natCast (Real.ne_neg_natCast_of_pos hds),
    Gamma_add_natCast (Real.ne_neg_natCast_of_pos hds'),
    ascPochhammer_eval_sub_natCast hs2 hkL, show 1 - (1 + s / 2) = -s / 2 by ring]
  have eP : (jacobi ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) L).eval 1 =
      Real.Gamma (L + d / 2 + 1) / (Real.Gamma (1 + d / 2) * L.factorial) := by
    rw [← jacobiPoly, eval_one_jacobiPoly_eq, Real.Gamma_nat_eq_factorial, add_comm (1 : ℝ),
      mul_comm]
  have ex : (ascPochhammer ℝ L).eval (1 + s / 2) =
      Real.Gamma (L + s / 2 + 1) / Real.Gamma (1 + s / 2) := by
    rw [show (L : ℝ) + s / 2 + 1 = 1 + s / 2 + L by ring,
      Gamma_add_natCast (Real.ne_neg_natCast_of_pos hs2),
      mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hs2).ne']
  rw [eP, ex, constL, Real.Gamma_nat_eq_factorial,
    show (L : ℝ) - s / 2 + d = d - s / 2 + L by ring]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_pow]
  -- only `2 ^ k` cancels; all the other factors are the same on the two sides
  have hQ : (2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)
  generalize (2 : ℝ) ^ k = Q at hQ ⊢
  generalize (2 : ℝ) ^ ((d : ℝ) - 1 - s / 2) = P
  simp only [div_eq_mul_inv, mul_inv, sq]
  linear_combination (P * Real.Gamma ((L : ℝ) + d * 2⁻¹) * Real.Gamma ((L : ℝ) + d * 2⁻¹ + 1) *
    Real.Gamma ((L : ℝ) + s * 2⁻¹ + 1) * Real.Gamma (((d : ℝ) - s) * 2⁻¹) *
    (ascPochhammer ℝ k).eval (-(L : ℝ)) * (ascPochhammer ℝ k).eval ((d : ℝ) + L) *
    (ascPochhammer ℝ k).eval (((d : ℝ) - s) * 2⁻¹) * (ascPochhammer ℝ k).eval (-s * 2⁻¹) *
    (L.factorial : ℝ)⁻¹ * (L.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ *
    (Real.Gamma ((d : ℝ) - s * 2⁻¹ + L))⁻¹ * (Real.Gamma (1 + s * 2⁻¹))⁻¹ *
    (Real.Gamma (1 + (d : ℝ) * 2⁻¹))⁻¹ * ((ascPochhammer ℝ k).eval ((d : ℝ) * 2⁻¹ + 1))⁻¹ *
    ((ascPochhammer ℝ k).eval ((d : ℝ) - s * 2⁻¹ + L))⁻¹ *
    ((ascPochhammer ℝ k).eval (-s * 2⁻¹ - (L : ℝ)))⁻¹) * hQ

/-- The integrand of the `s`-energy times the weight of Lemma 1: on `(-1, 1)`,
`(2 - 2t)^{-s/2} (1 - t²)^{d/2-1} = 2^{-s/2} (1 - t)^{d/2-1-s/2} (1 + t)^{d/2-1}`. -/
theorem two_sub_two_mul_rpow_mul_weight (d : ℕ) (s : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    (2 - 2 * t) ^ (-s / 2) * (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1) =
      2 ^ (-s / 2) * ((1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) * (1 + t) ^ ((d : ℝ) / 2 - 1)) := by
  have h1 : 0 < 1 - t := by linarith [ht.2]
  have h2 : 0 < 1 + t := by linarith [ht.1]
  have hsplit : (1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) =
      (1 - t) ^ ((d : ℝ) / 2 - 1) * (1 - t) ^ (-s / 2) := by
    rw [← Real.rpow_add h1]
    ring_nf
  rw [show 2 - 2 * t = 2 * (1 - t) by ring, Real.mul_rpow zero_le_two h1.le,
    show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, Real.mul_rpow h1.le h2.le, hsplit]
  ring

/-- **Lemma 2**, first equality. -/
theorem integral_jacobiPoly_sq_div_dist (hd : 1 ≤ d) (L : ℕ) (s : ℝ) (v : Sph d) :
    ∫ x, (jacobiPoly d L).eval (sphInner x v) ^ 2 / dist x v ^ s ∂normSurface d =
      sphereArea (d - 1) / (2 ^ (s / 2) * sphereArea d) * ∫ t in Ioo (-1 : ℝ) 1,
        (jacobiPoly d L).eval t ^ 2 * (1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) *
          (1 + t) ^ ((d : ℝ) / 2 - 1) := by
  set g : ℝ → ℝ := fun t ↦ (jacobiPoly d L).eval t ^ 2 * (2 - 2 * t) ^ (-s / 2) with hg
  have hgm : Measurable g :=
    ((jacobiPoly d L).continuous.measurable.pow_const 2).mul (by fun_prop)
  have e1 : ∀ x : Sph d, (jacobiPoly d L).eval (sphInner x v) ^ 2 / dist x v ^ s =
      g (sphInner x v) := fun x ↦ by rw [div_eq_mul_inv, inv_dist_rpow_eq]
  have e2 : EqOn (fun t ↦ g t * (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1))
      (fun t ↦ (2 ^ (s / 2))⁻¹ * ((jacobiPoly d L).eval t ^ 2 *
        (1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) * (1 + t) ^ ((d : ℝ) / 2 - 1))) (Ioo (-1) 1) := by
    intro t ht
    simp only [hg]
    rw [mul_assoc, two_sub_two_mul_rpow_mul_weight d s ht, neg_div, Real.rpow_neg zero_le_two]
    ring
  simp only [e1]
  rw [integral_sphInner hd v hgm, setIntegral_congr_fun measurableSet_Ioo e2, integral_const_mul]
  ring


/-- **Lemma 2.** The integral of `P_L^{(1+λ,λ)}(⟨x, 𝐧⟩)² / ‖x - 𝐧‖^s`; any point can be `𝐧`. -/
theorem lemma2 (hd : 1 ≤ d) (L : ℕ) {s : ℝ} (hs : -2 < s) (hsd : s < d) (v : Sph d) :
    ∫ x, (jacobiPoly d L).eval (sphInner x v) ^ 2 / dist x v ^ s ∂normSurface d =
      2 ^ (d - 1 - s) * sphereArea (d - 1) * constL s d L * Real.Gamma ((d - s) / 2) /
        (sphereArea d * Real.Gamma (1 + (d : ℝ) / 2) * Real.Gamma (1 + s / 2)) *
          hypF d L s := by
  rw [integral_jacobiPoly_sq_div_dist hd, integral_jacobiPoly_sq hd L hs hsd]
  have e : (2 : ℝ) ^ ((d : ℝ) - 1 - s) = 2 ^ ((d : ℝ) - 1 - s / 2) * (2 ^ (s / 2))⁻¹ := by
    rw [← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos]
    ring_nf
  rw [e]
  ring


end HarmonicEnsemble
