/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Special.JacobiIntegral
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The formulas of Mehler–Heine

Formula (3) of the paper. The first one is proved for all the Jacobi polynomials, with the expansion
at `t = 1`; the second one follows by the symmetry `P_n^{(α,β)}(-t) = (-1)^n P_n^{(β,α)}(t)`. The
factor `(-1)^L` is missing in the paper.

## Implementation notes

* The paper quotes (3) (Szegő, Theorem 8.1.1). The proof is the termwise limit in the expansion at
  `t = 1`, by dominated convergence with values in `C(closedBall 0 R, ℂ)`.
* NOTEBOOK: the second formula of (3) needs the factor `(-1)^L`.
-/

public section

open Set Filter Topology Polynomial

namespace HarmonicEnsemble

/-- The entire function `(z/2)^{-ν} J_ν(z) = ∑ (-1)^k (z/2)^{2k} / (k! Γ(ν+k+1))`. -/
@[expose] noncomputable def besselEntire (ν : ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (-1) ^ k * (z / 2) ^ (2 * k) / (k.factorial * (Real.Gamma (ν + k + 1) : ℂ))

/-- `besselEntire ν z` is `2^ν` times the entire Bessel function of Tau Ceti at `z²`. -/
private lemma besselEntire_eq (ν : ℝ) (z : ℂ) :
    besselEntire ν z = 2 ^ (ν : ℂ) * Complex.besselJEntire ν (z ^ 2) := by
  have h2 : (2 : ℂ) ^ (ν : ℂ) ≠ 0 := by simp [Complex.cpow_eq_zero_iff]
  rw [besselEntire, ← (Complex.hasSum_besselJEntire ν (z ^ 2)).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hΓ : Complex.Gamma ((ν : ℂ) + k + 1) = (Real.Gamma (ν + k + 1) : ℂ) := by
    rw [← Complex.Gamma_ofReal]
    push_cast
    rfl
  have hz : (-(z ^ 2) / 4) ^ k = (-1) ^ k * (z / 2) ^ (2 * k) := by
    rw [pow_mul, ← mul_pow]
    ring
  rw [hΓ, hz]
  field_simp

/-- `J_ν(z) = (z/2)^ν · besselEntire ν z`. -/
theorem besselJ_eq (ν : ℝ) (z : ℂ) :
    Complex.besselJ ν z = (z / 2) ^ (ν : ℂ) * besselEntire ν z := by
  have h : (z : ℂ) ^ (ν : ℂ) = 2 ^ (ν : ℂ) * (z / 2) ^ (ν : ℂ) := by
    rw [← Complex.ofNat_mul_cpow, mul_div_cancel₀ _ two_ne_zero]
  rw [Complex.besselJ_eq_cpow_mul_besselJEntire, besselEntire_eq, h]
  ring

/-- For `‖w‖ ≤ 1`: `‖sin w - w‖ ≤ ‖w‖³` and `‖sin w‖ ≤ 2 ‖w‖`. -/
private lemma norm_sin_le_two_mul {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.sin w - w‖ ≤ ‖w‖ ^ 3 ∧ ‖Complex.sin w‖ ≤ 2 * ‖w‖ := by
  have h := Complex.sin_bound hw
  have h0 : 0 ≤ ‖w‖ := norm_nonneg w
  have h5 : ‖w‖ ^ 5 ≤ ‖w‖ ^ 3 := pow_le_pow_of_le_one h0 hw (by norm_num)
  have h3 : ‖w‖ ^ 3 ≤ ‖w‖ := pow_le_of_le_one h0 hw (by norm_num)
  have h6 : ‖w ^ 3 / 6‖ = ‖w‖ ^ 3 / 6 := by simp
  have h1 : ‖Complex.sin w - w‖ ≤ ‖w‖ ^ 3 := by
    have : Complex.sin w - w = (Complex.sin w - (w - w ^ 3 / 6)) - w ^ 3 / 6 := by ring
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [h6]
    linarith [pow_nonneg h0 3]
  refine ⟨h1, ?_⟩
  have := norm_le_norm_add_norm_sub' (Complex.sin w) w
  linarith

/-- The series `∑ x^k / ((α+1)_k k!)` converges for `α > -1`. -/
private lemma summable_pow_div_ascPochhammer {α : ℝ} (hα : -1 < α) (x : ℝ) :
    Summable fun k : ℕ ↦ x ^ k / ((ascPochhammer ℝ k).eval (α + 1) * k.factorial) := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  have h : ∀ᶠ k : ℕ in atTop, 2 * |x| + 1 ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [h] with k hk
  have hx : 0 ≤ |x| := abs_nonneg x
  have hq : 0 < (α + 1 + k) * ((k : ℝ) + 1) := mul_pos (by linarith) (by positivity)
  have heq : x ^ (k + 1) / ((ascPochhammer ℝ (k + 1)).eval (α + 1) * (k + 1).factorial) =
      x / ((α + 1 + k) * ((k : ℝ) + 1)) *
        (x ^ k / ((ascPochhammer ℝ k).eval (α + 1) * k.factorial)) := by
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, pow_succ, div_mul_div_comm]
    push_cast
    ring
  rw [heq, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hq, div_le_iff₀ hq]
  have h1 : (k : ℝ) ≤ (α + 1 + k) * ((k : ℝ) + 1) := by
    have h2 : (k : ℝ) * 1 ≤ (α + 1 + k) * ((k : ℝ) + 1) :=
      mul_le_mul (by linarith) (by linarith) zero_le_one (by linarith)
    rwa [mul_one] at h2
  linarith

/-- `n^{-α} P_n^{(α,β)}(1) → 1 / Γ(α + 1)`. -/
private lemma tendsto_rpow_mul_eval_one {α : ℝ} (hα : -1 < α) (β : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-α) * (jacobi α β n).eval 1) atTop
      (𝓝 (Real.Gamma (α + 1))⁻¹) := by
  have hΓ : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h := (tendsto_Gamma_div (α + 1) 1).mul_const (Real.Gamma (α + 1))⁻¹
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : ∀ m : ℕ, α + 1 ≠ -(m : ℝ) := Real.ne_neg_natCast_of_pos (by linarith)
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hp : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hn' _).ne'
  rw [eval_one_jacobi_eq_div, show (n : ℝ) + (α + 1) = α + 1 + n by ring,
    Gamma_add_natCast hpos, Real.Gamma_nat_eq_factorial,
    show α + 1 - 1 = α by ring, Real.rpow_neg hn'.le]
  field_simp

/-- The term of degree `k` of the expansion of `n^{-α} P_n^{(α,β)}(cos (z/n))`, on the disc. -/
private noncomputable def mhTerm (α β R : ℝ) (n k : ℕ) : C(Metric.closedBall (0 : ℂ) R, ℂ) :=
  ((((n : ℝ) ^ (-α) * (jacobi α β n).eval 1) *
      (∏ i ∈ Finset.range k, (-(n : ℝ) + i) * ((n : ℝ) + α + β + 1 + i) / (n : ℝ) ^ 2) /
      ((ascPochhammer ℝ k).eval (α + 1) * k.factorial) : ℝ) : ℂ) •
    (⟨fun z ↦ (n : ℂ) * Complex.sin ((z : ℂ) / (2 * n)), by fun_prop⟩ :
      C(Metric.closedBall (0 : ℂ) R, ℂ)) ^ (2 * k)

/-- The value of `mhTerm` at a point of the disc. -/
private lemma mhTerm_apply (α β R : ℝ) (n k : ℕ) (z : Metric.closedBall (0 : ℂ) R) :
    mhTerm α β R n k z = ((((n : ℝ) ^ (-α) * (jacobi α β n).eval 1) *
      (∏ i ∈ Finset.range k, (-(n : ℝ) + i) * ((n : ℝ) + α + β + 1 + i) / (n : ℝ) ^ 2) /
      ((ascPochhammer ℝ k).eval (α + 1) * k.factorial) : ℝ) : ℂ) *
        ((n : ℂ) * Complex.sin ((z : ℂ) / (2 * n))) ^ (2 * k) := rfl

/-- The terms `mhTerm` of degree at most `n` add up to `n^{-α} P_n^{(α,β)}(cos (z/n))`. -/
private lemma sum_mhTerm {α : ℝ} (hα : -1 < α) (β R : ℝ) {n : ℕ} (hn : n ≠ 0)
    (z : Metric.closedBall (0 : ℂ) R) :
    ∑ k ∈ Finset.range (n + 1), mhTerm α β R n k z =
      ((n : ℝ) ^ (-α) : ℝ) * aeval (Complex.cos (z / n)) (jacobi α β n) := by
  have hcos : (1 / 2 : ℂ) * (1 - Complex.cos ((z : ℂ) / n)) =
      Complex.sin ((z : ℂ) / (2 * n)) ^ 2 := by
    have h : (z : ℂ) / n = 2 * ((z : ℂ) / (2 * n)) := by ring
    rw [h, Complex.cos_two_mul']
    linear_combination (-1 / 2 : ℂ) * Complex.sin_sq_add_cos_sq ((z : ℂ) / (2 * n))
  conv_rhs => rw [jacobi_eq_sum hα β n]
  rw [map_mul, map_sum, aeval_C, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h12 : (algebraMap ℝ ℂ) (1 / 2) = 1 / 2 := by simp
  rw [mhTerm_apply, map_mul, aeval_C, map_pow, map_mul, map_sub, map_one, aeval_X, aeval_C,
    h12, hcos, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, ← TauCeti.ascPochhammer_eval_eq_prod_range,
    ← TauCeti.ascPochhammer_eval_eq_prod_range,
    mul_pow, ← pow_mul, Complex.coe_algebraMap]
  push_cast
  field_simp
  rw [← pow_mul]

/-- The terms `mhTerm` of degree larger than `n` vanish. -/
private lemma mhTerm_eq_zero (α β R : ℝ) {n k : ℕ} (hk : n < k) : mhTerm α β R n k = 0 := by
  have h : ∏ i ∈ Finset.range k,
      (-(n : ℝ) + i) * ((n : ℝ) + α + β + 1 + i) / (n : ℝ) ^ 2 = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.2 hk) (by simp)
  simp [mhTerm, h]

/-- `(-n + i)(n + c + i) / n² → -1` as `n → ∞`. -/
private lemma tendsto_mhFactor (c : ℝ) (i : ℕ) :
    Tendsto (fun n : ℕ ↦ (-(n : ℝ) + i) * ((n : ℝ) + c + i) / (n : ℝ) ^ 2) atTop (𝓝 (-1)) := by
  have key (a : ℝ) : Tendsto (fun n : ℕ ↦ (a + (n : ℝ)) / n) atTop (𝓝 1) := by
    simpa using tendsto_add_mul_div_add_mul_atTop_nhds a 0 (1 : ℝ) one_ne_zero
  have h := ((key (-i)).mul (key (c + i))).neg
  rw [mul_one] at h
  refine h.congr fun n ↦ ?_
  ring

/-- `n sin (z / (2n)) → z/2` uniformly on a disc, and its modulus is eventually at most the radius.
-/
private lemma tendsto_mhSin (R : ℝ) :
    Tendsto (fun n : ℕ ↦ (⟨fun z ↦ (n : ℂ) * Complex.sin ((z : ℂ) / (2 * n)), by fun_prop⟩ :
      C(Metric.closedBall (0 : ℂ) R, ℂ))) atTop
      (𝓝 ⟨fun z ↦ (z : ℂ) / 2, by fun_prop⟩) ∧
    ∀ᶠ n : ℕ in atTop, ∀ z : Metric.closedBall (0 : ℂ) R,
      ‖(n : ℂ) * Complex.sin ((z : ℂ) / (2 * n))‖ ≤ |R| := by
  have hev : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ∧ |R| ≤ n :=
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop 0).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)
  have hw : ∀ n : ℕ, 0 < (n : ℝ) → |R| ≤ n → ∀ z : Metric.closedBall (0 : ℂ) R,
      ‖(z : ℂ) / (2 * n)‖ ≤ |R| / (2 * n) ∧ ‖(z : ℂ) / (2 * n)‖ ≤ 1 := by
    intro n hn hRn z
    have hz : ‖(z : ℂ)‖ ≤ |R| :=
      (mem_closedBall_zero_iff.1 z.property).trans (le_abs_self R)
    have h1 : ‖(z : ℂ) / (2 * n)‖ ≤ |R| / (2 * n) := by
      rw [norm_div, norm_mul, Complex.norm_two, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hz (by positivity)
    refine ⟨h1, h1.trans ?_⟩
    rw [div_le_one (by positivity)]
    linarith
  constructor
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (|R| ^ 3))
    filter_upwards [hev] with n hn
    refine (ContinuousMap.norm_le _ (by have := hn.1; positivity)).2 fun z ↦ ?_
    obtain ⟨h1, h2⟩ := hw n hn.1 hn.2 z
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; simp at hn)
    have h3 : (n : ℂ) * Complex.sin ((z : ℂ) / (2 * n)) - (z : ℂ) / 2 =
        n * (Complex.sin ((z : ℂ) / (2 * n)) - (z : ℂ) / (2 * n)) := by
      field_simp
    change ‖(n : ℂ) * Complex.sin ((z : ℂ) / (2 * n)) - (z : ℂ) / 2‖ ≤ _
    rw [h3, norm_mul, Complex.norm_natCast]
    have hn1 : (1 : ℝ) ≤ n := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at hn)
    calc (n : ℝ) * ‖Complex.sin ((z : ℂ) / (2 * n)) - (z : ℂ) / (2 * n)‖
        ≤ n * (|R| / (2 * n)) ^ 3 := by
          exact mul_le_mul_of_nonneg_left ((norm_sin_le_two_mul h2).1.trans
            (pow_le_pow_left₀ (norm_nonneg _) h1 3)) hn.1.le
      _ = |R| ^ 3 / n / (8 * n) := by
          have := hn.1.ne'
          field_simp
          ring
      _ ≤ |R| ^ 3 / n := div_le_self (by positivity) (by linarith)
  · filter_upwards [hev] with n hn z
    obtain ⟨h1, h2⟩ := hw n hn.1 hn.2 z
    rw [norm_mul, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left ((norm_sin_le_two_mul h2).2.trans
      (mul_le_mul_of_nonneg_left h1 zero_le_two)) hn.1.le).trans_eq ?_
    have := hn.1.ne'
    field_simp

/-- The product of the first `k` factors `(-n + i)(n + c + i) / n²` is at most `(2 + |c|)^k` in
absolute value. -/
private lemma abs_prod_mhFactor_le (c : ℝ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    |∏ i ∈ Finset.range k, (-(n : ℝ) + i) * ((n : ℝ) + c + i) / (n : ℝ) ^ 2| ≤
      (2 + |c|) ^ k := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases le_or_gt k n with hk | hk
  · rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i hi ↦ ?_).trans_eq
      (by rw [Finset.prod_const, Finset.card_range])
    have hi' : (i : ℝ) ≤ n := by
      exact_mod_cast ((Finset.mem_range.1 hi).le.trans hk)
    have h1 : |-(n : ℝ) + i| ≤ n := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |(n : ℝ) + c + i| ≤ (2 + |c|) * n := by
      have hc : |c| * 1 ≤ |c| * n := mul_le_mul_of_nonneg_left hn' (abs_nonneg c)
      have := le_abs_self c
      have := neg_abs_le c
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    rw [abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < (n : ℝ) ^ 2 by positivity),
      div_le_iff₀ (by positivity)]
    refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  · rw [Finset.prod_eq_zero (Finset.mem_range.2 hk) (by simp), abs_zero]
    positivity

/-- The formula of Mehler–Heine at `t = 1`, uniformly on a disc. -/
private lemma tendstoUniformlyOn_mh {α : ℝ} (hα : -1 < α) (β R : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ ((n : ℝ) ^ (-α) : ℝ) *
        aeval (Complex.cos (z / n)) (jacobi α β n))
      (besselEntire α) atTop (Metric.closedBall 0 R) := by
  set c : ℝ := α + β + 1 with hc
  set A : ℝ := |(Real.Gamma (α + 1))⁻¹| + 1
  set bound : ℕ → ℝ := fun k ↦ A *
    (((2 + |c|) * |R| ^ 2) ^ k / ((ascPochhammer ℝ k).eval (α + 1) * k.factorial)) with hb
  have hbs : Summable bound := (summable_pow_div_ascPochhammer hα _).mul_left A
  have hprod (n k : ℕ) : ∏ i ∈ Finset.range k,
      (-(n : ℝ) + i) * ((n : ℝ) + α + β + 1 + i) / (n : ℝ) ^ 2 =
      ∏ i ∈ Finset.range k, (-(n : ℝ) + i) * ((n : ℝ) + c + i) / (n : ℝ) ^ 2 :=
    Finset.prod_congr rfl fun i _ ↦ by rw [hc]; ring
  have hle : ∀ᶠ n : ℕ in atTop, ∀ k, ‖mhTerm α β R n k‖ ≤ bound k := by
    have h1 := (tendsto_rpow_mul_eval_one hα β).abs.eventually_le_const
      (show |(Real.Gamma (α + 1))⁻¹| < A by linarith)
    filter_upwards [h1, (tendsto_mhSin R).2, eventually_ge_atTop 1] with n h1 h2 h3 k
    have hP : 0 < (ascPochhammer ℝ k).eval (α + 1) * k.factorial :=
      mul_pos (ascPochhammer_pos _ _ (by linarith)) (by positivity)
    have hA0 : 0 ≤ A := by positivity
    refine (ContinuousMap.norm_le _ (by simp only [hb]; positivity)).2 fun z ↦ ?_
    rw [mhTerm_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos hP, norm_pow, hprod, pow_mul]
    refine (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul h1
      (abs_prod_mhFactor_le c h3 k) (abs_nonneg _) hA0) hP.le)
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) (h2 z) 2) k)
      (by positivity) (div_nonneg (mul_nonneg hA0 (by positivity)) hP.le)).trans_eq ?_
    simp only [hb, mul_pow]
    ring
  set g : ℕ → C(Metric.closedBall (0 : ℂ) R, ℂ) := fun k ↦
    ((((Real.Gamma (α + 1))⁻¹ * (-1) ^ k /
      ((ascPochhammer ℝ k).eval (α + 1) * k.factorial) : ℝ)) : ℂ) •
    (⟨fun z ↦ (z : ℂ) / 2, by fun_prop⟩ : C(Metric.closedBall (0 : ℂ) R, ℂ)) ^ (2 * k)
  have hterm (k : ℕ) : Tendsto (fun n ↦ mhTerm α β R n k) atTop (𝓝 (g k)) := by
    have h1 : Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.range k,
        (-(n : ℝ) + i) * ((n : ℝ) + α + β + 1 + i) / (n : ℝ) ^ 2) atTop (𝓝 ((-1) ^ k)) := by
      simp only [hprod]
      have := tendsto_finsetProd (Finset.range k) fun i _ ↦ tendsto_mhFactor c i
      simpa using this
    have h2 := (((tendsto_rpow_mul_eval_one hα β).mul h1).div_const
      ((ascPochhammer ℝ k).eval (α + 1) * k.factorial))
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h2).smul
      ((tendsto_mhSin R).1.pow (2 * k))
  have hlim := tendsto_tsum_of_dominated_convergence hbs hterm hle
  have hgb (k : ℕ) : ‖g k‖ ≤ bound k :=
    le_of_tendsto (hterm k).norm (hle.mono fun n h ↦ h k)
  have hgs : Summable g := hbs.of_norm_bounded hgb
  have hval (z : Metric.closedBall (0 : ℂ) R) : (∑' k, g k) z = besselEntire α z := by
    rw [tsum_apply hgs]
    refine tsum_congr fun k ↦ ?_
    have hΓ : Real.Gamma (α + k + 1) =
        (ascPochhammer ℝ k).eval (α + 1) * Real.Gamma (α + 1) := by
      rw [show α + k + 1 = α + 1 + k by ring]
      exact Gamma_add_natCast (Real.ne_neg_natCast_of_pos (by linarith)) k
    have happ : g k z = ((((Real.Gamma (α + 1))⁻¹ * (-1) ^ k /
        ((ascPochhammer ℝ k).eval (α + 1) * k.factorial) : ℝ)) : ℂ) *
          ((z : ℂ) / 2) ^ (2 * k) := rfl
    rw [happ, hΓ]
    push_cast
    ring
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  have h := ContinuousMap.tendsto_iff_tendstoUniformly.1 hlim
  have h' : TendstoUniformly (fun n z ↦ (∑' k, mhTerm α β R n k) z)
      (besselEntire α ∘ Subtype.val) atTop := by
    rwa [show (besselEntire α ∘ Subtype.val : Metric.closedBall (0 : ℂ) R → ℂ) = ⇑(∑' k, g k)
      from funext fun z ↦ (hval z).symm]
  rw [← tendstoUniformlyOn_univ] at h' ⊢
  refine h'.congr ?_
  filter_upwards [eventually_ne_atTop 0] with n hn z _
  dsimp only
  rw [tsum_eq_sum (s := Finset.range (n + 1))
    (fun k hk ↦ mhTerm_eq_zero α β R (by simpa using hk)), sum_apply]
  exact sum_mhTerm hα β R hn z

/-- The formula of Mehler–Heine at `t = 1`, locally uniformly in the complex plane. -/
theorem tendstoLocallyUniformly_jacobi {α : ℝ} (hα : -1 < α) (β : ℝ) :
    TendstoLocallyUniformly
      (fun (n : ℕ) (z : ℂ) ↦ ((n : ℝ) ^ (-α) : ℝ) *
        aeval (Complex.cos (z / n)) (jacobi α β n))
      (besselEntire α) atTop := by
  rw [← tendstoLocallyUniformlyOn_univ,
    tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  exact (tendstoUniformlyOn_mh hα β R).mono hR

/-- The formula of Mehler–Heine at `t = -1`. -/
theorem tendstoLocallyUniformly_jacobi_neg (α : ℝ) {β : ℝ} (hβ : -1 < β) :
    TendstoLocallyUniformly
      (fun (n : ℕ) (z : ℂ) ↦ (-1) ^ n * ((n : ℝ) ^ (-β) : ℝ) *
        aeval (-Complex.cos (z / n)) (jacobi α β n))
      (besselEntire β) atTop := by
  refine (tendstoLocallyUniformly_jacobi hβ α).congr fun n z ↦ ?_
  have h : aeval (-Complex.cos (z / n)) (jacobi α β n) =
      (-1) ^ n * aeval (Complex.cos (z / n)) (jacobi β α n) := by
    have h1 := congrArg (aeval (Complex.cos (z / n))) (jacobi_comp_neg_X α β n)
    rw [aeval_comp, map_neg, aeval_X, map_smul, Algebra.smul_def, map_pow, map_neg,
      map_one] at h1
    exact h1
  have h2 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  rw [h]
  linear_combination -(((n : ℝ) ^ (-β) : ℝ) : ℂ) * aeval (Complex.cos (z / n)) (jacobi β α n) * h2

/-- The first formula of (3), for `P_L^{(1+λ,λ)}` and a real variable. -/
theorem tendsto_jacobiPoly_cos (d : ℕ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun L : ℕ ↦ (L : ℝ) ^ (-((d : ℝ) / 2)) * (jacobiPoly d L).eval (Real.cos (x / L)))
      atTop (𝓝 ((x / 2) ^ (-((d : ℝ) / 2)) * (Complex.besselJ ((d : ℝ) / 2 : ℝ) x).re)) := by
  have hα : (-1 : ℝ) < (d : ℝ) / 2 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h := (tendstoLocallyUniformly_jacobi hα ((d : ℝ) / 2 - 1)).tendstoLocallyUniformlyOn
    (s := univ) |>.tendsto_at (mem_univ (x : ℂ))
  set e : ℝ := ∑' k : ℕ, (-1) ^ k * (x / 2) ^ (2 * k) /
    (k.factorial * Real.Gamma ((d : ℝ) / 2 + k + 1)) with he
  have hE : besselEntire ((d : ℝ) / 2) x = e := by
    rw [besselEntire, he, Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    push_cast
    ring
  have hJ : (Complex.besselJ ((d : ℝ) / 2 : ℝ) x).re = (x / 2) ^ ((d : ℝ) / 2) * e := by
    rw [besselJ_eq, hE, show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hJ, Real.rpow_neg (by positivity),
    inv_mul_cancel_left₀ (Real.rpow_pos_of_pos (by positivity) _).ne']
  refine Complex.isometry_ofReal.isEmbedding.tendsto_nhds_iff.2 ?_
  rw [← hE]
  refine h.congr fun L ↦ ?_
  have haev : aeval (Complex.cos ((x : ℂ) / L)) (jacobi ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) L) =
      (((jacobiPoly d L).eval (Real.cos (x / L)) : ℝ) : ℂ) := by
    rw [show Complex.cos ((x : ℂ) / L) = algebraMap ℝ ℂ (Real.cos (x / L)) by simp,
      aeval_algebraMap_apply, coe_aeval_eq_eval, jacobiPoly, Complex.coe_algebraMap]
  rw [haev]
  exact (Complex.ofReal_mul _ _).symm

end HarmonicEnsemble
