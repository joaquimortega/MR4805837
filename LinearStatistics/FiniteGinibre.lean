/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Ginibre
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# The finite Ginibre ensemble

Lemma 2.18 and Theorems 2.10 and 2.11 of the paper.

## Implementation notes

* CORRECTION (of the paper). In Lemma 2.18 the comparison of `K_N` with the kernel of the infinite
  process needs `|z w| < 1`, so the points `w` far from the disc are treated separately.
* SIMPLIFICATION. In condition (a) the tail of the infinite kernel is bounded by
  `4 e^{-n δ² / 2} |K^∞_{n/2}|²`, without computing the Gaussian integral.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal InnerProductSpace
open ProbabilityTheory

namespace LinearStatistics

/- The Gaussian moments, copied from `MR2956927/WeightedFekete/Ginibre.lean` (same author,
Apache 2.0). -/

private lemma integral_Ioi_exp_mul_pow {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(t * x)) * x ^ k = k.factorial / t ^ (k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := k + 1) (by positivity) ht
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  rw [← Nat.cast_add_one, Real.rpow_natCast, one_div_pow] at h
  simp only [mul_comm (Real.exp _)]
  rw [h]
  ring

/-- The Gaussian moments: the monomials are orthogonal on the plane. -/
private lemma integral_moment {t : ℝ} (ht : 0 < t) (a b : ℕ) :
    ∫ z : ℂ, (Real.exp (-(t * ‖z‖ ^ 2)) : ℂ) * z ^ a * (starRingEnd ℂ) z ^ b =
      if a = b then ((Real.pi * (a.factorial / t ^ (a + 1)) : ℝ) : ℂ) else 0 := by
  rw [TauCeti.integral_fun_sq_norm_mul_pow_mul_conj_pow
    (fun x ↦ (Real.exp (-(t * x)) : ℂ)) a b]
  split_ifs
  · rw [← integral_Ioi_exp_mul_pow ht, Complex.ofReal_mul, ← integral_complex_ofReal]
    push_cast
    rfl
  · rfl

/-- `e^{-t|z|²} |z|^{2k}` is integrable. -/
private lemma integrable_exp_mul_norm_pow {t : ℝ} (ht : 0 < t) (k : ℕ) :
    Integrable fun z : ℂ ↦ Real.exp (-(t * ‖z‖ ^ 2)) * ‖z‖ ^ (2 * k) := by
  have h : Integrable fun z : ℂ ↦
      (Real.exp (-(t * ‖z‖ ^ 2)) : ℂ) * z ^ k * (starRingEnd ℂ) z ^ k := by
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_moment ht, ite_eq_left rfl, Complex.ofReal_ne_zero]
    positivity
  refine h.norm.congr (.of_forall fun z ↦ ?_)
  beta_reduce
  rw [norm_mul, norm_mul, norm_pow, norm_pow, RCLike.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, two_mul, pow_add, mul_assoc]

/-- The orthonormal functions `√(N/π) (√N z)^k e^{-N|z|²/2} / √k!`. -/
private def ginibreBasis (N : ℕ) (k : Fin N) (z : ℂ) : ℂ :=
  (√(N / Real.pi) * √N ^ (k : ℕ) / √(k : ℕ).factorial : ℝ) *
    (z ^ (k : ℕ) * (Real.exp (-(N * ‖z‖ ^ 2 / 2)) : ℂ))

private lemma measurable_ginibreBasis (N : ℕ) (k : Fin N) : Measurable (ginibreBasis N k) := by
  unfold ginibreBasis
  fun_prop

private lemma ginibreBasis_mul_star (N : ℕ) (j k : Fin N) (z w : ℂ) :
    ginibreBasis N j z * star (ginibreBasis N k w) =
      ((√(N / Real.pi) * √N ^ (j : ℕ) / √(j : ℕ).factorial) *
        (√(N / Real.pi) * √N ^ (k : ℕ) / √(k : ℕ).factorial) : ℝ) *
      (((Real.exp (-(N * ‖z‖ ^ 2 / 2)) * Real.exp (-(N * ‖w‖ ^ 2 / 2)) : ℝ) : ℂ) *
        z ^ (j : ℕ) * (starRingEnd ℂ) w ^ (k : ℕ)) := by
  simp only [ginibreBasis, ← starRingEnd_apply, map_mul, map_pow, Complex.conj_ofReal]
  push_cast
  ring

private lemma finiteGinibreKernel_eq (N : ℕ) :
    finiteGinibreKernel N = TauCeti.finiteRankKernel (ginibreBasis N) := by
  funext z w
  rw [TauCeti.finiteRankKernel_def, finiteGinibreKernel,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ (N * z * (starRingEnd ℂ) w) ^ k / (k.factorial : ℂ)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h : √(N / Real.pi) * √N ^ (k : ℕ) / √(k : ℕ).factorial *
      (√(N / Real.pi) * √N ^ (k : ℕ) / √(k : ℕ).factorial) =
      N / Real.pi * N ^ (k : ℕ) / (k : ℕ).factorial := by
    rw [div_mul_div_comm, mul_mul_mul_comm, ← mul_pow,
      Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity),
      Real.mul_self_sqrt (by positivity)]
  have he : Complex.exp (-(N * (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2)) =
      ((Real.exp (-(N * ‖z‖ ^ 2 / 2)) * Real.exp (-(N * ‖w‖ ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [← Real.exp_add, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [ginibreBasis_mul_star, h, he]
  push_cast
  ring

private lemma memLp_ginibreBasis (N : ℕ) (k : Fin N) : MemLp (ginibreBasis N k) 2 volume := by
  have hN : (0 : ℝ) < N := by exact_mod_cast k.pos
  rw [memLp_two_iff_integrable_sq_norm (measurable_ginibreBasis N k).aestronglyMeasurable]
  refine ((integrable_exp_mul_norm_pow hN k).const_mul
    ((√(N / Real.pi) * √N ^ (k : ℕ) / √(k : ℕ).factorial) ^ 2)).congr (.of_forall fun z ↦ ?_)
  have he : Real.exp (-(N * ‖z‖ ^ 2 / 2)) ^ 2 = Real.exp (-(N * ‖z‖ ^ 2)) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  beta_reduce
  rw [ginibreBasis, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity), mul_pow,
    mul_pow, he, ← pow_mul, mul_comm (k : ℕ) 2]
  ring

private lemma orthonormal_ginibreBasis (N : ℕ) (j k : Fin N) :
    ∫ z, ginibreBasis N j z * star (ginibreBasis N k z) = if j = k then 1 else 0 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast k.pos
  have h (z : ℂ) : ginibreBasis N j z * star (ginibreBasis N k z) =
      ((√(N / Real.pi) * √N ^ (j : ℕ) / √(j : ℕ).factorial) *
        (√(N / Real.pi) * √N ^ (k : ℕ) / √(k : ℕ).factorial) : ℝ) *
      ((Real.exp (-(N * ‖z‖ ^ 2)) : ℂ) * z ^ (j : ℕ) * (starRingEnd ℂ) z ^ (k : ℕ)) := by
    rw [ginibreBasis_mul_star, ← Real.exp_add]
    congr 5
    ring
  simp only [h]
  rw [integral_const_mul, integral_moment hN]
  simp only [Fin.val_inj]
  split_ifs with hjk
  · subst hjk
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1
    rw [div_mul_div_comm, mul_mul_mul_comm, ← mul_pow,
      Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity),
      Real.mul_self_sqrt (by positivity), pow_succ]
    field_simp
  · rw [mul_zero]

/-- The kernel of the finite Ginibre ensemble is a projection kernel. -/
theorem isProjectionKernel_finiteGinibreKernel (N : ℕ) :
    IsProjectionKernel volume (finiteGinibreKernel N) := by
  rw [finiteGinibreKernel_eq]
  exact isProjectionKernel_of_orthonormal (measurable_ginibreBasis N) (memLp_ginibreBasis N)
    (orthonormal_ginibreBasis N)

/-- The finite Ginibre ensemble has `N` points. -/
theorem hasTrace_finiteGinibreKernel (N : ℕ) : HasTrace volume (finiteGinibreKernel N) N := by
  rw [finiteGinibreKernel_eq]
  simpa using hasTrace_finiteRankKernel (memLp_ginibreBasis N) (orthonormal_ginibreBasis N)

/-- The partial sums of the exponential series, in absolute value. -/
private lemma norm_sum_pow_div_factorial_le (N : ℕ) (x : ℂ) :
    ‖∑ k ∈ Finset.range N, x ^ k / k.factorial‖ ≤ Real.exp ‖x‖ := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_div, norm_pow, RCLike.norm_natCast]
  exact Real.sum_le_exp_of_nonneg (norm_nonneg _) _

private lemma norm_cexp_gaussian (N : ℕ) (z w : ℂ) :
    ‖Complex.exp (-(N * (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2))‖ =
      Real.exp (-(N * (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2)) := by
  rw [Complex.norm_exp]
  norm_cast

/-- `0 ≤ K_N(z, z) ≤ N/π`. -/
theorem finiteGinibreKernel_self_le (N : ℕ) (z : ℂ) :
    0 ≤ (finiteGinibreKernel N z z).re ∧ (finiteGinibreKernel N z z).re ≤ N / Real.pi := by
  have h : finiteGinibreKernel N z z = ((N / Real.pi * (Real.exp (-(N * ‖z‖ ^ 2)) *
      ∑ k ∈ Finset.range N, (N * ‖z‖ ^ 2) ^ k / k.factorial) : ℝ) : ℂ) := by
    have h1 : (N : ℂ) * z * (starRingEnd ℂ) z = N * (‖z‖ : ℂ) ^ 2 := by
      rw [mul_assoc, Complex.mul_conj']
    have h2 : -((N : ℂ) * ((‖z‖ : ℂ) ^ 2 + (‖z‖ : ℂ) ^ 2) / 2) = -(N * (‖z‖ : ℂ) ^ 2) := by
      ring
    rw [finiteGinibreKernel, h1, h2]
    push_cast
    ring
  have hs : ∑ k ∈ Finset.range N, (N * ‖z‖ ^ 2) ^ k / (k.factorial : ℝ) ≤
      Real.exp (N * ‖z‖ ^ 2) := Real.sum_le_exp_of_nonneg (by positivity) _
  rw [h, Complex.ofReal_re]
  refine ⟨by positivity, mul_le_of_le_one_right (by positivity) ?_⟩
  refine (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- `|K_N(z, w)| ≤ (N/π) e^{-N (|z| - |w|)²/2}`. -/
theorem norm_finiteGinibreKernel_le (N : ℕ) (z w : ℂ) :
    ‖finiteGinibreKernel N z w‖ ≤ N / Real.pi * Real.exp (-(N * (‖z‖ - ‖w‖) ^ 2 / 2)) := by
  have hs := norm_sum_pow_div_factorial_le N (N * z * (starRingEnd ℂ) w)
  rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_natCast] at hs
  have hc : ‖(N / Real.pi : ℂ)‖ = N / Real.pi := by
    rw [norm_div, RCLike.norm_natCast, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [finiteGinibreKernel, norm_mul, norm_mul, hc, norm_cexp_gaussian, mul_assoc]
  gcongr
  refine (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- The tail of the exponential series at `N a`, for `0 ≤ a < 1`. -/
private lemma norm_cexp_sub_sum_le {N : ℕ} (hN : 1 ≤ N) {x : ℂ} {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hx : ‖x‖ = N * a) :
    ‖Complex.exp x - ∑ k ∈ Finset.range N, x ^ k / k.factorial‖ ≤
      (N * a) ^ N / N.factorial * (1 - a)⁻¹ := by
  have hs : Summable fun k : ℕ ↦ x ^ k / (k.factorial : ℂ) :=
    NormedSpace.expSeries_div_summable x
  have he : Complex.exp x = ∑' k : ℕ, x ^ k / (k.factorial : ℂ) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [he, ← hs.sum_add_tsum_nat_add N, add_sub_cancel_left]
  refine tsum_of_norm_bounded ((hasSum_geometric_of_lt_one ha ha1).mul_left _) fun k ↦ ?_
  rw [norm_div, norm_pow, RCLike.norm_natCast, hx]
  have hf : (N.factorial : ℝ) * (N : ℝ) ^ k ≤ (k + N).factorial := by
    have h := Nat.factorial_mul_pow_le_factorial (m := N) (n := k)
    rw [add_comm k N]
    refine le_trans ?_ (Nat.cast_le (α := ℝ).2 h)
    push_cast
    gcongr
    linarith
  have : (0 : ℝ) < N := by exact_mod_cast hN
  calc (N * a) ^ (k + N) / ((k + N).factorial : ℝ)
      ≤ (N * a) ^ (k + N) / (N.factorial * (N : ℝ) ^ k) := by gcongr
    _ = (N * a) ^ N / N.factorial * a ^ k := by
      rw [pow_add, mul_pow (N : ℝ) a k]
      field_simp

/-- For `|z w| ≤ q < 1` the two Ginibre kernels are exponentially close:
`|K_N^∞(z, w) - K_N(z, w)| ≤ √N (q e^{1-q})^N / (π (1 - q))`. -/
theorem norm_ginibreKernel_sub_finiteGinibreKernel_le {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq : q < 1)
    {z w : ℂ} (h : ‖z‖ * ‖w‖ ≤ q) :
    ‖ginibreKernel N z w - finiteGinibreKernel N z w‖ ≤
      √N * (q * Real.exp (1 - q)) ^ N / (Real.pi * (1 - q)) := by
  set a : ℝ := ‖z‖ * ‖w‖ with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a < 1 := h.trans_lt hq
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hx : ‖(N : ℂ) * z * (starRingEnd ℂ) w‖ = N * a := by
    rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_natCast, mul_assoc]
  have hdiff : ginibreKernel N z w - finiteGinibreKernel N z w =
      N / Real.pi * Complex.exp (-(N * (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2)) *
        (Complex.exp (N * z * (starRingEnd ℂ) w) -
          ∑ k ∈ Finset.range N, (N * z * (starRingEnd ℂ) w) ^ k / k.factorial) := by
    rw [mul_sub, finiteGinibreKernel, ginibreKernel, mul_assoc (N / Real.pi : ℂ)
      (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
    push_cast
    congr 3
    ring
  have hc : ‖(N / Real.pi : ℂ)‖ = N / Real.pi := by
    rw [norm_div, RCLike.norm_natCast, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hE : Real.exp (-(N * (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2)) ≤ Real.exp (-(N * a)) := by
    rw [Real.exp_le_exp, ha]
    nlinarith [mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖z‖ ‖w‖) hN'.le]
  -- Stirling's formula
  have hS : (N : ℝ) ^ N / N.factorial ≤ Real.exp 1 ^ N / √N := by
    have h1 : √N ≤ √(2 * Real.pi * N) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_left hN'.le (by linarith [Real.two_le_pi]))
    have h2 := (mul_le_mul_of_nonneg_right h1 (by positivity)).trans
      (Stirling.le_factorial_stirling N)
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h2
    rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.2 hN'), mul_comm]
    linarith
  have hmono : a * Real.exp (1 - a) ≤ q * Real.exp (1 - q) := by
    have h1 : a ≤ q * Real.exp (a - q) := by
      have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a - q)) (ha0.trans h)
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hq.le)]
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  rw [hdiff, norm_mul, norm_mul, hc, norm_cexp_gaussian]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hE (by positivity))
    (norm_cexp_sub_sum_le hN ha0 ha1 hx) (norm_nonneg _) (by positivity)).trans ?_
  have : 0 < 1 - a := by linarith
  have : 0 < 1 - q := by linarith
  have hsq : (N : ℝ) / √N = √N := Real.div_sqrt
  calc N / Real.pi * Real.exp (-(N * a)) * ((N * a) ^ N / N.factorial * (1 - a)⁻¹)
      = N / Real.pi * Real.exp (-(N * a)) * a ^ N * (N ^ N / N.factorial) * (1 - a)⁻¹ := by
        rw [mul_pow (N : ℝ) a]; ring
    _ ≤ N / Real.pi * Real.exp (-(N * a)) * a ^ N * (Real.exp 1 ^ N / √N) * (1 - q)⁻¹ := by
        gcongr
    _ = (N / √N) * (a * Real.exp (1 - a)) ^ N / (Real.pi * (1 - q)) := by
        have h2 : Real.exp (1 - a) ^ N = Real.exp (-(N * a)) * Real.exp 1 ^ N := by
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
          ring_nf
        rw [mul_pow a (Real.exp (1 - a)), h2]
        field_simp
    _ ≤ √N * (q * Real.exp (1 - q)) ^ N / (Real.pi * (1 - q)) := by
        rw [hsq]; gcongr

/-- The functions `ϱ_{p,n}(z, w) = π Γ(p/2+1)⁻¹ n^{(p-2)/2} |K_n(z, w)|² |z - w|^p` of
Lemma 2.18. -/
def finiteGinibreMollifier (p : ℝ) (n : ℕ) (z w : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.pi / Real.Gamma (p / 2 + 1) * (n : ℝ) ^ ((p - 2) / 2) *
    ‖finiteGinibreKernel n z w‖ ^ 2 * dist z w ^ p)

/-- Near a compact subset of the unit disc the squared moduli of the finite and of the infinite
kernel are exponentially close, uniformly in the second variable. -/
private lemma exists_abs_norm_sq_sub_le {K : Set ℂ} (hK : IsCompact K)
    (hK1 : K ⊆ Metric.ball 0 1) :
    ∃ b > 0, ∃ A > 0, ∀ n : ℕ, 1 ≤ n → ∀ x ∈ K, ∀ y : ℂ,
      |‖finiteGinibreKernel n x y‖ ^ 2 - ‖ginibreKernel n x y‖ ^ 2| ≤
        A * (n : ℝ) ^ 2 * Real.exp (-b * n) := by
  obtain ⟨r, hr, hKr⟩ := exists_lt_subset_ball hK.isClosed hK1
  set l : ℝ := max r (1 / 2)
  have hl0 : 0 < l := lt_max_of_lt_right (by norm_num)
  have hl1 : l < 1 := max_lt hr (by norm_num)
  set R : ℝ := (1 + l) / (2 * l) with hR
  set q : ℝ := (1 + l) / 2 with hq
  have hq1 : q < 1 := by rw [hq]; linarith
  have : 0 < q := by rw [hq]; linarith
  have hlR : l * R = q := by rw [hR, hq]; field_simp
  have hR1 : 1 ≤ R := by rw [hR, le_div_iff₀ (by positivity)]; linarith
  set κ : ℝ := R - l
  have hκ : 0 < κ := by simp only [κ]; linarith
  set θ : ℝ := q * Real.exp (1 - q) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by
    have h := Real.add_one_lt_exp (x := q - 1) (by linarith [hq1])
    rw [sub_add_cancel] at h
    refine (mul_lt_mul_of_pos_right h (Real.exp_pos (1 - q))).trans_eq ?_
    rw [← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero]
  have : 0 < 1 - q := by linarith
  set b : ℝ := min (-Real.log θ) (κ ^ 2)
  have hb0 : 0 < b := lt_min (neg_pos.2 (Real.log_neg hθ0 hθ1)) (by positivity)
  set A : ℝ := max (2 / (Real.pi ^ 2 * (1 - q))) (1 / Real.pi ^ 2)
  have hA0 : 0 < A := lt_max_of_lt_right (by positivity)
  refine ⟨b, hb0, A, hA0, fun n hn x hx y ↦ ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hxl : ‖x‖ ≤ l := by
    have := hKr hx
    rw [mem_ball_zero_iff] at this
    exact this.le.trans (le_max_left _ _)
  have hG : ‖ginibreKernel n x y‖ = n / Real.pi * Real.exp (-(n * dist x y ^ 2 / 2)) :=
    norm_ginibreKernel (Nat.cast_nonneg n) x y
  have hF := norm_finiteGinibreKernel_le n x y
  have hle (t : ℝ) : n / Real.pi * Real.exp (-(n * t ^ 2 / 2)) ≤ n / Real.pi :=
    mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  rcases le_or_gt ‖y‖ R with hy | hy
  · have hxy : ‖x‖ * ‖y‖ ≤ q := hlR ▸ mul_le_mul hxl hy (norm_nonneg _) hl0.le
    have hd := norm_ginibreKernel_sub_finiteGinibreKernel_le hn hq1 hxy
    rw [← hθ, norm_sub_rev] at hd
    have hθn : θ ^ n ≤ Real.exp (-b * n) := by
      rw [← Real.exp_log hθ0, ← Real.exp_natCast_mul, Real.exp_le_exp, mul_comm]
      have : b ≤ -Real.log θ := min_le_left _ _
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
    have hsn : √n ≤ n := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    have hsum : ‖finiteGinibreKernel n x y‖ + ‖ginibreKernel n x y‖ ≤ 2 * (n / Real.pi) := by
      rw [two_mul, hG]
      exact add_le_add (hF.trans (hle _)) (hle _)
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
    calc (‖finiteGinibreKernel n x y‖ + ‖ginibreKernel n x y‖) *
          |‖finiteGinibreKernel n x y‖ - ‖ginibreKernel n x y‖|
        ≤ 2 * (n / Real.pi) * (n * Real.exp (-b * n) / (Real.pi * (1 - q))) := by
          refine mul_le_mul hsum ((abs_norm_sub_norm_le _ _).trans (hd.trans ?_))
            (abs_nonneg _) (by positivity)
          gcongr
      _ = 2 / (Real.pi ^ 2 * (1 - q)) * (n : ℝ) ^ 2 * Real.exp (-b * n) := by
          field_simp
      _ ≤ A * (n : ℝ) ^ 2 * Real.exp (-b * n) := by
          gcongr
          exact le_max_left _ _
  · have h1 : κ ≤ ‖y‖ - ‖x‖ := by simp only [κ]; linarith
    have h2 : κ ≤ dist x y := by
      rw [dist_comm, dist_eq_norm]
      exact h1.trans (norm_sub_norm_le _ _)
    set B : ℝ := n / Real.pi * Real.exp (-(n * κ ^ 2 / 2))
    have hF' : ‖finiteGinibreKernel n x y‖ ≤ B := by
      refine hF.trans ?_
      have : κ ^ 2 ≤ (‖x‖ - ‖y‖) ^ 2 := by
        rw [sub_sq_comm ‖x‖]; exact pow_le_pow_left₀ hκ.le h1 2
      simp only [B]
      gcongr
    have hG' : ‖ginibreKernel n x y‖ ≤ B := by
      rw [hG]
      simp only [B]
      gcongr
    have hB : B ^ 2 ≤ A * (n : ℝ) ^ 2 * Real.exp (-b * n) := by
      have he : Real.exp (-(n * κ ^ 2 / 2)) ^ 2 ≤ Real.exp (-b * n) := by
        rw [← Real.exp_natCast_mul, Real.exp_le_exp]
        have : b ≤ κ ^ 2 := min_le_right _ _
        have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) n)
        push_cast
        linarith
      calc B ^ 2 = 1 / Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.exp (-(n * κ ^ 2 / 2)) ^ 2 := by
            simp only [B]; ring
        _ ≤ A * (n : ℝ) ^ 2 * Real.exp (-b * n) := by
            gcongr
            exact le_max_right _ _
    refine le_trans (abs_sub_le_of_nonneg_of_le (sq_nonneg _) ?_ (sq_nonneg _) ?_) hB
    · exact pow_le_pow_left₀ (norm_nonneg _) hF' 2
    · exact pow_le_pow_left₀ (norm_nonneg _) hG' 2

private lemma tendsto_natCast_rpow_mul_exp (s : ℝ) {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c * ((n : ℝ) ^ s * Real.exp (-b * n))) atTop (𝓝 0) := by
  simpa using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s b hb).comp
    tendsto_natCast_atTop_atTop).const_mul c

/-- The mass of the infinite kernel far from the diagonal. -/
private lemma setIntegral_compl_ball_norm_sq_le {n : ℕ} (hn : 1 ≤ n) (x : ℂ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∫ y in (Metric.ball x δ)ᶜ, ‖ginibreKernel n x y‖ ^ 2 ≤
      2 * n / Real.pi * Real.exp (-(δ ^ 2 / 2) * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (0 : ℝ) < n / 2 := by positivity
  have hP := isProjectionKernel_ginibreKernel h2
  have hi : Integrable fun y ↦ ‖ginibreKernel (n / 2 : ℝ) x y‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (hP.memLp x).aestronglyMeasurable).1 (hP.memLp x)
  set C : ℝ := 4 * Real.exp (-(δ ^ 2 / 2) * n)
  have hle : ∀ y ∈ (Metric.ball x δ)ᶜ,
      ‖ginibreKernel n x y‖ ^ 2 ≤ C * ‖ginibreKernel (n / 2 : ℝ) x y‖ ^ 2 := by
    intro y hy
    have hd : δ ≤ dist x y := by simpa [dist_comm] using hy
    have he : Real.exp (-(n * dist x y ^ 2 / 2)) ^ 2 ≤
        Real.exp (-(δ ^ 2 / 2) * n) * Real.exp (-(n / 2 * dist x y ^ 2 / 2)) ^ 2 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hd 2) hn'.le
      push_cast
      linarith
    rw [norm_ginibreKernel hn'.le, norm_ginibreKernel h2.le, mul_pow]
    refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
    simp only [C]
    ring
  refine (integral_mono_of_nonneg (.of_forall fun y ↦ sq_nonneg _) (hi.const_mul C).restrict
    ((ae_restrict_iff' measurableSet_ball.compl).2 (.of_forall hle))).trans ?_
  refine (setIntegral_le_integral (hi.const_mul C) (.of_forall fun y ↦ by positivity)).trans_eq ?_
  rw [integral_const_mul, hP.integral_norm_sq, ginibreKernel_self, Complex.ofReal_re]
  simp only [C]
  ring

/-- The constant of the mollifiers of Lemma 2.18. -/
private def mollConst (p : ℝ) (n : ℕ) : ℝ :=
  Real.pi / Real.Gamma (p / 2 + 1) * (n : ℝ) ^ ((p - 2) / 2)

private lemma mollConst_nonneg {p : ℝ} (hp : -2 < p) (n : ℕ) : 0 ≤ mollConst p n := by
  have : 0 < Real.Gamma (p / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  unfold mollConst
  positivity

private lemma finiteGinibreMollifier_eq (p : ℝ) (n : ℕ) (x y : ℂ) :
    finiteGinibreMollifier p n x y =
      ENNReal.ofReal (mollConst p n * ‖finiteGinibreKernel n x y‖ ^ 2 * dist x y ^ p) :=
  (rfl)

private lemma ginibreMollifier_dist_eq (p : ℝ) (n : ℕ) (x y : ℂ) :
    ginibreMollifier p n (dist x y) =
      ENNReal.ofReal (mollConst p n * ‖ginibreKernel n x y‖ ^ 2 * dist x y ^ p) := by
  rw [norm_ginibreKernel (Nat.cast_nonneg n), ginibreMollifier, mollConst]

private lemma toReal_finiteGinibreMollifier {p : ℝ} (hp : -2 < p) (n : ℕ) (x y : ℂ) :
    (finiteGinibreMollifier p n x y).toReal =
      mollConst p n * ‖finiteGinibreKernel n x y‖ ^ 2 * dist x y ^ p := by
  have := mollConst_nonneg hp n
  rw [finiteGinibreMollifier_eq, ENNReal.toReal_ofReal (by positivity)]

private lemma toReal_ginibreMollifier_dist {p : ℝ} (hp : -2 < p) (n : ℕ) (x y : ℂ) :
    (ginibreMollifier p n (dist x y)).toReal =
      mollConst p n * ‖ginibreKernel n x y‖ ^ 2 * dist x y ^ p := by
  have := mollConst_nonneg hp n
  rw [ginibreMollifier_dist_eq, ENNReal.toReal_ofReal (by positivity)]

private lemma edist_rpow {p : ℝ} (hp : 0 ≤ p) (x y : ℂ) :
    edist x y ^ p = ENNReal.ofReal (dist x y ^ p) := by
  rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp]

private lemma volume_ball_one (x : ℂ) : volume (Metric.ball x 1) = ENNReal.ofReal Real.pi := by
  rw [Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul, ← NNReal.coe_real_pi,
    ENNReal.ofReal_coe_nnreal]

/-- The error of the two kernels on a compact set, times the constant, tends to zero. -/
private lemma exists_mollConst_error {p : ℝ} (hp : -2 < p) {K : Set ℂ} (hK : IsCompact K)
    (hK1 : K ⊆ Metric.ball 0 1) :
    ∃ E : ℕ → ℝ, (∀ n, 0 ≤ E n) ∧ Tendsto (fun n ↦ mollConst p n * E n) atTop (𝓝 0) ∧
      ∀ n, 1 ≤ n → ∀ x ∈ K, ∀ y : ℂ,
        |‖finiteGinibreKernel n x y‖ ^ 2 - ‖ginibreKernel n x y‖ ^ 2| ≤ E n := by
  have : 0 < Real.Gamma (p / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  obtain ⟨b, hb, A, hA, h⟩ := exists_abs_norm_sq_sub_le hK hK1
  refine ⟨fun n ↦ A * (n : ℝ) ^ 2 * Real.exp (-b * n), fun n ↦ by positivity, ?_, h⟩
  refine (tendsto_natCast_rpow_mul_exp ((p - 2) / 2 + 2) hb
    (Real.pi / Real.Gamma (p / 2 + 1) * A)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_add hn', Real.rpow_two]
  simp only [mollConst]
  ring

private lemma abs_toReal_sub_le {p : ℝ} (hp : -2 < p) (n : ℕ) (x y : ℂ) (E : ℝ)
    (h : |‖finiteGinibreKernel n x y‖ ^ 2 - ‖ginibreKernel n x y‖ ^ 2| ≤ E) :
    |(finiteGinibreMollifier p n x y).toReal - (ginibreMollifier p n (dist x y)).toReal| ≤
      mollConst p n * E * dist x y ^ p := by
  have := mollConst_nonneg hp n
  rw [toReal_finiteGinibreMollifier hp, toReal_ginibreMollifier_dist hp, ← sub_mul, ← mul_sub,
    abs_mul, abs_mul, abs_of_nonneg (mollConst_nonneg hp n),
    abs_of_nonneg (Real.rpow_nonneg dist_nonneg p)]
  gcongr

/-- Condition (a) of Lemma 2.18. -/
private lemma tendsto_iSup_compl_ball {p : ℝ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ) {K : Set ℂ}
    (hK : IsCompact K) (hK1 : K ⊆ Metric.ball 0 1) :
    Tendsto (fun n ↦ ⨆ x ∈ K, ∫⁻ y in (Metric.ball x δ)ᶜ,
      finiteGinibreMollifier p n x y / edist x y ^ p) atTop (𝓝 0) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hp2 : -2 < p := by linarith
  have : 0 < Real.Gamma (p / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  obtain ⟨E, hE0, hE, h⟩ := exists_mollConst_error hp2 hK hK1
  set δ' : ℝ := min δ 1
  have hδ'0 : 0 < δ' := lt_min hδ one_pos
  set B : ℕ → ℝ := fun n ↦
    mollConst p n * (2 * n / Real.pi * Real.exp (-(δ' ^ 2 / 2) * n) + E n * Real.pi) with hB
  have hBt : Tendsto B atTop (𝓝 0) := by
    have h1 := (tendsto_natCast_rpow_mul_exp ((p - 2) / 2 + 1) (b := δ' ^ 2 / 2)
      (by positivity) (2 / Real.Gamma (p / 2 + 1))).add (hE.mul_const Real.pi)
    rw [zero_mul, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.rpow_add hn', Real.rpow_one]
    simp only [hB, mollConst]
    field_simp
  have hle : ∀ᶠ n : ℕ in atTop, (⨆ x ∈ K, ∫⁻ y in (Metric.ball x δ)ᶜ,
      finiteGinibreMollifier p n x y / edist x y ^ p) ≤ ENNReal.ofReal (B n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine iSup₂_le fun x hx ↦ ?_
    have hP := isProjectionKernel_finiteGinibreKernel n
    have hPG := isProjectionKernel_ginibreKernel (L := n) (by exact_mod_cast hn)
    have hi : Integrable fun y ↦ ‖finiteGinibreKernel n x y‖ ^ 2 :=
      (memLp_two_iff_integrable_sq_norm (hP.memLp x).aestronglyMeasurable).1 (hP.memLp x)
    have hiG : Integrable fun y ↦ ‖ginibreKernel n x y‖ ^ 2 :=
      (memLp_two_iff_integrable_sq_norm (hPG.memLp x).aestronglyMeasurable).1 (hPG.memLp x)
    have hpt (y : ℂ) : finiteGinibreMollifier p n x y / edist x y ^ p ≤
        ENNReal.ofReal (mollConst p n * ‖finiteGinibreKernel n x y‖ ^ 2) := by
      refine ENNReal.div_le_of_le_mul ?_
      have := mollConst_nonneg hp2 n
      rw [finiteGinibreMollifier_eq p, edist_rpow hp0, ← ENNReal.ofReal_mul (by positivity)]
    have h1 : ∫ y in (Metric.ball x δ')ᶜ, ‖finiteGinibreKernel n x y‖ ^ 2 ≤
        2 * n / Real.pi * Real.exp (-(δ' ^ 2 / 2) * n) + E n * Real.pi := by
      have hF := integral_add_compl (μ := volume) (measurableSet_ball (x := x) (ε := δ')) hi
      have hG := integral_add_compl (μ := volume) (measurableSet_ball (x := x) (ε := δ')) hiG
      rw [hP.integral_norm_sq] at hF
      rw [hPG.integral_norm_sq, ginibreKernel_self, Complex.ofReal_re] at hG
      have hd := (finiteGinibreKernel_self_le n x).2
      have ht := setIntegral_compl_ball_norm_sq_le hn x hδ'0
      have hsub : Metric.ball x δ' ⊆ Metric.ball x 1 :=
        Metric.ball_subset_ball (min_le_right _ _)
      have hfin : volume (Metric.ball x δ') ≠ ∞ := measure_ball_lt_top.ne
      have hv : volume.real (Metric.ball x δ') ≤ Real.pi := by
        refine ENNReal.toReal_le_of_le_ofReal Real.pi_pos.le ?_
        exact (measure_mono hsub).trans (volume_ball_one x).le
      have hmono : ∫ y in Metric.ball x δ', (‖ginibreKernel n x y‖ ^ 2 - E n) ≤
          ∫ y in Metric.ball x δ', ‖finiteGinibreKernel n x y‖ ^ 2 := by
        refine setIntegral_mono_on (hiG.integrableOn.sub (integrableOn_const hfin))
          hi.integrableOn measurableSet_ball fun y _ ↦ ?_
        have := (abs_le.1 (h n hn x hx y)).1
        linarith
      rw [integral_sub hiG.integrableOn (integrableOn_const hfin), setIntegral_const,
        smul_eq_mul] at hmono
      have := mul_le_mul_of_nonneg_right hv (hE0 n)
      linarith
    calc ∫⁻ y in (Metric.ball x δ)ᶜ, finiteGinibreMollifier p n x y / edist x y ^ p
        ≤ ∫⁻ y in (Metric.ball x δ')ᶜ,
            ENNReal.ofReal (mollConst p n * ‖finiteGinibreKernel n x y‖ ^ 2) :=
          (lintegral_mono fun y ↦ hpt y).trans (lintegral_mono_set
            (compl_subset_compl.2 (Metric.ball_subset_ball (min_le_left _ _))))
      _ = ENNReal.ofReal (mollConst p n * ∫ y in (Metric.ball x δ')ᶜ,
            ‖finiteGinibreKernel n x y‖ ^ 2) := by
          rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
            (hi.const_mul _).restrict
              (.of_forall fun y ↦ mul_nonneg (mollConst_nonneg hp2 n) (sq_nonneg _))]
      _ ≤ ENNReal.ofReal (B n) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h1 (mollConst_nonneg hp2 n))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (.of_forall fun _ ↦ zero_le) hle
  simpa using ENNReal.tendsto_ofReal hBt

/-- Condition (b) of Lemma 2.18. -/
private lemma tendstoUniformlyOn_mass {p : ℝ} (hp : 1 ≤ p) {K : Set ℂ} (hK : IsCompact K)
    (hK1 : K ⊆ Metric.ball 0 1) :
    TendstoUniformlyOn (fun n x ↦ (∫⁻ y in Metric.ball x 1, finiteGinibreMollifier p n x y).toReal)
      (fun _ ↦ 1) atTop K := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hp2 : -2 < p := by linarith
  obtain ⟨E, hE0, hE, h⟩ := exists_mollConst_error hp2 hK hK1
  set J : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ u in Metric.ball (0 : ℂ) 1, ginibreMollifier p n ‖u‖ with hJ
  have hJx (n : ℕ) (x : ℂ) :
      ∫⁻ y in Metric.ball x 1, ginibreMollifier p n (dist x y) = J n := by
    simp only [hJ]
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
      ← lintegral_sub_left_eq_self ((Metric.ball (0 : ℂ) 1).indicator
        fun u ↦ ginibreMollifier p n ‖u‖) x]
    refine lintegral_congr fun y ↦ ?_
    have hmem : y ∈ Metric.ball x 1 ↔ x - y ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_iff_norm, mem_ball_zero_iff, norm_sub_rev]
    by_cases hy : y ∈ Metric.ball x 1
    · rw [indicator_of_mem hy, indicator_of_mem (hmem.1 hy), dist_eq_norm]
    · rw [indicator_of_notMem hy, indicator_of_notMem (mt hmem.2 hy)]
  have hr := isRadialMollifier_ginibreMollifier (p := p) (by linarith)
  have hsum : ∀ᶠ n : ℕ in atTop, J n +
      ∫⁻ u in (Metric.ball (0 : ℂ) 1)ᶜ, ginibreMollifier p n ‖u‖ = 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hJ, lintegral_add_compl _ measurableSet_ball]
    exact lintegral_ginibreMollifier (by linarith) (by exact_mod_cast hn)
  have hJ1 : ∀ᶠ n : ℕ in atTop, J n ≤ 1 := by
    filter_upwards [hsum] with n hn
    exact hn ▸ le_self_add
  have hJt : Tendsto (fun n ↦ (J n).toReal) atTop (𝓝 1) := by
    have h0 := (hr.tendsto_compl_ball 1 one_pos).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have h1 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞)) (f := atTop)) h0
      (.inl ENNReal.one_ne_top)
    rw [tsub_zero] at h1
    refine (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp (h1.congr' ?_)
    filter_upwards [hsum] with n hn
    exact (ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top hn).symm
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h1 : ∀ᶠ n : ℕ in atTop, |1 - (J n).toReal| < ε / 2 := by
    have := Metric.tendsto_nhds.1 hJt (ε / 2) (by positivity)
    simpa [Real.dist_eq, abs_sub_comm] using this
  have h2 : ∀ᶠ n : ℕ in atTop, mollConst p n * E n * Real.pi < ε / 2 := by
    have := hE.mul_const Real.pi
    rw [zero_mul] at this
    exact this.eventually_lt_const (by positivity)
  filter_upwards [h1, h2, hJ1, eventually_ge_atTop 1] with n h1 h2 hn1 hn x hx
  set I := ∫⁻ y in Metric.ball x 1, finiteGinibreMollifier p n x y
  have hCE : 0 ≤ mollConst p n * E n := mul_nonneg (mollConst_nonneg hp2 n) (hE0 n)
  have hpt (y : ℂ) (hy : y ∈ Metric.ball x 1) :
      finiteGinibreMollifier p n x y ≤
          ginibreMollifier p n (dist x y) + ENNReal.ofReal (mollConst p n * E n) ∧
        ginibreMollifier p n (dist x y) ≤
          finiteGinibreMollifier p n x y + ENNReal.ofReal (mollConst p n * E n) := by
    have hd1 : dist x y ^ p ≤ 1 :=
      Real.rpow_le_one dist_nonneg (by rw [dist_comm]; exact (Metric.mem_ball.1 hy).le) hp0
    have hd := abs_le.1 ((abs_toReal_sub_le hp2 n x y _ (h n hn x hx y)).trans
      (mul_le_of_le_one_right hCE hd1))
    have e1 : finiteGinibreMollifier p n x y =
        ENNReal.ofReal (finiteGinibreMollifier p n x y).toReal := by
      rw [toReal_finiteGinibreMollifier hp2, finiteGinibreMollifier_eq p]
    have e2 : ginibreMollifier p n (dist x y) =
        ENNReal.ofReal (ginibreMollifier p n (dist x y)).toReal := by
      rw [toReal_ginibreMollifier_dist hp2, ginibreMollifier_dist_eq]
    rw [e1, e2, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hCE,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg hCE]
    exact ⟨ENNReal.ofReal_le_ofReal (by linarith [hd.2]),
      ENNReal.ofReal_le_ofReal (by linarith [hd.1])⟩
  have hint : ∫⁻ _ in Metric.ball x 1, ENNReal.ofReal (mollConst p n * E n) =
      ENNReal.ofReal (mollConst p n * E n * Real.pi) := by
    rw [setLIntegral_const, volume_ball_one, ← ENNReal.ofReal_mul hCE]
  have hIJ : I ≤ J n + ENNReal.ofReal (mollConst p n * E n * Real.pi) := by
    rw [← hJx n x, ← hint, ← lintegral_add_right _ measurable_const]
    exact setLIntegral_mono' measurableSet_ball fun y hy ↦ (hpt y hy).1
  have hJI : J n ≤ I + ENNReal.ofReal (mollConst p n * E n * Real.pi) := by
    rw [← hJx n x, ← hint, ← lintegral_add_right _ measurable_const]
    exact setLIntegral_mono' measurableSet_ball fun y hy ↦ (hpt y hy).2
  have hJtop : J n ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hn1
  have hItop : I ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hJtop, ENNReal.ofReal_ne_top⟩) hIJ
  have hM : 0 ≤ mollConst p n * E n * Real.pi := mul_nonneg hCE Real.pi_pos.le
  have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hJtop, ENNReal.ofReal_ne_top⟩) hIJ
  have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hItop, ENNReal.ofReal_ne_top⟩) hJI
  rw [ENNReal.toReal_add hJtop ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hM] at h3
  rw [ENNReal.toReal_add hItop ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hM] at h4
  rw [abs_lt] at h1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h1.1, h1.2]

/-- **Lemma 2.18**: the functions `ϱ_{p,n}` are asymptotically radial `p`-mollifiers in the unit
disc, for `p ≥ 1`. -/
theorem isAsympRadialMollifier_finiteGinibreMollifier {p : ℝ} (hp : 1 ≤ p) :
    IsAsympRadialMollifier atTop p (Metric.ball (0 : ℂ) 1) (finiteGinibreMollifier p) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hp2 : -2 < p := by linarith
  have hm (n : ℕ) : Measurable (Function.uncurry (finiteGinibreMollifier p n)) := by
    unfold finiteGinibreMollifier finiteGinibreKernel Function.uncurry
    fun_prop
  refine ⟨hm, fun δ hδ K hK hK1 ↦ tendsto_iSup_compl_ball hp hδ hK hK1,
    fun K hK hK1 ↦ tendstoUniformlyOn_mass hp hK hK1,
    ⟨fun n t ↦ (ginibreMollifier p n t).toReal, fun n ↦ ?_, fun n t ↦ ENNReal.toReal_nonneg,
      fun K hK hK1 ↦ ?_⟩, fun n x y ↦ ENNReal.ofReal_ne_top, fun n x y ↦ ?_⟩
  · unfold ginibreMollifier
    fun_prop
  -- (c)
  · obtain ⟨E, hE0, hE, h⟩ := exists_mollConst_error hp2 hK hK1
    have hle : ∀ᶠ n : ℕ in atTop, (⨆ x ∈ K, ∫⁻ y in Metric.ball x 1,
        ‖(finiteGinibreMollifier p n x y).toReal - (ginibreMollifier p n (dist x y)).toReal‖ₑ /
          edist x y ^ p) ≤ ENNReal.ofReal (mollConst p n * E n * Real.pi) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      refine iSup₂_le fun x hx ↦ ?_
      have hCE : 0 ≤ mollConst p n * E n := mul_nonneg (mollConst_nonneg hp2 n) (hE0 n)
      rw [ENNReal.ofReal_mul hCE, ← volume_ball_one x, ← setLIntegral_const]
      refine lintegral_mono fun y ↦ ENNReal.div_le_of_le_mul ?_
      rw [edist_rpow hp0, ← ENNReal.ofReal_mul hCE, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (abs_toReal_sub_le hp2 n x y _ (h n hn x hx y))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (.of_forall fun _ ↦ zero_le) hle
    simpa using ENNReal.tendsto_ofReal (hE.mul_const Real.pi)
  -- (d)
  · rw [finiteGinibreMollifier_eq, finiteGinibreMollifier_eq, dist_comm,
      ← (isProjectionKernel_finiteGinibreKernel n).conj_apply x y, RCLike.norm_conj]

/-- Formula (2) for the finite Ginibre ensemble and a bounded `f` or `f ∈ L²`. -/
private lemma evariance_linStat_finiteGinibreEnsemble (N : ℕ) {f : ℂ → ℝ} (hf : Measurable f)
    (hf2 : MemLp f 2) :
    evariance (linStat f) (finiteGinibreEnsemble N) =
      varianceForm volume (finiteGinibreKernel N) f := by
  refine evariance_linStat_dppMeasure (isProjectionKernel_finiteGinibreKernel N)
    (hasTrace_finiteGinibreKernel N) hf ?_
  have hm : Measurable fun x ↦ (finiteGinibreKernel N x x).re := by
    unfold finiteGinibreKernel
    fun_prop
  refine hf2.integrable_sq.bdd_mul (c := N / Real.pi) hm.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  have h := finiteGinibreKernel_self_le N x
  rw [Real.norm_of_nonneg h.1]
  exact h.2

/-- **Theorem 2.10**: `Var (∑ f(x_i)) → (4π)⁻¹ ∫ |∇f|²` for the finite Ginibre ensemble and
`f ∈ L²(ℂ)` with compact support in the open unit disc; the limit is `∞` if `f ∉ H¹`. -/
theorem tendsto_evariance_finiteGinibreEnsemble {f : ℂ → ℝ} (hf : Measurable f) (hf2 : MemLp f 2)
    (hs : tsupport f ⊆ Metric.ball 0 1) :
    Tendsto (fun N : ℕ ↦ evariance (linStat f) (finiteGinibreEnsemble N)) atTop
      (𝓝 (ENNReal.ofReal (1 / (4 * Real.pi)) * gradEnergy 2 f)) := by
  have hc : HasCompactSupport f :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_tsupport f)
      (hs.trans Metric.ball_subset_closedBall)
  have h := tendsto_interaction_asympRadial (E := ℂ) (l := atTop) (p := 2) one_lt_two
    (f := f) (by rwa [ENNReal.ofReal_ofNat]) hc hs
    (isAsympRadialMollifier_finiteGinibreMollifier (p := 2) one_le_two)
  rw [Complex.finrank_real_complex, bbmConst_two one_le_two, Nat.cast_ofNat] at h
  have h' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 / (2 * Real.pi))) h
    (.inr ENNReal.ofReal_ne_top)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show 1 / (2 * Real.pi) * (1 / 2) = 1 / (4 * Real.pi) by ring] at h'
  refine h'.congr fun N ↦ ?_
  have hg : finiteGinibreMollifier 2 N = fun z w ↦
      ENNReal.ofReal (Real.pi * ‖finiteGinibreKernel N z w‖ ^ 2 * dist z w ^ (2 : ℝ)) := by
    funext z w
    rw [finiteGinibreMollifier, show (2 : ℝ) / 2 + 1 = 2 by norm_num, Real.Gamma_two, sub_self,
      zero_div, Real.rpow_zero, div_one, mul_one]
  have hπ : ENNReal.ofReal (1 / (2 * Real.pi)) * ENNReal.ofReal Real.pi = 2⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity),
      show 1 / (2 * Real.pi) * Real.pi = 2⁻¹ by field_simp,
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [evariance_linStat_finiteGinibreEnsemble N hf hf2, hg,
    interaction_ofReal_norm_sq two_pos Real.pi_pos.le, ← mul_assoc, hπ, varianceForm]
  simp only [ENNReal.rpow_two]

/-- **Theorem 2.11**: `Var (n_A) / √N → H¹(∂_* A) / (2 π √π)` for the finite Ginibre ensemble and a
Borel set `A` whose closure is contained in the open unit disc. -/
theorem tendsto_evariance_countIn_finiteGinibreEnsemble {A : Set ℂ} (hA : MeasurableSet A)
    (hs : closure A ⊆ Metric.ball 0 1) :
    Tendsto (fun N : ℕ ↦ evariance (countIn A) (finiteGinibreEnsemble N) / ENNReal.ofReal √N) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * Real.pi * √Real.pi)) *
        μHE[1] (TauCeti.essentialBoundary volume A))) := by
  have hf : Measurable (A.indicator (1 : ℂ → ℝ)) := measurable_one.indicator hA
  have hv : volume A ≠ ∞ :=
    ((Metric.isBounded_ball.subset (subset_closure.trans hs)).measure_lt_top).ne
  have hf1 : Integrable (A.indicator (1 : ℂ → ℝ)) :=
    (integrable_indicator_iff hA).2 (integrableOn_const hv)
  have hf2 : MemLp (A.indicator (1 : ℂ → ℝ)) 2 :=
    memLp_indicator_const 2 hA.nullMeasurableSet 1 (.inr hv)
  have hts : tsupport (A.indicator (1 : ℂ → ℝ)) ⊆ closure A :=
    closure_mono support_indicator_subset
  have hc : HasCompactSupport (A.indicator (1 : ℂ → ℝ)) :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_tsupport _)
      (hts.trans (hs.trans Metric.ball_subset_closedBall))
  have h := tendsto_interaction_one_asympRadial (E := ℂ) (l := atTop) hf1 hc (hts.trans hs)
    (isAsympRadialMollifier_finiteGinibreMollifier (p := 1) le_rfl)
  have hP : totalVar (A.indicator (1 : ℂ → ℝ)) =
      μHE[1] (TauCeti.essentialBoundary volume A) := by
    have := perimeter_eq_euclideanHausdorffMeasure (E := ℂ) hA
    rwa [perimeter, Complex.finrank_real_complex] at this
  rw [Complex.finrank_real_complex, bbmConst_two_one, hP] at h
  have hπ : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 / (4 * √Real.pi))) h
    (.inr ENNReal.ofReal_ne_top)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show 1 / (4 * √Real.pi) * (2 / Real.pi) = 1 / (2 * Real.pi * √Real.pi) by
      field_simp; ring] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hs' : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN'
  have hΓ : Real.Gamma (1 / 2 + 1) = √Real.pi / 2 := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  have hg : finiteGinibreMollifier 1 N = fun z w ↦ ENNReal.ofReal
      (2 * √Real.pi / √N * ‖finiteGinibreKernel N z w‖ ^ 2 * dist z w ^ (1 : ℝ)) := by
    funext z w
    have hr : (N : ℝ) ^ (((1 : ℝ) - 2) / 2) = (√N)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hN'.le]; norm_num
    have hc : Real.pi / (√Real.pi / 2) = 2 * √Real.pi := by
      field_simp
      rw [Real.sq_sqrt Real.pi_pos.le]
    rw [finiteGinibreMollifier, hΓ, hr, hc, div_eq_mul_inv _ (√N)]
  have hk : ENNReal.ofReal (1 / (4 * √Real.pi)) * ENNReal.ofReal (2 * √Real.pi / √N) =
      2⁻¹ * (ENNReal.ofReal √N)⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity),
      show 1 / (4 * √Real.pi) * (2 * √Real.pi / √N) = 2⁻¹ * (√N)⁻¹ by field_simp; ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_inv_of_pos hs', ENNReal.ofReal_ofNat]
  have hcount : evariance (countIn A) (finiteGinibreEnsemble N) =
      varianceForm volume (finiteGinibreKernel N) (A.indicator 1) :=
    evariance_linStat_finiteGinibreEnsemble N hf hf2
  rw [hg, interaction_ofReal_norm_sq one_pos (by positivity), ← mul_assoc, hk, hcount,
    varianceForm_indicator, ENNReal.div_eq_inv_mul, ← mul_assoc,
    mul_comm (ENNReal.ofReal √N)⁻¹]
  simp only [ENNReal.rpow_one]

end LinearStatistics
