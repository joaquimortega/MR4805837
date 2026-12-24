/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.HarmonicKernel
public import LinearStatistics.Variance
public import LinearStatistics.NormRepresentationSphere
public import LinearStatistics.SphereBoundary
public import LinearStatistics.RoughHarmonic.Weight

/-!
# Rough linear statistics of the harmonic ensemble

Theorem 2.3 of the paper.

## Implementation notes

SIMPLIFICATION: `∫ r / sin² (r/2)` is computed with the antiderivative
`-2 r cot (r/2) + 4 log sin (r/2)`, and the oscillating term is integrated by parts against the
whole weight, so the splitting `4/r + bounded` is not needed. For the mollifiers the integral over
`[δ, π]` is bounded by the same estimates as in the computation of `C_L`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal InnerProductSpace
open ProbabilityTheory

namespace LinearStatistics

variable {d : ℕ}

/-- The value of `|K_L|²` at distance `r`. -/
def harmonicProfile (d L : ℕ) (r : ℝ) : ℝ :=
  ‖harmonicKernel d L (circlePoint d 0) (circlePoint d r)‖ ^ 2

/-- The constant `C_L = ∫ K_L(d(x, y))² d(x, y) dσ(x)`. -/
def roughMass (d L : ℕ) : ℝ≥0∞ :=
  sphereMass d fun r ↦ ENNReal.ofReal (harmonicProfile d L r * r)

/-! ### The profile of the kernel -/

/-- The first two points of the great circle have scalar product `cos r`. -/
private lemma inner_circlePoint (hd : 1 ≤ d) (r : ℝ) :
    inner ℝ (circlePoint d 0 : EuclideanSpace ℝ (Fin (d + 1)))
      (circlePoint d r : EuclideanSpace ℝ (Fin (d + 1))) = Real.cos r := by
  have h : (0 : Fin (d + 1)) ≠ 1 := by
    intro h
    have := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 1 < d + 1 by omega)] at this
  simp [circlePoint, h, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_left]

/-- `|K_L(x, y)|² = k_L(d(x, y))`. -/
private lemma norm_sq_eq_harmonicProfile (hd : 1 ≤ d) (L : ℕ) (x y : Sph d) :
    ‖harmonicKernel d L x y‖ ^ 2 = harmonicProfile d L (geoDist x y) := by
  have h := abs_real_inner_le_norm (x : EuclideanSpace ℝ (Fin (d + 1))) y
  rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, one_mul, abs_le] at h
  unfold harmonicProfile harmonicKernel geoDist
  rw [inner_circlePoint hd, Real.cos_arccos h.1 h.2]

private lemma geoDist_circlePoint (hd : 1 ≤ d) {r : ℝ} (h0 : 0 ≤ r) (hπ : r ≤ Real.pi) :
    geoDist (circlePoint d 0) (circlePoint d r) = r := by
  unfold geoDist
  rw [inner_circlePoint hd, Real.arccos_cos h0 hπ]

private lemma continuous_harmonicProfile (hd : 1 ≤ d) (L : ℕ) :
    Continuous (harmonicProfile d L) := by
  unfold harmonicProfile harmonicKernel
  simp only [inner_circlePoint hd]
  fun_prop

private lemma harmonicProfile_nonneg (d L : ℕ) (r : ℝ) : 0 ≤ harmonicProfile d L r :=
  sq_nonneg _

/-! ### The integral of the profile -/

/-- The integrand of `C_L`. -/
private def roughInt (d L : ℕ) (r : ℝ) : ℝ := harmonicProfile d L r * r * Real.sin r ^ (d - 1)

private lemma continuous_roughInt (hd : 1 ≤ d) (L : ℕ) : Continuous (roughInt d L) :=
  ((continuous_harmonicProfile hd L).mul continuous_id).mul (Real.continuous_sin.pow _)

private lemma roughInt_nonneg (d L : ℕ) {r : ℝ} (h0 : 0 ≤ r) (hπ : r ≤ Real.pi) :
    0 ≤ roughInt d L r :=
  mul_nonneg (mul_nonneg (harmonicProfile_nonneg d L r) h0)
    (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ) _)

/-- The two end intervals contribute `O(L^{d-1})`. -/
private lemma exists_integral_roughInt_ends_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 2 ≤ L →
      (∫ r in (0 : ℝ)..(1 / (L : ℝ)), roughInt d L r) ≤ C * (L : ℝ) ^ (d - 1) ∧
      (∫ r in (Real.pi - 1 / (L : ℝ))..Real.pi, roughInt d L r) ≤ C * (L : ℝ) ^ (d - 1) := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  obtain ⟨C, hC, hK⟩ := exists_norm_harmonicKernel_le hd
  refine ⟨4 * C ^ 2, by positivity, fun L hL ↦ ?_⟩
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  set a : ℝ := 1 / L with haL
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hL'
  have haL1 : a * L = 1 := by rw [haL]; field_simp
  have hpow : (L : ℝ) ^ d = L ^ (d - 1) * L := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have hapow : a ^ d = a ^ (d - 1) * a := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have haLpow : a ^ (d - 1) * (L : ℝ) ^ (d - 1) = 1 := by rw [← mul_pow, haL1, one_pow]
  have hk : ∀ r, 0 ≤ r → r ≤ Real.pi →
      harmonicProfile d L r ≤ (C * (L : ℝ) ^ d / (1 + L * r)) ^ 2 := by
    intro r h0 hπ
    have h := hK L (by omega) (circlePoint d 0) (circlePoint d r)
    rw [geoDist_circlePoint hd h0 hπ] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hbound : ∀ x y B : ℝ, x ≤ y → y - x = a →
      (∀ r ∈ Icc x y, roughInt d L r ≤ B) → (∫ r in x..y, roughInt d L r) ≤ B * a := by
    intro x y B hxy hxa h
    refine (intervalIntegral.integral_mono_on hxy
      ((continuous_roughInt hd L).intervalIntegrable _ _) intervalIntegrable_const h).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, hxa, mul_comm]
  constructor
  · refine (hbound 0 a (C ^ 2 * L ^ d) ha0.le (sub_zero a) fun r hr ↦ ?_).trans ?_
    · have hrπ : r ≤ Real.pi := hr.2.trans (by linarith)
      have hLr : 0 ≤ (L : ℝ) * r := mul_nonneg hL0.le hr.1
      have h1 : harmonicProfile d L r ≤ (C * (L : ℝ) ^ d) ^ 2 :=
        (hk r hr.1 hrπ).trans (pow_le_pow_left₀ (div_nonneg (by positivity) (by linarith))
          (div_le_self (by positivity) (by linarith)) 2)
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi hr.1 hrπ
      have h2 : r * Real.sin r ^ (d - 1) ≤ a ^ d := by
        rw [hapow, mul_comm (a ^ (d - 1))]
        exact mul_le_mul hr.2 (pow_le_pow_left₀ hs ((Real.sin_le hr.1).trans hr.2) _)
          (pow_nonneg hs _) ha0.le
      have h3 : 0 ≤ r * Real.sin r ^ (d - 1) := mul_nonneg hr.1 (pow_nonneg hs _)
      rw [roughInt, mul_assoc]
      refine (mul_le_mul h1 h2 h3 (by positivity)).trans_eq ?_
      have e : a ^ d * (L : ℝ) ^ d = 1 := by rw [← mul_pow, haL1, one_pow]
      linear_combination C ^ 2 * (L : ℝ) ^ d * e
    · have e : C ^ 2 * (L : ℝ) ^ d * a = C ^ 2 * L ^ (d - 1) := by
        rw [hpow]
        linear_combination C ^ 2 * (L : ℝ) ^ (d - 1) * haL1
      rw [e]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg C]) (by positivity)
  · refine (hbound (Real.pi - a) Real.pi (4 * C ^ 2 * L ^ (d - 1)) (by linarith)
      (sub_sub_cancel _ _) fun r hr ↦ ?_).trans ?_
    · have hr0 : 0 ≤ r := le_trans (by linarith) hr.1
      have hr1 : 1 ≤ r := le_trans (by linarith) hr.1
      have hLr : 0 ≤ (L : ℝ) * r := mul_nonneg hL0.le hr0
      have h1 : harmonicProfile d L r ≤ (C * (L : ℝ) ^ (d - 1)) ^ 2 := by
        refine (hk r hr0 hr.2).trans (pow_le_pow_left₀
          (div_nonneg (by positivity) (by linarith)) ?_ 2)
        rw [div_le_iff₀ (by linarith), hpow, ← mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := mul_le_mul_of_nonneg_left hr1 hL0.le
        linarith
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi hr0 hr.2
      have h2 : Real.sin r ^ (d - 1) ≤ a ^ (d - 1) := by
        refine pow_le_pow_left₀ hs ?_ _
        rw [← Real.sin_pi_sub]
        refine (Real.sin_le (by linarith [hr.2])).trans ?_
        linarith [hr.1]
      have h3 : r * Real.sin r ^ (d - 1) ≤ 4 * a ^ (d - 1) :=
        mul_le_mul (hr.2.trans hpi4) h2 (pow_nonneg hs _) (by norm_num)
      rw [roughInt, mul_assoc]
      refine (mul_le_mul h1 h3 (mul_nonneg hr0 (pow_nonneg hs _)) (by positivity)).trans_eq ?_
      linear_combination 4 * C ^ 2 * (L : ℝ) ^ (d - 1) * haLpow
    · exact mul_le_of_le_one_right (by positivity) (by linarith)

/-- In the middle, `g_L = 2^{d-1} w · (k_L sin^{d+1}(r/2) cos^{d-1}(r/2))`. -/
private lemma roughInt_eq (hd : 1 ≤ d) (L : ℕ) {r : ℝ} (h0 : 0 < r) (hπ : r < Real.pi) :
    roughInt d L r = 2 ^ (d - 1) * roughWeight r * (harmonicProfile d L r *
      (Real.sin (r / 2) ^ (d + 1) * Real.cos (r / 2) ^ (d - 1))) := by
  have hs := (sin_half_pos h0 hπ.le).ne'
  have hsin : Real.sin r = 2 * Real.sin (r / 2) * Real.cos (r / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  have hp : Real.sin (r / 2) ^ (d + 1) = Real.sin (r / 2) ^ (d - 1) * Real.sin (r / 2) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  rw [roughInt, hp, hsin, mul_pow, mul_pow, roughWeight]
  field_simp

/-- The asymptotic formula for the profile. -/
private lemma exists_abs_harmonicProfile_sub_le (hd : 1 ≤ d) :
    ∃ (C : ℝ) (κ φ : ℕ → ℝ), 0 < C ∧ Tendsto κ atTop (𝓝 1) ∧ ∀ L : ℕ, 2 ≤ L →
      ∀ r ∈ Icc (1 / (L : ℝ)) (Real.pi - 1 / L),
      |harmonicProfile d L r * (Real.sin (r / 2) ^ (d + 1) * Real.cos (r / 2) ^ (d - 1)) /
          (L : ℝ) ^ (d - 1) -
        jacobiConst d * κ L * (1 + Real.cos ((2 * L + d) * r - φ L))| ≤
        C / (L * Real.sin r) := by
  obtain ⟨C, κ, φ, hC, hκ, h⟩ := exists_abs_norm_harmonicKernel_sq_sub_le hd
  refine ⟨C, κ, φ, hC, hκ, fun L hL r hr ↦ ?_⟩
  have h0 : 0 ≤ r := le_trans (by positivity) hr.1
  have hπ : r ≤ Real.pi := hr.2.trans (sub_le_self _ (by positivity))
  have hg := geoDist_circlePoint hd h0 hπ
  have h' := h L hL (circlePoint d 0) (circlePoint d r) (hg.symm ▸ hr.1) (hg.symm ▸ hr.2)
  rwa [hg] at h'

private lemma jacobiConst_pos (d : ℕ) : 0 < jacobiConst d := by
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < d / 2 + 1 by positivity)
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < d + 1 by positivity)
  unfold jacobiConst
  positivity

/-- The asymptotics of `∫₀^π g_L`. -/
private lemma tendsto_integral_roughInt (hd : 1 ≤ d) :
    Tendsto (fun L : ℕ ↦ (∫ r in (0 : ℝ)..Real.pi, roughInt d L r) /
      ((L : ℝ) ^ (d - 1) * Real.log L)) atTop (𝓝 (2 ^ (d + 1) * jacobiConst d)) := by
  have hpi := Real.pi_gt_three
  obtain ⟨C, κ, φ, hC, hκ, hA⟩ := exists_abs_harmonicProfile_sub_le hd
  obtain ⟨Ce, _, hends⟩ := exists_integral_roughInt_ends_le hd
  set c := jacobiConst d
  have hlog : Tendsto (fun L : ℕ ↦ Real.log L) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbdd : ∀ (f : ℕ → ℝ) (B : ℝ), (∀ᶠ L in atTop, |f L| ≤ B) →
      Tendsto (fun L : ℕ ↦ f L / Real.log L) atTop (𝓝 0) := by
    intro f B h
    refine squeeze_zero_norm' (a := fun L : ℕ ↦ B / Real.log L) ?_
      ((tendsto_const_nhds (x := B)).div_atTop hlog)
    filter_upwards [h, hlog.eventually_gt_atTop 0] with L h1 h2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h2]
    exact div_le_div_of_nonneg_right h1 h2.le
  set W : ℕ → ℝ := fun L ↦ ∫ r in (1 / (L : ℝ))..(Real.pi - 1 / L), roughWeight r with hW
  set V : ℕ → ℝ := fun L ↦ ∫ r in (1 / (L : ℝ))..(Real.pi - 1 / L),
    roughWeight r * Real.cos ((2 * L + d) * r - φ L)
  set M : ℕ → ℝ := fun L ↦ (∫ r in (1 / (L : ℝ))..(Real.pi - 1 / L), roughInt d L r) /
    (L : ℝ) ^ (d - 1) with hM
  set R : ℕ → ℝ := fun L ↦ M L - 2 ^ (d - 1) * (c * κ L) * (W L + V L) with hR
  set E : ℕ → ℝ := fun L ↦ ((∫ r in (0 : ℝ)..(1 / (L : ℝ)), roughInt d L r) +
    ∫ r in (Real.pi - 1 / (L : ℝ))..Real.pi, roughInt d L r) / (L : ℝ) ^ (d - 1) with hE
  have hRlim : Tendsto (fun L ↦ R L / Real.log L) atTop (𝓝 0) := by
    refine hbdd R (2 ^ (d - 1) * (C * (3 * Real.pi ^ 3 / 2))) ?_
    filter_upwards [eventually_ge_atTop 2] with L hL
    have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
    set a : ℝ := 1 / L with haL
    have ha0 : 0 < a := by positivity
    have ha1 : a ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hL'
    have hab : a ≤ Real.pi - a := by linarith
    have : (0 : ℝ) < (L : ℝ) ^ (d - 1) := by positivity
    set h : ℝ → ℝ := fun r ↦ roughWeight r * (c * κ L * (1 + Real.cos ((2 * L + d) * r - φ L)))
      with hh
    have hwi : IntervalIntegrable roughWeight volume a (Real.pi - a) :=
      (continuousOn_roughWeight ha0 (by linarith)).intervalIntegrable_of_Icc hab
    have hwci : IntervalIntegrable (fun r ↦ roughWeight r * Real.cos ((2 * L + d) * r - φ L))
        volume a (Real.pi - a) :=
      ((continuousOn_roughWeight ha0 (by linarith)).mul (by fun_prop)).intervalIntegrable_of_Icc
        hab
    have hint : ∫ r in a..(Real.pi - a), h r = c * κ L * (W L + V L) := by
      have e : h = fun r ↦ c * κ L *
          (roughWeight r + roughWeight r * Real.cos ((2 * L + d) * r - φ L)) := by
        funext r
        simp only [hh]
        ring
      rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hwi hwci]
    have hhi : IntervalIntegrable h volume a (Real.pi - a) :=
      ((continuousOn_roughWeight ha0 (by linarith)).mul (by fun_prop)).intervalIntegrable_of_Icc
        hab
    have hgi : IntervalIntegrable (fun r ↦ roughInt d L r / (L : ℝ) ^ (d - 1)) volume
        a (Real.pi - a) := ((continuous_roughInt hd L).intervalIntegrable _ _).div_const _
    have e : R L = ∫ r in a..(Real.pi - a),
        (roughInt d L r / (L : ℝ) ^ (d - 1) - 2 ^ (d - 1) * h r) := by
      rw [intervalIntegral.integral_sub hgi (hhi.const_mul _),
        intervalIntegral.integral_div, intervalIntegral.integral_const_mul, hint]
      simp only [hR, hM, ← haL]
      ring
    obtain ⟨hi, hle⟩ := integral_roughWeight_div_sin_le hL
    rw [← haL] at hi hle
    rw [e]
    have hb := intervalIntegral.norm_integral_le_of_norm_le hab
      (f := fun r ↦ roughInt d L r / (L : ℝ) ^ (d - 1) - 2 ^ (d - 1) * h r)
      (g := fun r ↦ 2 ^ (d - 1) * C * (roughWeight r / (L * Real.sin r)))
      (.of_forall fun r hr ↦ by
        have hr' : r ∈ Icc a (Real.pi - a) := Ioc_subset_Icc_self hr
        have h0 := ha0.trans_le hr'.1
        have hπ : r < Real.pi := by linarith [hr'.2]
        have h1 := hA L hL r hr'
        have h2 : roughInt d L r / (L : ℝ) ^ (d - 1) - 2 ^ (d - 1) * h r =
            2 ^ (d - 1) * roughWeight r * (harmonicProfile d L r *
              (Real.sin (r / 2) ^ (d + 1) * Real.cos (r / 2) ^ (d - 1)) / (L : ℝ) ^ (d - 1) -
              c * κ L * (1 + Real.cos ((2 * L + d) * r - φ L))) := by
          rw [roughInt_eq hd L h0 hπ]
          simp only [hh]
          ring
        have hw := roughWeight_nonneg h0.le
        rw [h2, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_nonneg (by positivity) hw)]
        refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg (by positivity) hw)).trans_eq ?_
        ring) (hi.const_mul _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, mul_assoc] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hC.le)
      (by positivity))
  have hVlim : Tendsto (fun L ↦ V L / Real.log L) atTop (𝓝 0) := by
    refine hbdd V (Real.pi ^ 2 + (Real.pi ^ 2 + Real.pi ^ 3) / 2) ?_
    filter_upwards [eventually_ge_atTop 2] with L hL
    exact abs_integral_roughWeight_mul_cos_le hL (le_add_of_nonneg_right (Nat.cast_nonneg d))
  have hElim : Tendsto (fun L ↦ E L / Real.log L) atTop (𝓝 0) := by
    refine hbdd E (2 * Ce) ?_
    filter_upwards [eventually_ge_atTop 2] with L hL
    have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have ha0 : (0 : ℝ) < 1 / L := by positivity
    have ha1 : (1 : ℝ) / L ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hL'
    have hP : (0 : ℝ) < (L : ℝ) ^ (d - 1) := by positivity
    have h1 : 0 ≤ ∫ r in (0 : ℝ)..(1 / (L : ℝ)), roughInt d L r :=
      intervalIntegral.integral_nonneg ha0.le fun r hr ↦
        roughInt_nonneg d L hr.1 (hr.2.trans (by linarith))
    have h2 : 0 ≤ ∫ r in (Real.pi - 1 / (L : ℝ))..Real.pi, roughInt d L r :=
      intervalIntegral.integral_nonneg (by linarith) fun r hr ↦
        roughInt_nonneg d L (le_trans (by linarith) hr.1) hr.2
    obtain ⟨h3, h4⟩ := hends L hL
    simp only [hE]
    rw [abs_of_nonneg (div_nonneg (add_nonneg h1 h2) hP.le), div_le_iff₀ hP]
    linarith
  have hmain := ((hElim.add hRlim).add (((hκ.const_mul c).const_mul (2 ^ (d - 1))).mul
    (tendsto_integral_roughWeight_div_log.add hVlim)))
  have e : (0 : ℝ) + 0 + 2 ^ (d - 1) * (c * 1) * (4 + 0) = 2 ^ (d + 1) * c := by
    have h : (2 : ℝ) ^ (d + 1) = 2 ^ (d - 1) * 4 := by
      rw [show d + 1 = d - 1 + 2 by omega, pow_add]
      norm_num
    rw [h]
    ring
  rw [e] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with L _
  have hint : ∀ x y : ℝ, IntervalIntegrable (roughInt d L) volume x y := fun x y ↦
    (continuous_roughInt hd L).intervalIntegrable x y
  have hsplit : ∫ r in (0 : ℝ)..Real.pi, roughInt d L r =
      (∫ r in (0 : ℝ)..(1 / (L : ℝ)), roughInt d L r) +
      (∫ r in (1 / (L : ℝ))..(Real.pi - 1 / L), roughInt d L r) +
      ∫ r in (Real.pi - 1 / (L : ℝ))..Real.pi, roughInt d L r := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  have e : (∫ r in (0 : ℝ)..Real.pi, roughInt d L r) / (L : ℝ) ^ (d - 1) =
      E L + R L + 2 ^ (d - 1) * (c * κ L) * (W L + V L) := by
    rw [hsplit]
    simp only [hE, hR, hM]
    ring
  rw [← div_div, e]
  simp only [hW]
  ring

/-- Away from the diagonal the integral of `g_L` is `O(L^{d-1})`. -/
private lemma exists_integral_roughInt_far_le (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ B : ℝ, ∀ᶠ L : ℕ in atTop, ∫ r in δ..Real.pi, roughInt d L r ≤ B * (L : ℝ) ^ (d - 1) := by
  have hpi := Real.pi_gt_three
  obtain ⟨C, κ, φ, hC, hκ, hA⟩ := exists_abs_harmonicProfile_sub_le hd
  obtain ⟨Ce, _, hends⟩ := exists_integral_roughInt_ends_le hd
  obtain ⟨K, hK⟩ := hκ.bddAbove_range
  set c := jacobiConst d
  have hc0 : 0 < c := jacobiConst_pos d
  refine ⟨2 ^ (d - 1) * (2 * c * |K| * (Real.pi ^ 2 / δ) * Real.pi + C * (3 * Real.pi ^ 3 / 2)) +
    Ce, ?_⟩
  have ha : Tendsto (fun L : ℕ ↦ 1 / (L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  filter_upwards [eventually_ge_atTop 2, ha.eventually (ge_mem_nhds hδ)] with L hL haδ
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  set a : ℝ := 1 / L with haL
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hL'
  have hab : δ ≤ Real.pi - a := by linarith
  have : (0 : ℝ) < (L : ℝ) ^ (d - 1) := by positivity
  have hint : ∀ x y : ℝ, IntervalIntegrable (roughInt d L) volume x y := fun x y ↦
    (continuous_roughInt hd L).intervalIntegrable x y
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint δ (Real.pi - a)) (hint _ _),
    add_mul]
  refine add_le_add ?_ (hends L hL).2
  obtain ⟨hi, hle⟩ := integral_roughWeight_div_sin_le hL
  rw [← haL] at hi hle
  set A : ℝ := 2 * c * |K| * (Real.pi ^ 2 / δ) with hAdef
  have hsub : uIcc δ (Real.pi - a) ⊆ uIcc a (Real.pi - a) := by
    rw [uIcc_of_le hab, uIcc_of_le (haδ.trans hab)]
    exact Icc_subset_Icc_left haδ
  have hi' := hi.mono_set hsub
  have hnonneg : ∀ r ∈ Icc a (Real.pi - a), 0 ≤ roughWeight r / (L * Real.sin r) := by
    intro r hr
    have h0 := ha0.trans_le hr.1
    exact div_nonneg (roughWeight_nonneg h0.le) (mul_nonneg (Nat.cast_nonneg _)
      (Real.sin_nonneg_of_nonneg_of_le_pi h0.le (by linarith [hr.2])))
  have hmono : ∫ r in δ..(Real.pi - a), roughWeight r / (L * Real.sin r) ≤
      3 * Real.pi ^ 3 / 2 := by
    refine le_trans ?_ hle
    refine intervalIntegral.integral_mono_interval haδ hab le_rfl ?_ hi
    refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ ?_)
    exact hnonneg r (Ioc_subset_Icc_self hr)
  have hpt : ∀ r ∈ Icc δ (Real.pi - a), roughInt d L r ≤ (L : ℝ) ^ (d - 1) * 2 ^ (d - 1) *
      (A + C * (roughWeight r / (L * Real.sin r))) := by
    intro r hr
    have h0 := hδ.trans_le hr.1
    have hπ : r < Real.pi := by linarith [hr.2]
    have h1 := hA L hL r ⟨haδ.trans hr.1, hr.2⟩
    have hw := roughWeight_nonneg h0.le
    have hw1 : roughWeight r ≤ Real.pi ^ 2 / δ :=
      (roughWeight_le h0 hπ.le).trans (div_le_div_of_nonneg_left (by positivity) hδ hr.1)
    have h2 : c * κ L * (1 + Real.cos ((2 * L + d) * r - φ L)) ≤ 2 * c * |K| := by
      have h3 : κ L ≤ |K| := (hK ⟨L, rfl⟩).trans (le_abs_self K)
      have h4 := Real.cos_le_one ((2 * L + d) * r - φ L)
      have h5 := Real.neg_one_le_cos ((2 * L + d) * r - φ L)
      have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hc0.le)
        (show 0 ≤ 1 + Real.cos ((2 * L + d) * r - φ L) by linarith)
      refine h6.trans ?_
      have h7 := mul_le_mul_of_nonneg_left (show 1 + Real.cos ((2 * L + d) * r - φ L) ≤ 2 by
        linarith) (mul_nonneg hc0.le (abs_nonneg K))
      linarith
    set Q := harmonicProfile d L r *
      (Real.sin (r / 2) ^ (d + 1) * Real.cos (r / 2) ^ (d - 1)) / (L : ℝ) ^ (d - 1) with hQ
    have hQle : Q ≤ 2 * c * |K| + C / (L * Real.sin r) := by
      linarith [(abs_le.1 h1).2]
    have e : roughInt d L r = (L : ℝ) ^ (d - 1) * 2 ^ (d - 1) * (roughWeight r * Q) := by
      rw [roughInt_eq hd L h0 hπ, hQ]
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_left hQle hw).trans ?_
    rw [mul_add, hAdef]
    refine add_le_add ?_ (le_of_eq (by ring))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hw1 (by positivity)
  refine (intervalIntegral.integral_mono_on hab (hint _ _)
    ((intervalIntegrable_const.add (hi'.const_mul _)).const_mul _) hpt).trans ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (hi'.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  have hA0 : 0 ≤ A := by positivity
  have h1 : (Real.pi - a - δ) * A ≤ A * Real.pi := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) hA0
  have h2 := mul_le_mul_of_nonneg_left (add_le_add h1 (mul_le_mul_of_nonneg_left hmono hC.le))
    (show 0 ≤ (L : ℝ) ^ (d - 1) * 2 ^ (d - 1) by positivity)
  refine h2.trans_eq ?_
  ring

private lemma lintegral_ofReal_roughInt (hd : 1 ≤ d) (L : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδπ : δ ≤ Real.pi) :
    ∫⁻ r in Ioo δ Real.pi, ENNReal.ofReal (harmonicProfile d L r * r) *
        ENNReal.ofReal (Real.sin r ^ (d - 1)) =
      ENNReal.ofReal (∫ r in δ..Real.pi, roughInt d L r) := by
  rw [intervalIntegral.integral_of_le hδπ, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal
      ((continuous_roughInt hd L).integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  · refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [roughInt, ENNReal.ofReal_mul (mul_nonneg (harmonicProfile_nonneg d L r)
      (hδ.trans hr.1.le))]
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun r hr ↦ ?_)
    exact roughInt_nonneg d L (hδ.trans hr.1.le) hr.2.le

private lemma roughMass_eq (hd : 1 ≤ d) (L : ℕ) :
    roughMass d L = ENNReal.ofReal (sphereArea (d - 1) / sphereArea d *
      ∫ r in (0 : ℝ)..Real.pi, roughInt d L r) := by
  have h : 0 ≤ sphereArea (d - 1) / sphereArea d := by
    have h1 : ∀ n : ℕ, 0 ≤ sphereArea n := fun n ↦ by
      have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / 2 by positivity)
      unfold sphereArea
      positivity
    exact div_nonneg (h1 _) (h1 _)
  rw [roughMass, sphereMass, lintegral_ofReal_roughInt hd L le_rfl Real.pi_pos.le,
    ENNReal.ofReal_mul h]

/-! ### Theorem 2.3 -/

/-- `L^{d-1} log L / (π_L^{1-1/d} log π_L)` tends to a constant. -/
private lemma tendsto_pow_mul_log_div (hd : 1 ≤ d) :
    Tendsto (fun L : ℕ ↦ (L : ℝ) ^ (d - 1) * Real.log L /
      ((spherePolysDim d L : ℝ) ^ (1 - 1 / (d : ℝ)) * Real.log (spherePolysDim d L))) atTop
      (𝓝 ((2 / Real.Gamma (d + 1)) ^ (1 - 1 / (d : ℝ)) * d)⁻¹) := by
  set ν : ℝ := 2 / Real.Gamma (d + 1) with hν
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hν0 : 0 < ν :=
    div_pos two_pos (Real.Gamma_pos_of_pos (show (0 : ℝ) < d + 1 by positivity))
  have hlog : Tendsto (fun L : ℕ ↦ Real.log L) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hNL := tendsto_spherePolysDim_div hd
  rw [← hν] at hNL
  have h1 := hNL.rpow_const (p := 1 - 1 / (d : ℝ)) (Or.inl hν0.ne')
  have h2 := ((hNL.log hν0.ne').div_atTop hlog).add (tendsto_const_nhds (x := (d : ℝ)))
  rw [zero_add] at h2
  have h3 := (h1.mul h2).inv₀ (mul_ne_zero (Real.rpow_pos_of_pos hν0 _).ne' hd'.ne')
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hNL.eventually (lt_mem_nhds hν0)] with L hL hpos
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  set N : ℝ := (spherePolysDim d L : ℝ)
  have hN0 : 0 < N := by
    have h := mul_pos hpos (pow_pos hL0 d)
    rwa [div_mul_cancel₀ _ (pow_pos hL0 d).ne'] at h
  have e1 : (N / (L : ℝ) ^ d) ^ (1 - 1 / (d : ℝ)) =
      N ^ (1 - 1 / (d : ℝ)) / (L : ℝ) ^ (d - 1) := by
    rw [Real.div_rpow hN0.le (by positivity), ← Real.rpow_natCast_mul hL0.le,
      ← Real.rpow_natCast (L : ℝ) (d - 1), Nat.cast_sub hd, Nat.cast_one, mul_one_sub,
      mul_one_div_cancel hd'.ne']
  have e2 : Real.log (N / (L : ℝ) ^ d) / Real.log L + d = Real.log N / Real.log L := by
    rw [Real.log_div hN0.ne' (by positivity), Real.log_pow]
    field_simp
    ring
  rw [e1, e2, div_mul_div_comm, inv_div]

/-- The constant of Theorem 2.3, from `B_d`, `K_{d,1}` and `π_L ∼ 2 L^d / Γ(d+1)`. -/
private lemma roughConst_eq (hd : 1 ≤ d) :
    2⁻¹ * (2 ^ (d + 2) * sphereArea (d - 1) * Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 /
        (Real.pi * sphereArea d * Real.Gamma (d + 1) ^ 2) *
      ((2 / Real.Gamma (d + 1)) ^ (1 - 1 / (d : ℝ)) * d)⁻¹) * bbmConst d 1 =
      2 ^ (d + 1 / (d : ℝ)) * Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 /
        (d * Real.pi ^ 2 * Real.Gamma (d + 1) ^ (1 + 1 / (d : ℝ))) := by
  set B : ℝ := 2 ^ (d + 2) * sphereArea (d - 1) * Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 /
    (Real.pi * sphereArea d * Real.Gamma (d + 1) ^ 2) with hB
  set ν : ℝ := 2 / Real.Gamma (d + 1) with hν
  set κ₀ : ℝ := 2⁻¹ * (B * (ν ^ (1 - 1 / (d : ℝ)) * d)⁻¹) with hκ₀
  have : (0 : ℝ) < d := by exact_mod_cast hd
  have hG1 := Real.Gamma_pos_of_pos (show (0 : ℝ) < d + 1 by positivity)
  have : ∀ n : ℕ, 0 < sphereArea n := fun n ↦ by
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / 2 by positivity)
    unfold sphereArea
    positivity
  have hωK : sphereArea (d - 1) / sphereArea d * bbmConst d 1 = Real.pi⁻¹ := by
    have e : (((d - 1 : ℕ) : ℝ) + 1) / 2 = (d : ℝ) / 2 := by
      rw [Nat.cast_sub hd, Nat.cast_one, sub_add_cancel]
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (d : ℝ) / 2 by positivity)
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((d : ℝ) + 1) / 2 by positivity)
    have hs : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hp : Real.pi ^ (((d : ℝ) + 1) / 2) = Real.pi ^ ((d : ℝ) / 2) * √Real.pi := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
      ring_nf
    have h2 : Real.Gamma (((1 : ℝ) + 1) / 2) = 1 := by norm_num
    have : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
    have : 0 < Real.pi ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
    unfold sphereArea bbmConst
    rw [e, h2, hp]
    have := Real.pi_ne_zero
    field_simp
    rw [hs]
  have hBK : B * bbmConst d 1 = 2 ^ (d + 2) * Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 /
      (Real.pi ^ 2 * Real.Gamma (d + 1) ^ 2) := by
    have e : B * bbmConst d 1 = 2 ^ (d + 2) * Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 /
        (Real.pi * Real.Gamma (d + 1) ^ 2) *
        (sphereArea (d - 1) / sphereArea d * bbmConst d 1) := by
      rw [hB]
      ring
    rw [e, hωK]
    have := Real.pi_ne_zero
    field_simp
  have h2 : (2 : ℝ) ^ (d + 1 / (d : ℝ)) = 2 ^ (d + 1) / 2 ^ (1 - 1 / (d : ℝ)) := by
    rw [← Real.rpow_natCast 2 (d + 1), ← Real.rpow_sub two_pos]
    push_cast
    ring_nf
  have h3 : Real.Gamma (d + 1) ^ (1 + 1 / (d : ℝ)) =
      Real.Gamma (d + 1) ^ 2 / Real.Gamma (d + 1) ^ (1 - 1 / (d : ℝ)) := by
    rw [← Real.rpow_natCast (Real.Gamma (d + 1)) 2, ← Real.rpow_sub hG1]
    push_cast
    ring_nf
  have e : κ₀ * bbmConst d 1 = 2⁻¹ * (B * bbmConst d 1) *
      (ν ^ (1 - 1 / (d : ℝ)) * d)⁻¹ := by
    rw [hκ₀]
    ring
  rw [e, hBK, h2, h3, hν, Real.div_rpow zero_le_two hG1.le]
  have := Real.rpow_pos_of_pos hG1 (1 - 1 / (d : ℝ))
  have := Real.rpow_pos_of_pos two_pos (1 - 1 / (d : ℝ))
  have := Real.pi_ne_zero
  rw [pow_succ 2 (d + 1), pow_succ 2 d]
  field_simp

/-- The variance of the number of points in `A` is `C_L / 2` times the interaction of `χ_A`. -/
private lemma evariance_countIn_eq (hd : 1 ≤ d) {A : Set (Sph d)} (hA : MeasurableSet A) (L : ℕ)
    (h0m : roughMass d L ≠ 0) (htm : roughMass d L ≠ ⊤) :
    evariance (countIn A) (harmonicEnsemble d L) =
      2⁻¹ * (roughMass d L * sphereInteraction 1
        (fun r ↦ ENNReal.ofReal (harmonicProfile d L r * r) / roughMass d L)
        (A.indicator 1)) := by
  set χ : Sph d → ℝ := A.indicator 1 with hχ
  have hχm : Measurable χ := measurable_const.indicator hA
  have hχi : Integrable χ (normSphereMeasure d) := (integrable_const 1).indicator hA
  have hf2 : Integrable (fun x ↦ (harmonicKernel d L x x).re * χ x ^ 2)
      (normSphereMeasure d) := by
    have e : (fun x ↦ (harmonicKernel d L x x).re * χ x ^ 2) =
        fun x ↦ (spherePolysDim d L : ℝ) * χ x := by
      funext x
      rw [harmonicKernel_self, Complex.natCast_re]
      by_cases hx : x ∈ A <;> simp [hχ, hx]
    rw [e]
    exact hχi.const_mul _
  have h1 : evariance (countIn A) (harmonicEnsemble d L) =
      varianceForm (normSphereMeasure d) (harmonicKernel d L) χ :=
    evariance_linStat_dppMeasure (isProjectionKernel_harmonicKernel hd L)
      (hasTrace_harmonicKernel d L) hχm hf2
  rw [h1, hχ, varianceForm_indicator, ← hχ]
  congr 1
  unfold sphereInteraction
  rw [← lintegral_const_mul' _ _ htm]
  refine lintegral_congr fun x ↦ ?_
  rw [← lintegral_const_mul' _ _ htm]
  refine lintegral_congr fun y ↦ ?_
  have hker : ‖harmonicKernel d L x y‖ₑ ^ 2 =
      ENNReal.ofReal (harmonicProfile d L (geoDist x y)) := by
    rw [← norm_sq_eq_harmonicProfile hd, ← ofReal_norm,
      ENNReal.ofReal_pow (norm_nonneg _)]
  have h0 : 0 ≤ geoDist x y := Real.arccos_nonneg _
  simp only [hker, ENNReal.rpow_one]
  rcases h0.eq_or_lt with h | h
  · have hxy : x = y := by
      have h2 := abs_real_inner_le_norm (x : EuclideanSpace ℝ (Fin (d + 1))) y
      rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, one_mul, abs_le] at h2
      have h3 : (1 : ℝ) ≤ inner ℝ (x : EuclideanSpace ℝ (Fin (d + 1))) y :=
        Real.arccos_eq_zero.1 h.symm
      exact Subtype.ext ((inner_eq_one_iff_of_norm_eq_one
        (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere y)).1 (le_antisymm h2.2 h3))
    simp [hxy]
  · have hr0 : ENNReal.ofReal (geoDist x y) ≠ 0 := (ENNReal.ofReal_pos.2 h).ne'
    rw [ENNReal.ofReal_mul (harmonicProfile_nonneg _ _ _)]
    set e := ‖χ x - χ y‖ₑ
    set k := ENNReal.ofReal (harmonicProfile d L (geoDist x y))
    set r := ENNReal.ofReal (geoDist x y)
    set m := roughMass d L
    have e1 : m * (e / r * (k * r / m)) = (m * m⁻¹) * (r⁻¹ * r) * (e * k) := by
      simp only [div_eq_mul_inv]
      ring
    rw [e1, ENNReal.mul_inv_cancel h0m htm,
      ENNReal.inv_mul_cancel hr0 ENNReal.ofReal_ne_top, one_mul, one_mul]

/-- Formula (35), with the constant corrected:
`C_L / (L^{d-1} log L) → B_d = 2^{d+2} ω_{d-1} Γ(d/2+1)² / (π ω_d Γ(d+1)²)`. -/
theorem tendsto_roughMass (hd : 1 ≤ d) :
    Tendsto (fun L : ℕ ↦ roughMass d L / ENNReal.ofReal ((L : ℝ) ^ (d - 1) * Real.log L)) atTop
      (𝓝 (ENNReal.ofReal (2 ^ (d + 2) * sphereArea (d - 1) * Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 /
        (Real.pi * sphereArea d * Real.Gamma (d + 1) ^ 2)))) := by
  have h := ENNReal.tendsto_ofReal ((tendsto_integral_roughInt hd).const_mul
    (sphereArea (d - 1) / sphereArea d))
  have e : sphereArea (d - 1) / sphereArea d * (2 ^ (d + 1) * jacobiConst d) =
      2 ^ (d + 2) * sphereArea (d - 1) * Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 /
        (Real.pi * sphereArea d * Real.Gamma (d + 1) ^ 2) := by
    rw [jacobiConst]
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with L hL
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog : 0 < Real.log L := Real.log_pos (by linarith)
  have hD : 0 < (L : ℝ) ^ (d - 1) * Real.log L := mul_pos (by positivity) hlog
  rw [roughMass_eq hd, ← ENNReal.ofReal_div_of_pos hD, mul_div_assoc]

/-- The functions `ϱ_L = C_L⁻¹ K_L² d` are radial mollifiers on the sphere. -/
theorem isSphereMollifier_harmonicProfile (hd : 1 ≤ d) :
    IsSphereMollifier d atTop fun (L : ℕ) (r : ℝ) ↦
      ENNReal.ofReal (harmonicProfile d L r * r) / roughMass d L := by
  have hcont : ∀ L : ℕ, Measurable fun r ↦ ENNReal.ofReal (harmonicProfile d L r * r) := fun L ↦
    (((continuous_harmonicProfile hd L).mul continuous_id).measurable).ennreal_ofReal
  have hlim := tendsto_roughMass hd
  set B : ℝ := 2 ^ (d + 2) * sphereArea (d - 1) * Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 /
    (Real.pi * sphereArea d * Real.Gamma (d + 1) ^ 2)
  have hω : ∀ n : ℕ, 0 < sphereArea n := fun n ↦ by
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / 2 by positivity)
    unfold sphereArea
    positivity
  have hB0 : 0 < B := by
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < d / 2 + 1 by positivity)
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < d + 1 by positivity)
    have := hω d
    have := hω (d - 1)
    positivity
  have hBne : ENNReal.ofReal B ≠ 0 := (ENNReal.ofReal_pos.2 hB0).ne'
  have hmass : ∀ᶠ L : ℕ in atTop, roughMass d L ≠ 0 ∧ roughMass d L ≠ ⊤ := by
    filter_upwards [hlim.eventually_ne hBne] with L hL
    refine ⟨fun h ↦ hL (by rw [h, ENNReal.zero_div]), ?_⟩
    rw [roughMass_eq hd]
    exact ENNReal.ofReal_ne_top
  have hgeo : ∀ (L : ℕ) (y : Sph d) (F : ℝ → ℝ≥0∞), Measurable F →
      ∫⁻ x, F (geoDist x y) / roughMass d L ∂normSphereMeasure d =
        sphereMass d F / roughMass d L := by
    intro L y F hF
    rw [lintegral_comp_geoDist hd y (F := fun r ↦ F r / roughMass d L) (hF.div_const _),
      sphereMass]
    simp only [div_eq_mul_inv]
    rw [mul_assoc, ← lintegral_mul_const _ (by fun_prop)]
    congr 1
    exact lintegral_congr fun r ↦ mul_right_comm _ _ _
  refine ⟨fun L ↦ (hcont L).div_const _, fun y ↦ ?_, fun y δ hδ ↦ ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmass] with L hL
    rw [hgeo L y _ (hcont L)]
    exact (ENNReal.div_self hL.1 hL.2).symm
  · set δ' := min δ 1
    have hδ'0 : 0 < δ' := lt_min hδ one_pos
    have hδ'1 : δ' ≤ 1 := min_le_right _ _
    have hpi := Real.pi_gt_three
    obtain ⟨Bf, hBf⟩ := exists_integral_roughInt_far_le hd hδ'0 hδ'1
    set c : ℝ := sphereArea (d - 1) / sphereArea d with hc
    have hc0 : 0 < c := div_pos (hω _) (hω _)
    have hlog : Tendsto (fun L : ℕ ↦ Real.log L) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h0 := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := c * Bf)).div_atTop hlog)
    rw [ENNReal.ofReal_zero] at h0
    have h1 := ENNReal.Tendsto.div h0 (Or.inr hBne) hlim (Or.inl ENNReal.ofReal_ne_top)
    rw [ENNReal.zero_div] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hBf, hmass, eventually_ge_atTop 2] with L hL _ hL2
    have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL2
    have hP : (0 : ℝ) < (L : ℝ) ^ (d - 1) := by positivity
    have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
    have hD : 0 < (L : ℝ) ^ (d - 1) * Real.log L := mul_pos hP hlogL
    set F : ℝ → ℝ≥0∞ := (Ici δ').indicator fun r ↦ ENNReal.ofReal (harmonicProfile d L r * r)
      with hF
    have hFm : Measurable F := (hcont L).indicator measurableSet_Ici
    have hle : ∫⁻ x in {x | δ ≤ geoDist x y},
        ENNReal.ofReal (harmonicProfile d L (geoDist x y) * geoDist x y) / roughMass d L
          ∂normSphereMeasure d ≤ sphereMass d F / roughMass d L := by
      rw [← hgeo L y F hFm]
      refine (setLIntegral_mono' (measurableSet_le measurable_const
        (by unfold geoDist; fun_prop)) fun x hx ↦ ?_).trans (setLIntegral_le_lintegral _ _)
      have h : geoDist x y ∈ Ici δ' := (min_le_left _ _).trans hx
      rw [hF, indicator_of_mem h]
    have hmassF : sphereMass d F ≤ ENNReal.ofReal (c * (Bf * (L : ℝ) ^ (d - 1))) := by
      rw [sphereMass, ← hc, ENNReal.ofReal_mul hc0.le]
      gcongr
      have e : ∀ r, F r * ENNReal.ofReal (Real.sin r ^ (d - 1)) = (Ici δ').indicator
          (fun r ↦ ENNReal.ofReal (harmonicProfile d L r * r) *
            ENNReal.ofReal (Real.sin r ^ (d - 1))) r := fun r ↦ by
        by_cases h : r ∈ Ici δ'
        · simp only [hF, indicator_of_mem h]
        · simp only [hF, indicator_of_notMem h, zero_mul]
      simp only [e]
      rw [setLIntegral_indicator measurableSet_Ici]
      have hsub : Ici δ' ∩ Ioo 0 Real.pi ⊆ Ico δ' Real.pi := fun r hr ↦ ⟨hr.1, hr.2.2⟩
      refine (lintegral_mono_set hsub).trans ?_
      rw [setLIntegral_congr Ioo_ae_eq_Ico.symm,
        lintegral_ofReal_roughInt hd L hδ'0.le (by linarith)]
      exact ENNReal.ofReal_le_ofReal hL
    refine hle.trans ((ENNReal.div_le_div_right hmassF _).trans_eq ?_)
    have e : ENNReal.ofReal (c * (Bf * (L : ℝ) ^ (d - 1))) =
        ENNReal.ofReal (c * Bf / Real.log L) *
          ENNReal.ofReal ((L : ℝ) ^ (d - 1) * Real.log L) := by
      rw [← ENNReal.ofReal_mul' hD.le]
      congr 1
      field_simp
    have hD0 : ENNReal.ofReal ((L : ℝ) ^ (d - 1) * Real.log L) ≠ 0 :=
      (ENNReal.ofReal_pos.2 hD).ne'
    rw [e, ← ENNReal.mul_div_mul_right (ENNReal.ofReal (c * Bf / Real.log L))
      (roughMass d L / ENNReal.ofReal ((L : ℝ) ^ (d - 1) * Real.log L)) hD0
      ENNReal.ofReal_ne_top, ENNReal.div_mul_cancel hD0 ENNReal.ofReal_ne_top]

/-- **Theorem 2.3** with the total variation of the characteristic function, `d ≥ 1`. The total
variation is defined with the normalized measure. -/
theorem tendsto_evariance_countIn_harmonicEnsemble_spherePerimeter (hd : 1 ≤ d) {A : Set (Sph d)}
    (hA : MeasurableSet A) :
    Tendsto (fun L : ℕ ↦ evariance (countIn A) (harmonicEnsemble d L) /
        ENNReal.ofReal ((spherePolysDim d L : ℝ) ^ (1 - 1 / (d : ℝ)) *
          Real.log (spherePolysDim d L))) atTop
      (𝓝 (ENNReal.ofReal (2 ^ (d + 1 / (d : ℝ)) * Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 /
          (d * Real.pi ^ 2 * Real.Gamma (d + 1) ^ (1 + 1 / (d : ℝ)))) * spherePerimeter A)) := by
  set χ : Sph d → ℝ := A.indicator 1 with hχ
  have hχi : Integrable χ (normSphereMeasure d) := (integrable_const 1).indicator hA
  have hmol := isSphereMollifier_harmonicProfile hd
  have hI := tendsto_sphereInteraction_one hd hχi hmol
  have hm := tendsto_roughMass hd
  set ϱ : ℕ → ℝ → ℝ≥0∞ := fun L r ↦
    ENNReal.ofReal (harmonicProfile d L r * r) / roughMass d L
  set B : ℝ := 2 ^ (d + 2) * sphereArea (d - 1) * Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 /
    (Real.pi * sphereArea d * Real.Gamma (d + 1) ^ 2) with hB
  set ν : ℝ := 2 / Real.Gamma (d + 1) with hν
  have : (0 : ℝ) < d := by exact_mod_cast hd
  have hG1 := Real.Gamma_pos_of_pos (show (0 : ℝ) < d + 1 by positivity)
  have hν0 : 0 < ν := div_pos two_pos hG1
  have hω : ∀ n : ℕ, 0 < sphereArea n := fun n ↦ by
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / 2 by positivity)
    unfold sphereArea
    positivity
  have hB0 : 0 < B := by
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < d / 2 + 1 by positivity)
    have := hω d
    have := hω (d - 1)
    positivity
  have hBne : ENNReal.ofReal B ≠ 0 := (ENNReal.ofReal_pos.2 hB0).ne'
  have hNL := tendsto_spherePolysDim_div hd
  rw [← hν] at hNL
  have hratio := tendsto_pow_mul_log_div hd
  rw [← hν] at hratio
  set κ₀ : ℝ := 2⁻¹ * (B * (ν ^ (1 - 1 / (d : ℝ)) * d)⁻¹) with hκ₀
  have hκ₀0 : 0 < κ₀ := by
    have := Real.rpow_pos_of_pos hν0 (1 - 1 / (d : ℝ))
    positivity
  have hA1 : Tendsto (fun L : ℕ ↦ (2⁻¹ : ℝ≥0∞) *
      (roughMass d L / ENNReal.ofReal ((L : ℝ) ^ (d - 1) * Real.log L)) *
      ENNReal.ofReal ((L : ℝ) ^ (d - 1) * Real.log L /
        ((spherePolysDim d L : ℝ) ^ (1 - 1 / (d : ℝ)) * Real.log (spherePolysDim d L)))) atTop
      (𝓝 (ENNReal.ofReal κ₀)) := by
    have h := ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul (a := 2⁻¹) hm
      (Or.inr (by simp))) (Or.inr ENNReal.ofReal_ne_top) (ENNReal.tendsto_ofReal hratio)
      (Or.inr (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top))
    have e : (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal B *
        ENNReal.ofReal (ν ^ (1 - 1 / (d : ℝ)) * d)⁻¹ = ENNReal.ofReal κ₀ := by
      rw [hκ₀, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hB0.le,
        ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, mul_assoc]
    rwa [e] at h
  have hfin := ENNReal.Tendsto.mul hA1 (Or.inl (ENNReal.ofReal_pos.2 hκ₀0).ne') hI
    (Or.inr ENNReal.ofReal_ne_top)
  have hconst : ENNReal.ofReal κ₀ * (ENNReal.ofReal (bbmConst d 1) * sphereTotalVar χ) =
      ENNReal.ofReal (2 ^ (d + 1 / (d : ℝ)) * Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 /
          (d * Real.pi ^ 2 * Real.Gamma (d + 1) ^ (1 + 1 / (d : ℝ)))) * spherePerimeter A := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hκ₀0.le, hκ₀, hB, hν, roughConst_eq hd]
    rfl
  rw [hconst] at hfin
  refine hfin.congr' ?_
  have hBm : ∀ᶠ L : ℕ in atTop, roughMass d L ≠ 0 ∧ roughMass d L ≠ ⊤ := by
    filter_upwards [hm.eventually_ne hBne] with L hL
    refine ⟨fun h ↦ hL (by rw [h, ENNReal.zero_div]), ?_⟩
    rw [roughMass_eq hd]
    exact ENNReal.ofReal_ne_top
  have hbig : ∀ᶠ L : ℕ in atTop, 2 ≤ (spherePolysDim d L : ℝ) := by
    have h := hNL.pos_mul_atTop hν0 ((tendsto_pow_atTop (show d ≠ 0 by omega)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
    have h' : Tendsto (fun L : ℕ ↦ (spherePolysDim d L : ℝ)) atTop atTop := by
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with L hL
      have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
      exact div_mul_cancel₀ _ (pow_pos hL0 d).ne'
    exact h'.eventually_ge_atTop 2
  filter_upwards [hBm, eventually_ge_atTop 2, hbig] with L hmL hL hN2
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have : (0 : ℝ) < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  have hD : 0 < (L : ℝ) ^ (d - 1) * Real.log L := mul_pos (by positivity) hlogL
  have hD0 : ENNReal.ofReal ((L : ℝ) ^ (d - 1) * Real.log L) ≠ 0 :=
    (ENNReal.ofReal_pos.2 hD).ne'
  have hvar := evariance_countIn_eq hd hA L hmL.1 hmL.2
  rw [← hχ] at hvar
  have hN0 : 0 < (spherePolysDim d L : ℝ) ^ (1 - 1 / (d : ℝ)) *
      Real.log (spherePolysDim d L) :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.log_pos (by linarith))
  rw [hvar, ENNReal.ofReal_div_of_pos hN0]
  simp only [div_eq_mul_inv]
  have hc := ENNReal.inv_mul_cancel hD0
    (ENNReal.ofReal_ne_top (r := (L : ℝ) ^ (d - 1) * Real.log L))
  set t := ENNReal.ofReal ((L : ℝ) ^ (d - 1) * Real.log L)
  set N := ENNReal.ofReal ((spherePolysDim d L : ℝ) ^ (1 - 1 / (d : ℝ)) *
    Real.log (spherePolysDim d L))
  have key : ∀ a b c : ℝ≥0∞, a * (b * t⁻¹) * (t * N⁻¹) * c = a * (b * c) * N⁻¹ := by
    intro a b c
    rw [show a * (b * t⁻¹) * (t * N⁻¹) * c = (t⁻¹ * t) * (a * (b * c) * N⁻¹) by ring, hc,
      one_mul]
  exact key _ _ _

/-- **Theorem 2.3**: `Var (n_A) / (N^{1-1/d} log N) → C_d H^{d-1}(∂_* A)` for the harmonic ensemble
on `𝕊^d`, `d ≥ 2`, and any Borel set, where
`C_d = 2^{d+1/d} Γ(d/2+1)² / (d π² ω_d Γ(d+1)^{1+1/d})`. The constant of the paper is not
correct. -/
theorem tendsto_evariance_countIn_harmonicEnsemble (hd : 2 ≤ d) {A : Set (Sph d)}
    (hA : MeasurableSet A) :
    Tendsto (fun L : ℕ ↦ evariance (countIn A) (harmonicEnsemble d L) /
        ENNReal.ofReal ((spherePolysDim d L : ℝ) ^ (1 - 1 / (d : ℝ)) *
          Real.log (spherePolysDim d L))) atTop
      (𝓝 (ENNReal.ofReal (2 ^ (d + 1 / (d : ℝ)) * Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 /
          (d * Real.pi ^ 2 * sphereArea d * Real.Gamma (d + 1) ^ (1 + 1 / (d : ℝ)))) *
        μHE[d - 1] (TauCeti.essentialBoundary (normSphereMeasure d) A))) := by
  have h := tendsto_evariance_countIn_harmonicEnsemble_spherePerimeter (show 1 ≤ d by omega) hA
  have hω : 0 < sphereArea d := by
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((d : ℝ) + 1) / 2 by positivity)
    unfold sphereArea
    positivity
  have hG := Real.Gamma_pos_of_pos (show (0 : ℝ) < d + 1 by positivity)
  rw [spherePerimeter_eq_euclideanHausdorffMeasure hd hA, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)] at h
  convert h using 4
  rw [← div_eq_mul_inv, div_div]
  ring

end LinearStatistics
