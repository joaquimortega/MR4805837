/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.HarmonicKernel
public import LinearStatistics.QuadraticForms
public import LinearStatistics.RiemannLebesgue
public import LinearStatistics.CentralLimit
import AnalysisToolkit.Sphere.Euclidean.Dimension

/-!
# Smooth linear statistics of the harmonic ensemble

Theorem 2.2 of the paper: the limit (10) of the variance of `∑ f(x_i)` divided by `N^{1-1/d}`, the
equivalence of the limit seminorm with `[f]_{1/2}`, the bound of the variance that is uniform in
`N`, the error of the Monte Carlo method and the central limit theorem.

One bound, `|K_L|² sin^{d+1}(θ/2) cos^{d-1}(θ/2) ≤ B L^{d-1}`, holds everywhere, also near the
diagonal and near the antipodes (`exists_normSq_mul_weight_le`). So (10) needs no decomposition of
`𝕊^d × 𝕊^d`: the asymptotic formula (17) is used pointwise, with dominated convergence for the
error term and the Riemann–Lebesgue lemma for the cosine. If `f ∉ H^{1/2}`, the quotient
`|f(x)-f(y)|² / (sin^{d+1} cos^{d-1})` is truncated at height `n`. See items 1.5 and 2.8 of
`NOTEBOOK.md`.

The central limit theorem comes from `tendsto_integral_exp_linStat` (`CentralLimit.lean`), see item
2.9 of `NOTEBOOK.md`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal InnerProductSpace
open ProbabilityTheory

namespace LinearStatistics

variable {d : ℕ}

/-- The weight `sin^{d+1}(θ/2) cos^{d-1}(θ/2)`, where `θ = d(x, y)`. -/
private def weight (d : ℕ) (x y : Sph d) : ℝ :=
  Real.sin (geoDist x y / 2) ^ (d + 1) * Real.cos (geoDist x y / 2) ^ (d - 1)

private theorem measurable_geoDist_prod : Measurable fun p : Sph d × Sph d ↦ geoDist p.1 p.2 :=
  (Real.continuous_arccos.comp (by fun_prop)).measurable

private theorem measurable_weight : Measurable fun p : Sph d × Sph d ↦ weight d p.1 p.2 := by
  have := measurable_geoDist_prod (d := d)
  unfold weight
  fun_prop

private theorem measurable_normSq_harmonicKernel (hd : 1 ≤ d) (L : ℕ) :
    Measurable fun p : Sph d × Sph d ↦ ‖harmonicKernel d L p.1 p.2‖ ^ 2 := by
  have h : Measurable fun p : Sph d × Sph d ↦ harmonicKernel d L p.1 p.2 :=
    (isProjectionKernel_harmonicKernel hd L).measurable
  exact h.norm.pow_const 2

private theorem half_geoDist_bounds (x y : Sph d) :
    0 ≤ Real.sin (geoDist x y / 2) ∧ 0 ≤ Real.cos (geoDist x y / 2) := by
  have h0 := geoDist_nonneg x y
  have hπ := geoDist_le_pi x y
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]),
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩⟩

private theorem weight_nonneg (x y : Sph d) : 0 ≤ weight d x y :=
  mul_nonneg (pow_nonneg (half_geoDist_bounds x y).1 _) (pow_nonneg (half_geoDist_bounds x y).2 _)

private theorem weight_le_one (x y : Sph d) : weight d x y ≤ 1 :=
  (mul_le_of_le_one_left (pow_nonneg (half_geoDist_bounds x y).2 _)
    (pow_le_one₀ (half_geoDist_bounds x y).1 (Real.sin_le_one _))).trans
      (pow_le_one₀ (half_geoDist_bounds x y).2 (Real.cos_le_one _))

private theorem weight_le_pow (x y : Sph d) : weight d x y ≤ geoDist x y ^ (d + 1) := by
  have h0 := geoDist_nonneg x y
  have hs : Real.sin (geoDist x y / 2) ≤ geoDist x y :=
    (Real.sin_le (by linarith)).trans (by linarith)
  refine le_trans (mul_le_of_le_one_right (pow_nonneg (half_geoDist_bounds x y).1 _)
    (pow_le_one₀ (half_geoDist_bounds x y).2 (Real.cos_le_one _))) ?_
  exact pow_le_pow_left₀ (half_geoDist_bounds x y).1 hs _

private theorem weight_le_pow_pi_sub (x y : Sph d) :
    weight d x y ≤ (Real.pi - geoDist x y) ^ (d - 1) := by
  have hπ := geoDist_le_pi x y
  have hc : Real.cos (geoDist x y / 2) ≤ Real.pi - geoDist x y := by
    rw [← Real.sin_pi_div_two_sub]
    exact (Real.sin_le (by linarith)).trans (by linarith)
  refine le_trans (mul_le_of_le_one_left (pow_nonneg (half_geoDist_bounds x y).2 _)
    (pow_le_one₀ (half_geoDist_bounds x y).1 (Real.sin_le_one _))) ?_
  exact pow_le_pow_left₀ (half_geoDist_bounds x y).2 hc _

private theorem weight_pos {x y : Sph d} (h0 : 0 < geoDist x y) (hπ : geoDist x y < Real.pi) :
    0 < weight d x y := by
  have hs : 0 < Real.sin (geoDist x y / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos (geoDist x y / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  unfold weight
  positivity

/-- Almost every pair of points is neither equal nor antipodal. -/
private theorem ae_geoDist_mem_Ioo (hd : 1 ≤ d) :
    ∀ᵐ p ∂(normSphereMeasure d).prod (normSphereMeasure d),
      geoDist p.1 p.2 ∈ Ioo 0 Real.pi := by
  have h (a : ℝ) : ∀ᵐ p ∂(normSphereMeasure d).prod (normSphereMeasure d),
      geoDist p.1 p.2 ≠ a := by
    have h0 := map_geoDist_absolutelyContinuous hd (measure_singleton (μ := volume) a)
    rw [Measure.map_apply measurable_geoDist_prod (measurableSet_singleton a)] at h0
    exact measure_eq_zero_iff_ae_notMem.1 h0
  filter_upwards [h 0, h Real.pi] with p h0 h1
  exact ⟨lt_of_le_of_ne (geoDist_nonneg _ _) h0.symm, lt_of_le_of_ne (geoDist_le_pi _ _) h1⟩

/-- The pointwise bound within distance `1/L` of the diagonal. -/
private lemma normSq_mul_weight_le_of_lt (hd : 1 ≤ d) {C : ℝ} (hC : 0 ≤ C) {L : ℕ} (hL : 0 < L)
    {x y : Sph d}
    (hK : ‖harmonicKernel d L x y‖ ≤ C * (L : ℝ) ^ d / (1 + L * geoDist x y))
    (h : geoDist x y < 1 / L) :
    ‖harmonicKernel d L x y‖ ^ 2 * weight d x y ≤ C ^ 2 * (L : ℝ) ^ (d - 1) := by
  have : (0 : ℝ) < L := by exact_mod_cast hL
  have hθ0 := geoDist_nonneg x y
  have hKn : ‖harmonicKernel d L x y‖ ≤ C * (L : ℝ) ^ d :=
    hK.trans (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity)))
  have hw : weight d x y ≤ (1 / L) ^ (d + 1) :=
    (weight_le_pow x y).trans (pow_le_pow_left₀ hθ0 h.le _)
  have hpow : (L : ℝ) ^ d = L ^ (d - 1) * L := by rw [← pow_succ, Nat.sub_add_cancel hd]
  calc ‖harmonicKernel d L x y‖ ^ 2 * weight d x y
      ≤ (C * (L : ℝ) ^ d) ^ 2 * (1 / L) ^ (d + 1) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hKn 2) hw (weight_nonneg x y) (sq_nonneg _)
    _ = C ^ 2 * (L : ℝ) ^ (d - 1) := by
        rw [show d + 1 = (d - 1) + 2 by omega, hpow, one_div, inv_pow, pow_add]
        field_simp

/-- The pointwise bound within distance `1/L` of the antipode. -/
private lemma normSq_mul_weight_le_of_pi_sub_lt (hd : 1 ≤ d) {C : ℝ} (hC : 0 ≤ C) {L : ℕ}
    (hL : 2 ≤ L) {x y : Sph d}
    (hK : ‖harmonicKernel d L x y‖ ≤ C * (L : ℝ) ^ d / (1 + L * geoDist x y))
    (h : Real.pi - 1 / L < geoDist x y) :
    ‖harmonicKernel d L x y‖ ^ 2 * weight d x y ≤ C ^ 2 * (L : ℝ) ^ (d - 1) := by
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have : (0 : ℝ) < L := by linarith
  have := geoDist_nonneg x y
  have hθπ := geoDist_le_pi x y
  have hhalf : 1 / (L : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hL2
  have hθ1 : 1 ≤ geoDist x y := by linarith [Real.pi_gt_three]
  have hpow : (L : ℝ) ^ d = L ^ (d - 1) * L := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have hKn : ‖harmonicKernel d L x y‖ ≤ C * (L : ℝ) ^ (d - 1) := by
    refine hK.trans ?_
    rw [div_le_iff₀ (by positivity), hpow]
    have : (L : ℝ) ≤ 1 + L * geoDist x y := by nlinarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hw : weight d x y ≤ (1 / L) ^ (d - 1) :=
    (weight_le_pow_pi_sub x y).trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  calc ‖harmonicKernel d L x y‖ ^ 2 * weight d x y
      ≤ (C * (L : ℝ) ^ (d - 1)) ^ 2 * (1 / L) ^ (d - 1) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hKn 2) hw (weight_nonneg x y) (sq_nonneg _)
    _ = C ^ 2 * (L : ℝ) ^ (d - 1) := by
        rw [one_div, inv_pow]
        field_simp

/-- The pointwise bound away from the diagonal and the antipode, from the formula (17). -/
private lemma normSq_mul_weight_le_of_mem_Icc {C c k K φ : ℝ} (hC : 0 ≤ C) (hk : |k| ≤ K) {L : ℕ}
    (hL : 2 ≤ L) {x y : Sph d} (h1 : 1 / (L : ℝ) ≤ geoDist x y)
    (h2 : geoDist x y ≤ Real.pi - 1 / L)
    (h : |‖harmonicKernel d L x y‖ ^ 2 * weight d x y / (L : ℝ) ^ (d - 1) -
      c * k * (1 + Real.cos ((2 * L + d) * geoDist x y - φ))| ≤
        C / (L * Real.sin (geoDist x y))) :
    ‖harmonicKernel d L x y‖ ^ 2 * weight d x y ≤
      (|c| * K * 2 + C * Real.pi / 2) * (L : ℝ) ^ (d - 1) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL1 : (0 : ℝ) ≤ 1 / L := by positivity
  set θ := geoDist x y
  have hsin : 2 / Real.pi / L ≤ Real.sin θ := by
    have key (t : ℝ) (ht : 1 / (L : ℝ) ≤ t) (ht2 : t ≤ Real.pi / 2) :
        2 / Real.pi / L ≤ Real.sin t := by
      refine le_trans ?_ (Real.mul_le_sin (le_trans hL1 ht) ht2)
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left ht (by positivity)
    rcases le_total θ (Real.pi / 2) with h | h
    · exact key θ h1 h
    · rw [← Real.sin_pi_sub]
      exact key _ (by linarith) (by linarith)
  have hsin0 : 0 < Real.sin θ := lt_of_lt_of_le (by positivity) hsin
  have herr : C / (L * Real.sin θ) ≤ C * Real.pi / 2 := by
    have : 2 / Real.pi ≤ L * Real.sin θ := by
      rw [div_le_iff₀ hL0] at hsin
      linarith
    refine (div_le_div_of_nonneg_left hC (by positivity) this).trans_eq ?_
    field_simp
  have hmain : c * k * (1 + Real.cos ((2 * L + d) * θ - φ)) ≤ |c| * K * 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    have h2 : |1 + Real.cos ((2 * L + d) * θ - φ)| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [Real.neg_one_le_cos ((2 * L + d) * θ - φ),
        Real.cos_le_one ((2 * L + d) * θ - φ)]
    have : 0 ≤ K := (abs_nonneg k).trans hk
    gcongr
  rw [← div_le_iff₀ (by positivity)]
  linarith [(abs_le.1 h).2]

/-- `|K_L|² sin^{d+1}(θ/2) cos^{d-1}(θ/2) ≤ B L^{d-1}`, everywhere and for every `L`. -/
private theorem exists_normSq_mul_weight_le (hd : 1 ≤ d) :
    ∃ B : ℝ, 0 < B ∧ ∀ (L : ℕ) (x y : Sph d),
      ‖harmonicKernel d L x y‖ ^ 2 * weight d x y ≤ B * (max L 1 : ℕ) ^ (d - 1) := by
  obtain ⟨C, hC, hK⟩ := exists_norm_harmonicKernel_le hd
  obtain ⟨C', κ, φ, hC', hκ, h17⟩ := exists_abs_norm_harmonicKernel_sq_sub_le hd
  obtain ⟨Kκ, hKκ⟩ := hκ.abs.bddAbove_range
  have hsmall (L : ℕ) : ∃ M : ℝ, ∀ x y : Sph d, ‖harmonicKernel d L x y‖ ≤ M := by
    have hc : Continuous fun p : Sph d × Sph d ↦ harmonicKernel d L p.1 p.2 := by
      unfold harmonicKernel
      fun_prop
    obtain ⟨M, hM⟩ := (isCompact_range hc.norm).bddAbove
    exact ⟨M, fun x y ↦ hM ⟨(x, y), rfl⟩⟩
  obtain ⟨M0, h0⟩ := hsmall 0
  obtain ⟨M1, h1⟩ := hsmall 1
  set c := jacobiConst d
  set B : ℝ := M0 ^ 2 + M1 ^ 2 + C ^ 2 + (|c| * |Kκ| * 2 + C' * Real.pi / 2) + 1 with hB
  have hrest : 0 ≤ |c| * |Kκ| * 2 + C' * Real.pi / 2 := by positivity
  refine ⟨B, by positivity, fun L x y ↦ ?_⟩
  have hsm (M : ℝ) (h : ‖harmonicKernel d L x y‖ ≤ M) :
      ‖harmonicKernel d L x y‖ ^ 2 * weight d x y ≤ M ^ 2 :=
    (mul_le_of_le_one_right (sq_nonneg _) (weight_le_one x y)).trans
      (pow_le_pow_left₀ (norm_nonneg _) h 2)
  rcases lt_or_ge L 2 with hL | hL
  · have e : (max L 1 : ℕ) = 1 := by omega
    rw [e, Nat.cast_one, one_pow, mul_one]
    interval_cases L
    · exact (hsm _ (h0 x y)).trans (by nlinarith [sq_nonneg M1, sq_nonneg C])
    · exact (hsm _ (h1 x y)).trans (by nlinarith [sq_nonneg M0, sq_nonneg C])
  rw [show (max L 1 : ℕ) = L by omega]
  have hP : (0 : ℝ) ≤ (L : ℝ) ^ (d - 1) := by positivity
  have hCB : C ^ 2 ≤ B := by nlinarith [sq_nonneg M0, sq_nonneg M1]
  have hKb := hK L (by omega) x y
  rcases lt_or_ge (geoDist x y) (1 / L) with hnear | hnear
  · exact (normSq_mul_weight_le_of_lt hd hC.le (by omega) hKb hnear).trans
      (mul_le_mul_of_nonneg_right hCB hP)
  rcases lt_or_ge (Real.pi - 1 / L) (geoDist x y) with hanti | hanti
  · exact (normSq_mul_weight_le_of_pi_sub_lt hd hC.le hL hKb hanti).trans
      (mul_le_mul_of_nonneg_right hCB hP)
  have hk : |κ L| ≤ |Kκ| := (hKκ ⟨L, rfl⟩).trans (le_abs_self _)
  refine (normSq_mul_weight_le_of_mem_Icc hC'.le hk hL hnear hanti
    (h17 L hL x y hnear hanti)).trans (mul_le_mul_of_nonneg_right ?_ hP)
  linarith [sq_nonneg M0, sq_nonneg M1, sq_nonneg C]

/-- The formula (17) on `𝕊^d × 𝕊^d`: the error is uniformly bounded and tends to zero almost
everywhere. -/
private lemma exists_tendsto_normSq_sub_cos (hd : 1 ≤ d) :
    ∃ (κ φ : ℕ → ℝ) (M : ℝ), Tendsto κ atTop (𝓝 1) ∧
      (∀ᶠ L : ℕ in atTop, ∀ p : Sph d × Sph d,
        ‖‖harmonicKernel d L p.1 p.2‖ ^ 2 * weight d p.1 p.2 / (L : ℝ) ^ (d - 1) -
          jacobiConst d * κ L * (1 + Real.cos ((2 * L + d) * geoDist p.1 p.2 - φ L))‖ ≤ M) ∧
      ∀ᵐ p ∂(normSphereMeasure d).prod (normSphereMeasure d), Tendsto (fun L : ℕ ↦
        ‖harmonicKernel d L p.1 p.2‖ ^ 2 * weight d p.1 p.2 / (L : ℝ) ^ (d - 1) -
          jacobiConst d * κ L * (1 + Real.cos ((2 * L + d) * geoDist p.1 p.2 - φ L)))
        atTop (𝓝 0) := by
  obtain ⟨B, -, hbound⟩ := exists_normSq_mul_weight_le hd
  obtain ⟨C', κ, φ, -, hκ, h17⟩ := exists_abs_norm_harmonicKernel_sq_sub_le hd
  obtain ⟨Kκ, hKκ⟩ := hκ.abs.bddAbove_range
  set c := jacobiConst d
  refine ⟨κ, φ, B + |c| * |Kκ| * 2, hκ, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with L hL p
    have h1 : ‖‖harmonicKernel d L p.1 p.2‖ ^ 2 * weight d p.1 p.2 / (L : ℝ) ^ (d - 1)‖ ≤ B := by
      have h := hbound L p.1 p.2
      rw [show (max L 1 : ℕ) = L by omega, ← div_le_iff₀ (by positivity)] at h
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (weight_nonneg _ _))
        (by positivity))]
      exact h
    have h2 : ‖c * κ L * (1 + Real.cos ((2 * L + d) * geoDist p.1 p.2 - φ L))‖ ≤
        |c| * |Kκ| * 2 := by
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h3 : |κ L| ≤ |Kκ| := (hKκ ⟨L, rfl⟩).trans (le_abs_self _)
      have h4 : ‖1 + Real.cos ((2 * L + d) * geoDist p.1 p.2 - φ L)‖ ≤ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, Real.norm_eq_abs]
        linarith [Real.abs_cos_le_one ((2 * L + d) * geoDist p.1 p.2 - φ L)]
      gcongr
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  · filter_upwards [ae_geoDist_mem_Ioo hd] with p hp
    refine squeeze_zero_norm' (a := fun L : ℕ ↦ C' / Real.sin (geoDist p.1 p.2) / L) ?_
      (tendsto_natCast_atTop_atTop.const_div_atTop _)
    have hlim : Tendsto (fun L : ℕ ↦ 1 / (L : ℝ)) atTop (𝓝 0) :=
      tendsto_natCast_atTop_atTop.const_div_atTop _
    filter_upwards [eventually_ge_atTop 2, hlim.eventually_le_const hp.1,
      hlim.eventually_le_const (sub_pos.2 hp.2)] with L hL h1 h2
    have h := h17 L hL p.1 p.2 h1 (by linarith)
    rw [Real.norm_eq_abs, div_div, mul_comm (Real.sin _)]
    exact h

/-- The weak limit of `|K_L|² sin^{d+1}(θ/2) cos^{d-1}(θ/2) / L^{d-1}` against `L¹` functions. -/
private theorem tendsto_integral_mul_normSq (hd : 1 ≤ d) {G : Sph d × Sph d → ℝ}
    (hG : Integrable G ((normSphereMeasure d).prod (normSphereMeasure d))) :
    Tendsto (fun L : ℕ ↦ ∫ p, G p * (‖harmonicKernel d L p.1 p.2‖ ^ 2 * weight d p.1 p.2 /
        (L : ℝ) ^ (d - 1)) ∂(normSphereMeasure d).prod (normSphereMeasure d)) atTop
      (𝓝 (jacobiConst d * ∫ p, G p ∂(normSphereMeasure d).prod (normSphereMeasure d))) := by
  set ν := (normSphereMeasure d).prod (normSphereMeasure d)
  set c := jacobiConst d
  set θ : Sph d × Sph d → ℝ := fun p ↦ geoDist p.1 p.2
  set H : ℕ → Sph d × Sph d → ℝ := fun L p ↦
    ‖harmonicKernel d L p.1 p.2‖ ^ 2 * weight d p.1 p.2 / (L : ℝ) ^ (d - 1) with hH
  obtain ⟨κ, φ, M, hκ, hEb, hElim⟩ := exists_tendsto_normSq_sub_cos hd
  set C : ℕ → Sph d × Sph d → ℝ := fun L p ↦ Real.cos ((2 * L + d) * θ p - φ L) with hCdef
  set E : ℕ → Sph d × Sph d → ℝ := fun L p ↦ H L p - c * κ L * (1 + C L p) with hE
  have hθm : Measurable θ := measurable_geoDist_prod
  have hHm (L : ℕ) : Measurable (H L) :=
    ((measurable_normSq_harmonicKernel hd L).mul measurable_weight).div_const _
  have hCm (L : ℕ) : Measurable (C L) := by
    simp only [hCdef]
    fun_prop
  have hEm (L : ℕ) : Measurable (E L) :=
    (hHm L).sub ((measurable_const.add (hCm L)).const_mul _)
  have hC1 (L : ℕ) (p) : ‖C L p‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hGm := hG.aestronglyMeasurable
  have hT1 : Tendsto (fun L ↦ c * κ L * ∫ p, G p ∂ν) atTop (𝓝 (c * 1 * ∫ p, G p ∂ν)) :=
    (hκ.const_mul c).mul_const _
  have hT2 : Tendsto (fun L ↦ c * κ L * ∫ p, G p * C L p ∂ν) atTop (𝓝 (c * 1 * 0)) := by
    refine (hκ.const_mul c).mul ?_
    exact tendsto_integral_mul_cos hG hθm (map_geoDist_absolutelyContinuous hd)
      (Λ := fun L : ℕ ↦ 2 * (L : ℝ) + d) (φ := φ)
      ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
  have hT3 : Tendsto (fun L ↦ ∫ p, G p * E L p ∂ν) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := ν) (l := atTop)
      (F := fun L p ↦ G p * E L p) (f := fun _ ↦ (0 : ℝ))
      (fun p ↦ ‖G p‖ * M)
      (.of_forall fun L ↦ hGm.mul (hEm L).aestronglyMeasurable)
      (by
        filter_upwards [hEb] with L hL
        refine .of_forall fun p ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hL p) (norm_nonneg _))
      (hG.norm.mul_const _)
      (by
        filter_upwards [hElim] with p hp
        simpa using hp.const_mul (G p))
    simpa using h
  have h := (hT1.add hT2).add hT3
  simp only [mul_one, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [hEb] with L hL
  have i1 : Integrable (fun p ↦ G p * C L p) ν :=
    hG.mul_bdd (hCm L).aestronglyMeasurable (.of_forall (hC1 L))
  have i2 : Integrable (fun p ↦ G p * E L p) ν :=
    hG.mul_bdd (hEm L).aestronglyMeasurable (.of_forall hL)
  have i0 : Integrable (fun p ↦ c * κ L * G p) ν := hG.const_mul _
  have i1' : Integrable (fun p ↦ c * κ L * (G p * C L p)) ν := i1.const_mul _
  have i01 : Integrable (fun p ↦ c * κ L * G p + c * κ L * (G p * C L p)) ν := i0.add i1'
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i0 i1', ← integral_add i01 i2]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [hE, hH]
  ring

/-- The same limit for nonnegative functions, integrable or not. -/
private theorem tendsto_lintegral_mul_normSq (hd : 1 ≤ d) {F : Sph d × Sph d → ℝ≥0∞}
    (hF : Measurable F)
    (hFt : ∀ᵐ p ∂(normSphereMeasure d).prod (normSphereMeasure d), F p ≠ ∞) :
    Tendsto (fun L : ℕ ↦ ∫⁻ p, F p * ENNReal.ofReal (‖harmonicKernel d L p.1 p.2‖ ^ 2 *
        weight d p.1 p.2 / (L : ℝ) ^ (d - 1))
        ∂(normSphereMeasure d).prod (normSphereMeasure d)) atTop
      (𝓝 (ENNReal.ofReal (jacobiConst d) *
        ∫⁻ p, F p ∂(normSphereMeasure d).prod (normSphereMeasure d))) := by
  set ν := (normSphereMeasure d).prod (normSphereMeasure d)
  set c := jacobiConst d with hc
  set H : ℕ → Sph d × Sph d → ℝ := fun L p ↦
    ‖harmonicKernel d L p.1 p.2‖ ^ 2 * weight d p.1 p.2 / (L : ℝ) ^ (d - 1)
  have hc0 : 0 < c := jacobiConst_pos d
  have hH0 (L p) : 0 ≤ H L p :=
    div_nonneg (mul_nonneg (sq_nonneg _) (weight_nonneg _ _)) (by positivity)
  have hHm (L : ℕ) : Measurable (H L) :=
    ((measurable_normSq_harmonicKernel hd L).mul measurable_weight).div_const _
  -- integrable functions
  have hfin : ∀ G : Sph d × Sph d → ℝ≥0∞, Measurable G → (∀ᵐ p ∂ν, G p ≠ ∞) →
      ∫⁻ p, G p ∂ν ≠ ∞ → Tendsto (fun L ↦ ∫⁻ p, G p * ENNReal.ofReal (H L p) ∂ν) atTop
        (𝓝 (ENNReal.ofReal c * ∫⁻ p, G p ∂ν)) := by
    intro G hG hGt hGi
    have hGint : Integrable (fun p ↦ (G p).toReal) ν :=
      integrable_toReal_of_lintegral_ne_top hG.aemeasurable hGi
    have h := ENNReal.tendsto_ofReal (tendsto_integral_mul_normSq hd hGint)
    rw [← hc, ENNReal.ofReal_mul hc0.le, integral_toReal hG.aemeasurable
      (hGt.mono fun p hp ↦ hp.lt_top), ENNReal.ofReal_toReal hGi] at h
    obtain ⟨B, -, hbound⟩ := exists_normSq_mul_weight_le hd
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hHB (p) : H L p ≤ B := by
      have h := hbound L p.1 p.2
      rwa [show (max L 1 : ℕ) = L by omega, ← div_le_iff₀ (by positivity)] at h
    have hi : Integrable (fun p ↦ (G p).toReal * H L p) ν :=
      hGint.mul_bdd (hHm L).aestronglyMeasurable (.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (hH0 L p)]
        exact hHB p)
    rw [ofReal_integral_eq_lintegral_ofReal hi
      (.of_forall fun p ↦ mul_nonneg ENNReal.toReal_nonneg (hH0 L p))]
    refine lintegral_congr_ae ?_
    filter_upwards [hGt] with p hp
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hp]
  by_cases hi : ∫⁻ p, F p ∂ν = ∞
  swap
  · exact hfin F hF hFt hi
  rw [hi, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc0).ne']
  set Fn : ℕ → Sph d × Sph d → ℝ≥0∞ := fun n p ↦ min (F p) n
  have hFnm (n : ℕ) : Measurable (Fn n) := hF.min measurable_const
  have hmono : Monotone Fn := fun a b hab p ↦ min_le_min le_rfl (by exact_mod_cast hab)
  have hsup : Tendsto (fun n ↦ ENNReal.ofReal c * ∫⁻ p, Fn n p ∂ν) atTop (𝓝 ∞) := by
    have h := lintegral_tendsto_of_tendsto_of_monotone (μ := ν) (f := Fn) (F := F)
      (fun n ↦ (hFnm n).aemeasurable) (.of_forall fun p a b hab ↦ hmono hab p)
      (.of_forall fun p ↦ by
        have h := (tendsto_const_nhds (x := F p)).min ENNReal.tendsto_nat_nhds_top
        rwa [min_top_right] at h)
    rw [hi] at h
    have h' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c) h (.inr ENNReal.ofReal_ne_top)
    rwa [ENNReal.mul_top (ENNReal.ofReal_pos.2 hc0).ne'] at h'
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ absurd ha (not_top_lt)⟩
  obtain ⟨n, hn⟩ := (hsup.eventually_const_lt ha).exists
  have hni : ∫⁻ p, Fn n p ∂ν ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, (n : ℝ≥0∞) ∂ν) ?_
      (lintegral_mono fun p ↦ min_le_right _ _)
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (measure_ne_top _ _)
  have h := hfin (Fn n) (hFnm n)
    (.of_forall fun p ↦ ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)) hni
  filter_upwards [h.eventually_const_lt hn] with L hL
  exact hL.trans_le (lintegral_mono fun p ↦ mul_le_mul_left (min_le_left _ _) _)

/-- The number of points is at least `c max(L, 1)^d`. -/
private theorem exists_le_spherePolysDim (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, c * (max L 1 : ℕ) ^ d ≤ spherePolysDim d L := by
  have hlim := tendsto_spherePolysDim_div hd
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < d + 1 by positivity)
  set a : ℝ := 1 / Real.Gamma (d + 1) with ha
  have ha0 : 0 < a := by positivity
  have h2 : a < 2 / Real.Gamma (d + 1) := by
    rw [ha]
    gcongr
    norm_num
  obtain ⟨L0, hL0⟩ := eventually_atTop.1 (hlim.eventually_const_le h2)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = max L0 1 := ⟨_, rfl⟩
  have hm0 : (0 : ℝ) < (m : ℝ) ^ d := by
    have : 0 < m := by omega
    positivity
  refine ⟨min a (1 / (m : ℝ) ^ d), lt_min ha0 (by positivity), fun L ↦ ?_⟩
  rcases le_or_gt m L with hL | hL
  · have hL1 : 0 < L := by omega
    have hP : (0 : ℝ) < (L : ℝ) ^ d := by positivity
    rw [show (max L 1 : ℕ) = L by omega]
    have h := hL0 L (by omega)
    rw [le_div_iff₀ hP] at h
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hP.le).trans h
  · have h1 : ((max L 1 : ℕ) : ℝ) ^ d ≤ (m : ℝ) ^ d := by
      gcongr
      exact_mod_cast (show max L 1 ≤ m by omega)
    have h2 : (1 : ℝ) ≤ spherePolysDim d L := Nat.one_le_cast.2 (spherePolysDim_pos d L)
    refine le_trans ?_ h2
    refine (mul_le_mul (min_le_right _ _) h1 (by positivity) (by positivity)).trans_eq ?_
    exact one_div_mul_cancel hm0.ne'

/-- `√(N^{1-1/d}) √(N^{1+1/d}) = N`. -/
private lemma sqrt_rpow_mul_sqrt_rpow (d : ℕ) {N : ℝ} (hN : 0 < N) :
    √(N ^ (1 - 1 / (d : ℝ))) * √(N ^ (1 + 1 / (d : ℝ))) = N := by
  rw [← Real.sqrt_mul (Real.rpow_nonneg hN.le _), ← Real.rpow_add hN,
    show 1 - 1 / (d : ℝ) + (1 + 1 / d) = (2 : ℕ) by push_cast; ring, Real.rpow_natCast,
    Real.sqrt_sq hN.le]

/-- The variance, written with the functions of this file. -/
private theorem evariance_harmonicEnsemble_eq (hd : 1 ≤ d) (L : ℕ) {f : Sph d → ℝ}
    (hf : Measurable f) (hf2 : MemLp f 2 (normSphereMeasure d)) :
    evariance (linStat f) (harmonicEnsemble d L) =
      2⁻¹ * ∫⁻ p, ‖f p.1 - f p.2‖ₑ ^ 2 * ENNReal.ofReal (‖harmonicKernel d L p.1 p.2‖ ^ 2)
        ∂(normSphereMeasure d).prod (normSphereMeasure d) := by
  have hi : Integrable (fun x ↦ (harmonicKernel d L x x).re * f x ^ 2) (normSphereMeasure d) := by
    simp only [harmonicKernel_self, Complex.natCast_re]
    exact hf2.integrable_sq.const_mul _
  have hm : Measurable fun p : Sph d × Sph d ↦
      ‖f p.1 - f p.2‖ₑ ^ 2 * ENNReal.ofReal (‖harmonicKernel d L p.1 p.2‖ ^ 2) :=
    (by fun_prop : Measurable fun p : Sph d × Sph d ↦ ‖f p.1 - f p.2‖ₑ ^ 2).mul
      (measurable_normSq_harmonicKernel hd L).ennreal_ofReal
  rw [harmonicEnsemble, evariance_linStat_dppMeasure (isProjectionKernel_harmonicKernel hd L)
    (hasTrace_harmonicKernel d L) hf hi, varianceForm, lintegral_prod _ hm.aemeasurable]
  refine congrArg _ (lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_)
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The integrand of `|||f|||²_{1/2}`. -/
private def quot (d : ℕ) (f : Sph d → ℝ) (p : Sph d × Sph d) : ℝ≥0∞ :=
  ‖f p.1 - f p.2‖ₑ ^ 2 / ENNReal.ofReal (weight d p.1 p.2)

private theorem measurable_quot {f : Sph d → ℝ} (hf : Measurable f) : Measurable (quot d f) := by
  unfold quot
  exact (by fun_prop : Measurable fun p : Sph d × Sph d ↦ ‖f p.1 - f p.2‖ₑ ^ 2).div
    measurable_weight.ennreal_ofReal

private theorem lintegral_quot {f : Sph d → ℝ} (hf : Measurable f) :
    ∫⁻ p, quot d f p ∂(normSphereMeasure d).prod (normSphereMeasure d) =
      ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ 2 / ENNReal.ofReal
        (Real.sin (geoDist x y / 2) ^ (d + 1) * Real.cos (geoDist x y / 2) ^ (d - 1))
        ∂normSphereMeasure d ∂normSphereMeasure d :=
  lintegral_prod _ (measurable_quot hf).aemeasurable

/-- Pointwise identity behind the variance, away from the diagonal and the antipodes. -/
private theorem mul_normSq_eq {f : Sph d → ℝ} {p : Sph d × Sph d}
    (hp : geoDist p.1 p.2 ∈ Ioo 0 Real.pi) {k P : ℝ} (hP : 0 < P) :
    ‖f p.1 - f p.2‖ₑ ^ 2 * ENNReal.ofReal k =
      ENNReal.ofReal P * (quot d f p * ENNReal.ofReal (k * weight d p.1 p.2 / P)) := by
  have hw := weight_pos hp.1 hp.2
  have e : ENNReal.ofReal k = ENNReal.ofReal P * ENNReal.ofReal (k * weight d p.1 p.2 / P) *
      (ENNReal.ofReal (weight d p.1 p.2))⁻¹ := by
    rw [← ENNReal.ofReal_mul hP.le, mul_div_cancel₀ _ hP.ne', ENNReal.ofReal_mul' hw.le,
      mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hw).ne' ENNReal.ofReal_ne_top,
      mul_one]
  rw [e]
  simp only [quot, div_eq_mul_inv]
  ring

/-- The seminorm `|||f|||_{1/2}` is equivalent to `[f]_{1/2}`, with constants that depend only on
the dimension. -/
theorem exists_harmonicSeminormSq_equiv (hd : 1 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ f : Sph d → ℝ, Measurable f →
      ENNReal.ofReal c * sphereGagliardoHalf f ≤ harmonicSeminormSq d f ∧
      harmonicSeminormSq d f ≤ ENNReal.ofReal C * sphereGagliardoHalf f := by
  obtain ⟨C, hC, h⟩ := exists_sphereGagliardoHalf_equiv hd
  set c : ℝ := (Real.Gamma (d + 1) / 2) ^ (1 - 1 / (d : ℝ)) *
    Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 / (Real.pi * Real.Gamma (d + 1) ^ 2)
  have hc0 : 0 < c := by
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < d / 2 + 1 by positivity)
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < d + 1 by positivity)
    positivity
  refine ⟨c, c * C, hc0, mul_pos hc0 hC, fun f hf ↦ ⟨?_, ?_⟩⟩
  · exact mul_le_mul_right (h f hf).1 _
  · rw [ENNReal.ofReal_mul hc0.le, mul_assoc]
    exact mul_le_mul_right (h f hf).2 _

/-- **Theorem 2.2**, (10): `Var (∑ f(x_i)) / N^{1-1/d} → |||f|||²_{1/2}` for the harmonic ensemble
on `𝕊^d` and `f ∈ L²`; the limit is `∞` if `f ∉ H^{1/2}`. -/
theorem tendsto_evariance_harmonicEnsemble (hd : 1 ≤ d) {f : Sph d → ℝ} (hf : Measurable f)
    (hf2 : MemLp f 2 (normSphereMeasure d)) :
    Tendsto (fun L : ℕ ↦ evariance (linStat f) (harmonicEnsemble d L) /
        ENNReal.ofReal ((spherePolysDim d L : ℝ) ^ (1 - 1 / (d : ℝ)))) atTop
      (𝓝 (harmonicSeminormSq d f)) := by
  set ν := (normSphereMeasure d).prod (normSphereMeasure d)
  set e : ℝ := 1 - 1 / (d : ℝ) with he
  set G : ℝ := Real.Gamma (d + 1) with hGdef
  have hG : 0 < G := Real.Gamma_pos_of_pos (by positivity)
  have hqt : ∀ᵐ p ∂ν, quot d f p ≠ ∞ := by
    filter_upwards [ae_geoDist_mem_Ioo hd] with p hp
    exact ENNReal.div_ne_top (ENNReal.pow_ne_top eNorm_ne_top)
      (ENNReal.ofReal_pos.2 (weight_pos hp.1 hp.2)).ne'
  have hmain := tendsto_lintegral_mul_normSq hd (measurable_quot hf) hqt
  -- the ratio of the normalizations
  have hratio := tendsto_pow_div_spherePolysDim_rpow hd
  rw [← he, ← hGdef] at hratio
  have h := ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul (a := 2⁻¹) hmain
      (.inr (by simp))) (.inr ENNReal.ofReal_ne_top) (ENNReal.tendsto_ofReal hratio)
    (.inl (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (div_pos hG two_pos) _)).ne')
  have hlim : 2⁻¹ * (ENNReal.ofReal (jacobiConst d) * ∫⁻ p, quot d f p ∂ν) *
      ENNReal.ofReal ((G / 2) ^ e) = harmonicSeminormSq d f := by
    have hj : 0 ≤ jacobiConst d := (jacobiConst_pos d).le
    have hconst : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (jacobiConst d) * ENNReal.ofReal ((G / 2) ^ e) =
        ENNReal.ofReal ((G / 2) ^ e * Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 / (Real.pi * G ^ 2)) := by
      rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ by
          rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hj)]
      congr 1
      rw [jacobiConst, ← hGdef]
      ring
    rw [harmonicSeminormSq, ← lintegral_quot hf, ← he, ← hGdef, ← hconst]
    ring
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hP : (0 : ℝ) < (L : ℝ) ^ (d - 1) := by positivity
  have hN : (0 : ℝ) < (spherePolysDim d L : ℝ) ^ e :=
    Real.rpow_pos_of_pos (by exact_mod_cast spherePolysDim_pos d L) _
  have hv : evariance (linStat f) (harmonicEnsemble d L) =
      2⁻¹ * (ENNReal.ofReal ((L : ℝ) ^ (d - 1)) * ∫⁻ p, quot d f p *
        ENNReal.ofReal (‖harmonicKernel d L p.1 p.2‖ ^ 2 * weight d p.1 p.2 /
          (L : ℝ) ^ (d - 1)) ∂ν) := by
    rw [evariance_harmonicEnsemble_eq hd L hf hf2,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine congrArg _ (lintegral_congr_ae ?_)
    filter_upwards [ae_geoDist_mem_Ioo hd] with p hp
    exact mul_normSq_eq hp hP
  rw [hv, ENNReal.ofReal_div_of_pos hN, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- The bound of the variance that is uniform in the number of points:
`Var (∑ f(x_i)) ≤ C N^{1-1/d} [f]²_{1/2}`. -/
theorem exists_evariance_harmonicEnsemble_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (f : Sph d → ℝ), Measurable f → MemLp f 2 (normSphereMeasure d) →
      evariance (linStat f) (harmonicEnsemble d L) ≤
        ENNReal.ofReal (C * (spherePolysDim d L : ℝ) ^ (1 - 1 / (d : ℝ))) *
          sphereGagliardoHalf f := by
  obtain ⟨B, hB, hbound⟩ := exists_normSq_mul_weight_le hd
  obtain ⟨Cq, hCq, hq⟩ := exists_sphereGagliardoHalf_equiv hd
  obtain ⟨c, hc, hdim⟩ := exists_le_spherePolysDim hd
  set e : ℝ := 1 - 1 / (d : ℝ)
  have he0 : 0 ≤ e := by
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have : 1 / (d : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact h1
    linarith
  have hce : 0 < c ^ e := Real.rpow_pos_of_pos hc _
  refine ⟨B * Cq / c ^ e, by positivity, fun L f hf hf2 ↦ ?_⟩
  set P : ℝ := ((max L 1 : ℕ) : ℝ) ^ (d - 1) with hPdef
  have hm0 : (0 : ℝ) < ((max L 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < max L 1 by omega)
  have hP : 0 < P := by positivity
  have h1 : evariance (linStat f) (harmonicEnsemble d L) ≤
      ENNReal.ofReal (B * P) * ∫⁻ p, quot d f p
        ∂(normSphereMeasure d).prod (normSphereMeasure d) := by
    rw [evariance_harmonicEnsemble_eq hd L hf hf2]
    refine le_trans (mul_le_of_le_one_left zero_le (ENNReal.inv_le_one.2 one_le_two)) ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_geoDist_mem_Ioo hd] with p hp
    rw [mul_normSq_eq hp hP, ENNReal.ofReal_mul hB.le, mul_comm (ENNReal.ofReal B), mul_assoc,
      mul_comm (quot d f p)]
    gcongr
    rw [div_le_iff₀ hP]
    exact hbound L p.1 p.2
  have h2 : P ≤ (spherePolysDim d L : ℝ) ^ e / c ^ e := by
    rw [le_div_iff₀ hce, mul_comm, hPdef, ← pow_rpow_one_sub_inv hd hm0.le,
      ← Real.mul_rpow hc.le (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (hdim L) he0
  refine h1.trans ?_
  rw [lintegral_quot hf]
  refine (mul_le_mul_right (hq f hf).2 _).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  calc B * P * Cq ≤ B * ((spherePolysDim d L : ℝ) ^ e / c ^ e) * Cq := by gcongr
    _ = _ := by ring

/-- The harmonic ensemble is a probability measure. -/
theorem isProbabilityMeasure_harmonicEnsemble (hd : 1 ≤ d) (L : ℕ) :
    IsProbabilityMeasure (harmonicEnsemble d L) :=
  isProbabilityMeasure_dppMeasure (isProjectionKernel_harmonicKernel hd L)
    (hasTrace_harmonicKernel d L)

/-- The mean of the linear statistic is `N ∫ f dσ`. -/
private theorem integral_linStat_harmonicEnsemble (hd : 1 ≤ d) (L : ℕ) {f : Sph d → ℝ}
    (hf2 : MemLp f 2 (normSphereMeasure d)) :
    ∫ x, linStat f x ∂harmonicEnsemble d L =
      spherePolysDim d L * ∫ y, f y ∂normSphereMeasure d := by
  have hi : Integrable (fun x ↦ (harmonicKernel d L x x).re • f x) (normSphereMeasure d) := by
    simp only [harmonicKernel_self, Complex.natCast_re]
    exact (hf2.integrable one_le_two).smul (spherePolysDim d L : ℝ)
  have h := (integral_linStat_dppMeasure (isProjectionKernel_harmonicKernel hd L)
    (hasTrace_harmonicKernel d L) hi).2
  rw [harmonicEnsemble, h]
  simp only [harmonicKernel_self, Complex.natCast_re, smul_eq_mul, integral_const_mul]

/-- **Theorem 2.2**, the error of the Monte Carlo method:
`𝔼 |N⁻¹ ∑ f(x_i) - ∫ f dσ| ≤ C [f]_{1/2} / √(N^{1+1/d})`. -/
theorem exists_lintegral_enorm_sub_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (f : Sph d → ℝ), Measurable f → MemLp f 2 (normSphereMeasure d) →
      ∫⁻ x, ‖linStat f x / spherePolysDim d L - ∫ y, f y ∂normSphereMeasure d‖ₑ
          ∂harmonicEnsemble d L ≤
        ENNReal.ofReal (C / √((spherePolysDim d L : ℝ) ^ (1 + 1 / (d : ℝ)))) *
          sphereGagliardoHalf f ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hvar⟩ := exists_evariance_harmonicEnsemble_le hd
  refine ⟨√C, Real.sqrt_pos.2 hC, fun L f hf hf2 ↦ ?_⟩
  have := isProbabilityMeasure_harmonicEnsemble hd L
  set μ := harmonicEnsemble d L
  set N : ℝ := (spherePolysDim d L : ℝ) with hNdef
  have hN : 0 < N := by
    rw [hNdef]
    exact_mod_cast spherePolysDim_pos d L
  set e : ℝ := 1 - 1 / (d : ℝ) with he
  set m : ℝ := ∫ x, linStat f x ∂μ with hm
  have hmean : m = N * ∫ y, f y ∂normSphereMeasure d :=
    integral_linStat_harmonicEnsemble hd L hf2
  have hSm : Measurable (linStat f : (Fin (spherePolysDim d L) → Sph d) → ℝ) :=
    measurable_linStat hf
  have h1 : ∫⁻ x, ‖linStat f x - m‖ₑ ∂μ ≤ evariance (linStat f) μ ^ (1 / 2 : ℝ) := by
    have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (p := 1) (q := 2)
      (f := fun x ↦ linStat f x - m) one_le_two
    have hm' := (hSm.sub_const m).aestronglyMeasurable (μ := μ)
    rw [eLpNorm_one_eq_lintegral_eNorm hm',
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm'] at h
    simpa [evariance, ← hm] using h
  have h2 : ∫⁻ x, ‖linStat f x / N - ∫ y, f y ∂normSphereMeasure d‖ₑ ∂μ =
      ENNReal.ofReal N⁻¹ * ∫⁻ x, ‖linStat f x - m‖ₑ ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x ↦ ?_
    have : linStat f x / N - ∫ y, f y ∂normSphereMeasure d = N⁻¹ * (linStat f x - m) := by
      rw [hmean]
      field_simp
    rw [this, eNorm_mul, Real.eNorm_of_nonneg (inv_nonneg.2 hN.le)]
  rw [h2]
  refine (mul_le_mul_right (h1.trans (ENNReal.rpow_le_rpow (hvar L f hf hf2)
    (by norm_num))) _).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hN.le), ← hNdef]
  congr 2
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hC.le]
  have key : N⁻¹ * √(N ^ e) = (√(N ^ (1 + 1 / (d : ℝ))))⁻¹ := by
    have h := sqrt_rpow_mul_sqrt_rpow d hN
    refine eq_inv_of_mul_eq_one_left ?_
    rw [mul_assoc, he, h, inv_mul_cancel₀ hN.ne']
  rw [div_eq_mul_inv, ← key]
  ring

/-- The standardized linear statistics `(S - 𝔼 S) / √(N^{1-1/d})` of a bounded function converge in
law to `N(0, |||f|||²_{1/2})`. -/
private lemma tendsto_law_standardized (hd : 2 ≤ d) {f : Sph d → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) (hf2 : sphereGagliardoHalf f ≠ ∞) (t : ℝ) :
    Tendsto (fun L : ℕ ↦ ∫ x, Complex.exp (t * Complex.I *
        ((linStat f x - ∫ y, linStat f y ∂harmonicEnsemble d L) /
          √((spherePolysDim d L : ℝ) ^ (1 - 1 / (d : ℝ))) : ℝ)) ∂harmonicEnsemble d L) atTop
      (𝓝 (Complex.exp (-((harmonicSeminormSq d f).toReal * t ^ 2 / 2)))) := by
  have hd1 : 1 ≤ d := by omega
  have hfL : MemLp f 2 (normSphereMeasure d) :=
    MemLp.of_bound hf.aestronglyMeasurable M (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact hM x)
  set e : ℝ := 1 - 1 / (d : ℝ) with he
  have he0 : 0 < e := by
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h2
    linarith
  set N : ℕ → ℝ := fun L ↦ (spherePolysDim d L : ℝ)
  set a : ℕ → ℝ := fun L ↦ √(N L ^ e) with hadef
  have ha : Tendsto a atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((tendsto_rpow_atTop he0).comp (tendsto_spherePolysDim_atTop hd1))
  have hfin : harmonicSeminormSq d f ≠ ∞ := by
    obtain ⟨c, C, -, -, h⟩ := exists_harmonicSeminormSq_equiv hd1
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf2) (h f hf).2
  set v : ℝ := (harmonicSeminormSq d f).toReal
  have hv : Tendsto (fun L ↦ variance (linStat f) (dppMeasure (normSphereMeasure d)
      (harmonicKernel d L) (spherePolysDim d L)) / a L ^ 2) atTop (𝓝 v) := by
    have h := (ENNReal.tendsto_toReal hfin).comp
      (tendsto_evariance_harmonicEnsemble hd1 hf hfL)
    refine h.congr fun L ↦ ?_
    have h0 : 0 ≤ N L ^ e := Real.rpow_nonneg (Nat.cast_nonneg _) _
    simp only [Function.comp_apply, hadef]
    rw [ENNReal.toReal_div, ← he, ENNReal.toReal_ofReal h0, Real.sq_sqrt h0]
    rfl
  exact tendsto_integral_exp_linStat (μ := normSphereMeasure d)
    (K := fun L ↦ harmonicKernel d L) (n := fun L ↦ spherePolysDim d L)
    (fun L ↦ isProjectionKernel_harmonicKernel hd1 L) (fun L ↦ hasTrace_harmonicKernel d L)
    hf hM ha hv t

/-- **Theorem 2.2**, the central limit theorem: for `d ≥ 2` and a bounded function `f ∈ H^{1/2}`,
`√(N^{1+1/d}) (N⁻¹ ∑ f(x_i) - ∫ f dσ)` converges in law to `N(0, |||f|||²_{1/2})`. -/
theorem tendsto_map_harmonicEnsemble_gaussianReal (hd : 2 ≤ d) {f : Sph d → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) (hf2 : sphereGagliardoHalf f ≠ ∞) (φ : ℝ → ℝ)
    (hφ : Continuous φ) (hφb : ∃ B, ∀ s, |φ s| ≤ B) :
    Tendsto (fun L : ℕ ↦ ∫ x, φ (√((spherePolysDim d L : ℝ) ^ (1 + 1 / (d : ℝ))) *
        (linStat f x / spherePolysDim d L - ∫ y, f y ∂normSphereMeasure d)) ∂harmonicEnsemble d L)
      atTop (𝓝 (∫ s, φ s ∂gaussianReal 0 (harmonicSeminormSq d f).toNNReal)) := by
  have hd1 : 1 ≤ d := by omega
  have hfL : MemLp f 2 (normSphereMeasure d) :=
    MemLp.of_bound hf.aestronglyMeasurable M (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact hM x)
  set e : ℝ := 1 - 1 / (d : ℝ) with he
  set N : ℕ → ℝ := fun L ↦ (spherePolysDim d L : ℝ) with hNdef
  have hN (L : ℕ) : 0 < N L := by
    simp only [hNdef]
    exact_mod_cast spherePolysDim_pos d L
  set a : ℕ → ℝ := fun L ↦ √(N L ^ e)
  set v : ℝ := (harmonicSeminormSq d f).toReal
  have hprob (L : ℕ) := isProbabilityMeasure_harmonicEnsemble hd1 L
  set m : ℕ → ℝ := fun L ↦ ∫ x, linStat f x ∂harmonicEnsemble d L
  set Z : (L : ℕ) → (Fin (spherePolysDim d L) → Sph d) → ℝ := fun L x ↦
    (linStat f x - m L) / a L
  have hZm (L : ℕ) : Measurable (Z L) := ((measurable_linStat hf).sub_const _).div_const _
  set ν : ℕ → ProbabilityMeasure ℝ := fun L ↦
    ⟨(harmonicEnsemble d L).map (Z L),
      (Measure.isProbabilityMeasure_map_iff (hZm L).aemeasurable).2 (hprob L)⟩
  set γ : ProbabilityMeasure ℝ :=
    ⟨gaussianReal 0 (harmonicSeminormSq d f).toNNReal, inferInstance⟩
  have hlaw : Tendsto ν atTop (𝓝 γ) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t ↦ ?_
    have h := tendsto_law_standardized hd hf hM hf2 t
    have hγc : charFun (γ : Measure ℝ) t = Complex.exp (-(v * t ^ 2 / 2)) := by
      change charFun (gaussianReal 0 (harmonicSeminormSq d f).toNNReal) t = _
      rw [charFun_gaussianReal]
      have : (((harmonicSeminormSq d f).toNNReal : ℝ) : ℂ) = (v : ℂ) := rfl
      rw [this]
      congr 1
      push_cast
      ring
    rw [hγc]
    refine h.congr fun L ↦ ?_
    change _ = charFun ((harmonicEnsemble d L).map (Z L)) t
    rw [charFun_apply_real, integral_map (hZm L).aemeasurable (by fun_prop)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change Complex.exp (t * Complex.I * (Z L x : ℂ)) = Complex.exp (t * (Z L x : ℂ) * Complex.I)
    rw [mul_right_comm]
  obtain ⟨B, hB⟩ := hφb
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlaw
    (BoundedContinuousFunction.ofNormedAddCommGroup φ hφ B fun s ↦ by
      rw [Real.norm_eq_abs]
      exact hB s)
  refine h.congr fun L ↦ ?_
  change ∫ s, φ s ∂(harmonicEnsemble d L).map (Z L) = _
  rw [integral_map (hZm L).aemeasurable hφ.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun x ↦ congrArg φ ?_)
  have hmean : m L = N L * ∫ y, f y ∂normSphereMeasure d :=
    integral_linStat_harmonicEnsemble hd1 L hfL
  have key : √(N L ^ (1 + 1 / (d : ℝ))) / N L = (a L)⁻¹ := by
    have h := sqrt_rpow_mul_sqrt_rpow d (hN L)
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← he] at h
    rw [div_mul_eq_mul_div, mul_comm, h, div_self (hN L).ne']
  change (linStat f x - m L) / a L = √(N L ^ (1 + 1 / (d : ℝ))) *
    (linStat f x / N L - ∫ y, f y ∂normSphereMeasure d)
  have hNL := (hN L).ne'
  rw [div_eq_mul_inv (linStat f x - m L), ← key, hmean]
  field_simp

end LinearStatistics
