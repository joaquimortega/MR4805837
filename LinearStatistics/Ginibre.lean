/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Variance
public import LinearStatistics.NormRepresentation
public import LinearStatistics.EssentialBoundary

/-!
# The infinite Ginibre process

Lemma 2.17 and Theorems 2.7 and 2.8 of the paper: for the process with kernel `K_L`,
`Var (∑ f(x)) → (4π)⁻¹ ∫ |∇f|²` and `Var (n_A) / √L → H¹(∂_* A) / (2 π √π)`.

The kernel is a projection kernel by a Gaussian integral. Up to a power of `L`, the variance is the
interaction of the radial mollifiers `h_{p,L}` of Lemma 2.17, `p ∈ {1, 2}`, and the theorems follow
from the norm representations of Bourgain–Brezis–Mironescu and Dávila. In Lemma 2.17 the mass
outside a disc of radius `δ` is bounded without the change of variables `z = u / √L`: there
`h_{p,L} ≤ 2^{(p+2)/2} e^{-δ² L/2} h_{p,L/2}`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal InnerProductSpace
open ProbabilityTheory

namespace LinearStatistics

/-- `|K_L(z, w)| = (L/π) e^{-L |z - w|²/2}`, formula (6). -/
theorem norm_ginibreKernel {L : ℝ} (hL : 0 ≤ L) (z w : ℂ) :
    ‖ginibreKernel L z w‖ = L / Real.pi * Real.exp (-(L * dist z w ^ 2 / 2)) := by
  have hre : ((L : ℂ) * (z * (starRingEnd ℂ) w) - L * (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2).re =
      -(L * dist z w ^ 2 / 2) := by
    have h : (L : ℂ) * (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 = ((L * (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [h, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul, dist_eq_norm,
      Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
    ring
  rw [ginibreKernel, norm_mul, Complex.norm_exp, hre, ← Complex.ofReal_div, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- `K_L(z, z) = L/π`. -/
theorem ginibreKernel_self (L : ℝ) (z : ℂ) : ginibreKernel L z z = (L / Real.pi : ℝ) := by
  have h : (L : ℂ) * (z * (starRingEnd ℂ) z) - L * (‖z‖ ^ 2 + ‖z‖ ^ 2) / 2 = 0 := by
    rw [Complex.mul_conj']; ring
  rw [ginibreKernel, h, Complex.exp_zero, mul_one, Complex.ofReal_div]

/-- The Gaussian integral that makes the Ginibre kernel idempotent. -/
private theorem integral_cexp_ginibre {L : ℝ} (hL : 0 < L) (z w : ℂ) :
    ∫ u : ℂ, Complex.exp (L * (z * (starRingEnd ℂ) u) + L * (u * (starRingEnd ℂ) w) -
        L * ‖u‖ ^ 2) =
      (Real.pi / L : ℝ) * Complex.exp (L * (z * (starRingEnd ℂ) w)) := by
  set c : Fin 2 → ℂ := ![L * (z + (starRingEnd ℂ) w),
    L * (-Complex.I * z + Complex.I * (starRingEnd ℂ) w)] with hc
  have key (u : ℂ) : (L : ℂ) * (z * (starRingEnd ℂ) u) + L * (u * (starRingEnd ℂ) w) -
      L * ‖u‖ ^ 2 = -(L : ℂ) * ∑ i, ((Complex.measurableEquivPi u i : ℝ) : ℂ) ^ 2 +
        ∑ i, c i * (Complex.measurableEquivPi u i : ℝ) := by
    obtain ⟨a, b⟩ := u
    have h1 : (‖(⟨a, b⟩ : ℂ)‖ : ℂ) ^ 2 = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_mk]; push_cast; ring
    have h2 : (starRingEnd ℂ) (⟨a, b⟩ : ℂ) = a - b * Complex.I := by
      apply Complex.ext <;> simp
    simp only [Complex.measurableEquivPi_apply, Fin.sum_univ_two, hc, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h1, h2, Complex.mk_eq_add_mul_I]
    ring
  simp only [key]
  rw [Complex.volume_preserving_equiv_pi.integral_comp
      Complex.measurableEquivPi.measurableEmbedding
      (fun v : Fin 2 → ℝ ↦ Complex.exp (-(L : ℂ) * ∑ i, (v i : ℂ) ^ 2 + ∑ i, c i * v i)),
    GaussianFourier.integral_cexp_neg_mul_sum_add (by simpa using hL) c]
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
  have h4 : (∑ i, c i ^ 2) / (4 * (L : ℂ)) = L * (z * (starRingEnd ℂ) w) := by
    simp only [Fin.sum_univ_two, hc, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp
    linear_combination ((starRingEnd ℂ) w - z) ^ 2 * Complex.I_sq
  rw [h4, Fintype.card_fin, Nat.cast_ofNat, div_self two_ne_zero, Complex.cpow_one,
    Complex.ofReal_div]

/-- The kernel of the infinite Ginibre process is a projection kernel. -/
theorem isProjectionKernel_ginibreKernel {L : ℝ} (hL : 0 < L) :
    IsProjectionKernel volume (ginibreKernel L) := by
  have hm : Measurable (Function.uncurry (ginibreKernel L)) := by
    unfold ginibreKernel Function.uncurry; fun_prop
  refine ⟨hm, fun z ↦ ?_, fun z w ↦ ?_, fun z w ↦ ?_⟩
  · have hz : Measurable (ginibreKernel L z) := hm.comp (measurable_prodMk_left (x := z))
    rw [memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable]
    have h := (Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 0) (b := L) (by norm_num)
      (by norm_num) hL)
    have hi : Integrable fun u : ℂ ↦ Real.exp (-L * ‖u‖ ^ 2) := by
      refine Integrable.of_integral_ne_zero ?_
      simp only [Real.rpow_zero, one_mul, Real.rpow_two] at h
      rw [h]
      have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (0 + 2) / 2 by norm_num)
      positivity
    refine ((hi.comp_sub_left z).const_mul ((L / Real.pi) ^ 2)).congr (.of_forall fun w ↦ ?_)
    simp only [norm_ginibreKernel hL.le, dist_eq_norm, mul_pow, ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  · simp only [ginibreKernel, map_mul, ← Complex.exp_conj, map_div₀, map_sub, map_add, map_pow,
      Complex.conj_ofReal, map_ofNat, Complex.conj_conj]
    congr 2
    ring
  · have h (u : ℂ) : ginibreKernel L z u * ginibreKernel L u w =
        ((L / Real.pi : ℂ) ^ 2 * Complex.exp (-(L * (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2))) *
          Complex.exp (L * (z * (starRingEnd ℂ) u) + L * (u * (starRingEnd ℂ) w) -
            L * ‖u‖ ^ 2) := by
      simp only [ginibreKernel]
      rw [mul_mul_mul_comm, ← Complex.exp_add, ← sq, mul_assoc, ← Complex.exp_add]
      congr 2
      ring
    simp only [h]
    rw [integral_const_mul, integral_cexp_ginibre hL, ginibreKernel, sub_eq_neg_add,
      Complex.exp_add]
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
    push_cast
    field_simp

/-- The function `h_{p,L}(t) = π Γ(p/2+1)⁻¹ L^{(p-2)/2} K_L(t)² t^p` of Lemma 2.17. -/
def ginibreMollifier (p L t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.pi / Real.Gamma (p / 2 + 1) * L ^ ((p - 2) / 2) *
    (L / Real.pi * Real.exp (-(L * t ^ 2 / 2))) ^ 2 * t ^ p)

/-- A closed formula for `h_{p,L}`. -/
private theorem ginibreMollifier_eq {p L : ℝ} (hL : 0 < L) (t : ℝ) :
    ginibreMollifier p L t = ENNReal.ofReal (L ^ ((p + 2) / 2) /
      (Real.pi * Real.Gamma (p / 2 + 1)) * (t ^ p * Real.exp (-L * t ^ 2))) := by
  have h : L ^ ((p + 2) / 2) = L ^ ((p - 2) / 2) * L ^ 2 := by
    rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL]
    congr 1
    push_cast
    ring
  have he : Real.exp (-(L * t ^ 2 / 2)) ^ 2 = Real.exp (-L * t ^ 2) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [ginibreMollifier, mul_pow, he, h]
  congr 1
  field_simp

/-- `∫ h_{p,L}(|z|) dz = 1`. -/
theorem lintegral_ginibreMollifier {p : ℝ} (hp : -2 < p) {L : ℝ} (hL : 0 < L) :
    ∫⁻ z : ℂ, ginibreMollifier p L ‖z‖ = 1 := by
  have hΓ : 0 < Real.Gamma (p / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := p) (b := L) (by norm_num)
    hp hL
  simp only [Real.rpow_two] at h
  have hv : ∫ z : ℂ, L ^ ((p + 2) / 2) / (Real.pi * Real.Gamma (p / 2 + 1)) *
      (‖z‖ ^ p * Real.exp (-L * ‖z‖ ^ 2)) = 1 := by
    have h1 : L ^ (-(p + 2) / 2) = (L ^ ((p + 2) / 2))⁻¹ := by
      rw [← Real.rpow_neg hL.le, neg_div]
    have h2 : (p + 2) / 2 = p / 2 + 1 := by ring
    have hΓ' : Real.Gamma ((p + 2) / 2) ≠ 0 := h2 ▸ hΓ.ne'
    rw [integral_const_mul, h, h1, ← h2]
    field_simp
  simp only [ginibreMollifier_eq hL]
  rw [← ofReal_integral_eq_lintegral_ofReal, hv, ENNReal.ofReal_one]
  · exact Integrable.of_integral_ne_zero (by rw [hv]; exact one_ne_zero)
  · exact .of_forall fun z ↦ by positivity

/-- **Lemma 2.17**: the functions `h_{p,L}` are radial mollifiers on `ℂ`, `p > -2`. -/
theorem isRadialMollifier_ginibreMollifier {p : ℝ} (hp : -2 < p) :
    IsRadialMollifier ℂ atTop (ginibreMollifier p) := by
  have hm (L : ℝ) : Measurable (ginibreMollifier p L) := by
    unfold ginibreMollifier; fun_prop
  refine ⟨hm, ?_, fun δ hδ ↦ ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    exact (lintegral_ginibreMollifier hp hL).symm
  -- outside the ball, `h_{p,L}` is bounded by an exponentially small multiple of `h_{p,L/2}`
  set C : ℝ := 2 ^ ((p + 2) / 2)
  have hb : ∀ᶠ L in atTop, ∫⁻ z in (Metric.ball (0 : ℂ) δ)ᶜ, ginibreMollifier p L ‖z‖ ≤
      ENNReal.ofReal (C * Real.exp (-(δ ^ 2 / 2) * L)) := by
    filter_upwards [eventually_gt_atTop 0] with L hL
    have h2 : 0 < L / 2 := by positivity
    have hle : ∀ z ∈ (Metric.ball (0 : ℂ) δ)ᶜ, ginibreMollifier p L ‖z‖ ≤
        ENNReal.ofReal (C * Real.exp (-(δ ^ 2 / 2) * L)) * ginibreMollifier p (L / 2) ‖z‖ := by
      intro z hz
      have hz' : δ ≤ ‖z‖ := by simpa using hz
      have hΓ : 0 < Real.Gamma (p / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
      rw [ginibreMollifier_eq hL, ginibreMollifier_eq h2, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hC : L ^ ((p + 2) / 2) = C * (L / 2) ^ ((p + 2) / 2) := by
        rw [← Real.mul_rpow zero_le_two h2.le, mul_div_cancel₀ L two_ne_zero]
      have he : Real.exp (-L * ‖z‖ ^ 2) ≤
          Real.exp (-(δ ^ 2 / 2) * L) * Real.exp (-(L / 2) * ‖z‖ ^ 2) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have : δ ^ 2 ≤ ‖z‖ ^ 2 := by gcongr
        nlinarith
      rw [hC]
      calc C * (L / 2) ^ ((p + 2) / 2) / (Real.pi * Real.Gamma (p / 2 + 1)) *
            (‖z‖ ^ p * Real.exp (-L * ‖z‖ ^ 2))
          ≤ C * (L / 2) ^ ((p + 2) / 2) / (Real.pi * Real.Gamma (p / 2 + 1)) *
            (‖z‖ ^ p *
              (Real.exp (-(δ ^ 2 / 2) * L) * Real.exp (-(L / 2) * ‖z‖ ^ 2))) := by gcongr
        _ = _ := by ring
    refine (setLIntegral_mono' measurableSet_ball.compl hle).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_of_le_one_right' ?_
    exact (setLIntegral_le_lintegral _ _).trans (lintegral_ginibreMollifier hp h2).le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (.of_forall fun _ ↦ zero_le) hb
  have h := (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (r := -(δ ^ 2 / 2)) (by nlinarith))).const_mul C
  rw [mul_zero] at h
  simpa using ENNReal.tendsto_ofReal h

/-- The interaction with the weight `c |K(z, w)|² |z - w|^p` is the form of the kernel `K`. -/
theorem interaction_ofReal_norm_sq {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (K : ℂ → ℂ → ℂ)
    (f : ℂ → ℝ) :
    interaction p (fun z w ↦ ENNReal.ofReal (c * ‖K z w‖ ^ 2 * dist z w ^ p)) f =
      ENNReal.ofReal c * ∫⁻ z, ∫⁻ w, ‖f z - f w‖ₑ ^ p * ‖K z w‖ₑ ^ 2 := by
  rw [interaction, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun w ↦ ?_
  rcases eq_or_ne z w with rfl | h
  · simp [ENNReal.zero_rpow_of_pos hp]
  have h0 : edist z w ^ p ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, h, edist_ne_top]
  have ht : edist z w ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le (edist_ne_top _ _)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hc,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le, ← edist_dist]
  calc ‖f z - f w‖ₑ ^ p / edist z w ^ p * (ENNReal.ofReal c * ‖K z w‖ₑ ^ 2 * edist z w ^ p)
      = ENNReal.ofReal c * (‖f z - f w‖ₑ ^ p / edist z w ^ p * edist z w ^ p) *
          ‖K z w‖ₑ ^ 2 := by ring
    _ = _ := by rw [ENNReal.div_mul_cancel h0 ht, mul_assoc]

/-- From the norm representation with `p = 2` to the variance: if `g_i` is the weight
`π |K_i(z, w)|² |z - w|²` of Lemmas 2.17 and 2.18 and its interaction tends to
`K_{2,2} ∫ |∇f|²`, then the variance for `K_i` tends to `(4π)⁻¹ ∫ |∇f|²`. -/
theorem tendsto_varianceForm_of_tendsto_interaction_two {ι : Type*} {l : Filter ι} {c : ι → ℝ}
    {K : ι → ℂ → ℂ → ℂ} {g : ι → ℂ → ℂ → ℝ≥0∞} {f : ℂ → ℝ}
    (hg : ∀ᶠ i in l, ∀ z w, g i z w = ENNReal.ofReal (Real.pi / Real.Gamma (2 / 2 + 1) *
      c i ^ (((2 : ℝ) - 2) / 2) * ‖K i z w‖ ^ 2 * dist z w ^ (2 : ℝ)))
    (h : Tendsto (fun i ↦ interaction 2 (g i) f) l
      (𝓝 (ENNReal.ofReal (bbmConst 2 2) * gradEnergy 2 f))) :
    Tendsto (fun i ↦ varianceForm volume (K i) f) l
      (𝓝 (ENNReal.ofReal (1 / (4 * Real.pi)) * gradEnergy 2 f)) := by
  rw [bbmConst_two one_le_two, Nat.cast_ofNat] at h
  have h' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 / (2 * Real.pi))) h
    (.inr ENNReal.ofReal_ne_top)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show 1 / (2 * Real.pi) * (1 / 2) = 1 / (4 * Real.pi) by ring] at h'
  refine h'.congr' ?_
  filter_upwards [hg] with i hi
  have hg' : g i = fun z w ↦ ENNReal.ofReal (Real.pi * ‖K i z w‖ ^ 2 * dist z w ^ (2 : ℝ)) := by
    funext z w
    rw [hi, show (2 : ℝ) / 2 + 1 = 2 by norm_num, Real.Gamma_two, sub_self, zero_div,
      Real.rpow_zero, div_one, mul_one]
  have hc : ENNReal.ofReal (1 / (2 * Real.pi)) * ENNReal.ofReal Real.pi = 2⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity),
      show 1 / (2 * Real.pi) * Real.pi = 2⁻¹ by field_simp,
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [hg', interaction_ofReal_norm_sq two_pos Real.pi_pos.le, ← mul_assoc, hc, varianceForm]
  simp only [ENNReal.rpow_two]

/-- From the norm representation with `p = 1` to the variance of `n_A`: if `g_i` is the weight
`2 √(π / c_i) |K_i(z, w)|² |z - w|` of Lemmas 2.17 and 2.18 and its interaction tends to
`K_{2,1} [χ_A]_{BV}`, then `Var (n_A) / √c_i → H¹(∂_* A) / (2 π √π)`. -/
theorem tendsto_varianceForm_indicator_of_tendsto_interaction_one {ι : Type*} {l : Filter ι}
    {c : ι → ℝ} {K : ι → ℂ → ℂ → ℂ} {g : ι → ℂ → ℂ → ℝ≥0∞} {A : Set ℂ} (hA : MeasurableSet A)
    (hg : ∀ᶠ i in l, 0 < c i ∧ ∀ z w, g i z w = ENNReal.ofReal (Real.pi /
      Real.Gamma (1 / 2 + 1) * c i ^ (((1 : ℝ) - 2) / 2) * ‖K i z w‖ ^ 2 * dist z w ^ (1 : ℝ)))
    (h : Tendsto (fun i ↦ interaction 1 (g i) (A.indicator 1)) l
      (𝓝 (ENNReal.ofReal (bbmConst 2 1) * totalVar (A.indicator (1 : ℂ → ℝ))))) :
    Tendsto (fun i ↦ varianceForm volume (K i) (A.indicator 1) / ENNReal.ofReal √(c i)) l
      (𝓝 (ENNReal.ofReal (1 / (2 * Real.pi * √Real.pi)) *
        μHE[1] (TauCeti.essentialBoundary volume A))) := by
  have hP : totalVar (A.indicator (1 : ℂ → ℝ)) =
      μHE[1] (TauCeti.essentialBoundary volume A) := by
    have := perimeter_eq_euclideanHausdorffMeasure (E := ℂ) hA
    rwa [perimeter, Complex.finrank_real_complex] at this
  rw [bbmConst_two_one, hP] at h
  have hπ : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 / (4 * √Real.pi))) h
    (.inr ENNReal.ofReal_ne_top)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show 1 / (4 * √Real.pi) * (2 / Real.pi) = 1 / (2 * Real.pi * √Real.pi) by
      field_simp; ring] at h'
  refine h'.congr' ?_
  filter_upwards [hg] with i hi
  obtain ⟨hi0, hi⟩ := hi
  have hs : 0 < √(c i) := Real.sqrt_pos.2 hi0
  have hΓ : Real.Gamma (1 / 2 + 1) = √Real.pi / 2 := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  have hg' : g i = fun z w ↦ ENNReal.ofReal
      (2 * √Real.pi / √(c i) * ‖K i z w‖ ^ 2 * dist z w ^ (1 : ℝ)) := by
    funext z w
    have hr : c i ^ (((1 : ℝ) - 2) / 2) = (√(c i))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hi0.le]; norm_num
    have hc : Real.pi / (√Real.pi / 2) = 2 * √Real.pi := by
      field_simp
      rw [Real.sq_sqrt Real.pi_pos.le]
    rw [hi, hΓ, hr, hc, div_eq_mul_inv _ (√(c i))]
  have hk : ENNReal.ofReal (1 / (4 * √Real.pi)) * ENNReal.ofReal (2 * √Real.pi / √(c i)) =
      2⁻¹ * (ENNReal.ofReal √(c i))⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity),
      show 1 / (4 * √Real.pi) * (2 * √Real.pi / √(c i)) = 2⁻¹ * (√(c i))⁻¹ by field_simp; ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_inv_of_pos hs, ENNReal.ofReal_ofNat]
  rw [hg', interaction_ofReal_norm_sq one_pos (by positivity), ← mul_assoc, hk,
    varianceForm_indicator, ENNReal.div_eq_inv_mul, ← mul_assoc,
    mul_comm (ENNReal.ofReal √(c i))⁻¹]
  simp only [ENNReal.rpow_one]

/-- **Theorem 2.7**, for the quadratic form of the variance:
`½ ∬ |f(z) - f(w)|² |K_L(z, w)|² → (4π)⁻¹ ∫ |∇f|²` for every locally integrable `f`. -/
theorem tendsto_varianceForm_ginibreKernel {f : ℂ → ℝ} (hf : LocallyIntegrable f) :
    Tendsto (fun L : ℝ ↦ varianceForm volume (ginibreKernel L) f) atTop
      (𝓝 (ENNReal.ofReal (1 / (4 * Real.pi)) * gradEnergy 2 f)) := by
  have h := tendsto_interaction (E := ℂ) (l := atTop) hf (p := 2) one_lt_two
    (isRadialMollifier_ginibreMollifier (p := 2) (by norm_num))
  rw [Complex.finrank_real_complex] at h
  refine tendsto_varianceForm_of_tendsto_interaction_two (c := fun L : ℝ ↦ L) ?_ h
  filter_upwards [eventually_gt_atTop 0] with L hL z w
  rw [ginibreMollifier, norm_ginibreKernel hL.le]

/-- **Theorem 2.8**, for the quadratic form of the variance and every Borel set. -/
theorem tendsto_varianceForm_ginibreKernel_indicator {A : Set ℂ} (hA : MeasurableSet A) :
    Tendsto (fun L : ℝ ↦ varianceForm volume (ginibreKernel L) (A.indicator 1) /
        ENNReal.ofReal √L) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * Real.pi * √Real.pi)) *
        μHE[1] (TauCeti.essentialBoundary volume A))) := by
  have hf : LocallyIntegrable (A.indicator (1 : ℂ → ℝ)) :=
    (locallyIntegrable_const (1 : ℝ)).indicator hA
  have h := tendsto_interaction_one (E := ℂ) (l := atTop) hf
    (isRadialMollifier_ginibreMollifier (p := 1) (by norm_num))
  rw [Complex.finrank_real_complex] at h
  refine tendsto_varianceForm_indicator_of_tendsto_interaction_one (c := fun L : ℝ ↦ L) hA ?_ h
  filter_upwards [eventually_gt_atTop 0] with L hL
  exact ⟨hL, fun z w ↦ by rw [ginibreMollifier, norm_ginibreKernel hL.le]⟩

variable {Ω : ℝ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)}
  {N : ∀ L, Ω L → TauCeti.PointMeasure ℂ}

/-- The diagonal of the Ginibre kernel is bounded. -/
private theorem re_ginibreKernel_self_le (L : ℝ) (z : ℂ) :
    (ginibreKernel L z z).re ≤ L / Real.pi := by
  rw [ginibreKernel_self, Complex.ofReal_re]

/-- **Theorem 2.7**: `Var (∑ f(x)) → (4π)⁻¹ ∫ |∇f|²` for the infinite Ginibre process with intensity
`L/π` and `f ∈ L²(ℂ)`. The variable is the centred linear statistic; for `f ∈ L¹ ∩ L²` it is
`∑ f(x) - 𝔼 ∑ f(x)`, by `isCentredStat_pointStat`. The limit is `∞` if `f ∉ H¹`. -/
theorem tendsto_evariance_ginibre
    (h : ∀ᶠ L in atTop, TauCeti.IsDeterminantal (P L) (N L) (ginibreKernel L) volume)
    {f : ℂ → ℝ} (hf : Measurable f) (hf2 : MemLp f 2) {Y : ∀ L, Ω L → ℝ}
    (hY : ∀ᶠ L in atTop, IsCentredStat (P L) (N L) volume f (Y L)) :
    Tendsto (fun L ↦ evariance (Y L) (P L)) atTop
      (𝓝 (ENNReal.ofReal (1 / (4 * Real.pi)) * gradEnergy 2 f)) := by
  refine (tendsto_varianceForm_ginibreKernel (hf2.locallyIntegrable one_le_two)).congr' ?_
  filter_upwards [eventually_gt_atTop 0, h, hY] with L hL h hY
  exact (hY.evariance_eq h (isProjectionKernel_ginibreKernel hL) (re_ginibreKernel_self_le L)
    hf hf2).symm

/-- **Theorem 2.7** for the linear statistic of `f ∈ L¹ ∩ L²`. -/
theorem tendsto_evariance_pointStat_ginibre
    (h : ∀ᶠ L in atTop, TauCeti.IsDeterminantal (P L) (N L) (ginibreKernel L) volume)
    {f : ℂ → ℝ} (hf : Measurable f) (hf1 : Integrable f) (hf2 : MemLp f 2) :
    Tendsto (fun L ↦ evariance (pointStat (N L) f) (P L)) atTop
      (𝓝 (ENNReal.ofReal (1 / (4 * Real.pi)) * gradEnergy 2 f)) := by
  refine (tendsto_varianceForm_ginibreKernel (hf2.locallyIntegrable one_le_two)).congr' ?_
  filter_upwards [eventually_gt_atTop 0, h] with L hL h
  exact (evariance_pointStat h (isProjectionKernel_ginibreKernel hL) (re_ginibreKernel_self_le L)
    hf hf1 hf2).2.symm

/-- **Theorem 2.8**: `Var (n_A) / √L → H¹(∂_* A) / (2 π √π)` for the infinite Ginibre process and a
Borel set of finite area. -/
theorem tendsto_evariance_count_ginibre
    (h : ∀ᶠ L in atTop, TauCeti.IsDeterminantal (P L) (N L) (ginibreKernel L) volume)
    {A : Set ℂ} (hA : MeasurableSet A) (hv : volume A ≠ ∞) :
    Tendsto (fun L ↦ evariance (pointStat (N L) (A.indicator 1)) (P L) / ENNReal.ofReal √L) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * Real.pi * √Real.pi)) *
        μHE[1] (TauCeti.essentialBoundary volume A))) := by
  refine (tendsto_varianceForm_ginibreKernel_indicator hA).congr' ?_
  filter_upwards [eventually_gt_atTop 0, h] with L hL h
  have hf : Measurable (A.indicator (1 : ℂ → ℝ)) := measurable_one.indicator hA
  have hf1 : Integrable (A.indicator (1 : ℂ → ℝ)) :=
    (integrable_indicator_iff hA).2 (integrableOn_const hv)
  have hf2 : MemLp (A.indicator (1 : ℂ → ℝ)) 2 :=
    memLp_indicator_const 2 hA.nullMeasurableSet 1 (.inr hv)
  rw [(evariance_pointStat h (isProjectionKernel_ginibreKernel hL) (re_ginibreKernel_self_le L)
    hf hf1 hf2).2]

end LinearStatistics
