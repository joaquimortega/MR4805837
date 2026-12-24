/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Manifold.MeanValue
public import BeurlingLandau.Karamata
public import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# The local Weyl law

The heat kernel on the diagonal, `∑ e^{-t λ_i²} φ_i(y)² ~ (4πt)^{-m/2}` uniformly in `y`, and the
local Weyl law `∑_{λ_i ≤ L} φ_i(y)² = κ L^m + o(L^m)`, `κ = (4π)^{-m/2} / Γ(m/2 + 1)`.

## Implementation notes

* In Duhamel's formula the monotonicity is used on `[0, T)`: `J` is differentiable at `0`, so no
  separate limit at `0` is needed.
* Duhamel's formula is applied for `T ≤ 1/2` and `T < s₀`.
* The heat flow of a finite sum is `heatSum`; the Cauchy–Schwarz inequality for the error term is
  Tau Ceti's `sq_integral_mul_le_integral_sq_mul_integral_sq`.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace BL

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

variable {S : SpectralSystem M (riemannianVolume I M)}

/-- The heat kernel on the diagonal is bounded by `C t^{-m/2}` for `0 < t ≤ 1`. -/
private theorem exists_heat_le (h : S.IsLaplace I) : ∃ C : ℝ, 0 < C ∧ ∀ y : M, ∀ t : ℝ, 0 < t →
    t ≤ 1 → (Summable fun i ↦ S.φ i y ^ 2 * Real.exp (-t * S.lam i ^ 2)) ∧
      ∑' i, S.φ i y ^ 2 * Real.exp (-t * S.lam i ^ 2) ≤ C * t ^ (-(finrank ℝ E : ℝ) / 2) := by
  set m := finrank ℝ E
  obtain ⟨B, hB, hdiag⟩ := h.hasSupBound.diag_le
  obtain ⟨C, hC, hsum⟩ := exists_sum_weight_le m
  set A : ℝ := Real.exp (((m + 2 : ℕ) : ℝ) ^ 2 / 4) with hA
  refine ⟨C * A * B, by positivity, fun y t ht ht1 ↦ ?_⟩
  set L : ℝ := (√t)⁻¹ with hLdef
  have hsqt : 0 < √t := Real.sqrt_pos.2 ht
  have hL : 1 ≤ L := (one_le_inv₀ hsqt).2 (Real.sqrt_le_one.2 ht1)
  have hLm : L ^ m = t ^ (-(m : ℝ) / 2) := by
    rw [hLdef, Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_natCast,
      ← Real.rpow_mul ht.le]
    congr 1
    ring
  have hW : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.exp (-s ^ 2) ∧
      Real.exp (-s ^ 2) ≤ A / (1 + s) ^ (m + 2) := by
    intro s hs
    refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [le_div_iff₀ (by positivity)]
    have h1 : (1 + s) ^ (m + 2) ≤ Real.exp (((m + 2 : ℕ) : ℝ) * s) := by
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp s]) _
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, hA]
    refine Real.exp_le_exp.2 ?_
    nlinarith [sq_nonneg (s - ((m + 2 : ℕ) : ℝ) / 2)]
  have hfin : ∀ F : Finset S.ι, ∑ i ∈ F, S.φ i y ^ 2 * Real.exp (-t * S.lam i ^ 2)
      ≤ C * A * B * t ^ (-(m : ℝ) / 2) := by
    intro F
    have h1 := hsum S.lam (fun i ↦ S.φ i y ^ 2) A B (fun s ↦ Real.exp (-s ^ 2)) S.lam_nonneg
      (fun i ↦ sq_nonneg _) (Real.exp_pos _).le hB.le (fun Λ hΛ G hG ↦ ?_) hW L hL 0 le_rfl F
      (fun i _ ↦ by rw [zero_mul]; exact S.lam_nonneg i)
    · rw [add_zero, div_one, hLm] at h1
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) h1
      rw [mul_comm, hLdef, div_inv_eq_mul, mul_pow, Real.sq_sqrt ht.le]
      ring_nf
    · refine le_trans ?_ (hdiag Λ hΛ y)
      simp only [SpectralSystem.K, ← pow_two]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ S.mem_idx.2 (hG i hi))
        fun i _ _ ↦ sq_nonneg _
  have h0 : ∀ i, 0 ≤ S.φ i y ^ 2 * Real.exp (-t * S.lam i ^ 2) := fun i ↦
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hs := summable_of_sum_le h0 hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

/-- The heat series on the diagonal converges. -/
theorem SpectralSystem.IsLaplace.summable_heat (h : S.IsLaplace I) (y : M) {t : ℝ} (ht : 0 < t) :
    Summable fun i ↦ S.φ i y ^ 2 * Real.exp (-t * S.lam i ^ 2) := by
  obtain ⟨C, -, hC⟩ := exists_heat_le h
  refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (fun i ↦ ?_) (hC y (min t 1) (lt_min ht one_pos) (min_le_right _ _)).1
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg _)

omit [I.Boundaryless] in
/-- The pointwise bound of the heat flow of a unit vector of coefficients. -/
private theorem abs_heatSum_le {Ch : ℝ} (hCh : 0 < Ch)
    (hheat : ∀ y : M, ∀ t : ℝ, 0 < t → t ≤ 1 →
      (Summable fun i ↦ S.φ i y ^ 2 * Real.exp (-t * S.lam i ^ 2)) ∧
        ∑' i, S.φ i y ^ 2 * Real.exp (-t * S.lam i ^ 2) ≤ Ch * t ^ (-(finrank ℝ E : ℝ) / 2))
    {T t : ℝ} (hT : 0 < T) (hT2 : T ≤ 1 / 2) (ht : T / 2 ≤ t) (ht' : t ≤ T) {F : Finset S.ι}
    {c : S.ι → ℝ} (hc : ∑ i ∈ F, c i ^ 2 ≤ 1) (x : M) :
    |∑ i ∈ F, c i * Real.exp (-t * S.lam i ^ 2) * S.φ i x| ≤
      √Ch * T ^ (-(finrank ℝ E : ℝ) / 4) := by
  set m : ℝ := (finrank ℝ E : ℝ)
  have h2t : 0 < 2 * t := by linarith
  obtain ⟨hsum, hle⟩ := hheat x (2 * t) h2t (by linarith)
  have h4 : (∑ i ∈ F, c i * Real.exp (-t * S.lam i ^ 2) * S.φ i x) ^ 2 ≤ (∑ i ∈ F, c i ^ 2) *
      ∑ i ∈ F, S.φ i x ^ 2 * Real.exp (-(2 * t) * S.lam i ^ 2) := by
    have e2 : ∑ i ∈ F, c i * Real.exp (-t * S.lam i ^ 2) * S.φ i x =
        ∑ i ∈ F, c i * (S.φ i x * Real.exp (-t * S.lam i ^ 2)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e2]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  have h5 : ∑ i ∈ F, S.φ i x ^ 2 * Real.exp (-(2 * t) * S.lam i ^ 2)
      ≤ Ch * (2 * t) ^ (-m / 2) :=
    (hsum.sum_le_tsum F fun i _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le).trans hle
  have h6 : (2 * t) ^ (-m / 2) ≤ T ^ (-m / 2) :=
    Real.rpow_le_rpow_of_nonpos hT (by linarith)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) zero_le_two)
  have h7 : T ^ (-m / 2) = (T ^ (-m / 4)) ^ 2 := by
    rw [← Real.rpow_mul_natCast hT.le]
    congr 1
    push_cast
    ring
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hT.le _))
  rw [mul_pow, Real.sq_sqrt hCh.le, ← h7]
  refine h4.trans ((mul_le_of_le_one_left (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hc).trans (h5.trans ?_))
  exact mul_le_mul_of_nonneg_left h6 hCh.le

/-- The error term of a heat test against a function of `L²` norm at most one. -/
private theorem abs_integral_mul_error_le {C₀ s₀ : ℝ} {g g' : M → ℝ → M → ℝ}
    (hg : IsHeatTest I C₀ s₀ g g') (y : M) {u : M → ℝ} (hu : Continuous u)
    (hu1 : ∫ x, u x ^ 2 ∂riemannianVolume I M ≤ 1) {T s : ℝ} (hT : 0 < T) (hs : T / 2 ≤ s)
    (hs' : s < s₀) :
    |∫ x, u x * (g' y s x - laplaceBeltrami I (g y s) x) ∂riemannianVolume I M| ≤
      √C₀ * √((2 : ℝ) ^ ((finrank ℝ E : ℝ) / 2)) * T ^ (-(finrank ℝ E : ℝ) / 4) * (√s)⁻¹ := by
  set m : ℝ := (finrank ℝ E : ℝ)
  have hC₀ := hg.C_pos
  have hs0 : 0 < s := by linarith
  have h2m : (0 : ℝ) < (2 : ℝ) ^ (m / 2) := Real.rpow_pos_of_pos two_pos _
  set Tm : ℝ := T ^ (-m / 4) with hTm
  have hg2 : ContMDiff I 𝓘(ℝ) 2 (g y s) :=
    (hg.contMDiff y _ hs0 hs').of_le (by exact WithTop.coe_le_coe.2 le_top)
  set e : M → ℝ := fun x ↦ g' y s x - laplaceBeltrami I (g y s) x
  have hec : Continuous e := (hg.continuous' y hs0 hs').sub (continuous_laplaceBeltrami hg2)
  change |∫ x, u x * e x ∂riemannianVolume I M| ≤ _
  have h4 : ∫ x, e x ^ 2 ∂riemannianVolume I M ≤ C₀ * (2 : ℝ) ^ (m / 2) * Tm ^ 2 * s⁻¹ := by
    refine (hg.integral_error_sq y _ hs0 hs').trans ?_
    have h5 : s ^ (-m / 2) ≤ (2 : ℝ) ^ (m / 2) * Tm ^ 2 := by
      have h6 : s ^ (-m / 2) ≤ (T / 2) ^ (-m / 2) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hs
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) zero_le_two)
      refine h6.trans_eq ?_
      rw [Real.div_rpow hT.le two_pos.le, neg_div, Real.rpow_neg two_pos.le, div_inv_eq_mul,
        mul_comm, hTm, ← Real.rpow_mul_natCast hT.le]
      congr 2
      push_cast
      ring
    rw [show -1 - m / 2 = -1 + -m / 2 by ring, Real.rpow_add hs0, Real.rpow_neg_one]
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5
      (inv_nonneg.2 hs0.le)) hC₀.le) (le_of_eq (by ring))
  have h7 : (∫ x, u x * e x ∂riemannianVolume I M) ^ 2 ≤
      (∫ x, u x ^ 2 ∂riemannianVolume I M) * ∫ x, e x ^ 2 ∂riemannianVolume I M :=
    sq_integral_mul_le_integral_sq_mul_integral_sq
      (hu.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hec.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hC₀.le, Real.sq_sqrt h2m.le,
    Real.sq_sqrt hs0.le]
  exact h7.trans ((mul_le_of_le_one_left (integral_nonneg fun x ↦ sq_nonneg _) hu1).trans h4)

/-- A bound for the pairings with all unit vectors is a bound for the norm. -/
private theorem sum_sq_le_of_forall_unit {ι : Type*} (F : Finset ι) (d : ι → ℝ) {R : ℝ}
    (h : ∀ c : ι → ℝ, ∑ i ∈ F, c i ^ 2 ≤ 1 → ∑ i ∈ F, c i * d i ≤ R) :
    ∑ i ∈ F, d i ^ 2 ≤ R ^ 2 := by
  set N : ℝ := ∑ i ∈ F, d i ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rcases hN0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact sq_nonneg _
  have hr : 0 < √N := Real.sqrt_pos.2 h0
  have h1 := h (fun i ↦ d i / √N) (le_of_eq (by
    simp only [div_pow, Real.sq_sqrt hN0]
    rw [← Finset.sum_div, ← hN, div_self h0.ne']))
  have h2 : ∑ i ∈ F, d i / √N * d i = √N := by
    have : ∀ i, d i / √N * d i = d i ^ 2 / √N := fun i ↦ by ring
    simp only [this]
    rw [← Finset.sum_div, ← hN, Real.div_sqrt]
  rw [h2] at h1
  have h3 := pow_le_pow_left₀ hr.le h1 2
  rwa [Real.sq_sqrt hN0] at h3

/-- The heat flow `∑ c_i e^{-t λ_i²} φ_i` of a finite sum of eigenfunctions. -/
private noncomputable def heatSum (S : SpectralSystem M (riemannianVolume I M)) (F : Finset S.ι)
    (c : S.ι → ℝ) (t : ℝ) (x : M) : ℝ :=
  ∑ i ∈ F, c i * Real.exp (-t * S.lam i ^ 2) * S.φ i x

/-- The time derivative of `heatSum`. -/
private noncomputable def heatSumDeriv (S : SpectralSystem M (riemannianVolume I M))
    (F : Finset S.ι) (c : S.ι → ℝ) (t : ℝ) (x : M) : ℝ :=
  ∑ i ∈ F, c i * Real.exp (-t * S.lam i ^ 2) * (-S.lam i ^ 2 * S.φ i x)

omit [I.Boundaryless] in
/-- `heatSum` and its derivative are jointly continuous. -/
private theorem continuous_heatSum (F : Finset S.ι) (c : S.ι → ℝ) :
    Continuous (fun p : ℝ × M ↦ heatSum S F c p.1 p.2) ∧
      Continuous (fun p : ℝ × M ↦ heatSumDeriv S F c p.1 p.2) := by
  have hac : ∀ i, Continuous (fun t ↦ c i * Real.exp (-t * S.lam i ^ 2)) := fun i ↦ by fun_prop
  exact ⟨continuous_finsetSum _ fun i _ ↦ ((hac i).comp continuous_fst).mul
      ((S.continuous_φ i).comp continuous_snd),
    continuous_finsetSum _ fun i _ ↦ ((hac i).comp continuous_fst).mul
      (continuous_const.mul ((S.continuous_φ i).comp continuous_snd))⟩

omit [I.Boundaryless] in
/-- `heatSumDeriv` is the time derivative of `heatSum`. -/
private theorem hasDerivAt_heatSum (F : Finset S.ι) (c : S.ι → ℝ) (t : ℝ) (x : M) :
    HasDerivAt (fun t ↦ heatSum S F c t x) (heatSumDeriv S F c t x) t := by
  have h1 : ∀ i, HasDerivAt (fun t ↦ c i * Real.exp (-t * S.lam i ^ 2))
      (c i * Real.exp (-t * S.lam i ^ 2) * -S.lam i ^ 2) t := by
    intro i
    refine (((hasDerivAt_id t).neg.mul_const (S.lam i ^ 2)).exp.const_mul (c i)).congr_deriv ?_
    simp only [Pi.neg_apply, id]
    ring
  refine (HasDerivAt.fun_sum fun i _ ↦ (h1 i).mul_const (S.φ i x)).congr_deriv ?_
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- `heatSum` is smooth in the space variable. -/
private theorem contMDiff_heatSum (h : S.IsLaplace I) (F : Finset S.ι) (c : S.ι → ℝ) (t : ℝ) :
    ContMDiff I 𝓘(ℝ) ∞ (heatSum S F c t) :=
  contMDiff_finsetSum fun i _ ↦ contMDiff_const.mul (h.contMDiff i)

omit [I.Boundaryless] in
/-- The square of the `L²` norm of `heatSum`. -/
private theorem integral_sq_heatSum (F : Finset S.ι) (c : S.ι → ℝ) (t : ℝ) :
    ∫ x, heatSum S F c t x ^ 2 ∂riemannianVolume I M =
      ∑ i ∈ F, (c i * Real.exp (-t * S.lam i ^ 2)) ^ 2 := by
  set a : S.ι → ℝ := fun i ↦ c i * Real.exp (-t * S.lam i ^ 2)
  set u : M → ℝ := fun x ↦ ∑ i ∈ F, a i * S.φ i x with hu
  change ∫ x, u x ^ 2 ∂riemannianVolume I M = ∑ i ∈ F, a i ^ 2
  have huc : Continuous u :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (S.continuous_φ i)
  have hi : ∀ v : M → ℝ, Continuous v → Integrable v (riemannianVolume I M) := fun v hv ↦
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : ∀ x, u x ^ 2 = ∑ i ∈ F, a i * (u x * S.φ i x) := by
    intro x
    rw [pow_two]
    conv_lhs => arg 2; rw [hu]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [e]
  rw [integral_finsetSum (f := fun i x ↦ a i * (u x * S.φ i x)) F
    fun i _ ↦ (hi _ (huc.mul (S.continuous_φ i))).const_mul _]
  refine Finset.sum_congr rfl fun i hiF ↦ ?_
  rw [integral_const_mul, pow_two]
  congr 1
  simp only [hu]
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum (f := fun j x ↦ a j * (S.φ j x * S.φ i x)) F
    fun j _ ↦ (hi _ ((S.continuous_φ j).mul (S.continuous_φ i))).const_mul _]
  simp [integral_const_mul, S.integral_mul, hiF]

/-- The derivative of `t ↦ ∫ u(t) g(y, T - t)`, `u` the heat flow of a unit vector of coefficients,
is `O(T^{-m/4} (T - t)^{-1/2})`. -/
private theorem abs_integral_heatSum_error_le (h : S.IsLaplace I) {Ch C₀ s₀ : ℝ} (hCh : 0 < Ch)
    (hheat : ∀ y : M, ∀ t : ℝ, 0 < t → t ≤ 1 →
      (Summable fun i ↦ S.φ i y ^ 2 * Real.exp (-t * S.lam i ^ 2)) ∧
        ∑' i, S.φ i y ^ 2 * Real.exp (-t * S.lam i ^ 2) ≤ Ch * t ^ (-(finrank ℝ E : ℝ) / 2))
    {g g' : M → ℝ → M → ℝ} (hg : IsHeatTest I C₀ s₀ g g') (y : M) {T t : ℝ} (hT : 0 < T)
    (hT2 : T ≤ 1 / 2) (hTs : T < s₀) (h1 : 0 ≤ t) (h2 : t < T) {F : Finset S.ι} {c : S.ι → ℝ}
    (hc : ∑ i ∈ F, c i ^ 2 ≤ 1) :
    |∫ x, (heatSumDeriv S F c t x * g y (T - t) x - heatSum S F c t x * g' y (T - t) x)
        ∂riemannianVolume I M| ≤
      (√Ch * C₀ + √C₀ * √((2 : ℝ) ^ ((finrank ℝ E : ℝ) / 2))) * T ^ (-(finrank ℝ E : ℝ) / 4) *
        (√(T - t))⁻¹ := by
  have hC₀ := hg.C_pos
  set m : ℝ := (finrank ℝ E : ℝ)
  set C₁ : ℝ := √Ch * C₀ + √C₀ * √((2 : ℝ) ^ (m / 2))
  set Tm : ℝ := T ^ (-m / 4)
  have hTm0 : 0 < Tm := Real.rpow_pos_of_pos hT _
  have hi : ∀ v : M → ℝ, Continuous v → Integrable v (riemannianVolume I M) := fun v hv ↦
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set u : ℝ → M → ℝ := heatSum S F c with hu
  set u' : ℝ → M → ℝ := heatSumDeriv S F c
  have hsm : ∀ t, ContMDiff I 𝓘(ℝ) ∞ (u t) := contMDiff_heatSum h F c
  have huc : ∀ t, Continuous (u t) := fun t ↦ (hsm t).continuous
  have hu'c : ∀ t, Continuous (u' t) := fun t ↦
    (continuous_heatSum F c).2.comp (f := fun x ↦ (t, x)) (by fun_prop)
  have hΔ : ∀ t x, laplaceBeltrami I (u t) x = u' t x := fun t x ↦
    h.laplaceBeltrami_sum_mul F _ x
  have hs0 : 0 < T - t := by linarith
  have hs : T - t < s₀ := by linarith
  have hsq : 0 < √(T - t) := Real.sqrt_pos.2 hs0
  have hgc := hg.continuous y hs0 hs
  have hg'c := hg.continuous' y hs0 hs
  have hg2 : ContMDiff I 𝓘(ℝ) 2 (g y (T - t)) := (hg.contMDiff y _ hs0 hs).of_le (by
    exact WithTop.coe_le_coe.2 le_top)
  have hu2 : ContMDiff I 𝓘(ℝ) 2 (u t) := (hsm t).of_le (by
    exact WithTop.coe_le_coe.2 le_top)
  have hΔg : Continuous (laplaceBeltrami I (g y (T - t))) := continuous_laplaceBeltrami hg2
  set e : M → ℝ := fun x ↦ g' y (T - t) x - laplaceBeltrami I (g y (T - t)) x with he
  have hec : Continuous e := hg'c.sub hΔg
  have green : ∫ x, u t x * laplaceBeltrami I (g y (T - t)) x ∂riemannianVolume I M =
      ∫ x, u' t x * g y (T - t) x ∂riemannianVolume I M := by
    rw [integral_mul_laplaceBeltrami_right_eq_left hu2 (HasCompactSupport.of_compactSpace _)
      hg2]
    simp only [hΔ]
  have hJe : ∫ x, (u' t x * g y (T - t) x - u t x * g' y (T - t) x) ∂riemannianVolume I M =
      -∫ x, u t x * e x ∂riemannianVolume I M := by
    have j1 : Integrable (fun x ↦ u' t x * g y (T - t) x) (riemannianVolume I M) :=
      hi _ ((hu'c t).mul hgc)
    have j2 : Integrable (fun x ↦ u t x * g' y (T - t) x) (riemannianVolume I M) :=
      hi _ ((huc t).mul hg'c)
    have j3 : Integrable (fun x ↦ u t x * laplaceBeltrami I (g y (T - t)) x)
        (riemannianVolume I M) := hi _ ((huc t).mul hΔg)
    have e1 : ∫ x, u t x * e x ∂riemannianVolume I M =
        (∫ x, u t x * g' y (T - t) x ∂riemannianVolume I M) -
          ∫ x, u t x * laplaceBeltrami I (g y (T - t)) x ∂riemannianVolume I M := by
      rw [← integral_sub j2 j3]
      simp only [he, mul_sub]
    rw [e1, green, neg_sub]
    exact integral_sub j1 j2
  rw [hJe, abs_neg]
  rcases le_total (T / 2) t with ht | ht
  · have hub : ∀ x, |u t x| ≤ √Ch * Tm := fun x ↦
      abs_heatSum_le hCh hheat hT hT2 ht h2.le hc x
    have h8 : ‖∫ x, u t x * e x ∂riemannianVolume I M‖ ≤
        ∫ x, √Ch * Tm * |e x| ∂riemannianVolume I M := by
      refine norm_integral_le_of_norm_le ((hi _ hec.abs).const_mul _)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hub x) (abs_nonneg _)
    rw [integral_const_mul] at h8
    have h9 : ∫ x, |e x| ∂riemannianVolume I M ≤ C₀ * (√(T - t))⁻¹ := by
      refine (hg.integral_error y _ hs0 hs).trans_eq ?_
      rw [neg_div, Real.rpow_neg hs0.le, ← Real.sqrt_eq_rpow]
    refine h8.trans ((mul_le_mul_of_nonneg_left h9 (by positivity)).trans ?_)
    have h10 : √Ch * C₀ ≤ C₁ := le_add_of_nonneg_right (by positivity)
    refine le_trans (le_of_eq (by ring : _ = √Ch * C₀ * Tm * (√(T - t))⁻¹)) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h10 hTm0.le)
      (inv_nonneg.2 hsq.le)
  · have h3 : ∫ x, u t x ^ 2 ∂riemannianVolume I M ≤ 1 := by
      rw [hu, integral_sq_heatSum]
      refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hc
      rw [mul_pow]
      refine mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (Real.exp_pos _).le ?_)
      rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]
      exact mul_nonneg h1 (sq_nonneg _)
    refine (abs_integral_mul_error_le hg y (huc t) h3 hT (s := T - t) (by linarith) hs).trans ?_
    have h10 : √C₀ * √((2 : ℝ) ^ (m / 2)) ≤ C₁ := le_add_of_nonneg_left (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h10 hTm0.le)
      (inv_nonneg.2 hsq.le)

/-- Duhamel's formula: the coefficients of the approximate heat kernel `g y T` are close to those of
the heat kernel, in `ℓ²`. -/
private theorem exists_coef_sub_le (h : S.IsLaplace I) {C₀ s₀ : ℝ} {g g' : M → ℝ → M → ℝ}
    (hg : IsHeatTest I C₀ s₀ g g') : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 < T → T < s₀ → T ≤ 1 / 2 →
      ∀ (y : M) (F : Finset S.ι),
        ∑ i ∈ F, (S.φ i y * Real.exp (-T * S.lam i ^ 2) - S.coef (g y T) i) ^ 2 ≤
          (C * T ^ (-(finrank ℝ E : ℝ) / 4) * √T) ^ 2 := by
  obtain ⟨Ch, hCh, hheat⟩ := exists_heat_le h
  have hC₀ := hg.C_pos
  set m : ℝ := (finrank ℝ E : ℝ)
  set C₁ : ℝ := √Ch * C₀ + √C₀ * √((2 : ℝ) ^ (m / 2))
  have : 0 < C₁ :=
    add_pos_of_pos_of_nonneg (mul_pos (Real.sqrt_pos.2 hCh) hC₀) (by positivity)
  refine ⟨2 * C₁, by positivity, fun T hT hTs hT2 y F ↦ ?_⟩
  set Tm : ℝ := T ^ (-m / 4)
  set R : ℝ := 2 * C₁ * Tm * √T with hR
  have : 0 ≤ R := by positivity
  have hi : ∀ v : M → ℝ, Continuous v → Integrable v (riemannianVolume I M) := fun v hv ↦
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgT := hg.continuous y hT hTs
  -- the duality estimate
  have dual : ∀ c : S.ι → ℝ, ∑ i ∈ F, c i ^ 2 ≤ 1 →
      ∑ i ∈ F, c i * (S.φ i y * Real.exp (-T * S.lam i ^ 2) - S.coef (g y T) i) ≤ R := by
    intro c hc
    set u : ℝ → M → ℝ := heatSum S F c with hu
    set u' : ℝ → M → ℝ := heatSumDeriv S F c
    have hcu : Continuous (fun p : ℝ × M ↦ u p.1 p.2) := (continuous_heatSum F c).1
    have hcu' : Continuous (fun p : ℝ × M ↦ u' p.1 p.2) := (continuous_heatSum F c).2
    have hdu : ∀ t x, HasDerivAt (fun t ↦ u t x) (u' t x) t := hasDerivAt_heatSum F c
    set J : ℝ → ℝ := fun t ↦ ∫ x, u t x * g y (T - t) x ∂riemannianVolume I M with hJ
    set J' : ℝ → ℝ := fun t ↦
      ∫ x, (u' t x * g y (T - t) x - u t x * g' y (T - t) x) ∂riemannianVolume I M
    have hderiv : ∀ t, 0 ≤ t → t < T → HasDerivAt J (J' t) t := fun t h1 h2 ↦
      hg.hasDerivAt_integral y hcu hcu' hdu h2 (by linarith)
    have hbound : ∀ t, 0 ≤ t → t < T → |J' t| ≤ C₁ * Tm * (√(T - t))⁻¹ := fun t h1 h2 ↦
      abs_integral_heatSum_error_le h hCh hheat hg y hT hT2 hTs h1 h2 hc
    -- monotonicity
    have hd' : ∀ (σ t : ℝ), 0 ≤ t → t < T →
        HasDerivAt (fun t ↦ σ * J t + 2 * (C₁ * Tm) * √(T - t))
          (σ * J' t - C₁ * Tm * (√(T - t))⁻¹) t := by
      intro σ t h1 h2
      have h0 : T - t ≠ 0 := (sub_pos.2 h2).ne'
      have h3 := (((hasDerivAt_id t).const_sub T).sqrt h0).const_mul (2 * (C₁ * Tm))
      refine (((hderiv t h1 h2).const_mul σ).add h3).congr_deriv ?_
      simp only [id]
      ring
    have hmono : ∀ σ : ℝ, |σ| = 1 → ∀ t ∈ Set.Ico 0 T, σ * J t - σ * J 0 ≤ R := by
      intro σ hσ t ht
      have hanti : AntitoneOn (fun t ↦ σ * J t + 2 * (C₁ * Tm) * √(T - t)) (Set.Ico 0 T) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico _ _)
          (f' := fun t ↦ σ * J' t - C₁ * Tm * (√(T - t))⁻¹)
          (fun t ht ↦ (hd' σ t ht.1 ht.2).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hd' σ t (interior_subset ht).1 (interior_subset ht).2).hasDerivWithinAt)
          fun t ht ↦ ?_
        have ht' := interior_subset ht
        refine sub_nonpos.2 ((le_abs_self _).trans ?_)
        rw [abs_mul, hσ, one_mul]
        exact hbound t ht'.1 ht'.2
      have h1 := hanti ⟨le_rfl, hT⟩ ht ht.1
      have h2 : 0 ≤ 2 * (C₁ * Tm) * √(T - t) := by positivity
      have : 2 * (C₁ * Tm) * √T = R := by
        rw [hR]
        ring
      simp only [sub_zero] at h1
      linarith
    have hlim : |u T y - J 0| ≤ R := by
      refine le_of_tendsto (((hg.tendsto_integral y hcu T).sub_const (J 0)).abs) ?_
      filter_upwards [Ioo_mem_nhdsLT hT] with t ht
      have h1 := hmono 1 abs_one t ⟨ht.1.le, ht.2⟩
      have h2 := hmono (-1) (by rw [abs_neg, abs_one]) t ⟨ht.1.le, ht.2⟩
      change |J t - J 0| ≤ R
      rw [abs_le]
      constructor <;> linarith
    have hJ0 : J 0 = ∑ i ∈ F, c i * S.coef (g y T) i := by
      have e : ∀ x, u 0 x * g y (T - 0) x = ∑ i ∈ F, c i * (g y T x * S.φ i x) := by
        intro x
        simp only [hu, heatSum, sub_zero, neg_zero, zero_mul, Real.exp_zero, mul_one]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp only [hJ, e]
      rw [integral_finsetSum (f := fun i x ↦ c i * (g y T x * S.φ i x)) F
        fun i _ ↦ (hi _ (hgT.mul (S.continuous_φ i))).const_mul _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul]
      rfl
    have huT : u T y = ∑ i ∈ F, c i * (S.φ i y * Real.exp (-T * S.lam i ^ 2)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans hlim)
    rw [huT, hJ0, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ mul_sub _ _ _
  exact sum_sq_le_of_forall_unit F _ dual

/-- Minkowski's inequality: two square summable families that are close in `ℓ²` have close norms. -/
private theorem abs_sqrt_tsum_sq_sub_le {ι : Type*} {a b : ι → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (ha : Summable fun i ↦ a i ^ 2) (hb : Summable fun i ↦ b i ^ 2)
    (h : ∀ F : Finset ι, ∑ i ∈ F, (a i - b i) ^ 2 ≤ R ^ 2) :
    |√(∑' i, a i ^ 2) - √(∑' i, b i ^ 2)| ≤ R := by
  have key : ∀ a b : ι → ℝ, Summable (fun i ↦ b i ^ 2) →
      (∀ F : Finset ι, ∑ i ∈ F, (a i - b i) ^ 2 ≤ R ^ 2) →
      √(∑' i, a i ^ 2) ≤ √(∑' i, b i ^ 2) + R := by
    intro a b hb h
    have hB : 0 ≤ √(∑' i, b i ^ 2) + R := add_nonneg (Real.sqrt_nonneg _) hR
    refine (Real.sqrt_le_left hB).2 (Real.tsum_le_of_sum_le (fun i ↦ sq_nonneg _) fun F ↦ ?_)
    have h1 : ‖(WithLp.toLp 2 fun i : F ↦ a i)‖ ≤
        ‖(WithLp.toLp 2 fun i : F ↦ b i)‖ + ‖(WithLp.toLp 2 fun i : F ↦ a i - b i)‖ := by
      have e : (WithLp.toLp 2 fun i : F ↦ a i) =
          (WithLp.toLp 2 fun i : F ↦ b i) + WithLp.toLp 2 fun i : F ↦ a i - b i := by
        ext i
        simp
      rw [e]
      exact norm_add_le _ _
    have h2 : ∀ v : ι → ℝ, ‖(WithLp.toLp 2 fun i : F ↦ v i)‖ = √(∑ i ∈ F, v i ^ 2) := by
      intro v
      rw [EuclideanSpace.norm_eq, ← Finset.sum_coe_sort F]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [h2 a, h2 b, h2 fun i ↦ a i - b i] at h1
    have h3 : √(∑ i ∈ F, b i ^ 2) ≤ √(∑' i, b i ^ 2) :=
      Real.sqrt_le_sqrt (hb.sum_le_tsum F fun i _ ↦ sq_nonneg _)
    have h4 : √(∑ i ∈ F, (a i - b i) ^ 2) ≤ R := (Real.sqrt_le_left hR).2 (h F)
    exact (Real.sqrt_le_left hB).1 (h1.trans (add_le_add h3 h4))
  have h1 := key a b hb h
  have h2 := key b a ha fun F ↦ by
    simpa only [show ∀ i, (b i - a i) ^ 2 = (a i - b i) ^ 2 from fun i ↦ by ring] using h F
  rw [abs_le]
  constructor <;> linarith

/-- The heat kernel on the diagonal is asymptotic to `(4πt)^{-m/2}`, uniformly. -/
theorem SpectralSystem.IsLaplace.heat_diagonal (h : S.IsLaplace I) {η : ℝ} (hη : 0 < η) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ∀ y : M,
      |t ^ ((finrank ℝ E : ℝ) / 2) * ∑' i, S.φ i y ^ 2 * Real.exp (-t * S.lam i ^ 2) -
        (4 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2)| ≤ η := by
  obtain ⟨C₀, s₀, g, g', hg⟩ := exists_isHeatTest I M
  obtain ⟨C, hC, hcoef⟩ := exists_coef_sub_le h hg
  set m : ℝ := (finrank ℝ E : ℝ)
  have hπ : (0 : ℝ) < 8 * Real.pi := by positivity
  set P : ℝ := (4 * Real.pi) ^ (m / 2) with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos (by positivity) _
  set D : ℝ := (8 * Real.pi) ^ (m / 4) * C with hD
  have hD0 : 0 < D := mul_pos (Real.rpow_pos_of_pos hπ _) hC
  -- the elementary step: `X` close to `Y` and `Y²` close to `1`
  set δ : ℝ := min (1 / 2) (η * P / 8)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨s₁, hs₁, hsq⟩ := hg.integral_sq δ hδ0
  set T₀ : ℝ := min (min s₁ (min s₀ (1 / 2))) ((δ / D) ^ 2)
  have hT₀0 : 0 < T₀ :=
    lt_min (lt_min hs₁ (lt_min hg.s₀_pos (by norm_num))) (by positivity)
  refine ⟨2 * T₀, by positivity, fun t ht htt y ↦ ?_⟩
  set T : ℝ := t / 2 with hTdef
  have hT : 0 < T := by positivity
  have hTT₀ : T < T₀ := by linarith
  have hT1 : T < s₁ := hTT₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hT2 : T < s₀ :=
    hTT₀.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hT3 : T ≤ 1 / 2 :=
    hTT₀.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hT4 : T ≤ (δ / D) ^ 2 := hTT₀.le.trans (min_le_right _ _)
  have hgT := hg.continuous y hT hT2
  set a : S.ι → ℝ := fun i ↦ S.φ i y * Real.exp (-T * S.lam i ^ 2) with ha
  set b : S.ι → ℝ := fun i ↦ S.coef (g y T) i
  have hasq : ∀ i, a i ^ 2 = S.φ i y ^ 2 * Real.exp (-t * S.lam i ^ 2) := by
    intro i
    rw [ha, mul_pow, ← Real.exp_natCast_mul]
    congr 2
    rw [hTdef]
    push_cast
    ring
  have hsa : Summable fun i ↦ a i ^ 2 := by
    simp only [hasq]
    exact h.summable_heat y ht
  have hsb : HasSum (fun i ↦ b i ^ 2) (∫ x, g y T x ^ 2 ∂riemannianVolume I M) :=
    h.complete _ (hgT.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  set R : ℝ := C * T ^ (-m / 4) * √T with hR
  have hR0 : 0 ≤ R := by
    have := Real.rpow_nonneg hT.le (-m / 4)
    positivity
  have h1 := abs_sqrt_tsum_sq_sub_le hR0 hsa hsb.summable (hcoef T hT hT2 hT3 y)
  rw [hsb.tsum_eq] at h1
  set Q : ℝ := (8 * Real.pi * T) ^ (m / 4) with hQ
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos (by positivity) _
  set X : ℝ := Q * √(∑' i, a i ^ 2) with hX
  set Y : ℝ := Q * √(∫ x, g y T x ^ 2 ∂riemannianVolume I M) with hY
  have hQ2 : Q ^ 2 = (8 * Real.pi * T) ^ (m / 2) := by
    rw [hQ, ← Real.rpow_mul_natCast (by positivity)]
    congr 1
    push_cast
    ring
  have hXY : |X - Y| ≤ δ := by
    rw [hX, hY, ← mul_sub, abs_mul, abs_of_pos hQ0]
    refine (mul_le_mul_of_nonneg_left h1 hQ0.le).trans ?_
    have h2 : Q * R = D * √T := by
      have h3 : T ^ (m / 4) * T ^ (-m / 4) = 1 := by
        rw [← Real.rpow_add hT, show m / 4 + -m / 4 = 0 by ring, Real.rpow_zero]
      rw [hQ, hR, hD, Real.mul_rpow hπ.le hT.le]
      linear_combination ((8 * Real.pi) ^ (m / 4) * C * √T) * h3
    rw [h2]
    have h4 : √T ≤ δ / D := (Real.sqrt_le_left (by positivity)).2 hT4
    rw [le_div_iff₀ hD0, mul_comm] at h4
    exact h4
  have hY2 : |Y ^ 2 - 1| ≤ δ := by
    rw [hY, mul_pow, hQ2, Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg _)]
    exact hsq T hT hT1 y
  have hX2 : |X ^ 2 - 1| ≤ 8 * δ := by
    have hY0 : 0 ≤ Y := mul_nonneg hQ0.le (Real.sqrt_nonneg _)
    have hX0 : 0 ≤ X := mul_nonneg hQ0.le (Real.sqrt_nonneg _)
    have hδ2 : δ ≤ 1 / 2 := min_le_left _ _
    have hY1 : Y ≤ 2 := by nlinarith [(abs_le.1 hY2).2]
    have h2 := abs_le.1 hXY
    have h3 : |X ^ 2 - Y ^ 2| ≤ δ * 5 := by
      rw [sq_sub_sq, abs_mul, mul_comm, abs_of_nonneg (add_nonneg hX0 hY0)]
      exact mul_le_mul hXY (by linarith [h2.2]) (add_nonneg hX0 hY0) hδ0.le
    have h4 := abs_sub_le (X ^ 2) (Y ^ 2) 1
    linarith
  have hfinal : t ^ (m / 2) * ∑' i, S.φ i y ^ 2 * Real.exp (-t * S.lam i ^ 2)
      = X ^ 2 / P := by
    have h2 : (8 * Real.pi * T) ^ (m / 2) = P * t ^ (m / 2) := by
      rw [hP, ← Real.mul_rpow (by positivity) ht.le, hTdef]
      congr 1
      ring
    rw [hX, mul_pow, hQ2, Real.sq_sqrt (tsum_nonneg fun i ↦ sq_nonneg _), h2]
    simp only [hasq]
    field_simp
  have hPinv : (4 * Real.pi) ^ (-m / 2) = 1 / P := by
    rw [hP, neg_div, Real.rpow_neg (by positivity), one_div]
  rw [hfinal, hPinv, ← sub_div, abs_div, abs_of_pos hP0, div_le_iff₀ hP0]
  have h5 : δ ≤ η * P / 8 := min_le_right _ _
  linarith

/-- **The local Weyl law.** -/
theorem SpectralSystem.IsLaplace.weyl (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {η : ℝ}
    (hη : 0 < η) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ z : M,
      |S.K L z z - (4 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) / Real.Gamma
        ((finrank ℝ E : ℝ) / 2 + 1) *
        L ^ finrank ℝ E| ≤ η * L ^ finrank ℝ E := by
  have hfin : ∀ X : ℝ, {i | S.lam i ^ 2 ≤ X}.Finite := fun X ↦
    (S.finite_le (√X)).subset fun i hi ↦ Real.le_sqrt_of_sq_le hi
  have hγ : (0 : ℝ) < (finrank ℝ E : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (finrank ℝ E : ℝ) := by exact_mod_cast hm
    linarith
  obtain ⟨X₀, -, H⟩ := karamata_uniform (Y := M) (a := fun y i ↦ S.φ i y ^ 2)
    (x := fun i ↦ S.lam i ^ 2) (fun y i ↦ sq_nonneg _) (fun i ↦ sq_nonneg _) hfin
    (κ := (4 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2)) hγ
    (fun y t ht ↦ h.summable_heat y ht) (fun η hη ↦ h.heat_diagonal hη) η hη
  refine ⟨max 1 X₀, lt_max_of_lt_left one_pos, fun L hL z ↦ ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 ≤ L := by linarith
  have hX : X₀ ≤ L ^ 2 := ((le_max_right _ _).trans hL).trans (le_self_pow₀ hL1 two_ne_zero)
  have hpow : (L ^ 2) ^ ((finrank ℝ E : ℝ) / 2) = L ^ finrank ℝ E := by
    rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hL0, ← Real.rpow_natCast L (finrank ℝ E)]
    congr 1
    push_cast
    ring
  have hidx : (hfin (L ^ 2)).toFinset = S.idx L := by
    ext i
    rw [Set.Finite.mem_toFinset, S.mem_idx]
    exact pow_le_pow_iff_left₀ (S.lam_nonneg i) hL0 two_ne_zero
  have h1 := H (L ^ 2) hX z
  rw [hidx, hpow] at h1
  simpa only [SpectralSystem.K, ← pow_two] using h1

end BL
