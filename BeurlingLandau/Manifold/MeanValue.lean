/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Manifold.HeatTest
public import BeurlingLandau.Manifold.Setup

/-!
# Mean value inequality for subsolutions and the bounds for band-limited functions

The mean value inequality for nonnegative subsolutions of `∂_t w - Δ w ≤ K w`, applied to `u²` and
to `|∇u|²`, gives the bounds `|f|² ≤ C L^m ‖f‖²` and `|∇f|² ≤ C L^{m+2} ‖f‖²` for `f ∈ E_L`.

## Implementation notes

* The absorption step is done with the infimum of the set of admissible constants (`le_of_absorb`),
  without normalising `‖f‖₂ = 1`.
* The range `1 ≤ L ≤ L₀` is handled by monotonicity of `E_L` (`exists_bound_of_large`).
* The statements on `t ↦ ∫ w(t) g(y, T - t)` are in the namespace `IsHeatTest`; they are also used
  for the Weyl law.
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

namespace IsHeatTest

variable {C s₀ : ℝ} {g g' : M → ℝ → M → ℝ}

/-- Heat tests are continuous at each time. -/
theorem continuous (hg : IsHeatTest I C s₀ g g') (y : M) {s : ℝ} (hs : 0 < s) (hs' : s < s₀) :
    Continuous (g y s) :=
  (hg.contMDiff y s hs hs').continuous

/-- The time derivatives of heat tests are continuous at each time. -/
theorem continuous' (hg : IsHeatTest I C s₀ g g') (y : M) {s : ℝ} (hs : 0 < s) (hs' : s < s₀) :
    Continuous (g' y s) :=
  (hg.continuousOn' y).comp_continuous (f := fun x ↦ (s, x)) (by fun_prop)
    fun _ ↦ ⟨⟨hs, hs'⟩, trivial⟩

/-- Differentiation of `t ↦ ∫ w(t) g(y, T - t)` under the integral. -/
theorem hasDerivAt_integral (hg : IsHeatTest I C s₀ g g') (y : M) {w w' : ℝ → M → ℝ}
    (hw : Continuous (fun p : ℝ × M ↦ w p.1 p.2)) (hw' : Continuous (fun p : ℝ × M ↦ w' p.1 p.2))
    (hd : ∀ t x, HasDerivAt (fun t ↦ w t x) (w' t x) t) {T t₀ : ℝ} (ht : t₀ < T)
    (ht' : T - t₀ < s₀) :
    HasDerivAt (fun t ↦ ∫ x, w t x * g y (T - t) x ∂riemannianVolume I M)
      (∫ x, (w' t₀ x * g y (T - t₀) x - w t₀ x * g' y (T - t₀) x) ∂riemannianVolume I M) t₀ := by
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < T - t₀ ∧ ε < s₀ - (T - t₀) := by
    have h1 : 0 < min (T - t₀) (s₀ - (T - t₀)) := lt_min (by linarith) (by linarith)
    refine ⟨_, half_pos h1, ?_, ?_⟩
    · linarith [min_le_left (T - t₀) (s₀ - (T - t₀))]
    · linarith [min_le_right (T - t₀) (s₀ - (T - t₀))]
  have hmem : ∀ t ∈ Metric.closedBall t₀ ε, 0 < T - t ∧ T - t < s₀ := by
    intro t h
    rw [Real.closedBall_eq_Icc] at h
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  set F' : ℝ × M → ℝ := fun p ↦
    w' p.1 p.2 * g y (T - p.1) p.2 - w p.1 p.2 * g' y (T - p.1) p.2 with hF'
  have hcont : ContinuousOn F' (Metric.closedBall t₀ ε ×ˢ Set.univ) := by
    have hmap : Set.MapsTo (fun p : ℝ × M ↦ (T - p.1, p.2))
        (Metric.closedBall t₀ ε ×ˢ Set.univ) (Set.Ioo 0 s₀ ×ˢ Set.univ) :=
      fun p hp ↦ ⟨hmem _ hp.1, trivial⟩
    have hc : Continuous (fun p : ℝ × M ↦ (T - p.1, p.2)) := by fun_prop
    exact (hw'.continuousOn.mul ((hg.continuousOn y).comp hc.continuousOn hmap)).sub
      (hw.continuousOn.mul ((hg.continuousOn' y).comp hc.continuousOn hmap))
  refine hasDerivAt_integral_of_compactSpace (riemannianVolume I M)
    (F' := fun t x ↦ F' (t, x)) (Metric.closedBall_mem_nhds t₀ hε) (isCompact_closedBall t₀ ε)
    (fun t h ↦ (hw.comp (f := fun x ↦ (t, x)) (by fun_prop)).mul
      (hg.continuous y (hmem t h).1 (hmem t h).2)) hcont fun t h x ↦ ?_
  have h1 := (hg.hasDerivAt y _ (hmem t h).1 (hmem t h).2 x).comp t
    ((hasDerivAt_id t).const_sub T)
  refine ((hd t x).mul h1).congr_deriv ?_
  simp only [hF', Function.comp_apply]
  ring

/-- `∫ w(t) g(y, T - t) → w(T, y)` as `t → T` from below. -/
theorem tendsto_integral (hg : IsHeatTest I C s₀ g g') (y : M) {w : ℝ → M → ℝ}
    (hw : Continuous (fun p : ℝ × M ↦ w p.1 p.2)) (T : ℝ) :
    Tendsto (fun t ↦ ∫ x, w t x * g y (T - t) x ∂riemannianVolume I M) (𝓝[<] T)
      (𝓝 (w T y)) := by
  have hs : Tendsto (fun t ↦ T - t) (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto (fun t ↦ T - t) (𝓝 T) (𝓝 (T - T)) := tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.2 ht
  have hwc : ∀ t, Continuous (w t) := fun t ↦ hw.comp (f := fun x ↦ (t, x)) (by fun_prop)
  have h1 : Tendsto (fun t ↦ ∫ x, w T x * g y (T - t) x ∂riemannianVolume I M) (𝓝[<] T)
      (𝓝 (w T y)) := (hg.tendsto y (w T) (hwc T)).comp hs
  have h2 : Tendsto (fun t ↦ (∫ x, w t x * g y (T - t) x ∂riemannianVolume I M) -
      ∫ x, w T x * g y (T - t) x ∂riemannianVolume I M) (𝓝[<] T) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hC := hg.C_pos
    have hu := Metric.tendstoUniformly_iff.1
      (Continuous.tendstoUniformly w (by exact hw) T) (ε / (2 * C)) (by positivity)
    have hlt : ∀ᶠ t in 𝓝[<] T, T - t < s₀ :=
      (hs.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hg.s₀_pos)
    filter_upwards [hu.filter_mono nhdsWithin_le_nhds, hlt, self_mem_nhdsWithin] with t h h' ht
    have h0 : 0 < T - t := sub_pos.2 ht
    have hgc := hg.continuous y h0 h'
    have hi : ∀ v : M → ℝ, Continuous v → Integrable v (riemannianVolume I M) := fun v hv ↦
      hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [dist_zero_right, ← integral_sub (hi _ (by exact (hwc t).mul hgc))
      (hi _ (by exact (hwc T).mul hgc))]
    have h3 : ‖∫ x, (w t x * g y (T - t) x - w T x * g y (T - t) x) ∂riemannianVolume I M‖
        ≤ ∫ x, ε / (2 * C) * g y (T - t) x ∂riemannianVolume I M := by
      refine norm_integral_le_of_norm_le ((hi _ hgc).const_mul _)
        (Eventually.of_forall fun x ↦ ?_)
      have hx := h x
      rw [dist_comm, Real.dist_eq] at hx
      rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg y _ h0 h' x)]
      exact mul_le_mul_of_nonneg_right hx.le (hg.nonneg y _ h0 h' x)
    rw [integral_const_mul] at h3
    refine h3.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hg.integral_le y _ h0 h')
      (by positivity)) ?_)
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have h3 := h2.add h1
  rw [zero_add] at h3
  exact h3.congr fun t ↦ sub_add_cancel _ _

/-- For a nonnegative subsolution `v ≤ B`, the derivative of `t ↦ ∫ v g(y, T - t)` at `s = T - t` is
at most `C s^{-1/2}`. -/
private theorem integral_subsolution_le (hg : IsHeatTest I C s₀ g g') (y : M) (K : ℝ)
    {v v' : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hv' : Continuous v') (hv0 : ∀ x, 0 ≤ v x) {B : ℝ}
    (hB : ∀ x, v x ≤ B) (hsub : ∀ x, v' x - laplaceBeltrami I v x ≤ K * v x) {s : ℝ}
    (hs0 : 0 < s) (hs : s < s₀) (hs1 : s ≤ 1) :
    ∫ x, (v' x * g y s x - v x * g' y s x) ∂riemannianVolume I M ≤
      (1 + |K|) * C * B * (√s)⁻¹ := by
  have hC := hg.C_pos
  have hB0 : 0 ≤ B := (hv0 y).trans (hB y)
  have hi : ∀ u : M → ℝ, Continuous u → Integrable u (riemannianVolume I M) := fun u hu ↦
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgc := hg.continuous y hs0 hs
  have hg'c := hg.continuous' y hs0 hs
  have hwc : Continuous v := hv.continuous
  have hg2 : ContMDiff I 𝓘(ℝ) 2 (g y s) := (hg.contMDiff y _ hs0 hs).of_le (by
    exact WithTop.coe_le_coe.2 le_top)
  have hw2 : ContMDiff I 𝓘(ℝ) 2 v := hv.of_le (by exact WithTop.coe_le_coe.2 le_top)
  have hΔg : Continuous (laplaceBeltrami I (g y s)) := continuous_laplaceBeltrami hg2
  have hΔw : Continuous (laplaceBeltrami I v) := continuous_laplaceBeltrami hw2
  set e : M → ℝ := fun x ↦ g' y s x - laplaceBeltrami I (g y s) x with he
  have hec : Continuous e := hg'c.sub hΔg
  have green : ∫ x, v x * laplaceBeltrami I (g y s) x ∂riemannianVolume I M =
      ∫ x, laplaceBeltrami I v x * g y s x ∂riemannianVolume I M :=
    integral_mul_laplaceBeltrami_right_eq_left hw2 (HasCompactSupport.of_compactSpace _) hg2
  have i1 : Integrable (fun x ↦ (laplaceBeltrami I v x + K * v x) * g y s x -
      v x * g' y s x) (riemannianVolume I M) :=
    hi _ (((hΔw.add (continuous_const.mul hwc)).mul hgc).sub (hwc.mul hg'c))
  have h3 : ∫ x, (v' x * g y s x - v x * g' y s x) ∂riemannianVolume I M ≤
      ∫ x, ((laplaceBeltrami I v x + K * v x) * g y s x -
      v x * g' y s x) ∂riemannianVolume I M := by
    refine integral_mono (hi _ ((hv'.mul hgc).sub (hwc.mul hg'c))) i1 fun x ↦ ?_
    have := hsub x
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right (by linarith)
      (hg.nonneg y _ hs0 hs x)) _
  have j1 : Integrable (fun x ↦ laplaceBeltrami I v x * g y s x)
      (riemannianVolume I M) := hi _ (hΔw.mul hgc)
  have j2 : Integrable (fun x ↦ v x * laplaceBeltrami I (g y s) x)
      (riemannianVolume I M) := hi _ (hwc.mul hΔg)
  have j3 : Integrable (fun x ↦ v x * g y s x) (riemannianVolume I M) :=
    hi _ (hwc.mul hgc)
  have j4 : Integrable (fun x ↦ v x * e x) (riemannianVolume I M) := hi _ (hwc.mul hec)
  have h4 : ∫ x, ((laplaceBeltrami I v x + K * v x) * g y s x -
      v x * g' y s x) ∂riemannianVolume I M =
      K * (∫ x, v x * g y s x ∂riemannianVolume I M) -
        ∫ x, v x * e x ∂riemannianVolume I M := by
    have : ∀ x, (laplaceBeltrami I v x + K * v x) * g y s x -
        v x * g' y s x = (laplaceBeltrami I v x * g y s x -
        v x * laplaceBeltrami I (g y s) x) +
        (K * (v x * g y s x) - v x * e x) := by
      intro x
      simp only [he]
      ring
    simp only [this]
    have k1 : Integrable (fun x ↦ laplaceBeltrami I v x * g y s x -
        v x * laplaceBeltrami I (g y s) x) (riemannianVolume I M) := j1.sub j2
    have k2 : Integrable (fun x ↦ K * (v x * g y s x) - v x * e x)
        (riemannianVolume I M) := (j3.const_mul K).sub j4
    rw [integral_add k1 k2,
      integral_sub j1 j2, integral_sub (j3.const_mul K) j4, integral_const_mul, green, sub_self,
      zero_add]
  have h5 : ∫ x, v x * g y s x ∂riemannianVolume I M ≤ B * C := by
    refine (integral_mono j3 ((hi _ hgc).const_mul B) fun x ↦ ?_).trans ?_
    · exact mul_le_mul_of_nonneg_right (hB x) (hg.nonneg y _ hs0 hs x)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hg.integral_le y _ hs0 hs) hB0
  have h5' : 0 ≤ ∫ x, v x * g y s x ∂riemannianVolume I M :=
    integral_nonneg fun x ↦ mul_nonneg (hv0 x) (hg.nonneg y _ hs0 hs x)
  have h6 : |∫ x, v x * e x ∂riemannianVolume I M| ≤ B * (C * (√s)⁻¹) := by
    have h7 : ‖∫ x, v x * e x ∂riemannianVolume I M‖ ≤
        ∫ x, B * |e x| ∂riemannianVolume I M := by
      refine norm_integral_le_of_norm_le ((hi _ hec.abs).const_mul B)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hv0 x)]
      exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _)
    rw [integral_const_mul] at h7
    refine h7.trans (mul_le_mul_of_nonneg_left ?_ hB0)
    refine (hg.integral_error y _ hs0 hs).trans_eq ?_
    rw [neg_div, Real.rpow_neg hs0.le, ← Real.sqrt_eq_rpow]
  have hr : 1 ≤ (√s)⁻¹ :=
    (one_le_inv₀ (Real.sqrt_pos.2 hs0)).2 (Real.sqrt_le_one.2 (by linarith))
  have h8 : K * (∫ x, v x * g y s x ∂riemannianVolume I M) ≤
      |K| * (B * C) * (√s)⁻¹ := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hr)
    exact (mul_le_mul_of_nonneg_right (le_abs_self K) h5').trans
      (mul_le_mul_of_nonneg_left h5 (abs_nonneg K))
  refine h3.trans (h4.le.trans ?_)
  have h9 := (neg_le_abs _).trans h6
  linear_combination h8 + h9

end IsHeatTest

variable (I M) in
/-- The mean value inequality. -/
theorem exists_mean_value (K : ℝ) :
    ∃ C T₀ : ℝ, 0 < C ∧ 0 < T₀ ∧ T₀ ≤ 1 ∧ ∀ T : ℝ, 0 < T → T ≤ T₀ → ∀ (w w' : ℝ → M → ℝ) (B : ℝ),
      Continuous (fun p : ℝ × M ↦ w p.1 p.2) → Continuous (fun p : ℝ × M ↦ w' p.1 p.2) →
      (∀ t x, HasDerivAt (fun t ↦ w t x) (w' t x) t) → (∀ t, ContMDiff I 𝓘(ℝ) ∞ (w t)) →
        (∀ t x, 0 ≤ w t x) →
      (∀ t x, w' t x - laplaceBeltrami I (w t) x ≤ K * w t x) →
      (∀ t : ℝ, T / 2 ≤ t → t ≤ T → ∀ x, w t x ≤ B) → ∀ y,
        w T y ≤ C * T ^ (-(finrank ℝ E : ℝ) / 2) * ∫ x,
          w (T / 2) x ∂riemannianVolume I M + C * √T * B := by
  obtain ⟨C₀, s₀, g, g', hg⟩ := exists_isHeatTest I M
  have hC₀ := hg.C_pos
  set m : ℝ := (finrank ℝ E : ℝ)
  set C₁ : ℝ := (1 + |K|) * C₀
  have : 0 < C₁ := by positivity
  refine ⟨C₀ * (2 : ℝ) ^ (m / 2) + 2 * C₁, min (s₀ / 2) 1,
    add_pos (mul_pos hC₀ (Real.rpow_pos_of_pos two_pos _)) (by positivity),
    lt_min (half_pos hg.s₀_pos) one_pos, min_le_right _ _, ?_⟩
  intro T hT hTle w w' B hw hw' hd hsm hw0 hsub hB y
  have hTs : T < s₀ := by linarith [hTle.trans (min_le_left _ _), hg.s₀_pos]
  have hT1 : T ≤ 1 := hTle.trans (min_le_right _ _)
  have hB0 : 0 ≤ B := (hw0 T y).trans (hB T (by linarith) le_rfl y)
  have hi : ∀ v : M → ℝ, Continuous v → Integrable v (riemannianVolume I M) := fun v hv ↦
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set F : ℝ → ℝ := fun t ↦ ∫ x, w t x * g y (T - t) x ∂riemannianVolume I M with hF
  set F' : ℝ → ℝ := fun t ↦
    ∫ x, (w' t x * g y (T - t) x - w t x * g' y (T - t) x) ∂riemannianVolume I M
  have hderiv : ∀ t, T / 2 ≤ t → t < T → HasDerivAt F (F' t) t := fun t h1 h2 ↦
    hg.hasDerivAt_integral y hw hw' hd h2 (by linarith)
  have hbound : ∀ t, T / 2 ≤ t → t < T → F' t ≤ C₁ * B * (√(T - t))⁻¹ := fun t h1 h2 ↦
    hg.integral_subsolution_le y K (hsm t)
      (hw'.comp (f := fun x ↦ (t, x)) (by fun_prop)) (hw0 t) (hB t h1 h2.le) (hsub t)
      (by linarith) (by linarith) (by linarith)
  have hanti : AntitoneOn (fun t ↦ F t + 2 * (C₁ * B) * √(T - t)) (Set.Ico (T / 2) T) := by
    have hd' : ∀ t ∈ Set.Ico (T / 2) T, HasDerivAt (fun t ↦ F t + 2 * (C₁ * B) * √(T - t))
        (F' t - C₁ * B * (√(T - t))⁻¹) t := by
      intro t ht
      have h0 : T - t ≠ 0 := (sub_pos.2 ht.2).ne'
      have h1 := (((hasDerivAt_id t).const_sub T).sqrt h0).const_mul (2 * (C₁ * B))
      refine ((hderiv t ht.1 ht.2).add h1).congr_deriv ?_
      simp only [id]
      ring
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico _ _)
      (f' := fun t ↦ F' t - C₁ * B * (√(T - t))⁻¹)
      (fun t ht ↦ (hd' t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd' t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    have ht' := interior_subset ht
    exact sub_nonpos.2 (hbound t ht'.1 ht'.2)
  have hlim : w T y ≤ F (T / 2) + 2 * (C₁ * B) * √(T / 2) := by
    refine le_of_tendsto (hg.tendsto_integral y hw T) ?_
    filter_upwards [Ioo_mem_nhdsLT (show T / 2 < T by linarith)] with t ht
    have h1 := hanti ⟨le_rfl, by linarith⟩ ⟨ht.1.le, ht.2⟩ ht.1.le
    have h2 : 0 ≤ 2 * (C₁ * B) * √(T - t) := by positivity
    have e : T - T / 2 = T / 2 := by ring
    simp only [e] at h1
    exact (le_add_of_nonneg_right h2).trans h1
  have hF0 : F (T / 2) ≤ C₀ * (2 : ℝ) ^ (m / 2) * T ^ (-m / 2) *
      ∫ x, w (T / 2) x ∂riemannianVolume I M := by
    have e : T - T / 2 = T / 2 := by ring
    have hs0 : 0 < T / 2 := by linarith
    have hs : T / 2 < s₀ := by linarith
    have hwc : Continuous (w (T / 2)) := (hsm _).continuous
    have hpow : C₀ * (T / 2) ^ (-m / 2) = C₀ * (2 : ℝ) ^ (m / 2) * T ^ (-m / 2) := by
      rw [Real.div_rpow hT.le two_pos.le, neg_div, Real.rpow_neg two_pos.le, div_inv_eq_mul]
      ring
    simp only [hF, e]
    rw [← hpow, ← integral_const_mul]
    refine integral_mono (hi _ (hwc.mul (hg.continuous y hs0 hs))) ((hi _ hwc).const_mul _)
      fun x ↦ ?_
    rw [mul_comm (C₀ * _)]
    exact mul_le_mul_of_nonneg_left (hg.le y _ hs0 hs x) (hw0 _ _)
  have hI : 0 ≤ ∫ x, w (T / 2) x ∂riemannianVolume I M := integral_nonneg fun x ↦ hw0 _ x
  have hTm : 0 ≤ T ^ (-m / 2) := Real.rpow_nonneg hT.le _
  have h2m : (0 : ℝ) ≤ (2 : ℝ) ^ (m / 2) := Real.rpow_nonneg two_pos.le _
  have hsq : √(T / 2) ≤ √T := Real.sqrt_le_sqrt (by linarith)
  refine hlim.trans (add_le_add (hF0.trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hTm) hI
  · calc 2 * (C₁ * B) * √(T / 2) ≤ 2 * C₁ * √T * B := by
          have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * (C₁ * B) by positivity)
          linear_combination this
      _ ≤ (C₀ * (2 : ℝ) ^ (m / 2) + 2 * C₁) * √T * B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left (mul_nonneg hC₀.le h2m)) (Real.sqrt_nonneg _)) hB0

/-! ### Absorption -/

/-- If every bound `a ≤ B b` improves to `a ≤ (α + β B) b` with `β ≤ 1/2`, then `a ≤ 2 α b`. -/
private theorem le_of_absorb {J : Type*} {a b : J → ℝ} (hb : ∀ j, 0 ≤ b j)
    (h0 : ∃ B, ∀ j, a j ≤ B * b j) {α β : ℝ} (hβ : β ≤ 1 / 2)
    (h : ∀ B, 0 ≤ B → (∀ j, a j ≤ B * b j) → ∀ j, a j ≤ (α + β * B) * b j)
    (hα : 0 ≤ α) (hβ0 : 0 ≤ β) : ∀ j, a j ≤ 2 * α * b j := by
  set 𝓑 : Set ℝ := {B | 0 ≤ B ∧ ∀ j, a j ≤ B * b j} with h𝓑
  have hne : 𝓑.Nonempty := by
    obtain ⟨B, hB⟩ := h0
    exact ⟨max B 0, le_max_right _ _, fun j ↦
      (hB j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hb j))⟩
  have hbdd : BddBelow 𝓑 := ⟨0, fun B hB ↦ hB.1⟩
  have hclosed : IsClosed 𝓑 := by
    have e : 𝓑 = Set.Ici 0 ∩ ⋂ j, {B | a j ≤ B * b j} := by
      ext B
      simp [h𝓑]
    rw [e]
    exact isClosed_Ici.inter (isClosed_iInter fun j ↦
      isClosed_le continuous_const (continuous_id.mul continuous_const))
  have hmem := hclosed.csInf_mem hne hbdd
  have h1 : α + β * sInf 𝓑 ∈ 𝓑 :=
    ⟨add_nonneg hα (mul_nonneg hβ0 hmem.1), h _ hmem.1 hmem.2⟩
  have h2 := csInf_le hbdd h1
  have h3 : β * sInf 𝓑 ≤ 1 / 2 * sInf 𝓑 := mul_le_mul_of_nonneg_right hβ hmem.1
  intro j
  exact (hmem.2 j).trans (mul_le_mul_of_nonneg_right (by linarith) (hb j))

variable {S : SpectralSystem M (riemannianVolume I M)}

omit [I.Boundaryless] in
/-- A bound for large `L` of a quantity attached to `f ∈ E_L` holds for all `L ≥ 1`. -/
private theorem exists_bound_of_large (p : ℕ) (Q : (M → ℝ) → M → ℝ) {C L₀ : ℝ} (hC : 0 < C)
    (hL₀ : 1 ≤ L₀) (h : ∀ L : ℝ, L₀ ≤ L → ∀ f ∈ S.E L, ∀ x,
      Q f x ≤ C * L ^ p * ∫ y, f y ^ 2 ∂riemannianVolume I M) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E L, ∀ x,
      Q f x ≤ C * L ^ p * ∫ y, f y ^ 2 ∂riemannianVolume I M := by
  refine ⟨C * L₀ ^ p, mul_pos hC (pow_pos (one_pos.trans_le hL₀) _), fun L hL f hf x ↦ ?_⟩
  have hI : 0 ≤ ∫ y, f y ^ 2 ∂riemannianVolume I M := integral_nonneg fun y ↦ sq_nonneg _
  have hLp : 1 ≤ L ^ p := one_le_pow₀ hL
  have hL₀p : 1 ≤ L₀ ^ p := one_le_pow₀ hL₀
  rcases le_total L₀ L with h' | h'
  · refine (h L h' f hf x).trans (mul_le_mul_of_nonneg_right ?_ hI)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hL₀p) (by positivity)
  · have hf' : f ∈ S.E L₀ :=
      Submodule.span_mono (Set.image_mono (show {i | S.lam i ≤ L} ⊆ {i | S.lam i ≤ L₀} from
        fun i hi ↦ le_trans hi h')) hf
    refine (h L₀ le_rfl f hf' x).trans (mul_le_mul_of_nonneg_right ?_ hI)
    exact le_mul_of_one_le_right (by positivity) hLp

/-! ### The heat flow backwards from `f ∈ E_L` -/

/-- The coefficients of the solution of the heat equation that equals `f` at time `T`. -/
private noncomputable def heatCoef (S : SpectralSystem M (riemannianVolume I M)) (f : M → ℝ)
    (T t : ℝ) (i : S.ι) : ℝ :=
  S.coef f i * Real.exp ((T - t) * S.lam i ^ 2)

omit [I.Boundaryless] in
/-- The coefficients `heatCoef` solve `c' = -λ² c`. -/
private theorem hasDerivAt_heatCoef (f : M → ℝ) (T t : ℝ) (i : S.ι) :
    HasDerivAt (fun t ↦ heatCoef S f T t i) (-S.lam i ^ 2 * heatCoef S f T t i) t := by
  refine ((((hasDerivAt_id t).const_sub T).mul_const (S.lam i ^ 2)).exp.const_mul
    (S.coef f i)).congr_deriv ?_
  simp only [heatCoef, id]
  ring

omit [I.Boundaryless] in
/-- `heatCoef` is continuous in time. -/
private theorem continuous_heatCoef (f : M → ℝ) (T : ℝ) (i : S.ι) :
    Continuous (fun t ↦ heatCoef S f T t i) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_heatCoef f T t i).continuousAt

omit [I.Boundaryless] in
/-- On `[T/2, T]`, `T = L⁻²`, the coefficients grow by a bounded factor. -/
private theorem sq_heatCoef_le (f : M → ℝ) {L T t : ℝ} (hT : T * L ^ 2 = 1) (ht : T / 2 ≤ t)
    (ht' : t ≤ T) {i : S.ι} (hi : i ∈ S.idx L) :
    heatCoef S f T t i ^ 2 ≤ Real.exp 1 * S.coef f i ^ 2 := by
  have h1 : S.lam i ^ 2 ≤ L ^ 2 :=
    pow_le_pow_left₀ (S.lam_nonneg i) (S.mem_idx.1 hi) 2
  have h2 : (T - t) * S.lam i ^ 2 ≤ T / 2 * L ^ 2 :=
    mul_le_mul (by linarith) h1 (sq_nonneg _) (by linarith)
  rw [heatCoef, mul_pow, mul_comm, ← Real.exp_natCast_mul]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
  push_cast
  nlinarith

omit [I.Boundaryless] in
/-- The square of the `L²` norm of the heat flow is the sum of the squares of its coefficients. -/
private theorem integral_sq_heat (f : M → ℝ) (L T t : ℝ) :
    ∫ x, (∑ i ∈ S.idx L, heatCoef S f T t i * S.φ i x) ^ 2 ∂riemannianVolume I M =
      ∑ i ∈ S.idx L, heatCoef S f T t i ^ 2 := by
  rw [S.integral_sq_eq_sum (S.sum_mem_E _)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [S.coef_sum, ite_eq_left (S.mem_idx.1 hi)]

omit [I.Boundaryless] in
/-- The `L²` norm of the heat flow on `[T/2, T]` is controlled by that of `f`. -/
private theorem integral_sq_heat_le {L T t : ℝ} {f : M → ℝ} (hf : f ∈ S.E L)
    (hT : T * L ^ 2 = 1) (ht : T / 2 ≤ t) (ht' : t ≤ T) :
    ∫ x, (∑ i ∈ S.idx L, heatCoef S f T t i * S.φ i x) ^ 2 ∂riemannianVolume I M ≤
      Real.exp 1 * ∫ y, f y ^ 2 ∂riemannianVolume I M := by
  rw [integral_sq_heat, S.integral_sq_eq_sum hf, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦ sq_heatCoef_le f hT ht ht' hi

omit [I.Boundaryless] in
/-- At time `T` the heat flow equals `f`. -/
private theorem sum_heatCoef_self {L T : ℝ} {f : M → ℝ} (hf : f ∈ S.E L) (x : M) :
    ∑ i ∈ S.idx L, heatCoef S f T T i * S.φ i x = f x := by
  rw [S.eq_sum_coef hf x]
  simp [heatCoef]

/-! ### The bounds -/

/-- The facts on the time `T = L⁻²` used in the bounds for `E_L`. -/
private theorem heat_time (m : ℕ) {L T₀ : ℝ} (hT₀ : 0 < T₀) (hL1 : 1 ≤ L) (hLT : T₀⁻¹ ≤ L) :
    0 < (L ^ 2)⁻¹ ∧ (L ^ 2)⁻¹ * L ^ 2 = 1 ∧ (L ^ 2)⁻¹ ≤ T₀ ∧ √(L ^ 2)⁻¹ = L⁻¹ ∧
      ((L ^ 2)⁻¹) ^ (-(m : ℝ) / 2) = L ^ m := by
  have hL0 : 0 < L := by linarith
  refine ⟨by positivity, inv_mul_cancel₀ (by positivity),
    inv_le_of_inv_le₀ hT₀ (hLT.trans (le_self_pow₀ hL1 two_ne_zero)), ?_, ?_⟩
  · rw [Real.sqrt_inv, Real.sqrt_sq hL0.le]
  · rw [neg_div, Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv,
      ← Real.rpow_natCast L 2, ← Real.rpow_mul hL0.le, ← Real.rpow_natCast L m]
    congr 1
    push_cast
    ring

/-- The regularity of `|∇u|²` for the heat flow `u` of a finite sum of eigenfunctions. -/
private theorem heatFlow_normSq_mgradient (h : S.IsLaplace I) (f : M → ℝ) (F : Finset S.ι) (T : ℝ)
    {u : ℝ → M → ℝ} (hu : u = fun t z ↦ ∑ i ∈ F, heatCoef S f T t i * S.φ i z) :
    Continuous (fun p : ℝ × M ↦ ‖mgradient I (u p.1) p.2‖ ^ 2) ∧
    Continuous (fun p : ℝ × M ↦
      2 * ⟪mgradient I (u p.1) p.2, mgradient I (laplaceBeltrami I (u p.1)) p.2⟫_ℝ) ∧
    (∀ t z, HasDerivAt (fun t ↦ ‖mgradient I (u t) z‖ ^ 2)
      (2 * ⟪mgradient I (u t) z, mgradient I (laplaceBeltrami I (u t)) z⟫_ℝ) t) ∧
    ∀ t, ContMDiff I 𝓘(ℝ) ∞ (fun z ↦ ‖mgradient I (u t) z‖ ^ 2) := by
  have hgrad : ∀ (a : S.ι → ℝ) (x : M),
      mgradient I (fun z ↦ ∑ i ∈ F, a i * S.φ i z) x = ∑ i ∈ F, a i • mgradient I (S.φ i) x :=
    fun a x ↦ mgradient_sum_mul _ a fun i ↦ (h.contMDiff i).mdifferentiable (by simp) x
  set Γ : S.ι → S.ι → M → ℝ := fun i j z ↦
    ⟪mgradient I (S.φ i) z, mgradient I (S.φ j) z⟫_ℝ
  have hΓs : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ (Γ i j) := by
    intro i j
    have : IsManifold I ((∞ : ℕ∞ω) + 1) M := inferInstanceAs (IsManifold I ∞ M)
    have hs : ∀ k, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun z ↦ (TotalSpace.mk' E z (mgradient I (S.φ k) z) :
          TotalSpace E (fun x : M ↦ TangentSpace I x))) := fun k ↦
      contMDiff_mgradient (n := ∞) (h.contMDiff k)
    exact ContMDiff.inner_bundle (F := E) (E := fun x : M ↦ TangentSpace I x) (hs i) (hs j)
  set d : ℝ → S.ι → ℝ := fun t i ↦ -S.lam i ^ 2 * heatCoef S f T t i with hd
  have hcd : ∀ i, Continuous (fun t ↦ d t i) := fun i ↦
    continuous_const.mul (continuous_heatCoef f T i)
  have hΔ : ∀ t, laplaceBeltrami I (u t) = fun z ↦ ∑ i ∈ F, d t i * S.φ i z := by
    intro t
    funext z
    rw [hu, h.laplaceBeltrami_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hd]
    ring
  have hwΓ : ∀ t z, ‖mgradient I (u t) z‖ ^ 2 = ∑ i ∈ F, ∑ j ∈ F,
      heatCoef S f T t i * heatCoef S f T t j * Γ i j z := by
    intro t z
    simp only [hu]
    rw [← real_inner_self_eq_norm_sq, hgrad, real_inner_sum_smul_sum_smul]
  have hw'Γ : ∀ t z, 2 * ⟪mgradient I (u t) z, mgradient I (laplaceBeltrami I (u t)) z⟫_ℝ =
      2 * ∑ i ∈ F, ∑ j ∈ F, heatCoef S f T t i * d t j * Γ i j z := by
    intro t z
    simp only [hΔ]
    simp only [hu]
    rw [hgrad, hgrad, real_inner_sum_smul_sum_smul]
  have hc2 : ∀ a b : ℝ → S.ι → ℝ, (∀ i, Continuous (fun t ↦ a t i)) →
      (∀ i, Continuous (fun t ↦ b t i)) → Continuous (fun p : ℝ × M ↦
        ∑ i ∈ F, ∑ j ∈ F, a p.1 i * b p.1 j * Γ i j p.2) := by
    intro a b ha hb
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (((ha i).comp continuous_fst).mul ((hb j).comp continuous_fst)).mul
        ((hΓs i j).continuous.comp continuous_snd)
  refine ⟨?_, ?_, fun t z ↦ ?_, fun t ↦ ?_⟩
  · simp only [hwΓ]
    exact hc2 _ _ (continuous_heatCoef f T) (continuous_heatCoef f T)
  · simp only [hw'Γ]
    exact continuous_const.mul (hc2 _ _ (continuous_heatCoef f T) hcd)
  · have h1 : HasDerivAt (fun t ↦ ∑ i ∈ F, heatCoef S f T t i • mgradient I (S.φ i) z)
        (∑ i ∈ F, d t i • mgradient I (S.φ i) z) t :=
      HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_heatCoef f T t i).smul_const _
    have e : (fun t ↦ ‖mgradient I (u t) z‖ ^ 2) = fun t ↦
        ‖∑ i ∈ F, heatCoef S f T t i • mgradient I (S.φ i) z‖ ^ 2 := by
      funext t
      simp only [hu, hgrad]
    rw [e]
    refine h1.norm_sq.congr_deriv ?_
    simp only [hΔ]
    simp only [hu, hgrad]
  · rw [funext (hwΓ t)]
    exact ContMDiff.sum fun i _ ↦ ContMDiff.sum fun j _ ↦ contMDiff_const.mul (hΓs i j)


/-- `|f|² ≤ C L^m ‖f‖²` for `f ∈ E_L`. -/
theorem SpectralSystem.IsLaplace.hasSupBound (h : S.IsLaplace I) : S.HasSupBound (finrank ℝ E) := by
  obtain ⟨C, T₀, hC, hT₀, -, hmv⟩ := exists_mean_value I M 0
  set m := finrank ℝ E
  set C₁ : ℝ := C * Real.exp 1 with hC₁
  have : 0 < C₁ := by positivity
  set L₀ : ℝ := max (max 1 (2 * C₁)) T₀⁻¹
  have hL₀1 : 1 ≤ L₀ := (le_max_left _ _).trans (le_max_left _ _)
  refine exists_bound_of_large m (fun f x ↦ f x ^ 2) (C := 2 * C₁) (by positivity) hL₀1 ?_
  intro L hL
  have hL1 : 1 ≤ L := hL₀1.trans hL
  have hL0 : 0 < L := by linarith
  set T : ℝ := (L ^ 2)⁻¹
  obtain ⟨hT, hTL, hTT₀, hsqrt, hTm⟩ :
      0 < T ∧ T * L ^ 2 = 1 ∧ T ≤ T₀ ∧ √T = L⁻¹ ∧ T ^ (-(m : ℝ) / 2) = L ^ m :=
    heat_time m hT₀ hL1 ((le_max_right _ _).trans hL)
  set J := {f : M → ℝ // f ∈ S.E L} × M
  have hI : ∀ j : J, 0 ≤ ∫ y, j.1.val y ^ 2 ∂riemannianVolume I M := fun j ↦
    integral_nonneg fun y ↦ sq_nonneg _
  have key := le_of_absorb (J := J) (a := fun j ↦ j.1.val j.2 ^ 2)
    (b := fun j ↦ ∫ y, j.1.val y ^ 2 ∂riemannianVolume I M) hI ?_ (α := C₁ * L ^ m)
    (β := C₁ * L⁻¹) ?_ ?_ (by positivity) (by positivity)
  · intro f hf x
    exact (key (⟨f, hf⟩, x)).trans_eq (by ring)
  · have hc : Continuous (fun x ↦ ∑ i ∈ S.idx L, S.φ i x ^ 2) :=
      continuous_finsetSum _ fun i _ ↦ (S.continuous_φ i).pow 2
    obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨A, fun j ↦ ?_⟩
    obtain ⟨⟨f, hf⟩, x⟩ := j
    simp only
    rw [S.integral_sq_eq_sum hf, S.eq_sum_coef hf x]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hA x trivial))
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  · rw [← div_eq_mul_inv, div_le_iff₀ hL0]
    linarith [(le_max_right 1 (2 * C₁)).trans ((le_max_left _ T₀⁻¹).trans hL)]
  · rintro B hB0 hB ⟨⟨f, hf⟩, x⟩
    simp only
    set N := ∫ y, f y ^ 2 ∂riemannianVolume I M
    have : 0 ≤ N := integral_nonneg fun y ↦ sq_nonneg _
    set u : ℝ → M → ℝ := fun t z ↦ ∑ i ∈ S.idx L, heatCoef S f T t i * S.φ i z
    set u' : ℝ → M → ℝ := fun t z ↦
      ∑ i ∈ S.idx L, heatCoef S f T t i * (-S.lam i ^ 2 * S.φ i z)
    have hsm : ∀ t, ContMDiff I 𝓘(ℝ) ∞ (u t) := fun t ↦
      contMDiff_finsetSum fun i _ ↦ contMDiff_const.mul (h.contMDiff i)
    have hcu : Continuous (fun p : ℝ × M ↦ u p.1 p.2) :=
      continuous_finsetSum _ fun i _ ↦ ((continuous_heatCoef f T i).comp continuous_fst).mul
        ((S.continuous_φ i).comp continuous_snd)
    have hcu' : Continuous (fun p : ℝ × M ↦ u' p.1 p.2) :=
      continuous_finsetSum _ fun i _ ↦ ((continuous_heatCoef f T i).comp continuous_fst).mul
        (continuous_const.mul ((S.continuous_φ i).comp continuous_snd))
    have hdu : ∀ t z, HasDerivAt (fun t ↦ u t z) (u' t z) t := by
      intro t z
      refine (HasDerivAt.fun_sum fun i _ ↦
        (hasDerivAt_heatCoef f T t i).mul_const (S.φ i z)).congr_deriv ?_
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hΔ : ∀ t z, laplaceBeltrami I (u t) z = u' t z := by
      intro t z
      exact h.laplaceBeltrami_sum_mul _ _ z
    have hmain := hmv T hT hTT₀ (fun t z ↦ u t z ^ 2) (fun t z ↦ 2 * u t z * u' t z)
      (B * (Real.exp 1 * N)) (hcu.pow 2) ((continuous_const.mul hcu).mul hcu')
      (fun t z ↦ ((hdu t z).pow 2).congr_deriv (by ring))
      (fun t ↦ (contDiff_id.pow 2 : ContDiff ℝ ∞ fun r : ℝ ↦ r ^ 2).comp_contMDiff (hsm t))
      (fun t z ↦ sq_nonneg _) (fun t z ↦ ?_) (fun t ht ht' z ↦ ?_) x
    · have e : u T x = f x := sum_heatCoef_self hf x
      rw [e, hTm, hsqrt] at hmain
      have h1 := integral_sq_heat_le hf hTL le_rfl (by linarith : T / 2 ≤ T)
      refine hmain.trans ?_
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C * L ^ m by positivity)
      refine (add_le_add h2 le_rfl).trans_eq ?_
      rw [hC₁]
      ring
    · rw [laplaceBeltrami_sq (hsm t), hΔ, zero_mul]
      have := sq_nonneg ‖mgradient I (u t) z‖
      linarith
    · refine (hB (⟨u t, S.sum_mem_E _⟩, z)).trans ?_
      exact mul_le_mul_of_nonneg_left (integral_sq_heat_le hf hTL ht ht') hB0

/-- `|∇f|² ≤ C L^{m+2} ‖f‖²` for `f ∈ E_L`. -/
theorem SpectralSystem.IsLaplace.exists_gradient_le (h : S.IsLaplace I) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E L, ∀ x,
      ‖mgradient I f x‖ ^ 2 ≤ C * L ^ (finrank ℝ E + 2) * ∫ y, f y ^ 2 ∂riemannianVolume I M := by
  obtain ⟨K, -, hbochner⟩ := exists_bochner I M
  obtain ⟨C, T₀, hC, hT₀, -, hmv⟩ := exists_mean_value I M (2 * K)
  set m := finrank ℝ E
  set C₁ : ℝ := C * Real.exp 1 with hC₁
  have : 0 < C₁ := by positivity
  set L₀ : ℝ := max (max 1 (2 * C₁)) T₀⁻¹
  have hL₀1 : 1 ≤ L₀ := (le_max_left _ _).trans (le_max_left _ _)
  refine exists_bound_of_large (m + 2) (fun f x ↦ ‖mgradient I f x‖ ^ 2) (C := 2 * C₁)
    (by positivity) hL₀1 ?_
  intro L hL
  have hL1 : 1 ≤ L := hL₀1.trans hL
  have hL0 : 0 < L := by linarith
  set T : ℝ := (L ^ 2)⁻¹
  obtain ⟨hT, hTL, hTT₀, hsqrt, hTm⟩ :
      0 < T ∧ T * L ^ 2 = 1 ∧ T ≤ T₀ ∧ √T = L⁻¹ ∧ T ^ (-(m : ℝ) / 2) = L ^ m :=
    heat_time m hT₀ hL1 ((le_max_right _ _).trans hL)
  set J := {f : M → ℝ // f ∈ S.E L} × M
  have hI : ∀ j : J, 0 ≤ ∫ y, j.1.val y ^ 2 ∂riemannianVolume I M := fun j ↦
    integral_nonneg fun y ↦ sq_nonneg _
  have key := le_of_absorb (J := J) (a := fun j ↦ ‖mgradient I j.1.val j.2‖ ^ 2)
    (b := fun j ↦ ∫ y, j.1.val y ^ 2 ∂riemannianVolume I M) hI ?_ (α := C₁ * L ^ (m + 2))
    (β := C₁ * L⁻¹) ?_ ?_ (by positivity) (by positivity)
  · intro f hf x
    exact (key (⟨f, hf⟩, x)).trans_eq (by ring)
  · have hc : Continuous (fun x ↦ ∑ i ∈ S.idx L, ‖mgradient I (S.φ i) x‖ ^ 2) :=
      continuous_finsetSum _ fun i _ ↦ continuous_norm_sq_mgradient
        ((h.contMDiff i).of_le (WithTop.coe_le_coe.2 le_top))
    obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨A, fun j ↦ ?_⟩
    obtain ⟨⟨f, hf⟩, x⟩ := j
    simp only
    have e : f = fun z ↦ ∑ i ∈ S.idx L, S.coef f i * S.φ i z := funext (S.eq_sum_coef hf)
    have e' : mgradient I f x = ∑ i ∈ S.idx L, S.coef f i • mgradient I (S.φ i) x :=
      (congrArg (fun v ↦ mgradient I v x) e).trans (mgradient_sum_mul _ _
        fun i ↦ (h.contMDiff i).mdifferentiable (by simp) x)
    rw [e', S.integral_sq_eq_sum hf]
    have h1 : ‖∑ i ∈ S.idx L, S.coef f i • mgradient I (S.φ i) x‖ ≤
        ∑ i ∈ S.idx L, |S.coef f i| * ‖mgradient I (S.φ i) x‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs])
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
    simp only [sq_abs]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    exact (le_abs_self _).trans (hA x trivial)
  · rw [← div_eq_mul_inv, div_le_iff₀ hL0]
    linarith [(le_max_right 1 (2 * C₁)).trans ((le_max_left _ T₀⁻¹).trans hL)]
  · rintro B hB0 hB ⟨⟨f, hf⟩, x⟩
    simp only
    set N := ∫ y, f y ^ 2 ∂riemannianVolume I M with hN
    have : 0 ≤ N := integral_nonneg fun y ↦ sq_nonneg _
    set u : ℝ → M → ℝ := fun t z ↦ ∑ i ∈ S.idx L, heatCoef S f T t i * S.φ i z with hu
    have hsm : ∀ t, ContMDiff I 𝓘(ℝ) ∞ (u t) := fun t ↦
      contMDiff_finsetSum fun i _ ↦ contMDiff_const.mul (h.contMDiff i)
    set w : ℝ → M → ℝ := fun t z ↦ ‖mgradient I (u t) z‖ ^ 2 with hw
    set w' : ℝ → M → ℝ := fun t z ↦
      2 * ⟪mgradient I (u t) z, mgradient I (laplaceBeltrami I (u t)) z⟫_ℝ with hw'
    obtain ⟨hwc, hw'c, hdw, hws⟩ := heatFlow_normSq_mgradient h f (S.idx L) T hu
    have hmain := hmv T hT hTT₀ w w' (B * (Real.exp 1 * N)) hwc hw'c hdw hws
      (fun t z ↦ sq_nonneg _) (fun t z ↦ ?_) (fun t ht ht' z ↦ ?_) x
    · have e : u T = f := funext fun z ↦ sum_heatCoef_self hf z
      have h0 : ∫ z, w (T / 2) z ∂riemannianVolume I M ≤ L ^ 2 * (Real.exp 1 * N) := by
        simp only [hw]
        rw [h.integral_norm_mgradient_sq (f := u (T / 2)) (L := L) (S.sum_mem_E _), hN,
          S.integral_sq_eq_sum hf, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [hu, S.coef_sum, ite_eq_left (S.mem_idx.1 hi)]
        exact mul_le_mul (pow_le_pow_left₀ (S.lam_nonneg i) (S.mem_idx.1 hi) 2)
          (sq_heatCoef_le f hTL le_rfl (by linarith) hi) (sq_nonneg _) (sq_nonneg _)
      have e' : w T x = ‖mgradient I f x‖ ^ 2 := by simp only [hw, e]
      rw [e', hTm, hsqrt] at hmain
      refine hmain.trans ?_
      have h2 := mul_le_mul_of_nonneg_left h0 (show 0 ≤ C * L ^ m by positivity)
      refine (add_le_add h2 le_rfl).trans_eq ?_
      rw [hC₁]
      ring
    · have := hbochner (u t) (hsm t) z
      simp only [hw, hw']
      linarith
    · refine (hB (⟨u t, S.sum_mem_E _⟩, z)).trans ?_
      exact mul_le_mul_of_nonneg_left (integral_sq_heat_le hf hTL ht ht') hB0

/-- The functions of `E_L` satisfy a Lipschitz bound of order `L^{m/2+1}`. -/
theorem SpectralSystem.IsLaplace.hasLipschitzBound [IsRiemannianManifold I M]
    (h : S.IsLaplace I) : S.HasLipschitzBound (finrank ℝ E) := by
  obtain ⟨C, hC, hb⟩ := h.exists_gradient_le
  refine ⟨C, hC, fun L hL f hf x y ↦ ?_⟩
  set A : ℝ := C * L ^ (finrank ℝ E + 2) * ∫ z, f z ^ 2 ∂riemannianVolume I M with hA
  have hL0 : 0 ≤ L := by linarith
  have hA0 : 0 ≤ A :=
    mul_nonneg (mul_nonneg hC.le (pow_nonneg hL0 _)) (integral_nonneg fun z ↦ sq_nonneg _)
  have h1 := abs_sub_le_of_norm_mgradient_le (I := I) (h.contMDiff_of_mem hf) (B := √A)
    (fun z ↦ Real.le_sqrt_of_sq_le (hb L hL f hf z)) x y
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hA0] at h2
  exact h2.trans_eq (by rw [hA]; ring)

end BL
