/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.SphereGeometry
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

/-!
# Quadratic forms and the Gagliardo seminorm

Proposition 2.14 of the paper: the lemma of Silvestre on a space with midpoints and balls of volume
at least `c r^m`, and its corollaries for complete Riemannian manifolds and for the sphere.

## Implementation notes

The proof is the one of the blueprint: midpoints give the estimate on each dyadic ring
`r ≤ δ < 2r`, and each pair lies in at most three of the enlarged annuli `r/4 < δ < 3r/2`.
No condition on the injectivity radius is used.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal ContDiff Manifold
open Module Bundle

namespace LinearStatistics

attribute [local instance]
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- The enorm of a difference squared. -/
private theorem enorm_sub_sq_le (a b c : ℝ) :
    ‖a - b‖ₑ ^ 2 ≤ 2 * (‖a - c‖ₑ ^ 2 + ‖b - c‖ₑ ^ 2) := by
  have h : ∀ t : ℝ, ‖t‖ₑ ^ 2 = ENNReal.ofReal (t ^ 2) := fun t ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [h, h, h, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [sq_nonneg (a - c + (b - c))]

/-- At most three of the annuli `r₀ / 2^k / 4 < t < 3 (r₀ / 2^k) / 2` contain `t`. -/
private theorem tsum_indicator_annuli_le {r₀ t : ℝ} (hr₀ : 0 < r₀) (b : ℝ≥0∞) :
    ∑' k : ℕ, {k : ℕ | r₀ / 2 ^ k / 4 < t ∧ t < 3 / 2 * (r₀ / 2 ^ k)}.indicator (fun _ ↦ b) k ≤
      {s : ℝ | s < 3 / 2 * r₀}.indicator (fun _ ↦ 3 * b) t := by
  classical
  set S : Set ℕ := {k : ℕ | r₀ / 2 ^ k / 4 < t ∧ t < 3 / 2 * (r₀ / 2 ^ k)} 
  by_cases hne : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne]
    simp
  set k₀ := sInf S
  have h0 : k₀ ∈ S := Nat.sInf_mem hne
  have hsub : S ⊆ (Finset.Ico k₀ (k₀ + 3) : Set ℕ) := by
    intro k hk
    have hle : k₀ ≤ k := Nat.sInf_le hk
    rw [Finset.coe_Ico, mem_Ico]
    refine ⟨hle, ?_⟩
    by_contra hcon
    have h8 : (2 : ℝ) ^ k₀ * 8 ≤ 2 ^ k := by
      have : (2 : ℝ) ^ (k₀ + 3) ≤ 2 ^ k := pow_le_pow_right₀ one_le_two (not_lt.1 hcon)
      rw [pow_add] at this
      norm_num at this
      exact this
    have h1 : r₀ / 2 ^ k ≤ r₀ / 2 ^ k₀ / 8 := by
      rw [div_div]
      exact div_le_div_of_nonneg_left hr₀.le (by positivity) h8
    have h2 : 0 < r₀ / 2 ^ k₀ := by positivity
    have h3 := h0.1
    have h4 := hk.2
    linarith
  have ht : t < 3 / 2 * r₀ := by
    refine h0.2.trans_le (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact div_le_self hr₀.le (one_le_pow₀ one_le_two)
  rw [indicator_of_mem (show t ∈ {s : ℝ | s < 3 / 2 * r₀} from ht),
    tsum_eq_sum (s := Finset.Ico k₀ (k₀ + 3))
      fun k hk ↦ indicator_of_notMem (fun h ↦ hk (hsub h)) _]
  refine (Finset.sum_le_card_nsmul _ _ b fun k _ ↦ indicator_le_self _ _ _).trans_eq ?_
  simp

/-- A positive number below `2 r₀` lies in one of the annuli `r₀ / 2^k ≤ t < 2 r₀ / 2^k`. -/
private theorem exists_dyadic_annulus {r₀ t : ℝ} (ht : 0 < t) (ht2 : t < 2 * r₀) :
    ∃ k : ℕ, r₀ / 2 ^ k ≤ t ∧ t < 2 * (r₀ / 2 ^ k) := by
  classical
  have hex : ∃ k : ℕ, r₀ / 2 ^ k ≤ t := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r₀ / t) one_lt_two
    refine ⟨k, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ ht] at hk
    linarith
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases h : Nat.find hex with _ | n
  · simpa using ht2
  · have hn := Nat.find_min hex (show n < Nat.find hex by omega)
    rw [not_le] at hn
    rw [pow_succ, ← div_div]
    linarith

/-- The estimate of Proposition 2.14 on one dyadic ring. -/
private theorem lintegral_ring_le {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {δ : X → X → ℝ} (hδm : Measurable (Function.uncurry δ)) (hδs : ∀ x y, δ x y = δ y x)
    (htri : ∀ x y z, δ x z ≤ δ x y + δ y z)
    (hmid : ∀ x y, ∃ z, δ x z = δ x y / 2 ∧ δ z y = δ x y / 2) (m : ℕ) {s c : ℝ} (hs : 0 ≤ s)
    (hc : 0 < c) {r r₀ : ℝ} (hr : 0 < r) (hrr : r ≤ r₀)
    (hball : ∀ x t, 0 < t → t ≤ r₀ → ENNReal.ofReal (c * t ^ m) ≤ μ {y | δ x y < t})
    {K : X → X → ℝ≥0∞} {Λ : ℝ≥0∞} (hKm : Measurable (Function.uncurry K))
    (hKs : ∀ x y, K x y = K y x)
    (hK : ∀ x, ∫⁻ y in {y | r ≤ δ x y ∧ δ x y < 2 * r}, K x y ∂μ ≤
      Λ * ENNReal.ofReal (r ^ (-(2 * s))))
    {g : X → ℝ} (hg : Measurable g) :
    ∫⁻ x, ∫⁻ y, {q : X × X | r ≤ δ q.1 q.2 ∧ δ q.1 q.2 < 2 * r}.indicator
        (fun q ↦ ‖g q.1 - g q.2‖ₑ ^ 2 * K q.1 q.2) (x, y) ∂μ ∂μ ≤
      ENNReal.ofReal (4 * 4 ^ m * (3 / 2) ^ ((m : ℝ) + 2 * s) / c) * Λ *
        ∫⁻ x, ∫⁻ y, {q : X × X | r / 4 < δ q.1 q.2 ∧ δ q.1 q.2 < 3 / 2 * r}.indicator
          (fun q ↦ ‖g q.1 - g q.2‖ₑ ^ 2 /
            ENNReal.ofReal (δ q.1 q.2 ^ ((m : ℝ) + 2 * s))) (x, y) ∂μ ∂μ := by
  set C₁ : ℝ := 4 * 4 ^ m * (3 / 2) ^ ((m : ℝ) + 2 * s) / c with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  set w : X → X → ℝ≥0∞ := fun x y ↦ ‖g x - g y‖ₑ ^ 2 with hw
  set p : ℝ := (m : ℝ) + 2 * s with hp
  have hwm : Measurable fun q : X × X ↦ w q.1 q.2 := by rw [hw]; fun_prop
  have hδm2 : Measurable fun q : X × X ↦ δ q.1 q.2 := hδm
  have hδx : ∀ x, Measurable (δ x) := fun x ↦ hδm2.comp (measurable_const.prodMk measurable_id)
  have hKm2 : Measurable fun q : X × X ↦ K q.1 q.2 := hKm
  set R : ℝ → Set (X × X) := fun r ↦ {q | r ≤ δ q.1 q.2 ∧ δ q.1 q.2 < 2 * r}
  set A : ℝ → Set (X × X) := fun r ↦ {q | r / 4 < δ q.1 q.2 ∧ δ q.1 q.2 < 3 / 2 * r}
  have hRm : ∀ r, MeasurableSet (R r) := fun r ↦
    (measurableSet_le measurable_const hδm2).inter (measurableSet_lt hδm2 measurable_const)
  have hAm : ∀ r, MeasurableSet (A r) := fun r ↦
    (measurableSet_lt measurable_const hδm2).inter (measurableSet_lt hδm2 measurable_const)
  set F : ℝ → X × X → ℝ≥0∞ := fun r ↦ (R r).indicator fun q ↦ w q.1 q.2 * K q.1 q.2 with hF
  set G : ℝ → X × X → ℝ≥0∞ := fun r ↦
    (A r).indicator fun q ↦ w q.1 q.2 / ENNReal.ofReal (δ q.1 q.2 ^ p) with hG
  have hquot : Measurable fun q : X × X ↦ w q.1 q.2 / ENNReal.ofReal (δ q.1 q.2 ^ p) :=
    hwm.div (hδm2.pow_const p).ennreal_ofReal
  have hFm : ∀ r, Measurable (F r) := fun r ↦ (hwm.mul hKm2).indicator (hRm r)
  have hGm : ∀ r, Measurable (G r) := fun r ↦ hquot.indicator (hAm r)
  change ∫⁻ x, ∫⁻ y, F r (x, y) ∂μ ∂μ ≤
    ENNReal.ofReal C₁ * Λ * ∫⁻ x, ∫⁻ y, G r (x, y) ∂μ ∂μ
  set S : X → ℝ≥0∞ := fun x ↦ ∫⁻ y, (A r).indicator (fun q ↦ w q.1 q.2) (x, y) ∂μ
  have hSm : Measurable S := (hwm.indicator (hAm r)).lintegral_prod_right'
  set V : ℝ≥0∞ := ENNReal.ofReal (c * (r / 4) ^ m) with hV
  have hpt : ∀ x y, r ≤ δ x y → δ x y < 2 * r → w x y * V ≤ 2 * S x + 2 * S y := by
    intro x y h1 h2
    obtain ⟨z, hz1, hz2⟩ := hmid x y
    set B : Set X := {u | δ z u < δ x y / 4}
    have hBm : MeasurableSet B := measurableSet_lt (hδx z) measurable_const
    have hVB : V ≤ μ B := by
      refine le_trans (ENNReal.ofReal_le_ofReal ?_)
        (hball z (δ x y / 4) (by linarith) (by linarith))
      gcongr
    have hpt' : ∀ u ∈ B, w x y ≤ 2 * ((A r).indicator (fun q ↦ w q.1 q.2) (x, u) +
        (A r).indicator (fun q ↦ w q.1 q.2) (y, u)) := by
      intro u hu
      have hu' : δ z u < δ x y / 4 := hu
      have hxu : (x, u) ∈ A r := by
        have a1 := htri x z u
        have a2 := htri x u z
        rw [hδs u z] at a2
        exact ⟨by change r / 4 < δ x u; linarith, by change δ x u < 3 / 2 * r; linarith⟩
      have hyu : (y, u) ∈ A r := by
        have a1 := htri y z u
        have a2 := htri y u z
        rw [hδs u z] at a2
        rw [hδs y z] at a1 a2
        exact ⟨by change r / 4 < δ y u; linarith, by change δ y u < 3 / 2 * r; linarith⟩
      rw [indicator_of_mem hxu, indicator_of_mem hyu]
      exact enorm_sub_sq_le _ _ _
    have hmx : Measurable fun u ↦ (A r).indicator (fun q ↦ w q.1 q.2) (x, u) :=
      (hwm.indicator (hAm r)).comp (measurable_const.prodMk measurable_id)
    have hmy : Measurable fun u ↦ (A r).indicator (fun q ↦ w q.1 q.2) (y, u) :=
      (hwm.indicator (hAm r)).comp (measurable_const.prodMk measurable_id)
    calc w x y * V ≤ w x y * μ B := by gcongr
      _ = ∫⁻ _ in B, w x y ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ u in B, 2 * ((A r).indicator (fun q ↦ w q.1 q.2) (x, u) +
            (A r).indicator (fun q ↦ w q.1 q.2) (y, u)) ∂μ := setLIntegral_mono' hBm hpt'
      _ ≤ ∫⁻ u, 2 * ((A r).indicator (fun q ↦ w q.1 q.2) (x, u) +
            (A r).indicator (fun q ↦ w q.1 q.2) (y, u)) ∂μ := setLIntegral_le_lintegral _ _
      _ = 2 * S x + 2 * S y := by
        rw [lintegral_const_mul _ (hmx.fun_add hmy), lintegral_add_left hmx, mul_add]
  set k : X × X → ℝ≥0∞ := fun q ↦ (R r).indicator (fun q ↦ K q.1 q.2) q with hk
  have hkm : Measurable k := hKm2.indicator (hRm r)
  have hks : ∀ x y, k (x, y) = k (y, x) := fun x y ↦ by
    have : (x, y) ∈ R r ↔ (y, x) ∈ R r := by
      change (r ≤ δ x y ∧ δ x y < 2 * r) ↔ (r ≤ δ y x ∧ δ y x < 2 * r)
      rw [hδs x y]
    simp only [hk, indicator_apply, this, hKs x y]
  have hkint : ∀ x, ∫⁻ y, k (x, y) ∂μ ≤ Λ * ENNReal.ofReal (r ^ (-(2 * s))) := by
    intro x
    refine le_of_eq_of_le ?_ (hK x)
    rw [← lintegral_indicator
      (s := {y | r ≤ δ x y ∧ δ x y < 2 * r})
      ((measurableSet_le measurable_const (hδx x)).inter
        (measurableSet_lt (hδx x) measurable_const))]
    rfl
  have h1 : (∫⁻ x, ∫⁻ y, F r (x, y) ∂μ ∂μ) * V ≤
      ∫⁻ x, ∫⁻ y, (2 * S x * k (x, y) + 2 * S y * k (x, y)) ∂μ ∂μ := by
    have hFr : Measurable fun x ↦ ∫⁻ y, F r (x, y) ∂μ := (hFm r).lintegral_prod_right'
    rw [← lintegral_mul_const _ hFr]
    refine lintegral_mono fun x ↦ ?_
    have hFx : Measurable fun y ↦ F r (x, y) :=
      (hFm r).comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_mul_const _ hFx]
    refine lintegral_mono fun y ↦ ?_
    by_cases hxy : (x, y) ∈ R r
    · simp only [hF, hk, indicator_of_mem hxy]
      rw [mul_right_comm, ← add_mul]
      exact mul_le_mul_left (hpt x y hxy.1 hxy.2) _
    · simp [hF, indicator_of_notMem hxy]
  have h2 : ∫⁻ x, ∫⁻ y, (2 * S x * k (x, y) + 2 * S y * k (x, y)) ∂μ ∂μ =
      4 * ∫⁻ x, S x * ∫⁻ y, k (x, y) ∂μ ∂μ := by
    have m1 : Measurable fun q : X × X ↦ 2 * S q.1 * k q :=
      ((hSm.comp measurable_fst).const_mul 2).mul hkm
    have m2 : Measurable fun q : X × X ↦ 2 * S q.2 * k q :=
      ((hSm.comp measurable_snd).const_mul 2).mul hkm
    have e1 : ∫⁻ x, ∫⁻ y, 2 * S x * k (x, y) ∂μ ∂μ =
        2 * ∫⁻ x, S x * ∫⁻ y, k (x, y) ∂μ ∂μ := by
      have hm : Measurable fun x ↦ S x * ∫⁻ y, k (x, y) ∂μ :=
        hSm.mul hkm.lintegral_prod_right'
      rw [← lintegral_const_mul _ hm]
      refine lintegral_congr fun x ↦ ?_
      have hkx : Measurable fun y ↦ k (x, y) :=
        hkm.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_const_mul _ hkx, mul_assoc]
    have e2 : ∫⁻ x, ∫⁻ y, 2 * S y * k (x, y) ∂μ ∂μ =
        ∫⁻ x, ∫⁻ y, 2 * S x * k (x, y) ∂μ ∂μ := by
      rw [lintegral_lintegral_swap (f := fun x y ↦ 2 * S y * k (x, y)) m2.aemeasurable]
      exact lintegral_congr fun x ↦ lintegral_congr fun y ↦ by rw [hks]
    have e3 : ∫⁻ x, ∫⁻ y, (2 * S x * k (x, y) + 2 * S y * k (x, y)) ∂μ ∂μ =
        (∫⁻ x, ∫⁻ y, 2 * S x * k (x, y) ∂μ ∂μ) + ∫⁻ x, ∫⁻ y, 2 * S y * k (x, y) ∂μ ∂μ := by
      have hm : Measurable fun x ↦ ∫⁻ y, 2 * S x * k (x, y) ∂μ := m1.lintegral_prod_right'
      rw [← lintegral_add_left hm]
      refine lintegral_congr fun x ↦ ?_
      exact lintegral_add_left (m1.comp (measurable_const.prodMk measurable_id)) _
    rw [e3, e2, e1, ← add_mul]
    norm_num
  -- from `S` to the quotient
  set I : ℝ≥0∞ := ∫⁻ x, ∫⁻ y, G r (x, y) ∂μ ∂μ with hI
  have h3 : ∫⁻ x, S x ∂μ ≤ ENNReal.ofReal ((3 / 2 * r) ^ p) * I := by
    have hm : Measurable fun x ↦ ∫⁻ y, G r (x, y) ∂μ := (hGm r).lintegral_prod_right'
    rw [hI, ← lintegral_const_mul _ hm]
    refine lintegral_mono fun x ↦ ?_
    rw [← lintegral_const_mul (f := fun y ↦ G r (x, y)) _
      ((hGm r).comp (measurable_const.prodMk measurable_id))]
    refine lintegral_mono fun y ↦ ?_
    by_cases hxy : (x, y) ∈ A r
    · simp only [hG, indicator_of_mem hxy]
      have hd : 0 < δ x y := lt_trans (by positivity) hxy.1
      have hdp : 0 < δ x y ^ p := Real.rpow_pos_of_pos hd _
      calc w x y = w x y / ENNReal.ofReal (δ x y ^ p) * ENNReal.ofReal (δ x y ^ p) :=
            (ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 hdp).ne' ENNReal.ofReal_ne_top).symm
        _ ≤ w x y / ENNReal.ofReal (δ x y ^ p) * ENNReal.ofReal ((3 / 2 * r) ^ p) := by
            gcongr
            exact hxy.2.le
        _ = _ := mul_comm _ _
    · simp [indicator_of_notMem hxy]
  have hV0 : V ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hVt : V ≠ ⊤ := ENNReal.ofReal_ne_top
  refine (ENNReal.mul_le_mul_iff_left hV0 hVt).1 ?_
  have h4 : ∫⁻ x, S x * ∫⁻ y, k (x, y) ∂μ ∂μ ≤
      (∫⁻ x, S x ∂μ) * (Λ * ENNReal.ofReal (r ^ (-(2 * s)))) := by
    rw [← lintegral_mul_const _ hSm]
    exact lintegral_mono fun x ↦ mul_le_mul_right (hkint x) _
  have hconst : 4 * ENNReal.ofReal ((3 / 2 * r) ^ p) * ENNReal.ofReal (r ^ (-(2 * s))) =
      ENNReal.ofReal C₁ * V := by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), hV, ← ENNReal.ofReal_mul hC₁0.le]
    congr 1
    have e : (3 / 2 * r) ^ p * r ^ (-(2 * s)) = (3 / 2) ^ p * r ^ m := by
      rw [Real.mul_rpow (by norm_num) hr.le, mul_assoc, ← Real.rpow_add hr, hp,
        add_neg_cancel_right, Real.rpow_natCast]
    rw [mul_assoc, e, hC₁, div_pow]
    field_simp
  calc (∫⁻ x, ∫⁻ y, F r (x, y) ∂μ ∂μ) * V
      ≤ 4 * ∫⁻ x, S x * ∫⁻ y, k (x, y) ∂μ ∂μ := h1.trans_eq h2
    _ ≤ 4 * ((ENNReal.ofReal ((3 / 2 * r) ^ p) * I) * (Λ * ENNReal.ofReal (r ^ (-(2 * s))))) := by
        gcongr
        exact h4.trans (mul_le_mul_left h3 _)
    _ = (4 * ENNReal.ofReal ((3 / 2 * r) ^ p) * ENNReal.ofReal (r ^ (-(2 * s)))) * Λ * I := by
        ring
    _ = ENNReal.ofReal C₁ * Λ * I * V := by rw [hconst]; ring

/-- The annuli `r₀ / 2^k / 4 < δ < 3 (r₀ / 2^k) / 2` overlap at most three times. -/
private theorem lintegral_tsum_annuli_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SFinite μ] {δ : X → X → ℝ} (hδm : Measurable (Function.uncurry δ)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {Q : X × X → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ x, ∫⁻ y, ∑' n : ℕ, {q : X × X | r₀ / 2 ^ n / 4 < δ q.1 q.2 ∧
        δ q.1 q.2 < 3 / 2 * (r₀ / 2 ^ n)}.indicator Q (x, y) ∂μ ∂μ ≤
      3 * ∫⁻ x, ∫⁻ y in {y | δ x y < 3 / 2 * r₀}, Q (x, y) ∂μ ∂μ := by
  have hδm2 : Measurable fun q : X × X ↦ δ q.1 q.2 := hδm
  have hδx : ∀ x, Measurable (δ x) := fun x ↦ hδm2.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable fun x ↦ ∫⁻ y in {y | δ x y < 3 / 2 * r₀}, Q (x, y) ∂μ := by
    have h' : Measurable fun q : X × X ↦
        {q : X × X | δ q.1 q.2 < 3 / 2 * r₀}.indicator Q q :=
      hQ.indicator (measurableSet_lt hδm2 measurable_const)
    have h'' := h'.lintegral_prod_right' (ν := μ)
    convert h'' using 1
    funext x
    rw [← lintegral_indicator (s := {y | δ x y < 3 / 2 * r₀})
      (measurableSet_lt (hδx x) measurable_const)]
    rfl
  rw [← lintegral_const_mul _ hm]
  refine lintegral_mono fun x ↦ ?_
  have hmq : Measurable fun y ↦ Q (x, y) := hQ.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_indicator (s := {y | δ x y < 3 / 2 * r₀})
    (measurableSet_lt (hδx x) measurable_const),
    ← lintegral_const_mul _ (hmq.indicator (measurableSet_lt (hδx x) measurable_const))]
  refine lintegral_mono fun y ↦ ?_
  have h := tsum_indicator_annuli_le (t := δ x y) hr₀ (Q (x, y))
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · exact tsum_congr fun n ↦ by simp only [indicator_apply, mem_ofPred_eq]
  · simp only [indicator_apply, mem_ofPred_eq, mul_ite, mul_zero]

/-- **Proposition 2.14**, in a space with a distance function `δ` that has midpoints, where the
balls have measure at least `c r^m` for `r ≤ r₀`. If the kernel `K ≥ 0` satisfies
`∫_{r ≤ δ(x,y) < 2r} K(x, y) dμ(y) ≤ Λ r^{-2s}` for `0 < r ≤ r₀`, then
`∬_{δ < 2r₀} |g(x)-g(y)|² K ≤ C Λ ∬_{δ < 3r₀/2} |g(x)-g(y)|² / δ^{m+2s}`, where `C` depends only on
`c`, `m` and `s`. -/
theorem exists_lintegral_mul_kernel_le (m : ℕ) {s : ℝ} (hs : 0 ≤ s) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X) [SFinite μ] (δ : X → X → ℝ),
      Measurable (Function.uncurry δ) → (∀ x y, 0 ≤ δ x y) →
      (∀ x y, δ x y = 0 → x = y) → (∀ x y, δ x y = δ y x) →
      (∀ x y z, δ x z ≤ δ x y + δ y z) →
      (∀ x y, ∃ z, δ x z = δ x y / 2 ∧ δ z y = δ x y / 2) →
      ∀ r₀ : ℝ, 0 < r₀ →
      (∀ x r, 0 < r → r ≤ r₀ → ENNReal.ofReal (c * r ^ m) ≤ μ {y | δ x y < r}) →
      ∀ (K : X → X → ℝ≥0∞) (Λ : ℝ≥0∞), Measurable (Function.uncurry K) →
      (∀ x y, K x y = K y x) →
      (∀ x r, 0 < r → r ≤ r₀ →
        ∫⁻ y in {y | r ≤ δ x y ∧ δ x y < 2 * r}, K x y ∂μ ≤ Λ * ENNReal.ofReal (r ^ (-(2 * s)))) →
      ∀ g : X → ℝ, Measurable g →
        ∫⁻ x, ∫⁻ y in {y | δ x y < 2 * r₀}, ‖g x - g y‖ₑ ^ 2 * K x y ∂μ ∂μ ≤
          ENNReal.ofReal C * Λ * ∫⁻ x, ∫⁻ y in {y | δ x y < 3 / 2 * r₀},
            ‖g x - g y‖ₑ ^ 2 / ENNReal.ofReal (δ x y ^ (m + 2 * s)) ∂μ ∂μ := by
  set C₁ : ℝ := 4 * 4 ^ m * (3 / 2) ^ ((m : ℝ) + 2 * s) / c with hC₁
  have : 0 < C₁ := by positivity
  refine ⟨3 * C₁, by positivity, ?_⟩
  intro X _ μ _ δ hδm hδ0 hδz hδs htri hmid r₀ hr₀ hball K Λ hKm hKs hK g hg
  set w : X → X → ℝ≥0∞ := fun x y ↦ ‖g x - g y‖ₑ ^ 2 with hw
  set p : ℝ := (m : ℝ) + 2 * s
  have hwm : Measurable fun q : X × X ↦ w q.1 q.2 := by rw [hw]; fun_prop
  have hδm2 : Measurable fun q : X × X ↦ δ q.1 q.2 := hδm
  have hδx : ∀ x, Measurable (δ x) := fun x ↦ hδm2.comp (measurable_const.prodMk measurable_id)
  have hKm2 : Measurable fun q : X × X ↦ K q.1 q.2 := hKm
  -- the rings and the annuli
  set R : ℝ → Set (X × X) := fun r ↦ {q | r ≤ δ q.1 q.2 ∧ δ q.1 q.2 < 2 * r}
  set A : ℝ → Set (X × X) := fun r ↦ {q | r / 4 < δ q.1 q.2 ∧ δ q.1 q.2 < 3 / 2 * r}
  have hRm : ∀ r, MeasurableSet (R r) := fun r ↦
    (measurableSet_le measurable_const hδm2).inter (measurableSet_lt hδm2 measurable_const)
  have hAm : ∀ r, MeasurableSet (A r) := fun r ↦
    (measurableSet_lt measurable_const hδm2).inter (measurableSet_lt hδm2 measurable_const)
  set F : ℝ → X × X → ℝ≥0∞ := fun r ↦ (R r).indicator fun q ↦ w q.1 q.2 * K q.1 q.2 with hF
  set G : ℝ → X × X → ℝ≥0∞ := fun r ↦
    (A r).indicator fun q ↦ w q.1 q.2 / ENNReal.ofReal (δ q.1 q.2 ^ p)
  have hquot : Measurable fun q : X × X ↦ w q.1 q.2 / ENNReal.ofReal (δ q.1 q.2 ^ p) :=
    hwm.div (hδm2.pow_const p).ennreal_ofReal
  have hFm : ∀ r, Measurable (F r) := fun r ↦ (hwm.mul hKm2).indicator (hRm r)
  have hGm : ∀ r, Measurable (G r) := fun r ↦ hquot.indicator (hAm r)
  have hring : ∀ r, 0 < r → r ≤ r₀ →
      ∫⁻ x, ∫⁻ y, F r (x, y) ∂μ ∂μ ≤
        ENNReal.ofReal C₁ * Λ * ∫⁻ x, ∫⁻ y, G r (x, y) ∂μ ∂μ := by
    intro r hr hrr
    exact lintegral_ring_le μ hδm hδs htri hmid m hs hc hr hrr hball hKm hKs
      (fun x ↦ hK x r hr hrr) hg
  -- sum over the dyadic rings
  set ρ : ℕ → ℝ := fun n ↦ r₀ / 2 ^ n
  have hρ0 : ∀ n, 0 < ρ n := fun n ↦ by positivity
  have hρr : ∀ n, ρ n ≤ r₀ := fun n ↦ div_le_self hr₀.le (one_le_pow₀ one_le_two)
  have hsum : ∀ H : ℕ → X × X → ℝ≥0∞, (∀ n, Measurable (H n)) →
      ∫⁻ x, ∫⁻ y, ∑' n, H n (x, y) ∂μ ∂μ = ∑' n, ∫⁻ x, ∫⁻ y, H n (x, y) ∂μ ∂μ := by
    intro H hH
    rw [← lintegral_tsum fun n ↦ ((hH n).lintegral_prod_right').aemeasurable]
    exact lintegral_congr fun x ↦ lintegral_tsum fun n ↦
      ((hH n).comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hL : ∫⁻ x, ∫⁻ y in {y | δ x y < 2 * r₀}, ‖g x - g y‖ₑ ^ 2 * K x y ∂μ ∂μ ≤
      ∫⁻ x, ∫⁻ y, ∑' n, F (ρ n) (x, y) ∂μ ∂μ := by
    refine lintegral_mono fun x ↦ ?_
    rw [← lintegral_indicator (s := {y | δ x y < 2 * r₀})
      (measurableSet_lt (hδx x) measurable_const)]
    refine lintegral_mono fun y ↦ ?_
    refine indicator_apply_le' (fun hy ↦ ?_) (fun _ ↦ zero_le)
    change w x y * K x y ≤ _
    rcases (hδ0 x y).eq_or_lt with h0 | h0
    · have : x = y := hδz x y h0.symm
      simp [hw, this]
    · obtain ⟨n, hn1, hn2⟩ := exists_dyadic_annulus h0 hy
      refine le_trans (le_of_eq ?_) (_root_.le_tsum (fun k ↦ F (ρ k) (x, y)) n)
      have hmem : (x, y) ∈ R (ρ n) := ⟨hn1, hn2⟩
      simp only [hF, indicator_of_mem hmem]
  have hRr : ∫⁻ x, ∫⁻ y, ∑' n, G (ρ n) (x, y) ∂μ ∂μ ≤
      3 * ∫⁻ x, ∫⁻ y in {y | δ x y < 3 / 2 * r₀},
        ‖g x - g y‖ₑ ^ 2 / ENNReal.ofReal (δ x y ^ p) ∂μ ∂μ :=
    lintegral_tsum_annuli_le μ hδm hr₀ hquot
  calc ∫⁻ x, ∫⁻ y in {y | δ x y < 2 * r₀}, ‖g x - g y‖ₑ ^ 2 * K x y ∂μ ∂μ
      ≤ ∑' n, ∫⁻ x, ∫⁻ y, F (ρ n) (x, y) ∂μ ∂μ := hL.trans_eq (hsum _ fun n ↦ hFm _)
    _ ≤ ∑' n, ENNReal.ofReal C₁ * Λ * ∫⁻ x, ∫⁻ y, G (ρ n) (x, y) ∂μ ∂μ :=
        tsum_le_tsum fun n ↦ hring _ (hρ0 n) (hρr n)
    _ = ENNReal.ofReal C₁ * Λ * ∫⁻ x, ∫⁻ y, ∑' n, G (ρ n) (x, y) ∂μ ∂μ := by
        rw [ENNReal.tsum_mul_left, hsum _ fun n ↦ hGm _]
    _ ≤ ENNReal.ofReal C₁ * Λ * (3 * ∫⁻ x, ∫⁻ y in {y | δ x y < 3 / 2 * r₀},
          ‖g x - g y‖ₑ ^ 2 / ENNReal.ofReal (δ x y ^ p) ∂μ ∂μ) := by gcongr
    _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
        ring

/-- **Proposition 2.14** for a complete Riemannian manifold of dimension `m`, where the balls of
radius `r ≤ r₀` have volume at least `c r^m`. No condition on the injectivity radius is needed. -/
theorem exists_lintegral_mul_kernel_le_manifold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] {M : Type*} [MetricSpace M] [CompleteSpace M] [SecondCountableTopology M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    [MeasurableSpace M] [BorelSpace M] {s : ℝ} (hs : 0 ≤ s) {c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    (hb : ∀ (x : M) (r : ℝ), 0 < r → r ≤ r₀ → ENNReal.ofReal (c * r ^ finrank ℝ E) ≤
      TauCeti.riemannianVolume I M (Metric.ball x r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : M → M → ℝ≥0∞) (Λ : ℝ≥0∞), Measurable (Function.uncurry K) →
      (∀ x y, K x y = K y x) →
      (∀ x r, 0 < r → r ≤ r₀ → ∫⁻ y in Metric.ball x (2 * r) \ Metric.ball x r, K x y
        ∂TauCeti.riemannianVolume I M ≤ Λ * ENNReal.ofReal (r ^ (-(2 * s)))) →
      ∀ g : M → ℝ, Measurable g →
        ∫⁻ x, ∫⁻ y in Metric.ball x (2 * r₀), ‖g x - g y‖ₑ ^ 2 * K x y
          ∂TauCeti.riemannianVolume I M ∂TauCeti.riemannianVolume I M ≤
          ENNReal.ofReal C * Λ * ∫⁻ x, ∫⁻ y, ‖g x - g y‖ₑ ^ 2 /
            ENNReal.ofReal (dist x y ^ (finrank ℝ E + 2 * s))
            ∂TauCeti.riemannianVolume I M ∂TauCeti.riemannianVolume I M := by
  have := TauCeti.Manifold.isGeodesicSpace_of_completeSpace (M := M) I
  obtain ⟨C, hC, h⟩ := exists_lintegral_mul_kernel_le (finrank ℝ E) hs hc
  refine ⟨C, hC, fun K Λ hKm hKs hK g hg ↦ ?_⟩
  have hball (x : M) (r : ℝ) : {y | dist x y < r} = Metric.ball x r := by
    ext y
    rw [mem_ofPred_eq, Metric.mem_ball, dist_comm]
  have hring (x : M) (r : ℝ) : {y | r ≤ dist x y ∧ dist x y < 2 * r} =
      Metric.ball x (2 * r) \ Metric.ball x r := by
    ext y
    rw [mem_ofPred_eq, Set.mem_sdiff, Metric.mem_ball, Metric.mem_ball, dist_comm y x, not_lt,
      and_comm]
  have hmid (x y : M) : ∃ z, dist x z = dist x y / 2 ∧ dist z y = dist x y / 2 := by
    obtain ⟨z, h1, h2⟩ := TauCeti.IsGeodesicSpace.exists_dist_eq_dist_sub (x := x) (y := y)
      (r := dist x y / 2) (by positivity) (by linarith [dist_nonneg (x := x) (y := y)])
    exact ⟨z, h1, by rw [h2]; ring⟩
  have key := h M (TauCeti.riemannianVolume I M) dist continuous_dist.measurable
    (fun _ _ ↦ dist_nonneg) (fun _ _ ↦ dist_eq_zero.1) dist_comm dist_triangle hmid r₀ hr₀
    (fun x r hr hrr ↦ by rw [hball]; exact hb x r hr hrr) K Λ hKm hKs
    (fun x r hr hrr ↦ by rw [hring]; exact hK x r hr hrr) g hg
  simp only [hball] at key
  refine key.trans (mul_le_mul_right (lintegral_mono fun x ↦ setLIntegral_le_lintegral _ _) _)

/-- The balls of `𝕊^d` of radius `r ≤ π/2` have measure at least `c r^d`. -/
private theorem exists_le_measure_cap {d : ℕ} (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : Sph d) (r : ℝ), 0 < r → r ≤ Real.pi / 2 →
      ENNReal.ofReal (c * r ^ d) ≤ normSphereMeasure d {y | geoDist x y < r} := by
  set κ : ℝ := sphereArea (d - 1) / sphereArea d
  have harea (n : ℕ) : 0 < sphereArea n := by
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / 2 by positivity)
    unfold sphereArea
    positivity
  have hκ0 : 0 < κ := div_pos (harea _) (harea _)
  have : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨κ * (2 / Real.pi) ^ (d - 1) / d, by positivity, fun x r hr hr2 ↦ ?_⟩
  have hm : MeasurableSet {y : Sph d | geoDist x y < r} :=
    measurableSet_lt (continuous_geoDist x).measurable measurable_const
  have h1 : normSphereMeasure d {y | geoDist x y < r} =
      ENNReal.ofReal κ * ∫⁻ t in Ioo 0 Real.pi,
        (Iio r).indicator 1 t * ENNReal.ofReal (Real.sin t ^ (d - 1)) := by
    rw [← lintegral_comp_geoDist hd x (F := (Iio r).indicator 1)
      (measurable_one.indicator measurableSet_Iio), ← lintegral_indicator_one hm]
    refine lintegral_congr fun y ↦ ?_
    rw [geoDist_comm]
    rfl
  have h2 : ∫⁻ t in Ioo 0 r, ENNReal.ofReal ((2 / Real.pi * t) ^ (d - 1)) ≤
      ∫⁻ t in Ioo 0 Real.pi, (Iio r).indicator 1 t * ENNReal.ofReal (Real.sin t ^ (d - 1)) := by
    have hsub : Ioo 0 r ⊆ Ioo 0 Real.pi := Ioo_subset_Ioo_right (by linarith [Real.pi_pos])
    refine le_trans (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_) (lintegral_mono_set hsub)
    rw [indicator_of_mem (show t ∈ Iio r from ht.2), Pi.one_apply, one_mul]
    have ht0 : 0 ≤ t := ht.1.le
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
      (Real.mul_le_sin ht0 (ht.2.le.trans hr2)) _)
  have h3 : ∫⁻ t in Ioo 0 r, ENNReal.ofReal ((2 / Real.pi * t) ^ (d - 1)) =
      ENNReal.ofReal ((2 / Real.pi) ^ (d - 1) * (r ^ d / d)) := by
    have hc : Continuous fun t : ℝ ↦ (2 / Real.pi * t) ^ (d - 1) := by fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((hc.integrableOn_Icc (a := 0) (b := r)).mono_set Ioo_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
        have : 0 ≤ t := ht.1.le
        positivity),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le]
    simp_rw [mul_pow]
    rw [intervalIntegral.integral_const_mul, integral_pow, Nat.sub_add_cancel hd,
      zero_pow (by omega), sub_zero, Nat.cast_sub hd, Nat.cast_one, sub_add_cancel]
  rw [h1]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (h3.symm.le.trans h2) _)
  rw [← ENNReal.ofReal_mul hκ0.le]
  congr 1
  ring

/-- The integral of the kernel `1 / (sin^{d+1}(θ/2) cos^{d-1}(θ/2))` over a dyadic ring. -/
private theorem exists_lintegral_ring_kernel_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (x : Sph d) (r : ℝ), 0 < r →
      ∫⁻ y in {y | r ≤ geoDist x y ∧ geoDist x y < 2 * r}, (ENNReal.ofReal
        (Real.sin (geoDist x y / 2) ^ (d + 1) *
          Real.cos (geoDist x y / 2) ^ (d - 1)))⁻¹ ∂normSphereMeasure d ≤
        ENNReal.ofReal (Λ / r) := by
  set κ : ℝ := sphereArea (d - 1) / sphereArea d
  have harea (n : ℕ) : 0 < sphereArea n := by
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / 2 by positivity)
    unfold sphereArea
    positivity
  have hκ0 : 0 < κ := div_pos (harea _) (harea _)
  refine ⟨κ * (2 ^ (d - 1) * Real.pi ^ 2), by positivity, fun x r hr ↦ ?_⟩
  set F : ℝ → ℝ≥0∞ := (Ico r (2 * r)).indicator fun t ↦
    (ENNReal.ofReal (Real.sin (t / 2) ^ (d + 1) * Real.cos (t / 2) ^ (d - 1)))⁻¹ with hF
  have hFm : Measurable F := by
    refine Measurable.indicator ?_ measurableSet_Ico
    fun_prop
  have hm : MeasurableSet {y : Sph d | r ≤ geoDist x y ∧ geoDist x y < 2 * r} :=
    (measurableSet_le measurable_const (continuous_geoDist x).measurable).inter
      (measurableSet_lt (continuous_geoDist x).measurable measurable_const)
  have h1 : ∫⁻ y in {y | r ≤ geoDist x y ∧ geoDist x y < 2 * r}, (ENNReal.ofReal
        (Real.sin (geoDist x y / 2) ^ (d + 1) *
          Real.cos (geoDist x y / 2) ^ (d - 1)))⁻¹ ∂normSphereMeasure d =
      ENNReal.ofReal κ * ∫⁻ t in Ioo 0 Real.pi, F t * ENNReal.ofReal (Real.sin t ^ (d - 1)) := by
    rw [← lintegral_comp_geoDist hd x hFm, ← lintegral_indicator hm]
    refine lintegral_congr fun y ↦ ?_
    rw [geoDist_comm y x]
    rfl
  set B : ℝ := 2 ^ (d - 1) * Real.pi ^ 2 / r ^ 2 with hB
  have h2 : ∀ t ∈ Ioo 0 Real.pi,
      F t * ENNReal.ofReal (Real.sin t ^ (d - 1)) ≤
        (Ico r (2 * r)).indicator (fun _ ↦ ENNReal.ofReal B) t := by
    intro t ht
    by_cases htr : t ∈ Ico r (2 * r)
    swap
    · simp [hF, indicator_of_notMem htr]
    rw [hF, indicator_of_mem htr, indicator_of_mem htr]
    have hs : 0 < Real.sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
    have hc : 0 < Real.cos (t / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
    have hden : 0 < Real.sin (t / 2) ^ (d + 1) * Real.cos (t / 2) ^ (d - 1) := by positivity
    rw [← ENNReal.ofReal_inv_of_pos hden, ← ENNReal.ofReal_mul (inv_nonneg.2 hden.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      rw [← Real.sin_two_mul]
      ring_nf
    have e : (Real.sin (t / 2) ^ (d + 1) * Real.cos (t / 2) ^ (d - 1))⁻¹ *
        Real.sin t ^ (d - 1) = 2 ^ (d - 1) / Real.sin (t / 2) ^ 2 := by
      rw [hsin, mul_pow, mul_pow, show d + 1 = (d - 1) + 2 by omega, pow_add]
      field_simp
    have hlow : r / Real.pi ≤ Real.sin (t / 2) := by
      have h := Real.mul_le_sin (x := t / 2) (by linarith [ht.1]) (by linarith [ht.2])
      refine le_trans ?_ h
      rw [show 2 / Real.pi * (t / 2) = t / Real.pi by ring]
      gcongr
      exact htr.1
    rw [e, hB]
    calc 2 ^ (d - 1) / Real.sin (t / 2) ^ 2 ≤ 2 ^ (d - 1) / (r / Real.pi) ^ 2 := by
          gcongr
      _ = _ := by
          rw [div_pow, div_div_eq_mul_div]
  have h3 : ∫⁻ t in Ioo 0 Real.pi, F t * ENNReal.ofReal (Real.sin t ^ (d - 1)) ≤
      ENNReal.ofReal B * ENNReal.ofReal r := by
    refine (setLIntegral_mono' measurableSet_Ioo h2).trans ?_
    refine (setLIntegral_le_lintegral _ _).trans_eq ?_
    rw [lintegral_indicator_const measurableSet_Ico, Real.volume_Ico]
    ring_nf
  rw [h1]
  refine (mul_le_mul_right h3 _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hκ0.le, hB]
  congr 1
  field_simp

/-- The kernel `k²` of the proof of Theorem 2.2 gives a seminorm equivalent to `[g]_{1/2}`:
`[g]²_{1/2} ≤ ∬ |g(x)-g(y)|² / (sin^{d+1}(θ/2) cos^{d-1}(θ/2)) ≤ C [g]²_{1/2}`. -/
theorem exists_sphereGagliardoHalf_equiv {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Sph d → ℝ, Measurable g →
      sphereGagliardoHalf g ≤ ∫⁻ x, ∫⁻ y, ‖g x - g y‖ₑ ^ 2 / ENNReal.ofReal
        (Real.sin (geoDist x y / 2) ^ (d + 1) * Real.cos (geoDist x y / 2) ^ (d - 1))
        ∂normSphereMeasure d ∂normSphereMeasure d ∧
      ∫⁻ x, ∫⁻ y, ‖g x - g y‖ₑ ^ 2 / ENNReal.ofReal
        (Real.sin (geoDist x y / 2) ^ (d + 1) * Real.cos (geoDist x y / 2) ^ (d - 1))
        ∂normSphereMeasure d ∂normSphereMeasure d ≤ ENNReal.ofReal C * sphereGagliardoHalf g := by
  obtain ⟨c, hc, hcap⟩ := exists_le_measure_cap hd
  obtain ⟨Λ, hΛ, hring⟩ := exists_lintegral_ring_kernel_le hd
  obtain ⟨C, hC, h214⟩ := exists_lintegral_mul_kernel_le d (s := 1 / 2) (by norm_num) hc
  refine ⟨C * Λ + 1, by positivity, fun g hg ↦ ⟨?_, ?_⟩⟩
  · refine lintegral_mono fun x ↦ lintegral_mono fun y ↦ ?_
    refine ENNReal.div_le_div_left ?_ _
    have h0 : 0 ≤ geoDist x y := geoDist_nonneg x y
    have hπ : geoDist x y ≤ Real.pi := geoDist_le_pi x y
    have hs0 : 0 ≤ Real.sin (geoDist x y / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    have hs : Real.sin (geoDist x y / 2) ≤ geoDist x y :=
      (Real.sin_le (by linarith)).trans (by linarith)
    have hc0 : 0 ≤ Real.cos (geoDist x y / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
    rw [← ENNReal.ofReal_pow h0]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.sin (geoDist x y / 2) ^ (d + 1) * Real.cos (geoDist x y / 2) ^ (d - 1)
        ≤ geoDist x y ^ (d + 1) * 1 :=
          mul_le_mul (pow_le_pow_left₀ hs0 hs _) (pow_le_one₀ hc0 (Real.cos_le_one _))
            (pow_nonneg hc0 _) (pow_nonneg h0 _)
      _ = _ := mul_one _
  · have hδm : Measurable (Function.uncurry (geoDist : Sph d → Sph d → ℝ)) :=
      (Real.continuous_arccos.comp (by fun_prop)).measurable
    set K : Sph d → Sph d → ℝ≥0∞ := fun x y ↦ (ENNReal.ofReal
      (Real.sin (geoDist x y / 2) ^ (d + 1) * Real.cos (geoDist x y / 2) ^ (d - 1)))⁻¹ with hK
    have hKm : Measurable (Function.uncurry K) := by
      have : Function.uncurry K = fun q ↦ (ENNReal.ofReal
          (Real.sin (Function.uncurry geoDist q / 2) ^ (d + 1) *
            Real.cos (Function.uncurry geoDist q / 2) ^ (d - 1)))⁻¹ := rfl
      rw [this]
      fun_prop
    have hmid : ∀ x y : Sph d, ∃ z, geoDist x z = geoDist x y / 2 ∧
        geoDist z y = geoDist x y / 2 := by
      intro x y
      have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast Nat.lt_add_of_pos_left hd
      obtain ⟨b, hb, hy⟩ := exists_orthonormal_geodesic hrank x y
      set θ := geoDist x y
      have h0 : 0 ≤ θ := geoDist_nonneg x y
      have hπ : θ ≤ Real.pi := geoDist_le_pi x y
      have hx1 : ‖(x : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := norm_eq_of_mem_sphere x
      have hb1 : ‖b‖ = 1 := by simpa using hb.1 1
      have hxb : inner ℝ (x : EuclideanSpace ℝ (Fin (d + 1))) b = 0 := by
        simpa using hb.2 (show (0 : Fin 2) ≠ 1 by decide)
      have hbx : inner ℝ b (x : EuclideanSpace ℝ (Fin (d + 1))) = 0 := by
        rw [real_inner_comm, hxb]
      set z : EuclideanSpace ℝ (Fin (d + 1)) :=
        Real.cos (θ / 2) • (x : EuclideanSpace ℝ (Fin (d + 1))) + Real.sin (θ / 2) • b with hz
      have hzn : ‖z‖ = 1 := by
        have hsq : ‖z‖ ^ 2 = 1 := by
          rw [hz, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
            real_inner_smul_right, hxb, hx1, hb1]
          simp
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hsq
      have hxz : inner ℝ (x : EuclideanSpace ℝ (Fin (d + 1))) z = Real.cos (θ / 2) := by
        rw [hz, inner_add_right, real_inner_smul_right, real_inner_smul_right, hxb,
          real_inner_self_eq_norm_sq, hx1]
        ring
      have hzy : inner ℝ z (y : EuclideanSpace ℝ (Fin (d + 1))) = Real.cos (θ / 2) := by
        rw [hy, hz]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          hxb, hbx, real_inner_self_eq_norm_sq, hx1, hb1]
        have h := Real.cos_sub θ (θ / 2)
        rw [sub_half] at h
        linear_combination -h
      refine ⟨⟨z, mem_sphere_zero_iff_norm.2 hzn⟩, ?_, ?_⟩
      · change Real.arccos (inner ℝ (x : EuclideanSpace ℝ (Fin (d + 1))) z) = θ / 2
        rw [hxz, Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])]
      · change Real.arccos (inner ℝ z (y : EuclideanSpace ℝ (Fin (d + 1)))) = θ / 2
        rw [hzy, Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])]
    have key := h214 (Sph d) (normSphereMeasure d) geoDist hδm geoDist_nonneg
      (fun _ _ ↦ geoDist_eq_zero_iff.1) geoDist_comm geoDist_triangle hmid (Real.pi / 2)
      (by positivity) hcap K (ENNReal.ofReal Λ) hKm
      (fun x y ↦ by simp only [hK, geoDist_comm x y])
      (fun x r hr _ ↦ by
        refine (hring x r hr).trans_eq ?_
        rw [← ENNReal.ofReal_mul hΛ, show -(2 * (1 / 2 : ℝ)) = -1 by ring, Real.rpow_neg_one,
          div_eq_mul_inv]) g hg
    have hae : ∀ x : Sph d, ∀ᵐ y ∂normSphereMeasure d, geoDist x y < 2 * (Real.pi / 2) := by
      intro x
      have h0 : ∫⁻ y, ({Real.pi} : Set ℝ).indicator 1 (geoDist y x) ∂normSphereMeasure d = 0 := by
        rw [lintegral_comp_geoDist hd x (F := ({Real.pi} : Set ℝ).indicator 1)
          (measurable_one.indicator (measurableSet_singleton _))]
        refine mul_eq_zero_of_right _ (setLIntegral_eq_zero measurableSet_Ioo fun t ht ↦ ?_)
        simp [ht.2.ne]
      have hm : Measurable fun y : Sph d ↦
          ({Real.pi} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) (geoDist y x) := by
        refine (measurable_one.indicator (measurableSet_singleton _)).comp ?_
        simp_rw [geoDist_comm _ x]
        exact (continuous_geoDist x).measurable
      filter_upwards [(lintegral_eq_zero_iff hm).1 h0] with y hy
      rw [mul_div_cancel₀ _ two_ne_zero]
      refine lt_of_le_of_ne (geoDist_le_pi x y) fun h ↦ ?_
      rw [geoDist_comm] at h
      simp [h] at hy
    have hL : ∫⁻ x, ∫⁻ y, ‖g x - g y‖ₑ ^ 2 / ENNReal.ofReal
        (Real.sin (geoDist x y / 2) ^ (d + 1) * Real.cos (geoDist x y / 2) ^ (d - 1))
        ∂normSphereMeasure d ∂normSphereMeasure d =
        ∫⁻ x, ∫⁻ y in {y | geoDist x y < 2 * (Real.pi / 2)}, ‖g x - g y‖ₑ ^ 2 * K x y
          ∂normSphereMeasure d ∂normSphereMeasure d := by
      refine lintegral_congr fun x ↦ ?_
      rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ y ∂normSphereMeasure d,
        y ∈ {y | geoDist x y < 2 * (Real.pi / 2)} from hae x)]
      rfl
    rw [hL]
    refine key.trans ?_
    rw [← ENNReal.ofReal_mul hC.le]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) (lintegral_mono fun x ↦ ?_)
    refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun y ↦ le_of_eq ?_)
    rw [show (d : ℝ) + 2 * (1 / 2) = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      ENNReal.ofReal_pow (geoDist_nonneg x y)]

end LinearStatistics
