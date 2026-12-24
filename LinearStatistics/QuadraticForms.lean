/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.SphereGeometry
import AnalysisToolkit.Sphere.Euclidean.Caps
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

/-!
# Quadratic forms and the Gagliardo seminorm

Proposition 2.14 of M. Levi, J. Marzo and J. Ortega-Cerdà, *Linear statistics of determinantal
point processes and norm representations*: the lemma of Silvestre on a space with midpoints and
balls of volume at least `c r^m`, and its corollaries for complete Riemannian manifolds and for the
sphere.

## Main results

* `exists_lintegral_mul_kernel_le`: the estimate on a metric measure space with midpoints.
* `exists_lintegral_mul_kernel_le_manifold`: complete Riemannian manifolds.
* `exists_sphereGagliardoHalf_equiv`: on `𝕊^d` the kernel of Theorem 2.2 gives a seminorm
  equivalent to `[g]_{1/2}`.

Midpoints give the estimate on each dyadic ring `r ≤ δ < 2r`, and each pair lies in at most three
of the enlarged annuli `r/4 < δ < 3r/2`. No condition on the injectivity radius is used (see
item 3.2 of `NOTEBOOK.md`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal ContDiff Manifold
open Module Bundle

namespace LinearStatistics

attribute [local instance]
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- `|a - b|² ≤ 2 (|a - c|² + |b - c|²)`. -/
private lemma enorm_sub_sq_le (a b c : ℝ) :
    ‖a - b‖ₑ ^ 2 ≤ 2 * (‖a - c‖ₑ ^ 2 + ‖b - c‖ₑ ^ 2) := by
  have h : ‖a - b‖₊ ≤ ‖a - c‖₊ + ‖b - c‖₊ := by
    simpa using nnNorm_sub_le (a - c) (b - c)
  simp only [eNorm_eq_nnNorm]
  exact_mod_cast (pow_le_pow_left h 2).trans add_sq_le

/-- At most three of the annuli `r₀ / 2^k / 4 < t < 3 (r₀ / 2^k) / 2` contain `t`. -/
private lemma tsum_indicator_annuli_le {r₀ t : ℝ} (hr₀ : 0 < r₀) (b : ℝ≥0∞) :
    ∑' k : ℕ, {k : ℕ | r₀ / 2 ^ k / 4 < t ∧ t < 3 / 2 * (r₀ / 2 ^ k)}.indicator (fun _ ↦ b) k ≤
      {s : ℝ | s < 3 / 2 * r₀}.indicator (fun _ ↦ 3 * b) t := by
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
private lemma exists_dyadic_annulus {r₀ t : ℝ} (ht : 0 < t) (ht2 : t < 2 * r₀) :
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

/-! ### One dyadic ring

The pairs with `r ≤ δ(x, y) < 2r` form a ring, and those with `r/4 < δ(x, y) < 3r/2` an annulus. -/

section Ring

variable {X : Type*}

/-- The pairs with `r ≤ δ(x, y) < 2r`. -/
private def ringSet (δ : X → X → ℝ) (r : ℝ) : Set (X × X) :=
  {q | r ≤ δ q.1 q.2 ∧ δ q.1 q.2 < 2 * r}

/-- The pairs with `r/4 < δ(x, y) < 3r/2`. -/
private def annulusSet (δ : X → X → ℝ) (r : ℝ) : Set (X × X) :=
  {q | r / 4 < δ q.1 q.2 ∧ δ q.1 q.2 < 3 / 2 * r}

variable [MeasurableSpace X] {δ : X → X → ℝ}

private lemma measurableSet_ringSet (hδm : Measurable (Function.uncurry δ)) (r : ℝ) :
    MeasurableSet (ringSet δ r) :=
  (measurableSet_le measurable_const hδm).inter (measurableSet_lt hδm measurable_const)

private lemma measurableSet_annulusSet (hδm : Measurable (Function.uncurry δ)) (r : ℝ) :
    MeasurableSet (annulusSet δ r) :=
  (measurableSet_lt measurable_const hδm).inter (measurableSet_lt hδm measurable_const)

/-- The midpoint estimate: if `z` is a midpoint of `x` and `y`, the points `u` with
`δ(z, u) < δ(x, y)/4` lie in the annuli around `x` and around `y`, and the inequality
`|g(x)-g(y)|² ≤ 2 |g(x)-g(u)|² + 2 |g(y)-g(u)|²` is integrated over them. -/
private lemma enorm_sq_mul_le_of_midpoint (μ : Measure X) (hδm : Measurable (Function.uncurry δ))
    (hδs : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) {g : X → ℝ}
    (hg : Measurable g) {r : ℝ} {x y z : X} (hz1 : δ x z = δ x y / 2) (hz2 : δ z y = δ x y / 2)
    (h1 : r ≤ δ x y) (h2 : δ x y < 2 * r) {V : ℝ≥0∞} (hV : V ≤ μ {u | δ z u < δ x y / 4}) :
    ‖g x - g y‖ₑ ^ 2 * V ≤
      2 * (∫⁻ u, (annulusSet δ r).indicator (fun q ↦ ‖g q.1 - g q.2‖ₑ ^ 2) (x, u) ∂μ) +
      2 * ∫⁻ u, (annulusSet δ r).indicator (fun q ↦ ‖g q.1 - g q.2‖ₑ ^ 2) (y, u) ∂μ := by
  set h : X × X → ℝ≥0∞ := (annulusSet δ r).indicator fun q ↦ ‖g q.1 - g q.2‖ₑ ^ 2 with hh
  have hhm : Measurable h := (((hg.comp measurable_fst).sub
    (hg.comp measurable_snd)).eNorm.pow_const 2).indicator (measurableSet_annulusSet hδm r)
  have hδx (x : X) : Measurable (δ x) := hδm.comp measurable_prodMk_left
  have hBm : MeasurableSet {u | δ z u < δ x y / 4} := measurableSet_lt (hδx z) measurable_const
  have hpt : ∀ u ∈ {u | δ z u < δ x y / 4}, ‖g x - g y‖ₑ ^ 2 ≤ 2 * (h (x, u) + h (y, u)) := by
    intro u hu
    have hu' : δ z u < δ x y / 4 := hu
    have hxu : (x, u) ∈ annulusSet δ r := by
      have a1 := htri x z u
      have a2 := htri x u z
      rw [hδs u z] at a2
      exact ⟨by change r / 4 < δ x u; linarith, by change δ x u < 3 / 2 * r; linarith⟩
    have hyu : (y, u) ∈ annulusSet δ r := by
      have a1 := htri y z u
      have a2 := htri y u z
      rw [hδs u z] at a2
      rw [hδs y z] at a1 a2
      exact ⟨by change r / 4 < δ y u; linarith, by change δ y u < 3 / 2 * r; linarith⟩
    rw [hh, indicator_of_mem hxu, indicator_of_mem hyu]
    exact enorm_sub_sq_le _ _ _
  have hmx : Measurable fun u ↦ h (x, u) := hhm.comp measurable_prodMk_left
  have hmy : Measurable fun u ↦ h (y, u) := hhm.comp measurable_prodMk_left
  calc ‖g x - g y‖ₑ ^ 2 * V ≤ ‖g x - g y‖ₑ ^ 2 * μ {u | δ z u < δ x y / 4} := by gcongr
    _ = ∫⁻ _ in {u | δ z u < δ x y / 4}, ‖g x - g y‖ₑ ^ 2 ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ u in {u | δ z u < δ x y / 4}, 2 * (h (x, u) + h (y, u)) ∂μ :=
        setLIntegral_mono' hBm hpt
    _ ≤ ∫⁻ u, 2 * (h (x, u) + h (y, u)) ∂μ := setLIntegral_le_lintegral _ _
    _ = _ := by
      rw [lintegral_const_mul _ (hmx.fun_add hmy), lintegral_add_left hmx, mul_add]

/-- Symmetrization against a symmetric kernel. -/
private lemma lintegral_lintegral_add_mul_symm (μ : Measure X) [SFinite μ] {S : X → ℝ≥0∞}
    (hS : Measurable S) {k : X × X → ℝ≥0∞} (hk : Measurable k) (hks : ∀ x y, k (x, y) = k (y, x)) :
    ∫⁻ x, ∫⁻ y, (2 * S x * k (x, y) + 2 * S y * k (x, y)) ∂μ ∂μ =
      4 * ∫⁻ x, S x * ∫⁻ y, k (x, y) ∂μ ∂μ := by
  have m1 : Measurable fun q : X × X ↦ 2 * S q.1 * k q :=
    ((hS.comp measurable_fst).const_mul 2).mul hk
  have m2 : Measurable fun q : X × X ↦ 2 * S q.2 * k q :=
    ((hS.comp measurable_snd).const_mul 2).mul hk
  have e1 : ∫⁻ x, ∫⁻ y, 2 * S x * k (x, y) ∂μ ∂μ =
      2 * ∫⁻ x, S x * ∫⁻ y, k (x, y) ∂μ ∂μ := by
    have hm : Measurable fun x ↦ S x * ∫⁻ y, k (x, y) ∂μ := hS.mul hk.lintegral_prod_right'
    rw [← lintegral_const_mul _ hm]
    refine lintegral_congr fun x ↦ ?_
    have hkx : Measurable fun y ↦ k (x, y) := hk.comp measurable_prodMk_left
    rw [lintegral_const_mul _ hkx, mul_assoc]
  have e2 : ∫⁻ x, ∫⁻ y, 2 * S y * k (x, y) ∂μ ∂μ = ∫⁻ x, ∫⁻ y, 2 * S x * k (x, y) ∂μ ∂μ := by
    rw [lintegral_lintegral_swap (f := fun x y ↦ 2 * S y * k (x, y)) m2.aemeasurable]
    exact lintegral_congr fun x ↦ lintegral_congr fun y ↦ by rw [hks]
  have e3 : ∫⁻ x, ∫⁻ y, (2 * S x * k (x, y) + 2 * S y * k (x, y)) ∂μ ∂μ =
      (∫⁻ x, ∫⁻ y, 2 * S x * k (x, y) ∂μ ∂μ) + ∫⁻ x, ∫⁻ y, 2 * S y * k (x, y) ∂μ ∂μ := by
    have hm : Measurable fun x ↦ ∫⁻ y, 2 * S x * k (x, y) ∂μ := m1.lintegral_prod_right'
    rw [← lintegral_add_left hm]
    exact lintegral_congr fun x ↦ lintegral_add_left (m1.comp measurable_prodMk_left) _
  rw [e3, e2, e1, ← add_mul]
  norm_num

/-- On the annulus `δ ≤ 3r/2`, so dividing by `δ^p` costs at most `(3r/2)^p`. -/
private lemma lintegral_annulus_le_quotient (μ : Measure X) [SFinite μ]
    (hδm : Measurable (Function.uncurry δ)) {w : X × X → ℝ≥0∞} (hw : Measurable w) {r p : ℝ}
    (hr : 0 < r) (hp : 0 ≤ p) :
    ∫⁻ x, ∫⁻ y, (annulusSet δ r).indicator w (x, y) ∂μ ∂μ ≤
      ENNReal.ofReal ((3 / 2 * r) ^ p) * ∫⁻ x, ∫⁻ y, (annulusSet δ r).indicator
        (fun q ↦ w q / ENNReal.ofReal (δ q.1 q.2 ^ p)) (x, y) ∂μ ∂μ := by
  set G : X × X → ℝ≥0∞ :=
    (annulusSet δ r).indicator fun q ↦ w q / ENNReal.ofReal (δ q.1 q.2 ^ p) with hG
  have hδm' : Measurable fun q : X × X ↦ δ q.1 q.2 := hδm
  have hGm : Measurable G :=
    (hw.div (hδm'.pow_const p).ennreal_ofReal).indicator (measurableSet_annulusSet hδm r)
  have hm : Measurable fun x ↦ ∫⁻ y, G (x, y) ∂μ := hGm.lintegral_prod_right'
  rw [← lintegral_const_mul _ hm]
  refine lintegral_mono fun x ↦ ?_
  rw [← lintegral_const_mul (f := fun y ↦ G (x, y)) _ (hGm.comp measurable_prodMk_left)]
  refine lintegral_mono fun y ↦ ?_
  by_cases hxy : (x, y) ∈ annulusSet δ r
  · simp only [hG, indicator_of_mem hxy]
    have hd : 0 < δ x y := lt_trans (by positivity) hxy.1
    have hdp : 0 < δ x y ^ p := Real.rpow_pos_of_pos hd _
    calc w (x, y) = w (x, y) / ENNReal.ofReal (δ x y ^ p) * ENNReal.ofReal (δ x y ^ p) :=
          (ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 hdp).ne' ENNReal.ofReal_ne_top).symm
      _ ≤ w (x, y) / ENNReal.ofReal (δ x y ^ p) * ENNReal.ofReal ((3 / 2 * r) ^ p) := by
          gcongr
          exact hxy.2.le
      _ = _ := mul_comm _ _
  · simp [indicator_of_notMem hxy]

/-- The powers of `r` in the estimate on one ring cancel. -/
private lemma ring_constant_eq (m : ℕ) (s : ℝ) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    4 * ENNReal.ofReal ((3 / 2 * r) ^ ((m : ℝ) + 2 * s)) * ENNReal.ofReal (r ^ (-(2 * s))) =
      ENNReal.ofReal (4 * 4 ^ m * (3 / 2) ^ ((m : ℝ) + 2 * s) / c) *
        ENNReal.ofReal (c * (r / 4) ^ m) := by
  rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e : (3 / 2 * r) ^ ((m : ℝ) + 2 * s) * r ^ (-(2 * s)) =
      (3 / 2) ^ ((m : ℝ) + 2 * s) * r ^ m := by
    rw [Real.mul_rpow (by norm_num) hr.le, mul_assoc, ← Real.rpow_add hr, add_neg_cancel_right,
      Real.rpow_natCast]
  rw [mul_assoc, e, div_pow]
  field_simp

/-- The estimate of Proposition 2.14 on one dyadic ring. -/
private lemma lintegral_ring_le (μ : Measure X) [SFinite μ]
    (hδm : Measurable (Function.uncurry δ)) (hδs : ∀ x y, δ x y = δ y x)
    (htri : ∀ x y z, δ x z ≤ δ x y + δ y z)
    (hmid : ∀ x y, ∃ z, δ x z = δ x y / 2 ∧ δ z y = δ x y / 2) (m : ℕ) {s c : ℝ} (hs : 0 ≤ s)
    (hc : 0 < c) {r r₀ : ℝ} (hr : 0 < r) (hrr : r ≤ r₀)
    (hball : ∀ x t, 0 < t → t ≤ r₀ → ENNReal.ofReal (c * t ^ m) ≤ μ {y | δ x y < t})
    {K : X → X → ℝ≥0∞} {Λ : ℝ≥0∞} (hKm : Measurable (Function.uncurry K))
    (hKs : ∀ x y, K x y = K y x)
    (hK : ∀ x, ∫⁻ y in {y | r ≤ δ x y ∧ δ x y < 2 * r}, K x y ∂μ ≤
      Λ * ENNReal.ofReal (r ^ (-(2 * s))))
    {g : X → ℝ} (hg : Measurable g) :
    ∫⁻ x, ∫⁻ y, (ringSet δ r).indicator (fun q ↦ ‖g q.1 - g q.2‖ₑ ^ 2 * K q.1 q.2) (x, y) ∂μ ∂μ ≤
      ENNReal.ofReal (4 * 4 ^ m * (3 / 2) ^ ((m : ℝ) + 2 * s) / c) * Λ *
        ∫⁻ x, ∫⁻ y, (annulusSet δ r).indicator (fun q ↦ ‖g q.1 - g q.2‖ₑ ^ 2 /
          ENNReal.ofReal (δ q.1 q.2 ^ ((m : ℝ) + 2 * s))) (x, y) ∂μ ∂μ := by
  set w : X × X → ℝ≥0∞ := fun q ↦ ‖g q.1 - g q.2‖ₑ ^ 2
  have hwm : Measurable w :=
    ((hg.comp measurable_fst).sub (hg.comp measurable_snd)).eNorm.pow_const 2
  set S : X → ℝ≥0∞ := fun x ↦ ∫⁻ y, (annulusSet δ r).indicator w (x, y) ∂μ
  have hSm : Measurable S :=
    (hwm.indicator (measurableSet_annulusSet hδm r)).lintegral_prod_right'
  set V : ℝ≥0∞ := ENNReal.ofReal (c * (r / 4) ^ m) with hV
  have hpt (x y : X) (h1 : r ≤ δ x y) (h2 : δ x y < 2 * r) : w (x, y) * V ≤ 2 * S x + 2 * S y := by
    obtain ⟨z, hz1, hz2⟩ := hmid x y
    refine enorm_sq_mul_le_of_midpoint μ hδm hδs htri hg hz1 hz2 h1 h2
      (le_trans (ENNReal.ofReal_le_ofReal ?_) (hball z (δ x y / 4) (by linarith) (by linarith)))
    gcongr
  set k : X × X → ℝ≥0∞ := (ringSet δ r).indicator fun q ↦ K q.1 q.2 with hk
  have hkm : Measurable k := Measurable.indicator hKm (measurableSet_ringSet hδm r)
  have hks (x y : X) : k (x, y) = k (y, x) := by
    have : (x, y) ∈ ringSet δ r ↔ (y, x) ∈ ringSet δ r := by
      change (r ≤ δ x y ∧ δ x y < 2 * r) ↔ (r ≤ δ y x ∧ δ y x < 2 * r)
      rw [hδs x y]
    by_cases h : (x, y) ∈ ringSet δ r
    · rw [hk, indicator_of_mem h, indicator_of_mem (this.1 h)]
      exact hKs x y
    · rw [hk, indicator_of_notMem h, indicator_of_notMem (mt this.2 h)]
  have hkint (x : X) : ∫⁻ y, k (x, y) ∂μ ≤ Λ * ENNReal.ofReal (r ^ (-(2 * s))) := by
    have hδx : Measurable (δ x) := hδm.comp measurable_prodMk_left
    refine le_of_eq_of_le ?_ (hK x)
    rw [← lintegral_indicator (s := {y | r ≤ δ x y ∧ δ x y < 2 * r})
      ((measurableSet_le measurable_const hδx).inter (measurableSet_lt hδx measurable_const))]
    rfl
  set F : X × X → ℝ≥0∞ := (ringSet δ r).indicator fun q ↦ w q * K q.1 q.2 with hF
  have hFm : Measurable F := (hwm.mul hKm).indicator (measurableSet_ringSet hδm r)
  have h1 : (∫⁻ x, ∫⁻ y, F (x, y) ∂μ ∂μ) * V ≤
      ∫⁻ x, ∫⁻ y, (2 * S x * k (x, y) + 2 * S y * k (x, y)) ∂μ ∂μ := by
    have hFr : Measurable fun x ↦ ∫⁻ y, F (x, y) ∂μ := hFm.lintegral_prod_right'
    rw [← lintegral_mul_const _ hFr]
    refine lintegral_mono fun x ↦ ?_
    have hFx : Measurable fun y ↦ F (x, y) := hFm.comp measurable_prodMk_left
    rw [← lintegral_mul_const _ hFx]
    refine lintegral_mono fun y ↦ ?_
    by_cases hxy : (x, y) ∈ ringSet δ r
    · simp only [hF, hk, indicator_of_mem hxy]
      rw [mul_right_comm, ← add_mul]
      exact mul_le_mul_left (hpt x y hxy.1 hxy.2) _
    · simp [hF, indicator_of_notMem hxy]
  set I : ℝ≥0∞ := ∫⁻ x, ∫⁻ y, (annulusSet δ r).indicator
    (fun q ↦ w q / ENNReal.ofReal (δ q.1 q.2 ^ ((m : ℝ) + 2 * s))) (x, y) ∂μ ∂μ
  have h3 : ∫⁻ x, S x ∂μ ≤ ENNReal.ofReal ((3 / 2 * r) ^ ((m : ℝ) + 2 * s)) * I :=
    lintegral_annulus_le_quotient μ hδm hwm hr (by positivity)
  have h4 : ∫⁻ x, S x * ∫⁻ y, k (x, y) ∂μ ∂μ ≤
      (∫⁻ x, S x ∂μ) * (Λ * ENNReal.ofReal (r ^ (-(2 * s)))) := by
    rw [← lintegral_mul_const _ hSm]
    exact lintegral_mono fun x ↦ mul_le_mul_right (hkint x) _
  have hV0 : V ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hVt : V ≠ ⊤ := ENNReal.ofReal_ne_top
  refine (ENNReal.mul_le_mul_iff_left hV0 hVt).1 ?_
  calc (∫⁻ x, ∫⁻ y, F (x, y) ∂μ ∂μ) * V
      ≤ 4 * ∫⁻ x, S x * ∫⁻ y, k (x, y) ∂μ ∂μ :=
        h1.trans_eq (lintegral_lintegral_add_mul_symm μ hSm hkm hks)
    _ ≤ 4 * ((ENNReal.ofReal ((3 / 2 * r) ^ ((m : ℝ) + 2 * s)) * I) *
          (Λ * ENNReal.ofReal (r ^ (-(2 * s))))) := by
        gcongr
        exact h4.trans (mul_le_mul_left h3 _)
    _ = (4 * ENNReal.ofReal ((3 / 2 * r) ^ ((m : ℝ) + 2 * s)) *
          ENNReal.ofReal (r ^ (-(2 * s)))) * Λ * I := by ring
    _ = _ := by rw [ring_constant_eq m s hc hr, ← hV]; ring

end Ring

/-- The annuli `r₀ / 2^k / 4 < δ < 3 (r₀ / 2^k) / 2` overlap at most three times. -/
private lemma lintegral_tsum_annuli_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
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
  set p : ℝ := (m : ℝ) + 2 * s
  set w : X × X → ℝ≥0∞ := fun q ↦ ‖g q.1 - g q.2‖ₑ ^ 2 with hw
  have hwm : Measurable w :=
    ((hg.comp measurable_fst).sub (hg.comp measurable_snd)).eNorm.pow_const 2
  have hδm2 : Measurable fun q : X × X ↦ δ q.1 q.2 := hδm
  have hquot : Measurable fun q : X × X ↦ w q / ENNReal.ofReal (δ q.1 q.2 ^ p) :=
    hwm.div (hδm2.pow_const p).ennreal_ofReal
  set ρ : ℕ → ℝ := fun n ↦ r₀ / 2 ^ n
  set F : ℕ → X × X → ℝ≥0∞ :=
    fun n ↦ (ringSet δ (ρ n)).indicator fun q ↦ w q * K q.1 q.2 with hF
  set G : ℕ → X × X → ℝ≥0∞ := fun n ↦
    (annulusSet δ (ρ n)).indicator fun q ↦ w q / ENNReal.ofReal (δ q.1 q.2 ^ p)
  have hFm (n : ℕ) : Measurable (F n) := (hwm.mul hKm).indicator (measurableSet_ringSet hδm _)
  have hGm (n : ℕ) : Measurable (G n) := hquot.indicator (measurableSet_annulusSet hδm _)
  have hring (n : ℕ) : ∫⁻ x, ∫⁻ y, F n (x, y) ∂μ ∂μ ≤
      ENNReal.ofReal C₁ * Λ * ∫⁻ x, ∫⁻ y, G n (x, y) ∂μ ∂μ := by
    have hρ0 : 0 < ρ n := by positivity
    have hρr : ρ n ≤ r₀ := div_le_self hr₀.le (one_le_pow₀ one_le_two)
    exact lintegral_ring_le μ hδm hδs htri hmid m hs hc hρ0 hρr hball hKm hKs
      (fun x ↦ hK x _ hρ0 hρr) hg
  -- sum over the dyadic rings
  have hsum : ∀ H : ℕ → X × X → ℝ≥0∞, (∀ n, Measurable (H n)) →
      ∫⁻ x, ∫⁻ y, ∑' n, H n (x, y) ∂μ ∂μ = ∑' n, ∫⁻ x, ∫⁻ y, H n (x, y) ∂μ ∂μ := by
    intro H hH
    rw [← lintegral_tsum fun n ↦ ((hH n).lintegral_prod_right').aemeasurable]
    exact lintegral_congr fun x ↦ lintegral_tsum fun n ↦
      ((hH n).comp measurable_prodMk_left).aemeasurable
  -- the rings cover `0 < δ < 2 r₀`
  have hL : ∫⁻ x, ∫⁻ y in {y | δ x y < 2 * r₀}, ‖g x - g y‖ₑ ^ 2 * K x y ∂μ ∂μ ≤
      ∫⁻ x, ∫⁻ y, ∑' n, F n (x, y) ∂μ ∂μ := by
    refine lintegral_mono fun x ↦ ?_
    have hδx : Measurable (δ x) := hδm2.comp measurable_prodMk_left
    rw [← lintegral_indicator (s := {y | δ x y < 2 * r₀})
      (measurableSet_lt hδx measurable_const)]
    refine lintegral_mono fun y ↦ ?_
    refine indicator_apply_le' (fun hy ↦ ?_) (fun _ ↦ zero_le)
    rcases (hδ0 x y).eq_or_lt with h0 | h0
    · simp [hδz x y h0.symm]
    · obtain ⟨n, hn1, hn2⟩ := exists_dyadic_annulus h0 hy
      refine le_trans (le_of_eq ?_) (_root_.le_tsum (fun k ↦ F k (x, y)) n)
      have hmem : (x, y) ∈ ringSet δ (ρ n) := ⟨hn1, hn2⟩
      simp only [hF, hw, indicator_of_mem hmem]
  have hR : ∫⁻ x, ∫⁻ y, ∑' n, G n (x, y) ∂μ ∂μ ≤
      3 * ∫⁻ x, ∫⁻ y in {y | δ x y < 3 / 2 * r₀},
        ‖g x - g y‖ₑ ^ 2 / ENNReal.ofReal (δ x y ^ p) ∂μ ∂μ :=
    lintegral_tsum_annuli_le μ hδm hr₀ hquot
  calc ∫⁻ x, ∫⁻ y in {y | δ x y < 2 * r₀}, ‖g x - g y‖ₑ ^ 2 * K x y ∂μ ∂μ
      ≤ ∑' n, ∫⁻ x, ∫⁻ y, F n (x, y) ∂μ ∂μ := hL.trans_eq (hsum _ hFm)
    _ ≤ ∑' n, ENNReal.ofReal C₁ * Λ * ∫⁻ x, ∫⁻ y, G n (x, y) ∂μ ∂μ := tsum_le_tsum hring
    _ = ENNReal.ofReal C₁ * Λ * ∫⁻ x, ∫⁻ y, ∑' n, G n (x, y) ∂μ ∂μ := by
        rw [ENNReal.tsum_mul_left, hsum _ hGm]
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

/-- The integral of the kernel `1 / (sin^{d+1}(θ/2) cos^{d-1}(θ/2))` over a dyadic ring. -/
private lemma exists_lintegral_ring_kernel_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (x : Sph d) (r : ℝ), 0 < r →
      ∫⁻ y in {y | r ≤ geoDist x y ∧ geoDist x y < 2 * r}, (ENNReal.ofReal
        (Real.sin (geoDist x y / 2) ^ (d + 1) *
          Real.cos (geoDist x y / 2) ^ (d - 1)))⁻¹ ∂normSphereMeasure d ≤
        ENNReal.ofReal (Λ / r) := by
  set κ : ℝ := sphereArea (d - 1) / sphereArea d
  have hκ0 : 0 < κ := div_pos (sphereArea_pos _) (sphereArea_pos _)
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

/-- Two points of `𝕊^d`, `d ≥ 1`, have a midpoint for the geodesic distance. -/
private lemma exists_geoDist_midpoint {d : ℕ} (hd : 1 ≤ d) (x y : Sph d) :
    ∃ z, geoDist x z = geoDist x y / 2 ∧ geoDist z y = geoDist x y / 2 := by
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

/-- Almost no point of `𝕊^d` is the antipode of a given one. -/
private lemma ae_geoDist_lt_pi {d : ℕ} (hd : 1 ≤ d) (x : Sph d) :
    ∀ᵐ y ∂normSphereMeasure d, geoDist x y < Real.pi := by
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
  refine lt_of_le_of_ne (geoDist_le_pi x y) fun h ↦ ?_
  rw [geoDist_comm] at h
  simp [h] at hy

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
  obtain ⟨c, C₀, hc, -, hcap⟩ := exists_normSphereMeasure_cap_bounds hd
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
    have key := h214 (Sph d) (normSphereMeasure d) geoDist hδm geoDist_nonneg
      (fun _ _ ↦ geoDist_eq_zero_iff.1) geoDist_comm geoDist_triangle
      (exists_geoDist_midpoint hd) (Real.pi / 2) (by positivity)
      (fun x r hr hr2 ↦ (ENNReal.ofReal_le_ofReal
        (hcap x r hr (hr2.trans (by linarith [Real.pi_le_four]))).1).trans_eq
          ofReal_measureReal) K (ENNReal.ofReal Λ) hKm
      (fun x y ↦ by simp only [hK, geoDist_comm x y])
      (fun x r hr _ ↦ by
        refine (hring x r hr).trans_eq ?_
        rw [← ENNReal.ofReal_mul hΛ, show -(2 * (1 / 2 : ℝ)) = -1 by ring, Real.rpow_neg_one,
          div_eq_mul_inv]) g hg
    have hae (x : Sph d) : ∀ᵐ y ∂normSphereMeasure d, geoDist x y < 2 * (Real.pi / 2) := by
      rw [mul_div_cancel₀ _ two_ne_zero]
      exact ae_geoDist_lt_pi hd x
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
