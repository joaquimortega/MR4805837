/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Kernels
public import AnalysisToolkit.Determinantal.LinearStatistic
public import TauCeti.Probability.Determinantal.SecondMoment
public import TauCeti.MeasureTheory.Integral.Bind

/-!
# The variance of a linear statistic, formula (2)

For the processes with `n` points it comes from AnalysisToolkit. For the infinite processes it is
proved here from the second factorial moments, first for `f ∈ L¹ ∩ L²` and then, for the centred
linear statistic, for `f ∈ L²`.

## Implementation notes

The second moments of an infinite process are those of one measure on `X × X`, `momentTwo`:
the random point measure is made an s-finite kernel `κ` (`pointKernel`), and
`(κ ×ₖ κ) ∘ₘ P = momentTwo μ K`, checked on rectangles with bounded sides. So the signed
integrals need no splitting into positive and negative parts. In `IsCentredStat.evariance_eq` the
continuity of the quadratic form is the triangle inequality for the `L²(μ ⊗ μ)` norm of
`(g x - g y) ‖K x y‖` (`tendsto_varianceForm`).

## References

M. Levi, J. Marzo, J. Ortega-Cerdà, *Linear statistics of determinantal point processes and norm
representations*, formula (2); see item 1.10 of `NOTEBOOK.md`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal
open ProbabilityTheory

namespace LinearStatistics

/-- The variance written as an integral for `μ ⊗ μ` is the quadratic form `varianceForm`. -/
private theorem ofReal_half_integral_eq_varianceForm {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {K : X → X → ℂ} (hK : IsProjectionKernel μ K) {f : X → ℝ}
    (hf : Measurable f)
    (hi : Integrable (fun p : X × X ↦ (f p.1 - f p.2) ^ 2 * ‖K p.1 p.2‖ ^ 2) (μ.prod μ)) :
    ENNReal.ofReal (1 / 2 * ∫ p : X × X, (f p.1 - f p.2) ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂μ.prod μ) =
      varianceForm μ K f := by
  have hKm : Measurable fun p : X × X ↦ K p.1 p.2 := hK.measurable
  rw [ENNReal.ofReal_mul (by norm_num),
    ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun p ↦ by positivity), varianceForm,
    lintegral_prod _ (by fun_prop)]
  congr 1
  · rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  · refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _), ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ← Real.norm_eq_abs, ofReal_norm,
      ofReal_norm]

/-- Formula (2) for a process with `n` points. -/
theorem evariance_linStat_dppMeasure {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {K : X → X → ℂ} {n : ℕ} (hK : IsProjectionKernel μ K)
    (hn : HasTrace μ K n) {f : X → ℝ} (hf : Measurable f)
    (hf2 : Integrable (fun x ↦ (K x x).re * f x ^ 2) μ) :
    evariance (linStat f) (dppMeasure μ K n) = varianceForm μ K f := by
  have := isProbabilityMeasure_dppMeasure hK hn
  have hi := hK.integrable_norm_sub_sq hf.aestronglyMeasurable (by simpa using hf2)
  have hi' : Integrable (fun p : X × X ↦ (f p.1 - f p.2) ^ 2 * ‖K p.1 p.2‖ ^ 2) (μ.prod μ) := by
    simpa using hi
  obtain ⟨h1, h2⟩ := variance_linStat_dppMeasure hK hn hf.aestronglyMeasurable hi'
  rw [← h1.ofReal_variance_eq, h2, ofReal_half_integral_eq_varianceForm hK hf hi']

/-- The quadratic form of a projection kernel with bounded diagonal is bounded in `L²`. -/
theorem varianceForm_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {K : X → X → ℂ} (hK : IsProjectionKernel μ K) {C : ℝ} (hC : ∀ x, (K x x).re ≤ C) {f : X → ℝ}
    (hf : Measurable f) :
    varianceForm μ K f ≤ 2 * ENNReal.ofReal C * eLpNorm f 2 μ ^ 2 := by
  have hKm : Measurable fun p : X × X ↦ K p.1 p.2 := hK.measurable
  have hrow (x : X) : ∫⁻ y, ‖K x y‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal C := by
    have h : ∫⁻ y, ‖K x y‖ₑ ^ 2 ∂μ = ENNReal.ofReal (K x x).re := by
      rw [← hK.integral_norm_sq x, ofReal_integral_eq_lintegral_ofReal
        (hK.integrable_norm_sq_apply x) (.of_forall fun y ↦ by positivity)]
      exact lintegral_congr fun y ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact h ▸ ENNReal.ofReal_le_ofReal (hC x)
  have hsymm (x y : X) : ‖K x y‖ₑ = ‖K y x‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, hK.norm_apply_comm]
  have hint : ∫⁻ x, ∫⁻ y, ‖f x‖ₑ ^ 2 * ‖K x y‖ₑ ^ 2 ∂μ ∂μ
      ≤ ENNReal.ofReal C * eLpNorm f 2 μ ^ 2 := by
    have h2 : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
      simpa using eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 2) two_ne_zero
        hf.aestronglyMeasurable
    rw [h2, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun x ↦ ?_
    rw [lintegral_const_mul _ (by fun_prop), mul_comm (ENNReal.ofReal C)]
    gcongr
    exact hrow x
  have hint' : ∫⁻ x, ∫⁻ y, ‖f y‖ₑ ^ 2 * ‖K x y‖ₑ ^ 2 ∂μ ∂μ
      ≤ ENNReal.ofReal C * eLpNorm f 2 μ ^ 2 := by
    rw [lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))]
    simp_rw [fun x y : X ↦ hsymm y x]
    exact hint
  have hpt (a b : ℝ) : ‖a - b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
    have h : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      rw [← mul_add]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans add_sq_le
    have h' := ENNReal.ofReal_le_ofReal h
    rwa [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ofReal_norm, ofReal_norm, ENNReal.ofReal_ofNat] at h'
  have hsum : ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ 2 * ‖K x y‖ₑ ^ 2 ∂μ ∂μ
      ≤ 2 * (∫⁻ x, ∫⁻ y, ‖f x‖ₑ ^ 2 * ‖K x y‖ₑ ^ 2 ∂μ ∂μ)
        + 2 * ∫⁻ x, ∫⁻ y, ‖f y‖ₑ ^ 2 * ‖K x y‖ₑ ^ 2 ∂μ ∂μ := by
    have h1 : Measurable fun x ↦ ∫⁻ y, ‖f x‖ₑ ^ 2 * ‖K x y‖ₑ ^ 2 ∂μ :=
      Measurable.lintegral_prod_right' (ν := μ)
        (f := fun p : X × X ↦ ‖f p.1‖ₑ ^ 2 * ‖K p.1 p.2‖ₑ ^ 2) (by fun_prop)
    rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      ← lintegral_add_left (h1.const_mul _)]
    refine lintegral_mono fun x ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← lintegral_add_left (by fun_prop)]
    refine lintegral_mono fun y ↦ ?_
    rw [← mul_assoc, ← mul_assoc, ← add_mul]
    gcongr
    exact hpt _ _
  calc varianceForm μ K f
      ≤ 2⁻¹ * (2 * (ENNReal.ofReal C * eLpNorm f 2 μ ^ 2)
          + 2 * (ENNReal.ofReal C * eLpNorm f 2 μ ^ 2)) := by
        unfold varianceForm
        gcongr
        exact hsum.trans (by gcongr)
    _ = 2 * ENNReal.ofReal C * eLpNorm f 2 μ ^ 2 := by
        rw [← mul_add, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
          one_mul, mul_assoc, two_mul]

/-- For a characteristic function `|f(x) - f(y)|² = |f(x) - f(y)|`. -/
theorem varianceForm_indicator {X : Type*} [MeasurableSpace X] (μ : Measure X) (K : X → X → ℂ)
    (A : Set X) :
    varianceForm μ K (A.indicator 1) = 2⁻¹ * ∫⁻ x, ∫⁻ y,
      ‖A.indicator (1 : X → ℝ) x - A.indicator (1 : X → ℝ) y‖ₑ * ‖K x y‖ₑ ^ 2 ∂μ ∂μ := by
  unfold varianceForm
  congr 1
  refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
  congr 1
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy]

/-- The quadratic form of a projection kernel with bounded diagonal is continuous for the
convergence in `L²(μ)`. -/
private theorem tendsto_varianceForm {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {K : X → X → ℂ} (hK : IsProjectionKernel μ K) {C : ℝ} (hC : ∀ x, (K x x).re ≤ C)
    {u : ℕ → X → ℝ} {f : X → ℝ} (hum : ∀ k, Measurable (u k)) (hf : Measurable f)
    (hf2 : MemLp f 2 μ) (hlim : Tendsto (fun k ↦ eLpNorm (u k - f) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ varianceForm μ K (u k)) atTop (𝓝 (varianceForm μ K f)) := by
  -- the quadratic form is the square of an `L²(μ ⊗ μ)` norm
  set D : (X → ℝ) → X × X → ℝ := fun g p ↦ (g p.1 - g p.2) * ‖K p.1 p.2‖ with hD
  have hKm : Measurable fun p : X × X ↦ K p.1 p.2 := hK.measurable
  have hDm {g : X → ℝ} (hg : Measurable g) : Measurable (D g) :=
    ((hg.comp measurable_fst).sub (hg.comp measurable_snd)).mul hKm.norm
  have hDV {g : X → ℝ} (hg : Measurable g) :
      varianceForm μ K g = 2⁻¹ * eLpNorm (D g) 2 (μ.prod μ) ^ 2 := by
    have h2 := eLpNorm_nnreal_pow_eq_lintegral (μ := μ.prod μ) (p := 2) (f := D g) two_ne_zero
      (hDm hg).aestronglyMeasurable
    simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_ofNat] at h2
    have hmeas : Measurable fun p : X × X ↦ ‖D g p‖ₑ ^ 2 := (hDm hg).eNorm.pow_const _
    rw [h2, varianceForm, lintegral_prod _ hmeas.aemeasurable]
    simp only [hD, eNorm_mul, eNorm_norm, mul_pow]
  have hDfin : eLpNorm (D f) 2 (μ.prod μ) ≠ ⊤ := by
    intro htop
    have hle := varianceForm_le hK hC hf
    rw [hDV hf, htop, ENNReal.top_pow two_ne_zero,
      ENNReal.mul_top (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top), top_le_iff] at hle
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.pow_ne_top hf2.eLpNorm_ne_top) hle
  have hDe : Tendsto (fun k ↦ eLpNorm (D (u k - f)) 2 (μ.prod μ)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ eLpNorm (D (u k - f)) 2 (μ.prod μ) ^ 2) atTop (𝓝 0) := by
      have hb : Tendsto (fun k ↦ 2 * (2 * ENNReal.ofReal C * eLpNorm (u k - f) 2 μ ^ 2)) atTop
          (𝓝 (2 * (2 * ENNReal.ofReal C * 0 ^ 2))) := by
        refine ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul
          (ENNReal.Tendsto.pow (n := 2) hlim) (.inr ?_)) (.inr ENNReal.ofNat_ne_top)
        exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hb
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ ↦ zero_le)
        fun k ↦ ?_
      have hm := (hum k).sub hf
      have hle := mul_le_mul_right (varianceForm_le hK hC hm) 2
      rwa [hDV hm, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
        one_mul] at hle
    have hroot (a : ℝ≥0∞) : (a ^ 2) ^ (2⁻¹ : ℝ) = a := by
      exact_mod_cast ENNReal.pow_rpow_inv_natCast two_ne_zero a
    have h1 := hsq.ennrpow_const (2⁻¹ : ℝ)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h1
    simpa only [hroot] using h1
  have hDlim : Tendsto (fun k ↦ eLpNorm (D (u k)) 2 (μ.prod μ)) atTop
      (𝓝 (eLpNorm (D f) 2 (μ.prod μ))) := by
    have hlow := ENNReal.Tendsto.sub (tendsto_const_nhds (x := eLpNorm (D f) 2 (μ.prod μ))) hDe
      (.inl hDfin)
    have hup := (tendsto_const_nhds (x := eLpNorm (D f) 2 (μ.prod μ))).add hDe
    rw [tsub_zero] at hlow
    rw [add_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun k ↦ ?_) fun k ↦ ?_
    · refine tsub_le_iff_right.2 ?_
      have heq : D f = D (u k) - D (u k - f) := by
        funext p
        simp only [hD, Pi.sub_apply]
        ring
      rw [heq]
      exact eLpNorm_sub_le one_le_two
    · have heq : D (u k) = D f + D (u k - f) := by
        funext p
        simp only [hD, Pi.add_apply, Pi.sub_apply]
        ring
      rw [heq]
      exact eLpNorm_add_le one_le_two
  have ht := ENNReal.Tendsto.const_mul (a := 2⁻¹) (ENNReal.Tendsto.pow (n := 2) hDlim)
    (.inr (ENNReal.inv_ne_top.2 two_ne_zero))
  rw [← hDV hf] at ht
  exact ht.congr fun k ↦ (hDV (hum k)).symm

section Infinite

variable {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω} [TopologicalSpace X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ] {N : Ω → TauCeti.PointMeasure X}
  {K : X → X → ℂ}

/-- A measurable random point measure, as a kernel. -/
private def pointKernel (N : Ω → TauCeti.PointMeasure X) (hN : Measurable N) : Kernel Ω X :=
  ⟨fun ω ↦ (N ω : Measure X), TauCeti.PointMeasure.measurable_toMeasure.comp hN⟩

private theorem isSFiniteKernel_pointKernel (hN : Measurable N) :
    IsSFiniteKernel (pointKernel N hN) := by
  set D : ℕ → Set X := disjointed (compactCovering X)
  have hDm (n : ℕ) : MeasurableSet (D n) :=
    MeasurableSet.disjointed (fun k ↦ (isCompact_compactCovering X k).measurableSet) n
  have hE (p : ℕ × ℕ) : MeasurableSet {ω | (N ω).count (D p.1) = (p.2 : ℕ∞)} :=
    ((TauCeti.PointMeasure.measurable_count (hDm p.1)).comp hN) (measurableSet_singleton _)
  classical
  set η : ℕ × ℕ → Kernel Ω X := fun p ↦
    Kernel.piecewise (hE p) ((pointKernel N hN).restrict (hDm p.1)) 0 with hη
  have happ (p : ℕ × ℕ) (ω : Ω) : η p ω =
      if (N ω).count (D p.1) = (p.2 : ℕ∞) then (N ω : Measure X).restrict (D p.1) else 0 := by
    simp only [hη, Kernel.piecewise_apply, mem_ofPred_eq, Kernel.restrict_apply, zero_apply]
    rfl
  have hfin (p : ℕ × ℕ) : IsFiniteKernel (η p) := by
    refine ⟨⟨p.2, ENNReal.natCast_lt_top _, fun ω ↦ ?_⟩⟩
    rw [happ]
    split_ifs with h
    · rw [Measure.restrict_apply_univ, ← TauCeti.PointMeasure.coe_count, h]
      simp
    · simp
  have hsum : pointKernel N hN = Kernel.sum η := by
    refine Kernel.ext fun ω ↦ Measure.ext fun s hs ↦ ?_
    rw [Kernel.sum_apply' _ _ hs, tsum_prod']
    have h1 (n : ℕ) : ∑' m : ℕ, η (n, m) ω s = (N ω : Measure X) (s ∩ D n) := by
      have hlt : (N ω).count (D n) ≠ ⊤ := by
        refine ((N ω).count_lt_top ?_).ne
        exact (isCompact_compactCovering X n).of_isClosed_subset isClosed_closure
          (closure_minimal (disjointed_subset _ n) (isCompact_compactCovering X n).isClosed)
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hlt
      rw [tsum_eq_single k]
      · rw [happ, ite_eq_left hk.symm, Measure.restrict_apply hs]
      · intro m hm
        rw [happ, ite_eq_right, FunLike.coe_zero, Pi.zero_apply]
        rw [← hk]
        exact fun h ↦ hm (ENat.natCast_inj.1 h).symm
    simp_rw [h1]
    rw [← measure_iUnion (fun i j h ↦ (disjoint_disjointed _ h).mono inter_subset_right
        inter_subset_right) (fun n ↦ hs.inter (hDm n)), ← inter_iUnion, iUnion_disjointed,
      iUnion_compactCovering, inter_univ]
    rfl
  rw [hsum]
  have := hfin
  infer_instance

/-- The second moment measure of a determinantal process: the two-point density off the diagonal
and the intensity on it. -/
private def momentTwo (μ : Measure X) (K : X → X → ℂ) : Measure (X × X) :=
  (μ.prod μ).withDensity (fun p ↦ ENNReal.ofReal (intensityTwo K p)) +
    (μ.withDensity fun x ↦ ENNReal.ofReal (K x x).re).map fun x ↦ (x, x)

omit [LocallyCompactSpace X] [T2Space X] [BorelSpace X] in
private theorem momentTwo_prod (hK : IsProjectionKernel μ K) {B B' : Set X}
    (hB : MeasurableSet B) (hB' : MeasurableSet B') :
    momentTwo μ K (B ×ˢ B') =
      (∫⁻ x in B, ∫⁻ y in B', ENNReal.ofReal (intensityTwo K (x, y)) ∂μ ∂μ) +
        ∫⁻ x in B ∩ B', ENNReal.ofReal (K x x).re ∂μ := by
  have hm := measurable_intensityTwo hK
  rw [momentTwo, add_apply, withDensity_apply _ (hB.prod hB'),
    Measure.map_apply (by fun_prop : Measurable fun x : X ↦ (x, x)) (hB.prod hB'),
    ← Measure.prod_restrict, lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  have h : (fun x : X ↦ (x, x)) ⁻¹' (B ×ˢ B') = B ∩ B' := rfl
  rw [h, withDensity_apply _ (hB.inter hB')]

/-- The measurable sets with compact closure generate the σ-algebra of a σ-compact Hausdorff
space. -/
private theorem generateFrom_measurableSet_isCompact_closure :
    MeasurableSpace.generateFrom {B : Set X | MeasurableSet B ∧ IsCompact (closure B)} =
      ‹MeasurableSpace X› := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun B hB ↦ hB.1) fun s hs ↦ ?_
  have hs' : s = ⋃ n, s ∩ compactCovering X n := by
    rw [← inter_iUnion, iUnion_compactCovering, inter_univ]
  rw [hs']
  refine MeasurableSet.iUnion fun n ↦ MeasurableSpace.measurableSet_generateFrom ?_
  exact ⟨hs.inter (isCompact_compactCovering X n).measurableSet,
    (isCompact_compactCovering X n).of_isClosed_subset isClosed_closure
      (closure_minimal inter_subset_right (isCompact_compactCovering X n).isClosed)⟩

omit [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X]
  [BorelSpace X] in
/-- Expansion of `𝔼 ν(B₁ ∪ D) ν(B₂ ∪ D)` for a random measure `ν`, with `B₁`, `B₂` disjoint from
`D`. -/
private theorem lintegral_measure_union_mul_union {ν : Ω → Measure X}
    (hν : ∀ A : Set X, MeasurableSet A → Measurable fun ω ↦ ν ω A) {B₁ B₂ D : Set X}
    (h1 : MeasurableSet B₁) (h2 : MeasurableSet B₂) (hD : MeasurableSet D)
    (hd1 : Disjoint B₁ D) (hd2 : Disjoint B₂ D) :
    ∫⁻ ω, ν ω (B₁ ∪ D) * ν ω (B₂ ∪ D) ∂P =
      (∫⁻ ω, ν ω B₁ * ν ω B₂ ∂P) + (∫⁻ ω, ν ω B₁ * ν ω D ∂P) +
        (∫⁻ ω, ν ω D * ν ω B₂ ∂P) + ∫⁻ ω, ν ω D * ν ω D ∂P := by
  have hexp (ω : Ω) : ν ω (B₁ ∪ D) * ν ω (B₂ ∪ D)
      = ν ω B₁ * ν ω B₂ + ν ω B₁ * ν ω D + ν ω D * ν ω B₂ + ν ω D * ν ω D := by
    rw [measure_union hd1 hD, measure_union hd2 hD]
    ring
  have m1 : Measurable fun ω ↦ ν ω B₁ * ν ω B₂ := (hν _ h1).mul (hν _ h2)
  have m2 : Measurable fun ω ↦ ν ω B₁ * ν ω D := (hν _ h1).mul (hν _ hD)
  have m3 : Measurable fun ω ↦ ν ω D * ν ω B₂ := (hν _ hD).mul (hν _ h2)
  have m12 : Measurable fun ω ↦ ν ω B₁ * ν ω B₂ + ν ω B₁ * ν ω D := m1.add m2
  have m123 : Measurable fun ω ↦ ν ω B₁ * ν ω B₂ + ν ω B₁ * ν ω D + ν ω D * ν ω B₂ :=
    m12.add m3
  simp_rw [hexp]
  rw [lintegral_add_left m123, lintegral_add_left m12, lintegral_add_left m1]

omit [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X]
  [BorelSpace X] [IsLocallyFiniteMeasure μ] in
/-- The integral on `(B₁ ∪ D) × (B₂ ∪ D)`, with `B₁`, `B₂` disjoint from `D`, is the sum of the
integrals on four rectangles. -/
private theorem setLIntegral_setLIntegral_union [SFinite μ] {q : X × X → ℝ≥0∞} (hq : Measurable q)
    {B₁ B₂ D : Set X} (hD : MeasurableSet D) (hd1 : Disjoint B₁ D) (hd2 : Disjoint B₂ D) :
    ∫⁻ x in B₁ ∪ D, ∫⁻ y in B₂ ∪ D, q (x, y) ∂μ ∂μ =
      (∫⁻ x in B₁, ∫⁻ y in B₂, q (x, y) ∂μ ∂μ) + (∫⁻ x in B₁, ∫⁻ y in D, q (x, y) ∂μ ∂μ) +
        (∫⁻ x in D, ∫⁻ y in B₂, q (x, y) ∂μ ∂μ) + ∫⁻ x in D, ∫⁻ y in D, q (x, y) ∂μ ∂μ := by
  have hin (A : Set X) : Measurable fun x ↦ ∫⁻ y in A, q (x, y) ∂μ := hq.lintegral_prod_right'
  have hsplit (x : X) : ∫⁻ y in B₂ ∪ D, q (x, y) ∂μ
      = (∫⁻ y in B₂, q (x, y) ∂μ) + ∫⁻ y in D, q (x, y) ∂μ := lintegral_union hD hd2
  simp_rw [hsplit]
  rw [lintegral_union hD hd1, lintegral_add_left (hin _), lintegral_add_left (hin _), ← add_assoc]

omit [LocallyCompactSpace X] [T2Space X] [BorelSpace X] in
/-- The second moment measure of the random point measure and `momentTwo` agree on the rectangles
with bounded sides. -/
private theorem comp_prod_pointKernel_apply_prod (h : TauCeti.IsDeterminantal P N K μ)
    (hK : IsProjectionKernel μ K) [IsSFiniteKernel (pointKernel N h.measurable)]
    {B B' : Set X} (hB : MeasurableSet B) (hBc : IsCompact (closure B)) (hB' : MeasurableSet B')
    (hB'c : IsCompact (closure B')) :
    ((pointKernel N h.measurable ×ₖ pointKernel N h.measurable) ∘ₘ P) (B ×ˢ B') =
      momentTwo μ K (B ×ˢ B') := by
  set κ := pointKernel N h.measurable
  set D := B ∩ B' with hDdef
  have hD : MeasurableSet D := hB.inter hB'
  have hDc : IsCompact (closure D) :=
    hBc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  have h1 : MeasurableSet (B \ D) := hB.diff hD
  have h1c : IsCompact (closure (B \ D)) :=
    hBc.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  have h2 : MeasurableSet (B' \ D) := hB'.diff hD
  have h2c : IsCompact (closure (B' \ D)) :=
    hB'c.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  have hBD : B = B \ D ∪ D := (sdiff_union_of_subset inter_subset_left).symm
  have hB'D : B' = B' \ D ∪ D := (sdiff_union_of_subset inter_subset_right).symm
  have hd1 : Disjoint (B \ D) D := disjoint_sdiff_left
  have hd2 : Disjoint (B' \ D) D := disjoint_sdiff_left
  have hd12 : Disjoint (B \ D) (B' \ D) :=
    disjoint_left.2 fun x hx hx' ↦ hx.2 ⟨hx.1, hx'.1⟩
  have hcm (A : Set X) (hA : MeasurableSet A) : Measurable fun ω ↦ (N ω : Measure X) A :=
    (Measure.measurable_coe hA).comp
      (TauCeti.PointMeasure.measurable_toMeasure.comp h.measurable)
  have hcnt (A : Set X) (ω : Ω) : (N ω : Measure X) A = ((N ω).count A : ℝ≥0∞) :=
    (TauCeti.PointMeasure.coe_count _ _).symm
  have hq (x y : X) : ENNReal.ofReal (RCLike.re (K x x * K y y - K x y * K y x))
      = ENNReal.ofReal (intensityTwo K (x, y)) := by
    congr 1
    rw [← hK.conj_apply x y, Complex.mul_conj, ← hK.ofReal_re_apply_self x,
      ← hK.ofReal_re_apply_self y, intensityTwo, Complex.sq_norm]
    simp
  -- disjoint sides: the second factorial moment
  have hmix {A A' : Set X} (hA : MeasurableSet A) (hAc : IsCompact (closure A))
      (hA' : MeasurableSet A') (hA'c : IsCompact (closure A')) (hd : Disjoint A A') :
      ∫⁻ ω, (N ω : Measure X) A * (N ω : Measure X) A' ∂P
        = ∫⁻ x in A, ∫⁻ y in A', ENNReal.ofReal (intensityTwo K (x, y)) ∂μ ∂μ := by
    simp_rw [hcnt, ← hq]
    exact h.lintegral_count_mul_count hA hAc hA' hA'c hd
  -- the same side: the intensity is added
  have hsq : ∫⁻ ω, (N ω : Measure X) D * (N ω : Measure X) D ∂P
      = (∫⁻ x in D, ENNReal.ofReal (K x x).re ∂μ)
        + ∫⁻ x in D, ∫⁻ y in D, ENNReal.ofReal (intensityTwo K (x, y)) ∂μ ∂μ := by
    simp_rw [← sq, hcnt, ← hq]
    exact h.lintegral_count_sq hD hDc
  have hL : ((κ ×ₖ κ) ∘ₘ P) (B ×ˢ B')
      = ∫⁻ ω, (N ω : Measure X) B * (N ω : Measure X) B' ∂P := by
    rw [Measure.bind_apply (hB.prod hB') (Kernel.aemeasurable _)]
    exact lintegral_congr fun ω ↦ Kernel.prod_apply_prod
  have hsplit : ∫⁻ x in B, ∫⁻ y in B', ENNReal.ofReal (intensityTwo K (x, y)) ∂μ ∂μ
      = (∫⁻ x in B \ D, ∫⁻ y in B' \ D, ENNReal.ofReal (intensityTwo K (x, y)) ∂μ ∂μ)
        + (∫⁻ x in B \ D, ∫⁻ y in D, ENNReal.ofReal (intensityTwo K (x, y)) ∂μ ∂μ)
        + (∫⁻ x in D, ∫⁻ y in B' \ D, ENNReal.ofReal (intensityTwo K (x, y)) ∂μ ∂μ)
        + ∫⁻ x in D, ∫⁻ y in D, ENNReal.ofReal (intensityTwo K (x, y)) ∂μ ∂μ := by
    conv_lhs => rw [hBD, hB'D]
    exact setLIntegral_setLIntegral_union (measurable_intensityTwo hK).ennreal_ofReal hD hd1 hd2
  have hprod : ∫⁻ ω, (N ω : Measure X) B * (N ω : Measure X) B' ∂P
      = (∫⁻ ω, (N ω : Measure X) (B \ D) * (N ω : Measure X) (B' \ D) ∂P)
        + (∫⁻ ω, (N ω : Measure X) (B \ D) * (N ω : Measure X) D ∂P)
        + (∫⁻ ω, (N ω : Measure X) D * (N ω : Measure X) (B' \ D) ∂P)
        + ∫⁻ ω, (N ω : Measure X) D * (N ω : Measure X) D ∂P := by
    conv_lhs => rw [hBD, hB'D]
    exact lintegral_measure_union_mul_union (ν := fun ω ↦ (N ω : Measure X)) hcm h1 h2 hD hd1 hd2
  rw [hL, momentTwo_prod hK hB hB', hsplit, ← hDdef, hprod, hmix h1 h1c h2 h2c hd12,
    hmix h1 h1c hD hDc hd1, hmix hD hDc h2 h2c hd2.symm, hsq]
  ring

omit [LocallyCompactSpace X] in
/-- `momentTwo` is finite on the squares of compact sets. -/
private theorem momentTwo_prod_self_ne_top (hK : IsProjectionKernel μ K) {C : ℝ}
    (hC : ∀ x, (K x x).re ≤ C) {A : Set X} (hA : IsCompact A) : momentTwo μ K (A ×ˢ A) ≠ ⊤ := by
  have hμ : μ A ≠ ⊤ := hA.measure_lt_top.ne
  have hρ (x : X) : ENNReal.ofReal (K x x).re ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal (hC x)
  have hQ (x y : X) : ENNReal.ofReal (intensityTwo K (x, y))
      ≤ ENNReal.ofReal C * ENNReal.ofReal C := by
    refine (ENNReal.ofReal_le_ofReal (sub_le_self _ (sq_nonneg _))).trans ?_
    rw [ENNReal.ofReal_mul (hK.re_apply_self_nonneg _)]
    exact mul_le_mul' (hρ _) (hρ _)
  rw [momentTwo_prod hK hA.measurableSet hA.measurableSet]
  refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
  · refine ne_top_of_le_ne_top ?_ (lintegral_mono fun x ↦ lintegral_mono fun y ↦ hQ x y)
    simp_rw [setLIntegral_const]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hμ) hμ
  · refine ne_top_of_le_ne_top ?_ (lintegral_mono hρ)
    rw [setLIntegral_const, inter_self]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ

/-- The second moment measure of the random point measure is `momentTwo`. -/
private theorem comp_prod_pointKernel (h : TauCeti.IsDeterminantal P N K μ)
    (hK : IsProjectionKernel μ K) {C : ℝ} (hC : ∀ x, (K x x).re ≤ C)
    [IsSFiniteKernel (pointKernel N h.measurable)] :
    (pointKernel N h.measurable ×ₖ pointKernel N h.measurable) ∘ₘ P = momentTwo μ K := by
  set W : Set (Set X) := {B | MeasurableSet B ∧ IsCompact (closure B)}
  have hcc (n : ℕ) : compactCovering X n ∈ W :=
    ⟨(isCompact_compactCovering X n).measurableSet, by
      rw [(isCompact_compactCovering X n).isClosed.closure_eq]
      exact isCompact_compactCovering X n⟩
  have hinter : ∀ B ∈ W, ∀ B' ∈ W, B ∩ B' ∈ W := fun B hB B' hB' ↦
    ⟨hB.1.inter hB'.1, hB.2.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)⟩
  have hspan : IsCountablySpanning W :=
    ⟨compactCovering X, hcc, iUnion_compactCovering X⟩
  have hgen : MeasurableSpace.generateFrom W = ‹MeasurableSpace X› :=
    generateFrom_measurableSet_isCompact_closure
  have hrect : ∀ B ∈ W, ∀ B' ∈ W,
      ((pointKernel N h.measurable ×ₖ pointKernel N h.measurable) ∘ₘ P) (B ×ˢ B') =
        momentTwo μ K (B ×ˢ B') := fun B hB B' hB' ↦
    comp_prod_pointKernel_apply_prod h hK hB.1 hB.2 hB'.1 hB'.2
  refine Measure.ext_of_generateFrom_of_iUnion (image2 (· ×ˢ ·) W W)
    (fun n ↦ compactCovering X n ×ˢ compactCovering X n)
    (generateFrom_eq_prod hgen hgen hspan hspan).symm ?_ ?_
    (fun n ↦ mem_image2_of_mem (hcc n) (hcc n)) (fun n ↦ ?_) ?_
  · rintro _ ⟨B, hB, B', hB', rfl⟩ _ ⟨A, hA, A', hA', rfl⟩ -
    dsimp only
    rw [prod_inter_prod]
    exact mem_image2_of_mem (hinter B hB A hA) (hinter B' hB' A' hA')
  · exact iUnion_prod_of_monotone (fun _ _ hmn ↦ compactCovering_subset X hmn)
      (fun _ _ hmn ↦ compactCovering_subset X hmn) |>.trans (by
        rw [iUnion_compactCovering, univ_prod_univ])
  · rw [hrect _ (hcc n) _ (hcc n)]
    exact momentTwo_prod_self_ne_top hK hC (isCompact_compactCovering X n)
  · rintro _ ⟨B, hB, B', hB', rfl⟩
    exact hrect B hB B' hB'

omit [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X]
  [BorelSpace X] [IsLocallyFiniteMeasure μ] in
/-- The integral of `f ⊗ f` for the second moment measure of a determinantal process. -/
private theorem integral_momentTwo_mul (hK : IsProjectionKernel μ K) {C : ℝ}
    (hC : ∀ x, (K x x).re ≤ C) {f : X → ℝ} (hf : Measurable f) (hf1 : Integrable f μ)
    (hf2 : MemLp f 2 μ) :
    Integrable (fun p : X × X ↦ f p.1 * f p.2) (momentTwo μ K) ∧
      ∫ p, f p.1 * f p.2 ∂momentTwo μ K
        = (∫ p, intensityTwo K p * (f p.1 * f p.2) ∂μ.prod μ)
          + ∫ x, (K x x).re * f x ^ 2 ∂μ := by
  set ρ : X → ℝ := fun x ↦ (K x x).re
  have hρm : Measurable ρ := hK.measurable_re_apply_self
  have hρ0 (x : X) : 0 ≤ ρ x := hK.re_apply_self_nonneg x
  have hρC (x : X) : ‖ρ x‖ ≤ C := by
    rw [Real.norm_of_nonneg (hρ0 x)]
    exact hC x
  have hqm := measurable_intensityTwo hK
  have hρf2 : Integrable (fun x ↦ ρ x * f x ^ 2) μ :=
    hf2.integrable_sq.bdd_mul hρm.aestronglyMeasurable (.of_forall hρC)
  set F : X × X → ℝ := fun p ↦ f p.1 * f p.2 with hF
  have hFm : Measurable F := (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  have hFi : Integrable F (μ.prod μ) := hf1.mul_prod hf1
  have hqC (p : X × X) : ‖intensityTwo K p‖ ≤ C * C := by
    rw [Real.norm_of_nonneg (intensityTwo_nonneg hK p)]
    refine (sub_le_self _ (sq_nonneg _)).trans ?_
    exact mul_le_mul (hC _) (hC _) (hρ0 _) ((hρ0 p.1).trans (hC _))
  have hqF : Integrable (fun p ↦ intensityTwo K p * F p) (μ.prod μ) :=
    hFi.bdd_mul hqm.aestronglyMeasurable (.of_forall hqC)
  have hdm : Measurable fun x : X ↦ (x, x) := measurable_id.prodMk measurable_id
  have hρm' : Measurable fun x ↦ ENNReal.ofReal (ρ x) := hρm.ennreal_ofReal
  have hlt : ∀ᵐ x ∂μ, ENNReal.ofReal (ρ x) < ⊤ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hlt2 : ∀ᵐ p ∂μ.prod μ, ENNReal.ofReal (intensityTwo K p) < ⊤ :=
    .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hi1 : Integrable F ((μ.prod μ).withDensity fun p ↦
      ENNReal.ofReal (intensityTwo K p)) := by
    rw [integrable_withDensity_iff_integrable_smul' hqm.ennreal_ofReal hlt2]
    refine hqF.congr (.of_forall fun p ↦ ?_)
    simp only [ENNReal.toReal_ofReal (intensityTwo_nonneg hK p), smul_eq_mul]
  have hi2 : Integrable F ((μ.withDensity fun x ↦ ENNReal.ofReal (ρ x)).map fun x ↦ (x, x)) := by
    rw [integrable_map_measure hFm.aestronglyMeasurable hdm.aemeasurable,
      integrable_withDensity_iff_integrable_smul' hρm' hlt]
    refine hρf2.congr (.of_forall fun x ↦ ?_)
    simp only [ENNReal.toReal_ofReal (hρ0 x), smul_eq_mul, Function.comp_apply, hF, sq]
  have hFM : Integrable F (momentTwo μ K) := hi1.add_measure hi2
  refine ⟨hFM, ?_⟩
  rw [momentTwo, integral_add_measure hi1 hi2,
    integral_withDensity_eq_integral_toReal_smul hqm.ennreal_ofReal hlt2,
    integral_map hdm.aemeasurable hFm.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hρm' hlt]
  congr 1
  · exact integral_congr_ae (.of_forall fun p ↦ by
      simp only [ENNReal.toReal_ofReal (intensityTwo_nonneg hK p), smul_eq_mul, hF])
  · exact integral_congr_ae (.of_forall fun x ↦ by
      simp only [ENNReal.toReal_ofReal (hρ0 x), smul_eq_mul, hF, sq]
      rfl)

/-- The linear statistic of `f ∈ L¹ ∩ L²` is in `L²(P)`, and this is its second moment. -/
private theorem memLp_pointStat_and_integral_sq (h : TauCeti.IsDeterminantal P N K μ)
    (hK : IsProjectionKernel μ K) {C : ℝ} (hC : ∀ x, (K x x).re ≤ C) {f : X → ℝ}
    (hf : Measurable f) (hf1 : Integrable f μ) (hf2 : MemLp f 2 μ) :
    MemLp (pointStat N f) 2 P ∧
      ∫ ω, pointStat N f ω ^ 2 ∂P
        = (∫ p, intensityTwo K p * (f p.1 * f p.2) ∂μ.prod μ)
          + ∫ x, (K x x).re * f x ^ 2 ∂μ := by
  have := h.isProbabilityMeasure
  have := isSFiniteKernel_pointKernel (X := X) h.measurable
  set κ := pointKernel N h.measurable
  set F : X × X → ℝ := fun p ↦ f p.1 * f p.2 with hF
  have hFm : Measurable F := (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  obtain ⟨hFM, hval⟩ := integral_momentTwo_mul hK hC hf hf1 hf2
  have hM := comp_prod_pointKernel h hK hC
  have hFM' : Integrable F ((κ ×ₖ κ) ∘ₘ P) := by rwa [hM]
  -- the statistic and its square
  have hSm : StronglyMeasurable (pointStat N f) :=
    hf.stronglyMeasurable.integral_kernel (κ := κ)
  have hsq (ω : Ω) : pointStat N f ω ^ 2 = ∫ p, F p ∂(κ ×ₖ κ) ω := by
    rw [Kernel.prod_apply, hF, sq]
    exact (integral_prod_mul f f).symm
  have hS2 : Integrable (fun ω ↦ pointStat N f ω ^ 2) P := by
    refine Integrable.congr ?_ (.of_forall fun ω ↦ (hsq ω).symm)
    exact ((Measure.integrable_comp_iff hFM'.aestronglyMeasurable).1 hFM').2.mono'
      (hFm.stronglyMeasurable.integral_kernel (κ := κ ×ₖ κ)).aestronglyMeasurable
      (.of_forall fun ω ↦ norm_integral_le_integral_norm _)
  have hmem : MemLp (pointStat N f) 2 P :=
    (memLp_two_iff_integrable_sq hSm.aestronglyMeasurable).2 hS2
  refine ⟨hmem, ?_⟩
  simp_rw [hsq]
  rw [← Measure.integral_bind (Kernel.aemeasurable _) hFM', hM]
  exact hval

/-- The expectation of the linear statistic of `f ∈ L¹`. -/
private theorem integral_pointStat_eq (h : TauCeti.IsDeterminantal P N K μ)
    (hK : IsProjectionKernel μ K) {C : ℝ} (hC : ∀ x, (K x x).re ≤ C) {f : X → ℝ}
    (hf1 : Integrable f μ) : ∫ ω, pointStat N f ω ∂P = ∫ x, (K x x).re * f x ∂μ := by
  have := isSFiniteKernel_pointKernel (X := X) h.measurable
  set κ := pointKernel N h.measurable
  set ρ : X → ℝ := fun x ↦ (K x x).re
  have hρm : Measurable ρ := hK.measurable_re_apply_self
  have hρ0 (x : X) : 0 ≤ ρ x := hK.re_apply_self_nonneg x
  have hρf : Integrable (fun x ↦ ρ x * f x) μ :=
    hf1.bdd_mul (c := C) hρm.aestronglyMeasurable
      (.of_forall fun x ↦ (Real.norm_of_nonneg (hρ0 x)).le.trans (hC x))
  have hρm' : Measurable fun x ↦ ENNReal.ofReal (ρ x) := hρm.ennreal_ofReal
  have hlt : ∀ᵐ x ∂μ, ENNReal.ofReal (ρ x) < ⊤ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hκP : κ ∘ₘ P = μ.withDensity fun x ↦ ENNReal.ofReal (ρ x) := by
    have h' := h.intensity_eq_withDensity
    rwa [Measure.intensity_def] at h'
  have hfi : Integrable f (κ ∘ₘ P) := by
    rw [hκP, integrable_withDensity_iff_integrable_smul' hρm' hlt]
    refine hρf.congr (.of_forall fun x ↦ ?_)
    simp only [ENNReal.toReal_ofReal (hρ0 x), smul_eq_mul]
  change ∫ ω, ∫ x, f x ∂κ ω ∂P = _
  rw [← Measure.integral_bind (Kernel.aemeasurable _) hfi, hκP,
    integral_withDensity_eq_integral_toReal_smul hρm' hlt]
  exact integral_congr_ae (.of_forall fun x ↦ by
    simp only [ENNReal.toReal_ofReal (hρ0 x), smul_eq_mul]
    rfl)
/-- Formula (2) for an infinite process and `f ∈ L¹ ∩ L²`. -/
theorem evariance_pointStat (h : TauCeti.IsDeterminantal P N K μ) (hK : IsProjectionKernel μ K)
    {C : ℝ} (hC : ∀ x, (K x x).re ≤ C) {f : X → ℝ} (hf : Measurable f) (hf1 : Integrable f μ)
    (hf2 : MemLp f 2 μ) :
    MemLp (pointStat N f) 2 P ∧ evariance (pointStat N f) P = varianceForm μ K f := by
  have := h.isProbabilityMeasure
  obtain ⟨hmem, hES2⟩ := memLp_pointStat_and_integral_sq h hK hC hf hf1 hf2
  refine ⟨hmem, ?_⟩
  set ρ : X → ℝ := fun x ↦ (K x x).re with hρ
  have hρm : Measurable ρ := hK.measurable_re_apply_self
  have hρ0 (x : X) : 0 ≤ ρ x := hK.re_apply_self_nonneg x
  have hρC (x : X) : ‖ρ x‖ ≤ C := by
    rw [Real.norm_of_nonneg (hρ0 x)]
    exact hC x
  have hρf : Integrable (fun x ↦ ρ x * f x) μ :=
    hf1.bdd_mul hρm.aestronglyMeasurable (.of_forall hρC)
  have hρf2 : Integrable (fun x ↦ ρ x * f x ^ 2) μ :=
    hf2.integrable_sq.bdd_mul hρm.aestronglyMeasurable (.of_forall hρC)
  have hqF : Integrable (fun p ↦ intensityTwo K p * (f p.1 * f p.2)) (μ.prod μ) := by
    refine (hf1.mul_prod hf1).bdd_mul (c := C * C)
      (measurable_intensityTwo hK).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (intensityTwo_nonneg hK p)]
    refine (sub_le_self _ (sq_nonneg _)).trans ?_
    exact mul_le_mul (hC _) (hC _) (hρ0 _) ((hρ0 p.1).trans (hC _))
  have hρρF : Integrable (fun p : X × X ↦ (ρ p.1 * f p.1) * (ρ p.2 * f p.2)) (μ.prod μ) :=
    hρf.mul_prod hρf
  have hKF : Integrable (fun p : X × X ↦ f p.1 * f p.2 * ‖K p.1 p.2‖ ^ 2) (μ.prod μ) := by
    refine (hρρF.sub hqF).congr (.of_forall fun p ↦ ?_)
    simp only [Pi.sub_apply, intensityTwo, hρ]
    ring
  have hES : ∫ ω, pointStat N f ω ∂P = ∫ x, ρ x * f x ∂μ := integral_pointStat_eq h hK hC hf1
  have hqint : ∫ p, intensityTwo K p * (f p.1 * f p.2) ∂μ.prod μ
      = (∫ x, ρ x * f x ∂μ) ^ 2 - ∫ x, ∫ y, f x * f y * ‖K x y‖ ^ 2 ∂μ ∂μ := by
    rw [sq, ← integral_prod_mul, integral_integral hKF, ← integral_sub hρρF hKF]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [intensityTwo, hρ]
    ring
  have hvar : variance (pointStat N f) P
      = 1 / 2 * ∫ p : X × X, (f p.1 - f p.2) ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂μ.prod μ := by
    have h2 := hK.half_integral_sub_mul_sub hf.aestronglyMeasurable hf.aestronglyMeasurable
      hρf2 hρf2
    simp only [← sq] at h2
    rw [h2, variance_eq_sub hmem]
    simp only [Pi.pow_apply]
    rw [hES2, hES, hqint]
    ring
  have hi' : Integrable (fun p : X × X ↦ (f p.1 - f p.2) ^ 2 * ‖K p.1 p.2‖ ^ 2) (μ.prod μ) := by
    have hi := hK.integrable_norm_sub_sq hf.aestronglyMeasurable (by simpa using hρf2)
    simpa using hi
  rw [← hmem.ofReal_variance_eq, hvar, ofReal_half_integral_eq_varianceForm hK hf hi']

/-- The square of the `L²(P)` norm of the centred statistic of `u ∈ L¹ ∩ L²` is the quadratic
form of the variance. -/
private theorem eLpNorm_sub_integral_sq (h : TauCeti.IsDeterminantal P N K μ)
    (hK : IsProjectionKernel μ K) {C : ℝ} (hC : ∀ x, (K x x).re ≤ C) {u : X → ℝ}
    (hu : Measurable u) (hu1 : Integrable u μ) (hu2 : MemLp u 2 μ) :
    eLpNorm (fun ω ↦ pointStat N u ω - ∫ ω', pointStat N u ω' ∂P) 2 P ^ 2
      = varianceForm μ K u := by
  obtain ⟨hmem, hv⟩ := evariance_pointStat h hK hC hu hu1 hu2
  rw [← hv]
  simpa [evariance] using eLpNorm_nnreal_pow_eq_lintegral (μ := P) (p := 2)
    (f := fun ω ↦ pointStat N u ω - ∫ ω', pointStat N u ω' ∂P) two_ne_zero
    (hmem.aestronglyMeasurable.sub aestronglyMeasurable_const)

/-- A function of `L¹(μ)` is integrable for almost every configuration. -/
private theorem ae_integrable_pointMeasure (h : TauCeti.IsDeterminantal P N K μ)
    {C : ℝ} (hC : ∀ x, (K x x).re ≤ C) {u : X → ℝ}
    (hu : Measurable u) (hu1 : Integrable u μ) :
    ∀ᵐ ω ∂P, Integrable u (N ω : Measure X) := by
  have hfin : ∫⁻ ω, ∫⁻ x, ‖u x‖ₑ ∂(N ω : Measure X) ∂P ≠ ⊤ := by
    rw [h.lintegral_lintegral_eq_lintegral_mul hu.eNorm]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hu1.hasFiniteIntegral.ne
      (ENNReal.ofReal_ne_top (r := C))) ?_
    rw [← lintegral_mul_const _ hu.eNorm]
    exact lintegral_mono fun x ↦ mul_le_mul_right (ENNReal.ofReal_le_ofReal (hC x)) _
  have hm : Measurable fun ω ↦ ∫⁻ x, ‖u x‖ₑ ∂(N ω : Measure X) :=
    (Measure.measurable_lintegral hu.eNorm).comp
      (TauCeti.PointMeasure.measurable_toMeasure.comp h.measurable)
  filter_upwards [ae_lt_top hm hfin] with ω hω
  exact ⟨hu.aestronglyMeasurable, hω⟩

/-- The centred statistics of `L¹ ∩ L²` functions are Lipschitz in the `L²(μ)` norm. -/
private theorem eLpNorm_sub_integral_sub_le (h : TauCeti.IsDeterminantal P N K μ)
    (hK : IsProjectionKernel μ K) {C : ℝ} (hC : ∀ x, (K x x).re ≤ C) {u v : X → ℝ}
    (hu : Measurable u) (hu1 : Integrable u μ) (hu2 : MemLp u 2 μ)
    (hv : Measurable v) (hv1 : Integrable v μ) (hv2 : MemLp v 2 μ) :
    eLpNorm ((fun ω ↦ pointStat N u ω - ∫ ω', pointStat N u ω' ∂P) -
        fun ω ↦ pointStat N v ω - ∫ ω', pointStat N v ω' ∂P) 2 P
      ≤ (2 * ENNReal.ofReal C) ^ (2⁻¹ : ℝ) * eLpNorm (u - v) 2 μ := by
  have := h.isProbabilityMeasure
  have hsub : pointStat N (u - v) =ᵐ[P] pointStat N u - pointStat N v := by
    filter_upwards [ae_integrable_pointMeasure h hC hu hu1,
      ae_integrable_pointMeasure h hC hv hv1] with ω h1 h2
    exact integral_sub h1 h2
  have hiu := (evariance_pointStat h hK hC hu hu1 hu2).1.integrable one_le_two
  have hiv := (evariance_pointStat h hK hC hv hv1 hv2).1.integrable one_le_two
  have hE : ∫ ω, pointStat N (u - v) ω ∂P
      = ∫ ω, pointStat N u ω ∂P - ∫ ω, pointStat N v ω ∂P := by
    rw [integral_congr_ae hsub]
    exact integral_sub hiu hiv
  have hae : ((fun ω ↦ pointStat N u ω - ∫ ω', pointStat N u ω' ∂P) -
        fun ω ↦ pointStat N v ω - ∫ ω', pointStat N v ω' ∂P)
      =ᵐ[P] fun ω ↦ pointStat N (u - v) ω - ∫ ω', pointStat N (u - v) ω' ∂P := by
    filter_upwards [hsub] with ω hω
    simp only [Pi.sub_apply] at hω ⊢
    rw [hω, hE]
    ring
  have hle := (eLpNorm_sub_integral_sq h hK hC (hu.sub hv) (hu1.sub hv1) (hu2.sub hv2)).trans_le
    (varianceForm_le hK hC (hu.sub hv))
  have hroot (a : ℝ≥0∞) : (a ^ 2) ^ (2⁻¹ : ℝ) = a := by
    exact_mod_cast ENNReal.pow_rpow_inv_natCast two_ne_zero a
  have hle' := ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hroot, hroot] at hle'
  rwa [eLpNorm_congr_ae hae]

/-- For `f ∈ L¹ ∩ L²` the centred linear statistic is `∑ f(x) - 𝔼 ∑ f(x)`. -/
theorem isCentredStat_pointStat (h : TauCeti.IsDeterminantal P N K μ)
    (hK : IsProjectionKernel μ K) {C : ℝ} (hC : ∀ x, (K x x).re ≤ C) {f : X → ℝ}
    (hf : Measurable f) (hf1 : Integrable f μ) (hf2 : MemLp f 2 μ) :
    IsCentredStat P N μ f fun ω ↦ pointStat N f ω - ∫ ω', pointStat N f ω' ∂P := by
  have := h.isProbabilityMeasure
  refine ⟨(evariance_pointStat h hK hC hf hf1 hf2).1.sub (memLp_const _), fun _ ↦ f,
    fun _ ↦ hf, fun _ ↦ hf1, fun _ ↦ hf2, ?_, ?_⟩
  · simp
  · simp only [sub_self, ← Pi.zero_def, eLpNorm_zero]
    exact tendsto_const_nhds

/-- For `f ∈ L²` there is a centred linear statistic. -/
theorem exists_isCentredStat (h : TauCeti.IsDeterminantal P N K μ) (hK : IsProjectionKernel μ K)
    {C : ℝ} (hC : ∀ x, (K x x).re ≤ C) {f : X → ℝ} (hf : Measurable f) (hf2 : MemLp f 2 μ) :
    ∃ Y, IsCentredStat P N μ f Y := by
  have := h.isProbabilityMeasure
  set A : ℕ → Set X := fun k ↦ compactCovering X k ∩ {x | ‖f x‖ ≤ k}
  have hA (k : ℕ) : MeasurableSet (A k) :=
    (isCompact_compactCovering X k).measurableSet.inter (hf.norm measurableSet_Iic)
  set u : ℕ → X → ℝ := fun k ↦ (A k).indicator f with hu
  have hum (k : ℕ) : Measurable (u k) := hf.indicator (hA k)
  have hu1 (k : ℕ) : Integrable (u k) μ := by
    refine (integrable_indicator_iff (hA k)).2 (Measure.integrableOn_of_bounded (M := k) ?_
      hf.aestronglyMeasurable (ae_restrict_of_forall_mem (hA k) fun x hx ↦ hx.2))
    exact ((measure_mono inter_subset_left).trans_lt
      (isCompact_compactCovering X k).measure_lt_top).ne
  have hu2 (k : ℕ) : MemLp (u k) 2 μ := hf2.indicator (hA k).nullMeasurableSet
  have hlim : Tendsto (fun k ↦ eLpNorm (u k - f) 2 μ) atTop (𝓝 0) := by
    have hpt (x : X) : ∀ᶠ k in atTop, u k x = f x := by
      obtain ⟨n, hn⟩ := exists_mem_compactCovering x
      filter_upwards [eventually_ge_atTop n, eventually_ge_atTop ⌈‖f x‖⌉₊] with k hk hk'
      have hmem : x ∈ A k :=
        ⟨compactCovering_subset X hk hn, (Nat.le_ceil _).trans (Nat.cast_le.2 hk')⟩
      exact indicator_of_mem hmem _
    have h0 : Tendsto (fun k ↦ ∫⁻ x, ‖u k x - f x‖ₑ ^ (2 : ℝ) ∂μ) atTop
        (𝓝 (∫⁻ _ : X, 0 ∂μ)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun x ↦ ‖f x‖ₑ ^ (2 : ℝ))
        (fun k ↦ ((hum k).sub hf).eNorm.pow_const _) (fun k ↦ .of_forall fun x ↦ ?_) ?_
        (.of_forall fun x ↦ ?_)
      · refine ENNReal.rpow_le_rpow ?_ zero_le_two
        by_cases hx : x ∈ A k <;> simp [hu, hx]
      · have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := 2) two_ne_zero
          ENNReal.ofNat_ne_top hf2.eLpNorm_lt_top
        simpa using this.ne
      · refine Tendsto.congr' (f₁ := fun _ ↦ 0) ?_ tendsto_const_nhds
        filter_upwards [hpt x] with k hk
        simp [hk]
    rw [lintegral_zero] at h0
    have h1 := h0.ennrpow_const (1 / 2 : ℝ)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h1
    refine h1.congr fun k ↦ ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      ((hum k).sub hf).aestronglyMeasurable]
    simp
  set Z : ℕ → Ω → ℝ := fun k ω ↦ pointStat N (u k) ω - ∫ ω', pointStat N (u k) ω' ∂P
  have hZ (k : ℕ) : MemLp (Z k) 2 P :=
    (evariance_pointStat h hK hC (hum k) (hu1 k) (hu2 k)).1.sub (memLp_const _)
  set c : ℝ≥0∞ := (2 * ENNReal.ofReal C) ^ (2⁻¹ : ℝ)
  have hc : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
  have hU : CauchySeq fun k ↦ (hu2 k).toLp (u k) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu2 f hf2 |>.2 hlim).cauchySeq
  have hcau : CauchySeq fun k ↦ (hZ k).toLp (Z k) := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hU (ε / (c.toReal + 1)) (by positivity)
    refine ⟨M, fun j hj k hk ↦ ?_⟩
    have hle : dist ((hZ j).toLp (Z j)) ((hZ k).toLp (Z k))
        ≤ c.toReal * dist ((hu2 j).toLp (u j)) ((hu2 k).toLp (u k)) := by
      rw [dist_edist, dist_edist, Lp.edist_toLp_toLp, Lp.edist_toLp_toLp, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hc ((hu2 j).sub (hu2 k)).eLpNorm_ne_top)
        (eLpNorm_sub_integral_sub_le h hK hC (hum j) (hu1 j) (hu2 j) (hum k) (hu1 k) (hu2 k))
    have h1 := (lt_div_iff₀ (by positivity)).1 (hM j hj k hk)
    nlinarith [dist_nonneg (x := (hu2 j).toLp (u j)) (y := (hu2 k).toLp (u k))]
  obtain ⟨Y, hY⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨Y, Lp.memLp Y, u, hum, hu1, hu2, hlim, ?_⟩
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hY |>.congr fun k ↦
    eLpNorm_congr_ae ((hZ k).coeFn_toLp.sub .rfl)

/-- Formula (2) for an infinite process and `f ∈ L²`. -/
theorem IsCentredStat.evariance_eq {f : X → ℝ} {Y : Ω → ℝ} (hY : IsCentredStat P N μ f Y)
    (h : TauCeti.IsDeterminantal P N K μ) (hK : IsProjectionKernel μ K) {C : ℝ}
    (hC : ∀ x, (K x x).re ≤ C) (hf : Measurable f) (hf2 : MemLp f 2 μ) :
    evariance Y P = varianceForm μ K f := by
  have := h.isProbabilityMeasure
  obtain ⟨hYm, u, hum, hu1, hu2, hlim, hZlim⟩ := hY
  set Z : ℕ → Ω → ℝ := fun k ω ↦ pointStat N (u k) ω - ∫ ω', pointStat N (u k) ω' ∂P
  have hZ (k : ℕ) : MemLp (Z k) 2 P :=
    (evariance_pointStat h hK hC (hum k) (hu1 k) (hu2 k)).1.sub (memLp_const _)
  -- the limit is centred
  have hZ0 (k : ℕ) : ∫ ω, Z k ω ∂P = 0 := by
    have hi := (evariance_pointStat h hK hC (hum k) (hu1 k) (hu2 k)).1.integrable one_le_two
    simp [Z, integral_sub hi (integrable_const _)]
  have hL1 : Tendsto (fun k ↦ eLpNorm (Z k - Y) 1 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hZlim (fun _ ↦ zero_le)
      fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  have hY0 : ∫ ω, Y ω ∂P = 0 := by
    have ht := tendsto_integral_of_L1' Y
      (.of_forall fun k ↦ (hZ k).integrable one_le_two) hL1
    simp only [hZ0] at ht
    exact (tendsto_nhds_unique tendsto_const_nhds ht).symm
  have hevar : evariance Y P = eLpNorm Y 2 P ^ 2 := by
    have h2 := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (p := 2) (f := Y) two_ne_zero
      hYm.aestronglyMeasurable
    simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_ofNat] at h2
    simp [evariance, hY0, h2]
  -- the norms of the centred statistics converge
  have hnorm : Tendsto (fun k ↦ eLpNorm (Z k) 2 P) atTop (𝓝 (eLpNorm Y 2 P)) := by
    have ht : Tendsto (fun k ↦ (hZ k).toLp (Z k)) atTop (𝓝 (hYm.toLp Y)) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Z hZ Y hYm).2 hZlim
    have h2 := ht.eNorm
    simpa only [Lp.eNorm_toLp] using h2
  have hV : Tendsto (fun k ↦ eLpNorm (Z k) 2 P ^ 2) atTop (𝓝 (varianceForm μ K f)) :=
    (tendsto_varianceForm hK hC hum hf hf2 hlim).congr fun k ↦
      (eLpNorm_sub_integral_sq h hK hC (hum k) (hu1 k) (hu2 k)).symm
  rw [hevar]
  exact tendsto_nhds_unique (ENNReal.Tendsto.pow (n := 2) hnorm) hV

end Infinite

end LinearStatistics
