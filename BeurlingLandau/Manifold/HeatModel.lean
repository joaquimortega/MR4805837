/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Manifold.Chart
public import BeurlingLandau.Manifold.Gaussian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

/-!
# Model computations for the approximate heat kernels

Gaussian integrals in the model space, the extension by zero of a function read in a chart, and the
metric, the volume density and cut-off functions in a chart.

## Implementation notes

The measurable structure of the model space is the Borel one, installed locally.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace BL

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

/-! ### Gaussian integrals in the model space -/

section Model

omit [TopologicalSpace H] in
/-- A Gaussian function of the norm is integrable. -/
lemma integrable_exp_neg_mul_norm_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun v : E ↦ Real.exp (-c * ‖v‖ ^ 2)) (finBasis ℝ E).addHaar := by
  set e := finBasis ℝ E
  set B : ℝ := 1 + ∑ i, ‖LinearMap.toContinuousLinearMap (e.coord i)‖ ^ 2 with hB
  have hB0 : 0 < B := by positivity
  have hQ : ∀ v, quadForm e 1 v ≤ B * ‖v‖ ^ 2 := by
    intro v
    have h1 : quadForm e 1 v = ∑ i, e.repr v i ^ 2 := by
      simp [quadForm, Matrix.one_apply, ite_mul, sq]
    have h2 : ∀ i, e.repr v i ^ 2 ≤ ‖LinearMap.toContinuousLinearMap (e.coord i)‖ ^ 2 * ‖v‖ ^ 2 :=
      fun i ↦ by
        rw [← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((LinearMap.toContinuousLinearMap (e.coord i)).le_opNorm v) 2
    rw [h1, hB, add_mul, one_mul, Finset.sum_mul]
    exact (Finset.sum_le_sum fun i _ ↦ h2 i).trans (le_add_of_nonneg_left (sq_nonneg _))
  set s : ℝ := B / (4 * c) with hs
  have hs0 : 0 < s := by positivity
  have hg := (integral_gaussian (e := e) (Matrix.PosDef.one) hs0).1
  refine (hg.const_mul ((4 * Real.pi * s) ^ (-(finrank ℝ E : ℝ) / 2))⁻¹).mono'
    (by fun_prop) (Eventually.of_forall fun v ↦ ?_)
  have h4 : (4 * Real.pi * s) ^ (-(finrank ℝ E : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), gaussian, inv_mul_cancel_left₀ h4,
    Real.exp_le_exp, neg_div, neg_mul, neg_le_neg_iff, div_le_iff₀ (by positivity)]
  have h5 : c * ‖v‖ ^ 2 * (4 * s) = B * ‖v‖ ^ 2 := by
    rw [hs]
    field_simp
  rw [h5]
  exact hQ v

/-- `∫ exp (-c |v|²) dv`. -/
noncomputable def gaussMass (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (c : ℝ) : ℝ :=
  ∫ v : E, Real.exp (-c * ‖v‖ ^ 2) ∂(finBasis ℝ E).addHaar

/-- The integral `gaussMass` is nonnegative. -/
lemma gaussMass_nonneg (c : ℝ) : 0 ≤ gaussMass E c :=
  integral_nonneg fun _ ↦ Real.exp_nonneg _

omit [TopologicalSpace H] in
/-- The integral of `s^{-n/2} exp (-c |v|² / s)` does not depend on `s`. -/
lemma integral_scaled_exp {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    Integrable (fun v : E ↦ s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-c * ‖v‖ ^ 2 / s))
      (finBasis ℝ E).addHaar ∧
    ∫ v : E, s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-c * ‖v‖ ^ 2 / s)
      ∂(finBasis ℝ E).addHaar = gaussMass E c := by
  have hsq : 0 < √s := Real.sqrt_pos.2 hs
  have h : (fun v : E ↦ Real.exp (-c * ‖v‖ ^ 2 / s)) =
      fun v : E ↦ Real.exp (-c * ‖(√s)⁻¹ • v‖ ^ 2) := by
    funext v
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hsq.le, mul_pow, inv_pow, Real.sq_sqrt hs.le]
    congr 1
    ring
  refine ⟨?_, ?_⟩
  · refine Integrable.const_mul ?_ _
    rw [h]
    exact (integrable_exp_neg_mul_norm_sq hc).comp_smul (inv_ne_zero hsq.ne')
  · rw [integral_const_mul, h, Measure.integral_comp_inv_smul_of_nonneg _
      (fun v : E ↦ Real.exp (-c * ‖v‖ ^ 2)) hsq.le, smul_eq_mul, ← mul_assoc,
      Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hs.le, ← Real.rpow_add hs]
    have h0 : -(finrank ℝ E : ℝ) / 2 + 1 / 2 * (finrank ℝ E : ℝ) = 0 := by ring
    rw [h0, Real.rpow_zero, one_mul, gaussMass]

/-- The first moment of a function with a Gaussian bound is `O(√s)`. -/
lemma integral_norm_mul_le {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℝ, 0 < s → ∀ Γ : E → ℝ, Continuous Γ → (∀ v, 0 ≤ Γ v) →
      (∀ v, Γ v ≤ C * s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-c * ‖v‖ ^ 2 / s)) →
      Integrable (fun v ↦ ‖v‖ * Γ v) (finBasis ℝ E).addHaar ∧
      ∫ v, ‖v‖ * Γ v ∂(finBasis ℝ E).addHaar ≤ A * √s := by
  set m : ℝ := min 1 (c / 2)
  have hm0 : 0 < m := lt_min one_pos (by positivity)
  have hJ := gaussMass_nonneg (E := E) (c / 2)
  refine ⟨C * m⁻¹ * gaussMass E (c / 2), by positivity, fun s hs Γ hΓc hΓ0 hΓ ↦ ?_⟩
  have hsq : 0 < √s := Real.sqrt_pos.2 hs
  obtain ⟨hint, hval⟩ := integral_scaled_exp (E := E) (half_pos hc) hs
  have hpt : ∀ v : E, ‖v‖ * Γ v ≤ C * m⁻¹ * √s *
      (s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-(c / 2) * ‖v‖ ^ 2 / s)) := by
    intro v
    set t : ℝ := ‖v‖ / √s with ht
    have : 0 ≤ t := by positivity
    have htv : ‖v‖ = √s * t := by rw [ht, mul_div_cancel₀ _ hsq.ne']
    have hexp : ∀ a : ℝ, -a * ‖v‖ ^ 2 / s = -a * t ^ 2 := fun a ↦ by
      rw [ht, div_pow, Real.sq_sqrt hs.le, mul_div_assoc]
    have h1 : t ≤ m⁻¹ * Real.exp (c / 2 * t ^ 2) := by
      rw [le_inv_mul_iff₀ hm0]
      have h2 : m ≤ 1 := min_le_left _ _
      have h3 : m * t ^ 2 ≤ c / 2 * t ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      have h4 : t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
      have h5 := Real.add_one_le_exp (c / 2 * t ^ 2)
      have h6 := mul_le_mul_of_nonneg_left h4 hm0.le
      linarith
    have h7 : t * Real.exp (-c * t ^ 2) ≤ m⁻¹ * Real.exp (-(c / 2) * t ^ 2) := by
      refine (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    refine (mul_le_mul_of_nonneg_left (hΓ v) (norm_nonneg _)).trans ?_
    rw [hexp c, hexp (c / 2)]
    have h8 : 0 ≤ √s * C * s ^ (-(finrank ℝ E : ℝ) / 2) := by positivity
    have h9 := mul_le_mul_of_nonneg_left h7 h8
    rw [htv]
    calc √s * t * (C * s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-c * t ^ 2))
        = √s * C * s ^ (-(finrank ℝ E : ℝ) / 2) * (t * Real.exp (-c * t ^ 2)) := by ring
      _ ≤ √s * C * s ^ (-(finrank ℝ E : ℝ) / 2) * (m⁻¹ * Real.exp (-(c / 2) * t ^ 2)) := h9
      _ = _ := by ring
  have hi : Integrable (fun v ↦ ‖v‖ * Γ v) (finBasis ℝ E).addHaar := by
    refine (hint.const_mul (C * m⁻¹ * √s)).mono'
      (continuous_norm.mul hΓc).aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hΓ0 v))]
    exact hpt v
  refine ⟨hi, (integral_mono hi (hint.const_mul _) hpt).trans_eq ?_⟩
  rw [integral_const_mul, hval]
  ring

/-- A weighted integral against a Gaussian is close to the value of the weight at the centre. -/
lemma abs_integral_mul_sub_le {Φ Γ : E → ℝ} (hΓ0 : ∀ v, 0 ≤ Γ v)
    (hΓi : Integrable Γ (finBasis ℝ E).addHaar)
    (hΓm : Integrable (fun v ↦ ‖v‖ * Γ v) (finBasis ℝ E).addHaar)
    (hΦ : AEStronglyMeasurable Φ (finBasis ℝ E).addHaar) {y : E} {a ε L : ℝ}
    (h : ∀ x, |Φ x - a| ≤ ε + L * ‖x - y‖) :
    |∫ x, Φ x * Γ (x - y) ∂(finBasis ℝ E).addHaar - a * ∫ v, Γ v ∂(finBasis ℝ E).addHaar| ≤
      ε * ∫ v, Γ v ∂(finBasis ℝ E).addHaar + L * ∫ v, ‖v‖ * Γ v ∂(finBasis ℝ E).addHaar := by
  set μ := (finBasis ℝ E).addHaar
  have h1 : Integrable (fun x ↦ Γ (x - y)) μ := hΓi.comp_sub_right y
  have h2 : Integrable (fun x ↦ ‖x - y‖ * Γ (x - y)) μ := hΓm.comp_sub_right y
  have h3 : Integrable (fun x ↦ ε * Γ (x - y) + L * (‖x - y‖ * Γ (x - y))) μ :=
    (h1.const_mul ε).add (h2.const_mul L)
  have hpt : ∀ x, ‖(Φ x - a) * Γ (x - y)‖ ≤ ε * Γ (x - y) + L * (‖x - y‖ * Γ (x - y)) := by
    intro x
    rw [norm_mul, Real.norm_of_nonneg (hΓ0 _), Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (h x) (hΓ0 _)).trans_eq (by ring)
  have h4 : Integrable (fun x ↦ (Φ x - a) * Γ (x - y)) μ :=
    h3.mono' ((hΦ.sub aestronglyMeasurable_const).mul h1.aestronglyMeasurable)
      (Eventually.of_forall hpt)
  have h5 : ∫ x, Φ x * Γ (x - y) ∂μ - a * ∫ v, Γ v ∂μ = ∫ x, (Φ x - a) * Γ (x - y) ∂μ := by
    have h6 : (fun x ↦ Φ x * Γ (x - y)) = fun x ↦ (Φ x - a) * Γ (x - y) + a * Γ (x - y) := by
      funext x
      ring
    rw [h6, integral_add h4 (h1.const_mul a), integral_const_mul,
      integral_sub_right_eq_self Γ y]
    ring
  rw [h5, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le h3 (Eventually.of_forall hpt)).trans_eq ?_
  rw [integral_add (h1.const_mul ε) (h2.const_mul L), integral_const_mul, integral_const_mul,
    integral_sub_right_eq_self Γ y, integral_sub_right_eq_self (fun v ↦ ‖v‖ * Γ v) y]

end Model

/-! ### Extension by zero of a function read in a chart -/

/-- `z ↦ h (φ_p z - ŷ)` on the domain of the chart at `p`, and `0` elsewhere. -/
noncomputable def chartLift (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (p : M) (y : E) (h : E → ℝ) : M → ℝ :=
  (extChartAt I p).source.indicator fun z ↦ h (extChartAt I p z - y)

section Lift

variable {p : M} {y : E} {a : ℝ} {h : E → ℝ}

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [I.Boundaryless] in
/-- `chartLift` read in the chart is the function `h (x - y)`. -/
lemma chartLift_symm {x : E} (hx : x ∈ (extChartAt I p).target) :
    chartLift I p y h ((extChartAt I p).symm x) = h (x - y) := by
  rw [chartLift, Set.indicator_of_mem ((extChartAt I p).map_target hx),
    (extChartAt I p).right_inv hx]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M] in
/-- Near a point of the target, `chartLift` read in the chart is `h (· - y)`. -/
lemma chartLift_comp_eventuallyEq {x : E} (hx : x ∈ (extChartAt I p).target) :
    (chartLift I p y h ∘ (extChartAt I p).symm) =ᶠ[𝓝 x] fun u ↦ h (u - y) := by
  filter_upwards [(isOpen_extChartAt_target p).mem_nhds hx] with u hu
  exact chartLift_symm hu

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [I.Boundaryless] in
/-- The support of `chartLift` lies over the ball of radius `a` around `y`. -/
lemma mem_of_chartLift_ne_zero (hh : ∀ v, a < ‖v‖ → h v = 0) {z : M}
    (hz : chartLift I p y h z ≠ 0) :
    z ∈ (extChartAt I p).source ∧ extChartAt I p z ∈ Metric.closedBall y a := by
  have h1 := Set.mem_of_indicator_ne_zero hz
  refine ⟨h1, ?_⟩
  rw [chartLift, Set.indicator_of_mem h1] at hz
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact not_lt.1 fun h2 ↦ hz (hh _ h2)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannianBundle
  (fun x : M ↦ TangentSpace I x)] [IsContMDiffRiemannianBundle I ∞ E
  (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M] [I.Boundaryless] in
/-- The preimage in `M` of a closed ball in the chart is closed. -/
lemma isClosed_image_closedBall (hya : Metric.closedBall y a ⊆ (extChartAt I p).target) :
    IsClosed ((extChartAt I p).symm '' Metric.closedBall y a) :=
  ((isCompact_closedBall y a).image_of_continuousOn
    ((continuousOn_extChartAt_symm p).mono hya)).isClosed

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannianBundle
  (fun x : M ↦ TangentSpace I x)] [IsContMDiffRiemannianBundle I ∞ E
  (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M] [I.Boundaryless]
  [FiniteDimensional ℝ E] in
/-- `chartLift` vanishes near the points outside the preimage of the ball. -/
lemma chartLift_eventuallyEq_zero (hh : ∀ v, a < ‖v‖ → h v = 0) {z : M}
    (hz : z ∉ (extChartAt I p).symm '' Metric.closedBall y a)
    (hS : IsClosed ((extChartAt I p).symm '' Metric.closedBall y a)) :
    chartLift I p y h =ᶠ[𝓝 z] 0 := by
  filter_upwards [hS.isOpen_compl.mem_nhds hz] with u hu
  by_contra h0
  obtain ⟨h1, h2⟩ := mem_of_chartLift_ne_zero hh h0
  exact hu ⟨_, h2, (extChartAt I p).left_inv h1⟩

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannianBundle
  (fun x : M ↦ TangentSpace I x)] [IsContMDiffRiemannianBundle I ∞ E
  (fun x : M ↦ TangentSpace I x)] [I.Boundaryless] in
/-- `chartLift` of a smooth function supported in a ball of the chart is smooth. -/
lemma contMDiff_chartLift (hya : Metric.closedBall y a ⊆ (extChartAt I p).target)
    (hh : ∀ v, a < ‖v‖ → h v = 0) (hc : ContDiff ℝ ∞ h) :
    ContMDiff I 𝓘(ℝ) ∞ (chartLift I p y h) := by
  intro z
  by_cases hz : z ∈ (extChartAt I p).symm '' Metric.closedBall y a
  · have hzs : z ∈ (chartAt H p).source := by
      obtain ⟨x, hx, rfl⟩ := hz
      rw [← extChartAt_source (I := I)]
      exact (extChartAt I p).map_target (hya hx)
    have h1 : ContMDiffAt I 𝓘(ℝ) ∞ (fun u ↦ h (extChartAt I p u - y)) z :=
      (hc.comp (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt.comp z
        (contMDiffAt_extChartAt' hzs)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_source (I := I) p).mem_nhds
      (by rwa [extChartAt_source])] with u hu
    exact Set.indicator_of_mem hu _
  · exact contMDiffAt_const.congr_of_eventuallyEq
      (chartLift_eventuallyEq_zero hh hz (isClosed_image_closedBall hya))

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannianBundle
  (fun x : M ↦ TangentSpace I x)] [IsContMDiffRiemannianBundle I ∞ E
  (fun x : M ↦ TangentSpace I x)] [I.Boundaryless] [IsManifold I ∞ M] in
/-- Joint continuity of `chartLift` of a continuous family. -/
lemma continuousOn_chartLift (hya : Metric.closedBall y a ⊆ (extChartAt I p).target)
    {h : ℝ → E → ℝ} (hh : ∀ s v, a < ‖v‖ → h s v = 0)
    (hc : ContinuousOn (fun q : ℝ × E ↦ h q.1 q.2) (Set.Ioo 0 1 ×ˢ Set.univ)) :
    ContinuousOn (fun q : ℝ × M ↦ chartLift I p y (h q.1) q.2) (Set.Ioo 0 1 ×ˢ Set.univ) := by
  have ho' : IsOpen (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set E)) := isOpen_Ioo.prod isOpen_univ
  refine continuousOn_of_forall_continuousAt fun q hq ↦ ?_
  by_cases hz : q.2 ∈ (extChartAt I p).symm '' Metric.closedBall y a
  · have hzs : q.2 ∈ (extChartAt I p).source := by
      obtain ⟨x, hx, h'⟩ := hz
      rw [← h']
      exact (extChartAt I p).map_target (hya hx)
    have h1 : ContinuousAt (fun q : ℝ × M ↦ (q.1, extChartAt I p q.2 - y)) q :=
      continuousAt_fst.prodMk
        (((continuousAt_extChartAt' hzs).comp continuousAt_snd).sub continuousAt_const)
    have h2 : ContinuousAt (fun q : ℝ × E ↦ h q.1 q.2) (q.1, extChartAt I p q.2 - y) :=
      hc.continuousAt (ho'.mem_nhds ⟨hq.1, Set.mem_univ _⟩)
    refine (ContinuousAt.comp (f := fun q : ℝ × M ↦ (q.1, extChartAt I p q.2 - y)) (x := q)
      h2 h1).congr ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := I) p).mem_nhds hzs)] with u hu
    exact (Set.indicator_of_mem (show u.2 ∈ (extChartAt I p).source from hu)
      (fun z ↦ h u.1 (extChartAt I p z - y))).symm
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((isClosed_image_closedBall hya).isOpen_compl.mem_nhds hz)] with u hu
    by_contra h0
    obtain ⟨h1, h2⟩ := mem_of_chartLift_ne_zero (hh u.1) (Ne.symm h0)
    exact hu ⟨_, h2, (extChartAt I p).left_inv h1⟩

omit [I.Boundaryless] in
/-- Integration of a function that is supported in the chart preimage of a set `U`. -/
lemma integral_eq_setIntegral_chart {U : Set E} (hUt : U ⊆ (extChartAt I p).target)
    {F : M → ℝ} (hF : ∀ z, F z ≠ 0 → z ∈ (extChartAt I p).source ∧ extChartAt I p z ∈ U) :
    ∫ z, F z ∂riemannianVolume I M =
      ∫ x in U, chartVolumeDensity (I := I) p ((extChartAt I p).symm x) *
        F ((extChartAt I p).symm x) ∂(finBasis ℝ E).addHaar := by
  have hs : Function.support F ⊆ (chartAt H p).source := fun z hz ↦ by
    rw [← extChartAt_source (I := I)]
    exact (hF z hz).1
  rw [integral_riemannianVolume_eq_setIntegral_of_support_subset hs]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_extChartAt_target p) hUt fun x hx ↦ ?_
  have h0 : F ((extChartAt I p).symm x) = 0 := by
    by_contra h0
    have h2 := (hF _ h0).2
    rw [(extChartAt I p).right_inv hx.1] at h2
    exact hx.2 h2
  rw [h0, smul_zero]

end Lift

/-- The Gram matrix of the metric in the chart at `p`. -/
noncomputable def chartG (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (p : M) (x : E) : Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
  Riemannian.Tensor.chartGramMatrix (I := I) p ((extChartAt I p).symm x)

/-- The density of the Riemannian volume in the chart at `p`. -/
noncomputable def chartRho (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (p : M) (x : E) : ℝ :=
  chartVolumeDensity (I := I) p ((extChartAt I p).symm x)

/-- A cut-off function which is `1` on the ball of radius `r` and vanishes outside the ball of
radius `2 r`. -/
structure IsChartCutoff (r : ℝ) (χ : E → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ χ
  compactSupport : HasCompactSupport χ
  nonneg : ∀ v, 0 ≤ χ v
  le_one : ∀ v, χ v ≤ 1
  eq_one : ∀ v, ‖v‖ ≤ r → χ v = 1
  eq_zero : ∀ v, 2 * r < ‖v‖ → χ v = 0

omit [TopologicalSpace H] in
/-- Cut-off functions exist. -/
lemma exists_isChartCutoff {r : ℝ} (hr : 0 < r) : ∃ χ : E → ℝ, IsChartCutoff r χ := by
  set χ : ContDiffBump (0 : E) := ⟨r, 2 * r, hr, by linarith⟩
  exact ⟨χ, χ.contDiff, χ.hasCompactSupport, fun _ ↦ χ.nonneg, fun _ ↦ χ.le_one,
    fun v hv ↦ χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hv),
    fun v hv ↦ χ.zero_of_le_dist (by rw [dist_zero_right]; exact hv.le)⟩

section Chart

variable {p : M}

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The Gram matrix of the metric is positive definite in the chart. -/
lemma posDef_chartG {x : E} (hx : x ∈ (extChartAt I p).target) :
    (chartG I p x).PosDef :=
  Riemannian.Tensor.posDef_chartGramMatrix (I := I) p (extChartAt_symm_mem_baseSet p hx)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] in
/-- A function that is `C¹` near a point of `M` is `C¹` when read in the chart. -/
lemma contDiffOn_chart {F : M → ℝ}
    (hF : ContMDiffOn I 𝓘(ℝ) 1 F (trivializationAt E (TangentSpace I) p).baseSet) :
    ContDiffOn ℝ 1 (fun x ↦ F ((extChartAt I p).symm x)) (extChartAt I p).target :=
  (hF.comp (contMDiffOn_extChartAt_symm p) fun _ hx ↦ extChartAt_symm_mem_baseSet p hx).contDiffOn

omit [I.Boundaryless]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The Gram matrix of the metric is `C¹` in the chart. -/
lemma contDiffOn_chartG (i j : Fin (finrank ℝ E)) :
    ContDiffOn ℝ 1 (fun x ↦ chartG I p x i j) (extChartAt I p).target := by
  have : IsManifold I (1 + 1) M := by
    rw [one_add_one_eq_two]
    infer_instance
  exact contDiffOn_chart
    (Riemannian.Tensor.contMDiffOn_chartGramMatrix_entry (I := I) (n := 1) p i j)

omit [I.Boundaryless]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The volume density is `C¹` in the chart. -/
lemma contDiffOn_chartRho : ContDiffOn ℝ 1 (chartRho I p) (extChartAt I p).target := by
  have : IsManifold I (1 + 1) M := by
    rw [one_add_one_eq_two]
    infer_instance
  exact contDiffOn_chart (contMDiffOn_chartVolumeDensity (I := I) (n := 1) p)

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The volume density is nonnegative. -/
lemma chartRho_nonneg (x : E) : 0 ≤ chartRho I p x := chartVolumeDensity_nonneg p _

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Bounds for the volume density near the centre of the chart. -/
lemma exists_chartRho_bounds {r : ℝ} (hr : 0 < r)
    (hUt : Metric.closedBall (extChartAt I p p) (4 * r) ⊆ (extChartAt I p).target) :
    ∃ R m L : ℝ, 0 ≤ R ∧ 0 < m ∧ 0 ≤ L ∧
      (∀ x ∈ Metric.closedBall (extChartAt I p p) (4 * r), chartRho I p x ≤ R) ∧
      (∀ x ∈ Metric.closedBall (extChartAt I p p) r, m ≤ chartRho I p x) ∧
      ∀ x ∈ Metric.closedBall (extChartAt I p p) (4 * r),
        ∀ y ∈ Metric.closedBall (extChartAt I p p) (4 * r),
          |chartRho I p x - chartRho I p y| ≤ L * ‖x - y‖ := by
  set c := extChartAt I p p
  have hKU : Metric.closedBall c r ⊆ Metric.closedBall c (4 * r) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hUc : IsCompact (Metric.closedBall c (4 * r)) := isCompact_closedBall _ _
  have hρs := contDiffOn_chartRho (I := I) (p := p)
  have hρc : ContinuousOn (chartRho I p) (Metric.closedBall c (4 * r)) := hρs.continuousOn.mono hUt
  obtain ⟨R, hR⟩ := hUc.exists_bound_of_continuousOn hρc
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR c (Metric.mem_closedBall_self (by positivity)))
  obtain ⟨m, hm0, hm⟩ := (isCompact_closedBall c r).exists_forall_le' (a := (0 : ℝ))
    (hρc.mono hKU) fun x hx ↦
      chartVolumeDensity_pos p (extChartAt_symm_mem_baseSet p (hUt (hKU hx)))
  obtain ⟨L, hL⟩ := hUc.exists_bound_of_continuousOn
    ((hρs.continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target p) le_rfl).mono hUt)
  refine ⟨R, m, max L 0, hR0, hm0, le_max_right _ _,
    fun x hx ↦ (le_abs_self _).trans (hR x hx), hm, fun x hx y hy ↦ ?_⟩
  exact (convex_closedBall c (4 * r)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := chartRho I p)
    (fun z hz ↦ (hρs.contDiffAt ((isOpen_extChartAt_target p).mem_nhds (hUt hz))).differentiableAt
      one_ne_zero) (fun z hz ↦ (hL z hz).trans (le_max_left _ _)) hy hx

omit [I.Boundaryless] in
/-- Integrals of functions of `chartLift` are coordinate integrals. -/
lemma integral_mul_chartLift {U : Set E} (hUm : MeasurableSet U)
    (hUt : U ⊆ (extChartAt I p).target) {y : E} {a : ℝ} (hball : Metric.closedBall y a ⊆ U)
    {h : E → ℝ} (hh : ∀ v, a < ‖v‖ → h v = 0) {F : ℝ → ℝ} (hF0 : F 0 = 0) (f : M → ℝ) :
    ∫ z, f z * F (chartLift I p y h z) ∂riemannianVolume I M =
      ∫ x in U, chartRho I p x * (f ((extChartAt I p).symm x) * F (h (x - y)))
        ∂(finBasis ℝ E).addHaar := by
  rw [integral_eq_setIntegral_chart (I := I) (p := p) hUt]
  · refine setIntegral_congr_fun hUm fun x hx ↦ ?_
    rw [chartLift_symm (hUt hx), chartRho]
  · intro z hz
    have h0 : chartLift I p y h z ≠ 0 := fun h0 ↦ hz (by rw [h0, hF0, mul_zero])
    obtain ⟨h1, h2⟩ := mem_of_chartLift_ne_zero hh h0
    exact ⟨h1, hball h2⟩

omit [TopologicalSpace H] in
/-- A coordinate integral is at most the integral of a majorant over the whole space. -/
lemma setIntegral_le_of_le {U : Set E} (hUm : MeasurableSet U) {F k : E → ℝ}
    (hk0 : ∀ x, 0 ≤ k x) (hk : Integrable k (finBasis ℝ E).addHaar) (hF0 : ∀ x ∈ U, 0 ≤ F x)
    (hFk : ∀ x ∈ U, F x ≤ k x) :
    ∫ x in U, F x ∂(finBasis ℝ E).addHaar ≤ ∫ x, k x ∂(finBasis ℝ E).addHaar := by
  refine (integral_mono_of_nonneg ?_ hk.integrableOn ?_).trans
    (setIntegral_le_integral hk (Eventually.of_forall hk0))
  · exact (ae_restrict_iff' hUm).2 (Eventually.of_forall hF0)
  · exact (ae_restrict_iff' hUm).2 (Eventually.of_forall hFk)

variable {r : ℝ} {χ : E → ℝ} {y : E}

omit [TopologicalSpace H] [FiniteDimensional ℝ E] in
/-- A multiple of the cut-off function vanishes outside the ball of radius `2 r`. -/
lemma IsChartCutoff.mul_eq_zero (hχ : IsChartCutoff r χ) (h : E → ℝ) (v : E)
    (hv : 2 * r < ‖v‖) :
    χ v * h v = 0 := by
  rw [hχ.eq_zero v hv, zero_mul]

end Chart

end BL
