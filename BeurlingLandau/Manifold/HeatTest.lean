/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Manifold.HeatModel

/-!
# Approximate heat kernels

For each `y ∈ M` a family `g y s` of smooth functions that solves the heat equation up to an error
that is integrable in time, with bounds that do not depend on `y`. This replaces the parametrix of
the heat kernel.

## Implementation notes

The functions are `χ (φ z - φ y) Γ_s (φ z - φ y)` in a chart `φ` chosen among finitely many, with
`Γ_s` the Gaussian function with the metric frozen at `y`, and `s₀ = 1`. The measurable structure of
the model space is the Borel one, installed locally. The estimates are proved for one chart, one
private lemma for each item of `IsHeatTest`. The computations that do not involve the Laplacian are
in `BeurlingLandau.Manifold.HeatModel`.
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

/-- Approximate heat kernels `g y s`, `0 < s < s₀`, with time derivative `g' y s`. -/
structure IsHeatTest (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (C s₀ : ℝ) (g g' : M → ℝ → M → ℝ) : Prop where
  C_pos : 0 < C
  s₀_pos : 0 < s₀
  s₀_le : s₀ ≤ 1
  contMDiff : ∀ y s, 0 < s → s < s₀ → ContMDiff I 𝓘(ℝ) ∞ (g y s)
  continuousOn : ∀ y, ContinuousOn (fun p : ℝ × M ↦ g y p.1 p.2) (Set.Ioo 0 s₀ ×ˢ Set.univ)
  continuousOn' : ∀ y, ContinuousOn (fun p : ℝ × M ↦ g' y p.1 p.2) (Set.Ioo 0 s₀ ×ˢ Set.univ)
  hasDerivAt : ∀ y s, 0 < s → s < s₀ → ∀ x, HasDerivAt (fun s ↦ g y s x) (g' y s x) s
  nonneg : ∀ y s, 0 < s → s < s₀ → ∀ x, 0 ≤ g y s x
  le : ∀ y s, 0 < s → s < s₀ → ∀ x, g y s x ≤ C * s ^ (-(finrank ℝ E : ℝ) / 2)
  integral_le : ∀ y s, 0 < s → s < s₀ → ∫ x, g y s x ∂riemannianVolume I M ≤ C
  integral_error : ∀ y s, 0 < s → s < s₀ →
    ∫ x, |g' y s x - laplaceBeltrami I (g y s) x| ∂riemannianVolume I M ≤ C * s ^ (-(1 : ℝ) / 2)
  integral_error_sq : ∀ y s, 0 < s → s < s₀ →
    ∫ x, (g' y s x - laplaceBeltrami I (g y s) x) ^ 2 ∂riemannianVolume I M ≤
      C * s ^ (-1 - (finrank ℝ E : ℝ) / 2)
  tendsto : ∀ y, ∀ f : M → ℝ, Continuous f →
    Tendsto (fun s ↦ ∫ x, f x * g y s x ∂riemannianVolume I M) (𝓝[>] 0) (𝓝 (f y))
  integral_sq : ∀ η : ℝ, 0 < η → ∃ s₁ : ℝ, 0 < s₁ ∧ ∀ s : ℝ, 0 < s → s < s₁ → ∀ y,
    |(8 * Real.pi * s) ^ ((finrank ℝ E : ℝ) / 2) * ∫ x, g y s x ^ 2 ∂riemannianVolume I M - 1| ≤ η

/-! ### The estimates in one chart -/

/-- The properties of an approximate heat kernel at one point `y`, for `0 < s < 1`. -/
private structure HeatAt (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (C : ℝ) (y : M) (g g' : ℝ → M → ℝ) : Prop where
  contMDiff : ∀ s, 0 < s → s < 1 → ContMDiff I 𝓘(ℝ) ∞ (g s)
  continuousOn : ContinuousOn (fun p : ℝ × M ↦ g p.1 p.2) (Set.Ioo 0 1 ×ˢ Set.univ)
  continuousOn' : ContinuousOn (fun p : ℝ × M ↦ g' p.1 p.2) (Set.Ioo 0 1 ×ˢ Set.univ)
  hasDerivAt : ∀ s, 0 < s → s < 1 → ∀ x, HasDerivAt (fun s ↦ g s x) (g' s x) s
  nonneg : ∀ s, 0 < s → s < 1 → ∀ x, 0 ≤ g s x
  le : ∀ s, 0 < s → s < 1 → ∀ x, g s x ≤ C * s ^ (-(finrank ℝ E : ℝ) / 2)
  integral_le : ∀ s, 0 < s → s < 1 → ∫ x, g s x ∂riemannianVolume I M ≤ C
  integral_error : ∀ s, 0 < s → s < 1 →
    ∫ x, |g' s x - laplaceBeltrami I (g s) x| ∂riemannianVolume I M ≤ C * s ^ (-(1 : ℝ) / 2)
  integral_error_sq : ∀ s, 0 < s → s < 1 →
    ∫ x, (g' s x - laplaceBeltrami I (g s) x) ^ 2 ∂riemannianVolume I M ≤
      C * s ^ (-1 - (finrank ℝ E : ℝ) / 2)
  tendsto : ∀ f : M → ℝ, Continuous f →
    Tendsto (fun s ↦ ∫ x, f x * g s x ∂riemannianVolume I M) (𝓝[>] 0) (𝓝 (f y))
  integral_sq : ∀ s : ℝ, 0 < s → s < 1 →
    |(8 * Real.pi * s) ^ ((finrank ℝ E : ℝ) / 2) * ∫ x, g s x ^ 2 ∂riemannianVolume I M - 1| ≤
      C * √s

section Chart

variable {p : M}

variable {r : ℝ} {χ : E → ℝ} {y : E}

/-! #### The approximate heat kernel at a point of the chart -/

/-- `χ (φ z - y) Γ_s (φ z - y)`. -/
private noncomputable def chartTest (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (p : M) (y : E) (χ : E → ℝ) (s : ℝ) : M → ℝ :=
  chartLift I p y fun v ↦ χ v * gaussian (finBasis ℝ E) (chartG I p y) s v

/-- The time derivative of `chartTest`. -/
private noncomputable def chartTest' (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (p : M) (y : E) (χ : E → ℝ) (s : ℝ) : M → ℝ :=
  chartLift I p y fun v ↦ χ v * gaussianDeriv (finBasis ℝ E) (chartG I p y) s v

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- `chartTest` is smooth in the space variable. -/
private lemma contMDiff_chartTest (hχ : IsChartCutoff r χ)
    (hballt : Metric.closedBall y (2 * r) ⊆ (extChartAt I p).target) (s : ℝ) :
    ContMDiff I 𝓘(ℝ) ∞ (chartTest I p y χ s) :=
  contMDiff_chartLift hballt (hχ.mul_eq_zero _) (hχ.contDiff.mul (contDiff_gaussian _ _))

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- `chartTest` and its time derivative are continuous in `(s, z)`. -/
private lemma continuousOn_chartTest (hχ : IsChartCutoff r χ)
    (hballt : Metric.closedBall y (2 * r) ⊆ (extChartAt I p).target) :
    ContinuousOn (fun q : ℝ × M ↦ chartTest I p y χ q.1 q.2) (Set.Ioo 0 1 ×ˢ Set.univ) ∧
    ContinuousOn (fun q : ℝ × M ↦ chartTest' I p y χ q.1 q.2) (Set.Ioo 0 1 ×ˢ Set.univ) := by
  have hχj : ContinuousOn (fun q : ℝ × E ↦ χ q.2) (Set.Ioo 0 1 ×ˢ Set.univ) :=
    (hχ.contDiff.continuous.comp continuous_snd).continuousOn
  have h := continuousOn_gaussian_family (e := finBasis ℝ E) (chartG I p y)
  exact ⟨continuousOn_chartLift hballt (fun s ↦ hχ.mul_eq_zero _) (hχj.mul h.1),
    continuousOn_chartLift hballt (fun s ↦ hχ.mul_eq_zero _) (hχj.mul h.2)⟩

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- `chartTest'` is the time derivative of `chartTest`. -/
private lemma hasDerivAt_chartTest {s : ℝ} (hs : 0 < s) (x : M) :
    HasDerivAt (fun s ↦ chartTest I p y χ s x) (chartTest' I p y χ s x) s := by
  by_cases hx : x ∈ (extChartAt I p).source
  · simp only [chartTest, chartTest', chartLift, Set.indicator_of_mem hx]
    exact (hasDerivAt_gaussian _ hs _).const_mul _
  · simp only [chartTest, chartTest', chartLift, Set.indicator_of_notMem hx]
    exact hasDerivAt_const _ _

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- `chartTest` is nonnegative. -/
private lemma chartTest_nonneg (hχ : IsChartCutoff r χ) {s : ℝ} (hs : 0 < s) (x : M) :
    0 ≤ chartTest I p y χ s x := by
  by_cases hx : x ∈ (extChartAt I p).source
  · simp only [chartTest, chartLift, Set.indicator_of_mem hx]
    exact mul_nonneg (hχ.nonneg _) (gaussian_nonneg _ hs _)
  · simp only [chartTest, chartLift, Set.indicator_of_notMem hx, le_refl]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The bound `chartTest ≤ C s^{-n/2}`. -/
private lemma chartTest_le (hχ : IsChartCutoff r χ)
    {c0 C0 : ℝ} (hc0 : 0 < c0) (hC0 : 0 < C0)
    (hΓ : ∀ s : ℝ, 0 < s → ∀ v : E, gaussian (finBasis ℝ E) (chartG I p y) s v ≤
      C0 * s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-c0 * ‖v‖ ^ 2 / s))
    {s : ℝ} (hs : 0 < s) (x : M) :
    chartTest I p y χ s x ≤ C0 * s ^ (-(finrank ℝ E : ℝ) / 2) := by
  have hΓ0 := gaussian_nonneg (e := finBasis ℝ E) (chartG I p y) hs
  by_cases hx : x ∈ (extChartAt I p).source
  swap
  · simp only [chartTest, chartLift, Set.indicator_of_notMem hx]
    positivity
  simp only [chartTest, chartLift, Set.indicator_of_mem hx]
  refine (mul_le_of_le_one_left (hΓ0 _) (hχ.le_one _)).trans ((hΓ s hs _).trans ?_)
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  rw [neg_mul, neg_div]
  exact neg_nonpos.2 (by positivity)

omit [I.Boundaryless] in
/-- The integral of `chartTest` is bounded uniformly in `s`. -/
private lemma integral_chartTest_le (hχ : IsChartCutoff r χ) {U : Set E} (hUm : MeasurableSet U)
    (hUt : U ⊆ (extChartAt I p).target) (hball : Metric.closedBall y (2 * r) ⊆ U)
    (hApos : (chartG I p y).PosDef) {R m : ℝ} (hR0 : 0 ≤ R) (hρR : ∀ x ∈ U, chartRho I p x ≤ R)
    (hm0 : 0 < m) (hρy : m ≤ chartRho I p y) {s : ℝ} (hs : 0 < s) :
    ∫ x, chartTest I p y χ s x ∂riemannianVolume I M ≤ R / m := by
  set A := chartG I p y
  have hΓ0 := gaussian_nonneg (e := finBasis ℝ E) A hs
  have hΓint := integral_gaussian (e := finBasis ℝ E) hApos hs
  have hρA : chartRho I p y = √A.det := chartVolumeDensity_def p _
  have h := integral_mul_chartLift (I := I) (p := p) (y := y) hUm hUt hball
    (hχ.mul_eq_zero (gaussian (finBasis ℝ E) A s)) (F := id) rfl (fun _ ↦ 1)
  simp only [one_mul, id] at h
  rw [chartTest, h]
  refine (setIntegral_le_of_le hUm (k := fun x ↦ R * gaussian (finBasis ℝ E) A s (x - y))
    (fun x ↦ mul_nonneg hR0 (hΓ0 _)) ((hΓint.1.comp_sub_right y).const_mul R)
    (fun x _ ↦ mul_nonneg (chartRho_nonneg x) (mul_nonneg (hχ.nonneg _) (hΓ0 _)))
    fun x hx ↦ mul_le_mul (hρR x hx) (mul_le_of_le_one_left (hΓ0 _) (hχ.le_one _))
      (mul_nonneg (hχ.nonneg _) (hΓ0 _)) hR0).trans ?_
  rw [integral_const_mul, integral_sub_right_eq_self (gaussian (finBasis ℝ E) A s) y, hΓint.2,
    ← hρA, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hm0 hρy) hR0

/-- The error of `chartTest` in the heat equation. -/
private noncomputable def chartErr (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (p : M) (y : E) (χ : E → ℝ) (s : ℝ) (z : M) : ℝ :=
  chartTest' I p y χ s z - laplaceBeltrami I (chartTest I p y χ s) z

omit [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The support of the error lies over the support of the cut-off function. -/
private lemma mem_of_chartErr_ne_zero (hχ : IsChartCutoff r χ)
    (hballt : Metric.closedBall y (2 * r) ⊆ (extChartAt I p).target) {s : ℝ} {z : M}
    (hz : chartErr I p y χ s z ≠ 0) :
    z ∈ (extChartAt I p).source ∧ extChartAt I p z ∈ Metric.closedBall y (2 * r) := by
  by_cases hzS : z ∈ (extChartAt I p).symm '' Metric.closedBall y (2 * r)
  · obtain ⟨x, hx, rfl⟩ := hzS
    refine ⟨(extChartAt I p).map_target (hballt hx), ?_⟩
    rwa [(extChartAt I p).right_inv (hballt hx)]
  · have hS := isClosed_image_closedBall (I := I) (p := p) hballt
    have h1 : chartTest I p y χ s =ᶠ[𝓝 z] 0 :=
      chartLift_eventuallyEq_zero (hχ.mul_eq_zero _) hzS hS
    have h2 : chartTest' I p y χ s =ᶠ[𝓝 z] 0 :=
      chartLift_eventuallyEq_zero (hχ.mul_eq_zero _) hzS hS
    have h3 : laplaceBeltrami I (chartTest I p y χ s) z = 0 :=
      laplaceBeltrami_eq_zero_of_notMem_tsupport I (notMem_tsupport_iff_eventuallyEq.2 h1)
    exact absurd (by simp only [chartErr, h3, h2.eq_of_nhds, Pi.zero_apply, sub_zero]) hz

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The pointwise bound of the error, from the chart formula for the Laplacian. -/
private lemma abs_chartErr_le (hχ : IsChartCutoff r χ)
    (hballt : Metric.closedBall y (2 * r) ⊆ (extChartAt I p).target)
    {b : E → Fin (finrank ℝ E) → ℝ}
    (hlap : ∀ x ∈ (extChartAt I p).target, ∀ f : M → ℝ,
      ContMDiffAt I 𝓘(ℝ) 2 f ((extChartAt I p).symm x) →
        laplaceBeltrami I f ((extChartAt I p).symm x) =
          ∑ i, ∑ j, Riemannian.Tensor.chartInvGramMatrix (I := I) p ((extChartAt I p).symm x) i j *
            fderiv ℝ (fun u ↦ fderiv ℝ (f ∘ (extChartAt I p).symm) u (finBasis ℝ E j)) x
              (finBasis ℝ E i) +
          ∑ j, b x j * fderiv ℝ (f ∘ (extChartAt I p).symm) x (finBasis ℝ E j))
    {s : ℝ} {x : E} (hx : x ∈ (extChartAt I p).target) {B : ℝ}
    (hB : |χ (x - y) * gaussianDeriv (finBasis ℝ E) (chartG I p y) s (x - y) -
        (∑ i, ∑ j, (chartG I p x)⁻¹ i j *
            fderiv ℝ (fun z ↦ fderiv ℝ
              (fun u ↦ χ (u - y) * gaussian (finBasis ℝ E) (chartG I p y) s (u - y)) z
              (finBasis ℝ E j)) x (finBasis ℝ E i) +
          ∑ j, b x j * fderiv ℝ
            (fun u ↦ χ (u - y) * gaussian (finBasis ℝ E) (chartG I p y) s (u - y)) x
            (finBasis ℝ E j))| ≤ B) :
    |chartErr I p y χ s ((extChartAt I p).symm x)| ≤ B := by
  set F : E → ℝ := fun u ↦ χ (u - y) * gaussian (finBasis ℝ E) (chartG I p y) s (u - y)
  have h1 : (chartTest I p y χ s ∘ (extChartAt I p).symm) =ᶠ[𝓝 x] F :=
    chartLift_comp_eventuallyEq hx
  have h2 : ∀ j, (fun u ↦ fderiv ℝ (chartTest I p y χ s ∘ (extChartAt I p).symm) u
      (finBasis ℝ E j)) =ᶠ[𝓝 x] fun u ↦ fderiv ℝ F u (finBasis ℝ E j) := fun j ↦ by
    filter_upwards [h1.eventuallyEq_nhds] with u hu
    rw [hu.fderiv_eq]
  have h3 := hlap x hx (chartTest I p y χ s)
    (((contMDiff_chartTest hχ hballt s).of_le
      (by exact WithTop.coe_le_coe.2 le_top)).contMDiffAt)
  have h4 : chartTest' I p y χ s ((extChartAt I p).symm x) =
      χ (x - y) * gaussianDeriv (finBasis ℝ E) (chartG I p y) s (x - y) :=
    chartLift_symm hx
  have h5 : Riemannian.Tensor.chartInvGramMatrix (I := I) p ((extChartAt I p).symm x) =
      (chartG I p x)⁻¹ :=
    Riemannian.Tensor.chartInvGramMatrix_def (I := I) p ((extChartAt I p).symm x)
  have h6 : ∀ j, fderiv ℝ (fun u ↦ fderiv ℝ (chartTest I p y χ s ∘ (extChartAt I p).symm) u
      (finBasis ℝ E j)) x = fderiv ℝ (fun u ↦ fderiv ℝ F u (finBasis ℝ E j)) x :=
    fun j ↦ (h2 j).fderiv_eq
  simp only [chartErr, h3, h4, h5, h1.fderiv_eq, h6]
  exact hB

omit [I.Boundaryless] in
/-- The `L¹` norm of the error is `O(s^{-1/2})`. -/
private lemma integral_abs_chartErr_le (hχ : IsChartCutoff r χ) {U : Set E} (hUm : MeasurableSet U)
    (hUt : U ⊆ (extChartAt I p).target) (hball : Metric.closedBall y (2 * r) ⊆ U)
    {R cE CE : ℝ} (hR0 : 0 ≤ R) (hρR : ∀ x ∈ U, chartRho I p x ≤ R) (hcE : 0 < cE) (hCE : 0 < CE)
    {s : ℝ} (hs : 0 < s)
    (herr : ∀ x ∈ U, |chartErr I p y χ s ((extChartAt I p).symm x)| ≤
      CE * s ^ (-(1 : ℝ) / 2) * s ^ (-(finrank ℝ E : ℝ) / 2) *
        Real.exp (-cE * ‖x - y‖ ^ 2 / s)) :
    ∫ z, |chartErr I p y χ s z| ∂riemannianVolume I M ≤
      R * CE * gaussMass E cE * s ^ (-(1 : ℝ) / 2) := by
  have hballt := hball.trans hUt
  rw [integral_eq_setIntegral_chart (I := I) (p := p) hUt fun z hz ↦
    ⟨(mem_of_chartErr_ne_zero hχ hballt (abs_ne_zero.1 hz)).1,
      hball (mem_of_chartErr_ne_zero hχ hballt (abs_ne_zero.1 hz)).2⟩]
  obtain ⟨hi, hv⟩ := integral_scaled_exp (E := E) hcE hs
  have hi' := (hi.comp_sub_right y).const_mul (R * CE * s ^ (-(1 : ℝ) / 2))
  refine (setIntegral_le_of_le hUm (fun x ↦ by positivity) hi' (fun x _ ↦
    mul_nonneg (chartRho_nonneg x) (abs_nonneg _)) fun x hx ↦ ?_).trans_eq ?_
  · refine (mul_le_mul (hρR x hx) (herr x hx) (abs_nonneg _) hR0).trans_eq ?_
    ring
  · rw [integral_const_mul, integral_sub_right_eq_self
      (fun v : E ↦ s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-cE * ‖v‖ ^ 2 / s)) y, hv]
    ring

omit [I.Boundaryless] in
/-- The square of the `L²` norm of the error is `O(s^{-1-n/2})`. -/
private lemma integral_sq_chartErr_le (hχ : IsChartCutoff r χ) {U : Set E} (hUm : MeasurableSet U)
    (hUt : U ⊆ (extChartAt I p).target) (hball : Metric.closedBall y (2 * r) ⊆ U)
    {R cE CE : ℝ} (hR0 : 0 ≤ R) (hρR : ∀ x ∈ U, chartRho I p x ≤ R) (hcE : 0 < cE)
    {s : ℝ} (hs : 0 < s)
    (herr : ∀ x ∈ U, |chartErr I p y χ s ((extChartAt I p).symm x)| ≤
      CE * s ^ (-(1 : ℝ) / 2) * s ^ (-(finrank ℝ E : ℝ) / 2) *
        Real.exp (-cE * ‖x - y‖ ^ 2 / s)) :
    ∫ z, chartErr I p y χ s z ^ 2 ∂riemannianVolume I M ≤
      R * CE ^ 2 * gaussMass E (2 * cE) * s ^ (-1 - (finrank ℝ E : ℝ) / 2) := by
  have hballt := hball.trans hUt
  rw [integral_eq_setIntegral_chart (I := I) (p := p) hUt fun z hz ↦
    ⟨(mem_of_chartErr_ne_zero hχ hballt (ne_zero_pow two_ne_zero hz)).1,
      hball (mem_of_chartErr_ne_zero hχ hballt (ne_zero_pow two_ne_zero hz)).2⟩]
  obtain ⟨hi, hv⟩ := integral_scaled_exp (E := E) (show 0 < 2 * cE by positivity) hs
  have hi' := (hi.comp_sub_right y).const_mul (R * CE ^ 2 * s ^ (-1 - (finrank ℝ E : ℝ) / 2))
  refine (setIntegral_le_of_le hUm (fun x ↦ by positivity) hi' (fun x _ ↦
    mul_nonneg (chartRho_nonneg x) (sq_nonneg _)) fun x hx ↦ ?_).trans_eq ?_
  · have h1 := pow_le_pow_left₀ (abs_nonneg _) (herr x hx) 2
    rw [sq_abs] at h1
    refine (mul_le_mul (hρR x hx) h1 (sq_nonneg _) hR0).trans_eq ?_
    have h2 : (s ^ (-(1 : ℝ) / 2)) ^ 2 * s ^ (-(finrank ℝ E : ℝ) / 2) =
        s ^ (-1 - (finrank ℝ E : ℝ) / 2) := by
      rw [← Real.rpow_mul_natCast hs.le, ← Real.rpow_add hs]
      congr 1
      push_cast
      ring
    have h3 : Real.exp (-cE * ‖x - y‖ ^ 2 / s) ^ 2 =
        Real.exp (-(2 * cE) * ‖x - y‖ ^ 2 / s) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [← h2, ← h3]
    ring
  · rw [integral_const_mul, integral_sub_right_eq_self
      (fun v : E ↦ s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-(2 * cE) * ‖v‖ ^ 2 / s)) y, hv]
    ring

omit [I.Boundaryless] in
/-- The integral of `f` against `chartTest` is an integral against the Gaussian function. -/
private lemma integral_mul_chartTest (hχ : IsChartCutoff r χ) {U : Set E} (hUm : MeasurableSet U)
    (hUt : U ⊆ (extChartAt I p).target) (hball : Metric.closedBall y (2 * r) ⊆ U) (f : M → ℝ)
    (s : ℝ) :
    ∫ z, f z * chartTest I p y χ s z ∂riemannianVolume I M =
      ∫ x, U.indicator (fun x ↦ chartRho I p x * (χ (x - y) * f ((extChartAt I p).symm x))) x *
        gaussian (finBasis ℝ E) (chartG I p y) s (x - y) ∂(finBasis ℝ E).addHaar := by
  have h := integral_mul_chartLift (I := I) (p := p) (y := y) hUm hUt hball
    (hχ.mul_eq_zero (gaussian (finBasis ℝ E) (chartG I p y) s)) (F := id) rfl f
  simp only [id] at h
  rw [chartTest, h, ← integral_indicator hUm]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ U
  · beta_reduce
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    ring
  · beta_reduce
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A bounded function that is continuous at `y` differs from its value at `y` by at most
`ε + L |x - y|`. -/
private lemma exists_abs_sub_le_add_mul_norm {Φ : E → ℝ} {M : ℝ} (hM : ∀ x, |Φ x| ≤ M) {y : E}
    (hc : ContinuousAt Φ y) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x, |Φ x - Φ y| ≤ ε + L * ‖x - y‖ := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hc ε hε
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM y)
  refine ⟨2 * M / δ, by positivity, fun x ↦ ?_⟩
  rcases lt_or_ge ‖x - y‖ δ with hx | hx
  · have h1 := h (x := x) (by rwa [dist_eq_norm])
    rw [Real.dist_eq] at h1
    exact h1.le.trans (le_add_of_nonneg_right (by positivity))
  · have h1 : 2 * M ≤ 2 * M / δ * ‖x - y‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      exact mul_le_mul_of_nonneg_left hx (by positivity)
    have h2 := (abs_sub _ _).trans (add_le_add (hM x) (hM y))
    linarith

/-- `chartTest` is an approximate identity at the point `φ⁻¹ y` as `s → 0`. -/
private lemma tendsto_chartTest (hχ : IsChartCutoff r χ) (hr : 0 < r)
    (hUt : Metric.closedBall (extChartAt I p p) (4 * r) ⊆ (extChartAt I p).target)
    (hy : y ∈ Metric.closedBall (extChartAt I p p) r)
    (hball : Metric.closedBall y (2 * r) ⊆ Metric.closedBall (extChartAt I p p) (4 * r))
    {R m A1 c0 C0 : ℝ} (hR0 : 0 ≤ R)
    (hρR : ∀ x ∈ Metric.closedBall (extChartAt I p p) (4 * r), chartRho I p x ≤ R)
    (hm0 : 0 < m) (hρy : m ≤ chartRho I p y)
    (hmom : ∀ s : ℝ, 0 < s → ∀ Γ : E → ℝ, Continuous Γ → (∀ v, 0 ≤ Γ v) →
      (∀ v, Γ v ≤ C0 * s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-c0 * ‖v‖ ^ 2 / s)) →
      Integrable (fun v ↦ ‖v‖ * Γ v) (finBasis ℝ E).addHaar ∧
      ∫ v, ‖v‖ * Γ v ∂(finBasis ℝ E).addHaar ≤ A1 * √s)
    (hΓle : ∀ s : ℝ, 0 < s → ∀ v : E, gaussian (finBasis ℝ E) (chartG I p y) s v ≤
      C0 * s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-c0 * ‖v‖ ^ 2 / s))
    {f : M → ℝ} (hf : Continuous f) :
    Tendsto (fun s ↦ ∫ x, f x * chartTest I p y χ s x ∂riemannianVolume I M) (𝓝[>] 0)
      (𝓝 (f ((extChartAt I p).symm y))) := by
  set c := extChartAt I p p
  set U := Metric.closedBall c (4 * r)
  have hUm : MeasurableSet U := measurableSet_closedBall
  have hyU : y ∈ U := Metric.closedBall_subset_closedBall (by linarith) hy
  set A := chartG I p y
  have hApos : A.PosDef := posDef_chartG (hUt hyU)
  set Γ : ℝ → E → ℝ := fun s ↦ gaussian (finBasis ℝ E) A s
  have hΓ0 : ∀ s, 0 < s → ∀ v, 0 ≤ Γ s v := fun s hs v ↦ gaussian_nonneg A hs v
  have hΓc : ∀ s, Continuous (Γ s) := fun s ↦ (contDiff_gaussian A s).continuous
  have hρA : chartRho I p y = √A.det := chartVolumeDensity_def p _
  have hΓint : ∀ s, 0 < s → Integrable (Γ s) (finBasis ℝ E).addHaar ∧
      ∫ v, Γ s v ∂(finBasis ℝ E).addHaar = (chartRho I p y)⁻¹ := fun s hs ↦ by
    rw [hρA]
    exact integral_gaussian (e := finBasis ℝ E) hApos hs
  have hρ0 := chartRho_nonneg (I := I) (p := p)
  have hρs := contDiffOn_chartRho (I := I) (p := p)
  have hρc : ContinuousOn (chartRho I p) U := hρs.continuousOn.mono hUt
  have hρyy : 0 < chartRho I p y := hm0.trans_le hρy
  have hχc := hχ.contDiff.continuous
  obtain ⟨Fb, hFb⟩ := (isCompact_univ (X := M)).exists_bound_of_continuousOn hf.continuousOn
  have hFb' : ∀ z, |f z| ≤ Fb := fun z ↦ hFb z (Set.mem_univ z)
  have hFb0 : 0 ≤ Fb := (abs_nonneg _).trans (hFb' p)
  set Φ : E → ℝ := U.indicator fun x ↦
    chartRho I p x * (χ (x - y) * f ((extChartAt I p).symm x)) with hΦ
  have hΦm : AEStronglyMeasurable Φ (finBasis ℝ E).addHaar := by
    refine (aestronglyMeasurable_indicator_iff hUm).2
      (ContinuousOn.aestronglyMeasurable ?_ hUm)
    exact hρc.mul ((hχc.comp (continuous_id.sub continuous_const)).continuousOn.mul
      (hf.comp_continuousOn ((continuousOn_extChartAt_symm p).mono hUt)))
  have hI : ∀ s, ∫ z, f z * chartTest I p y χ s z ∂riemannianVolume I M =
      ∫ x, Φ x * Γ s (x - y) ∂(finBasis ℝ E).addHaar := fun s ↦
    integral_mul_chartTest hχ hUm hUt hball f s
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' : ℝ := ε * m / 2 with hε'
  have hε'0 : 0 < ε' := by positivity
  have hyt := (isOpen_extChartAt_target (I := I) p).mem_nhds (hUt hyU)
  have hyU' : U ∈ 𝓝 y := by
    refine Filter.mem_of_superset (Metric.closedBall_mem_nhds y (show 0 < 2 * r by positivity)) ?_
    exact hball
  have hcont : ContinuousAt Φ y := by
    refine ContinuousAt.congr ?_ (Filter.eventuallyEq_of_mem hyU' fun x hx ↦
      (Set.indicator_of_mem hx _).symm)
    exact (hρs.continuousOn.continuousAt hyt).mul
      ((hχc.comp (continuous_id.sub continuous_const)).continuousAt.mul
        (hf.continuousAt.comp ((continuousOn_extChartAt_symm p).continuousAt hyt)))
  have hΦb : ∀ x, |Φ x| ≤ R * Fb := by
    intro x
    by_cases hx : x ∈ U
    · rw [hΦ, Set.indicator_of_mem hx, abs_mul, abs_mul, abs_of_nonneg (hρ0 x),
        abs_of_nonneg (hχ.nonneg _)]
      exact mul_le_mul (hρR x hx)
        ((mul_le_of_le_one_left (abs_nonneg _) (hχ.le_one _)).trans (hFb' _))
        (mul_nonneg (hχ.nonneg _) (abs_nonneg _)) hR0
    · rw [hΦ, Set.indicator_of_notMem hx, abs_zero]
      positivity
  set a : ℝ := chartRho I p y * f ((extChartAt I p).symm y) with ha
  have hΦy : Φ y = a := by
    rw [hΦ, Set.indicator_of_mem hyU, sub_self, hχ.eq_one 0 (by rw [norm_zero]; exact hr.le),
      one_mul]
  obtain ⟨B, hB0, hpt⟩ := exists_abs_sub_le_add_mul_norm hΦb hcont hε'0
  rw [hΦy] at hpt
  have htend : Tendsto (fun s : ℝ ↦ B * (A1 * √s)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun s : ℝ ↦ B * (A1 * √s)) := by fun_prop
    have h0 := h.tendsto 0
    rw [Real.sqrt_zero, mul_zero, mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  filter_upwards [htend.eventually_lt_const (half_pos hε), self_mem_nhdsWithin] with s h1 hs
  replace hs : 0 < s := hs
  obtain ⟨hmi, hmv⟩ := hmom s hs (Γ s) (hΓc s) (hΓ0 s hs) (hΓle s hs)
  have h2 := abs_integral_mul_sub_le (hΓ0 s hs) (hΓint s hs).1 hmi hΦm (y := y) hpt
  have h3 : a * (chartRho I p y)⁻¹ = f ((extChartAt I p).symm y) := by
    rw [ha]
    field_simp
  rw [(hΓint s hs).2, h3, ← hI] at h2
  rw [Real.dist_eq]
  refine h2.trans_lt ?_
  have h4 : ε' * (chartRho I p y)⁻¹ ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left (inv_anti₀ hm0 hρy) hε'0.le).trans_eq ?_
    rw [hε']
    field_simp
  have h5 := mul_le_mul_of_nonneg_left hmv hB0
  linarith

omit [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The density `ρ χ²` of the square of the cut-off Gaussian differs from `ρ (y)` by `O(|x - y|)`.
-/
private lemma abs_indicator_chartRho_mul_sq_sub_le (hχ : IsChartCutoff r χ) (hr : 0 < r) {c : E}
    (hy : y ∈ Metric.closedBall c r) {R L : ℝ} (hR0 : 0 ≤ R)
    (hρR : ∀ x ∈ Metric.closedBall c (4 * r), chartRho I p x ≤ R) (hL0 : 0 ≤ L)
    (hρL : ∀ x ∈ Metric.closedBall c (4 * r), ∀ z ∈ Metric.closedBall c (4 * r),
      |chartRho I p x - chartRho I p z| ≤ L * ‖x - z‖) (x : E) :
    |(Metric.closedBall c (4 * r)).indicator (fun x ↦ chartRho I p x * χ (x - y) ^ 2) x -
      chartRho I p y| ≤ (L + 2 * R / r) * ‖x - y‖ := by
  set U := Metric.closedBall c (4 * r) with hU
  have hyU : y ∈ U := Metric.closedBall_subset_closedBall (by linarith) hy
  have hyc : ‖y - c‖ ≤ r := by rwa [← dist_eq_norm]
  have hρ0 := chartRho_nonneg (I := I) (p := p)
  have hfar : r ≤ ‖x - y‖ → 2 * R ≤ (L + 2 * R / r) * ‖x - y‖ := fun h ↦ by
    have h1 : 2 * R ≤ 2 * R / r * ‖x - y‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact le_add_of_nonneg_left hL0
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx]
    rcases le_or_gt ‖x - y‖ r with h | h
    · rw [hχ.eq_one _ h, one_pow, mul_one]
      refine (hρL x hx y hyU).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact le_add_of_nonneg_right (by positivity)
    · refine le_trans ?_ (hfar h.le)
      have h1 : chartRho I p x * χ (x - y) ^ 2 ≤ R :=
        (mul_le_of_le_one_right (hρ0 x) (pow_le_one₀ (hχ.nonneg _) (hχ.le_one _))).trans
          (hρR x hx)
      have h2 : 0 ≤ chartRho I p x * χ (x - y) ^ 2 := mul_nonneg (hρ0 x) (sq_nonneg _)
      have h3 := hρR y hyU
      have := hρ0 y
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [Set.indicator_of_notMem hx, zero_sub, abs_neg, abs_of_nonneg (hρ0 _)]
    have h1 : r ≤ ‖x - y‖ := by
      rw [hU, Metric.mem_closedBall, dist_eq_norm, not_le] at hx
      have := norm_sub_le_norm_sub_add_norm_sub x y c
      linarith
    refine le_trans ?_ (hfar h1)
    have := hρR y hyU
    linarith

omit [I.Boundaryless] in
/-- The square of the `L²` norm of `chartTest` is `(8πs)^{-n/2} (1 + O(√s))`. -/
private lemma abs_integral_sq_chartTest_le (hχ : IsChartCutoff r χ) (hr : 0 < r)
    (hUt : Metric.closedBall (extChartAt I p p) (4 * r) ⊆ (extChartAt I p).target)
    (hy : y ∈ Metric.closedBall (extChartAt I p p) r)
    (hball : Metric.closedBall y (2 * r) ⊆ Metric.closedBall (extChartAt I p p) (4 * r))
    {R L A1 c0 C0 : ℝ} (hR0 : 0 ≤ R)
    (hρR : ∀ x ∈ Metric.closedBall (extChartAt I p p) (4 * r), chartRho I p x ≤ R)
    (hρy : 0 < chartRho I p y) (hL0 : 0 ≤ L)
    (hρL : ∀ x ∈ Metric.closedBall (extChartAt I p p) (4 * r),
      ∀ z ∈ Metric.closedBall (extChartAt I p p) (4 * r),
        |chartRho I p x - chartRho I p z| ≤ L * ‖x - z‖)
    (hA10 : 0 ≤ A1)
    (hmom : ∀ s : ℝ, 0 < s → ∀ Γ : E → ℝ, Continuous Γ → (∀ v, 0 ≤ Γ v) →
      (∀ v, Γ v ≤ C0 * s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-c0 * ‖v‖ ^ 2 / s)) →
      Integrable (fun v ↦ ‖v‖ * Γ v) (finBasis ℝ E).addHaar ∧
      ∫ v, ‖v‖ * Γ v ∂(finBasis ℝ E).addHaar ≤ A1 * √s)
    (hΓle : ∀ s : ℝ, 0 < s → ∀ v : E, gaussian (finBasis ℝ E) (chartG I p y) s v ≤
      C0 * s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-c0 * ‖v‖ ^ 2 / s))
    {s : ℝ} (hs : 0 < s) :
    |(8 * Real.pi * s) ^ ((finrank ℝ E : ℝ) / 2) *
        ∫ x, chartTest I p y χ s x ^ 2 ∂riemannianVolume I M - 1| ≤ (L + 2 * R / r) * A1 * √s := by
  set c := extChartAt I p p
  set U := Metric.closedBall c (4 * r)
  have hUm : MeasurableSet U := measurableSet_closedBall
  have hyU : y ∈ U := Metric.closedBall_subset_closedBall (by linarith) hy
  set A := chartG I p y
  have hApos : A.PosDef := posDef_chartG (hUt hyU)
  set Γ : ℝ → E → ℝ := fun s ↦ gaussian (finBasis ℝ E) A s
  have hΓ0 : ∀ s, 0 < s → ∀ v, 0 ≤ Γ s v := fun s hs v ↦ gaussian_nonneg A hs v
  have hΓc : ∀ s, Continuous (Γ s) := fun s ↦ (contDiff_gaussian A s).continuous
  have hρA : chartRho I p y = √A.det := chartVolumeDensity_def p _
  have hΓint : ∀ s, 0 < s → Integrable (Γ s) (finBasis ℝ E).addHaar ∧
      ∫ v, Γ s v ∂(finBasis ℝ E).addHaar = (chartRho I p y)⁻¹ := fun s hs ↦ by
    rw [hρA]
    exact integral_gaussian (e := finBasis ℝ E) hApos hs
  have hρc : ContinuousOn (chartRho I p) U :=
    (contDiffOn_chartRho (I := I) (p := p)).continuousOn.mono hUt
  have hχc := hχ.contDiff.continuous
  set Lsq : ℝ := L + 2 * R / r
  have hLsq0 : 0 ≤ Lsq := by positivity
  have hs2 : 0 < s / 2 := by positivity
  set Φ : E → ℝ := U.indicator fun x ↦ chartRho I p x * χ (x - y) ^ 2 with hΦ
  have hΦm : AEStronglyMeasurable Φ (finBasis ℝ E).addHaar := by
    refine (aestronglyMeasurable_indicator_iff hUm).2 (ContinuousOn.aestronglyMeasurable ?_ hUm)
    exact hρc.mul ((hχc.comp (continuous_id.sub continuous_const)).pow 2).continuousOn
  have hI : (8 * Real.pi * s) ^ ((finrank ℝ E : ℝ) / 2) *
      ∫ z, chartTest I p y χ s z ^ 2 ∂riemannianVolume I M =
      ∫ x, Φ x * Γ (s / 2) (x - y) ∂(finBasis ℝ E).addHaar := by
    have h := integral_mul_chartLift (I := I) (p := p) (y := y) hUm hUt hball
      (hχ.mul_eq_zero (Γ s)) (F := fun t ↦ t ^ 2) (zero_pow two_ne_zero) (fun _ ↦ 1)
    simp only [one_mul] at h
    rw [chartTest, h, ← integral_indicator hUm, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ U
    swap
    · simp only [hΦ]
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul, mul_zero]
    have h1 : Γ s (x - y) ^ 2 =
        (8 * Real.pi * s) ^ (-(finrank ℝ E : ℝ) / 2) * Γ (s / 2) (x - y) := gaussian_sq A hs _
    have h2 : (8 * Real.pi * s) ^ ((finrank ℝ E : ℝ) / 2) *
        (8 * Real.pi * s) ^ (-(finrank ℝ E : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity), neg_div, add_neg_cancel, Real.rpow_zero]
    simp only [hΦ]
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_pow, h1]
    linear_combination (chartRho I p x * χ (x - y) ^ 2 * Γ (s / 2) (x - y)) * h2
  have hpt : ∀ x, |Φ x - chartRho I p y| ≤ 0 + Lsq * ‖x - y‖ := fun x ↦ by
    rw [zero_add]
    exact abs_indicator_chartRho_mul_sq_sub_le hχ hr hy hR0 hρR hL0 hρL x
  obtain ⟨hmi, hmv⟩ := hmom (s / 2) hs2 (Γ (s / 2)) (hΓc _) (hΓ0 _ hs2) (hΓle _ hs2)
  have h2 := abs_integral_mul_sub_le (hΓ0 _ hs2) (hΓint _ hs2).1 hmi hΦm (y := y) hpt
  rw [(hΓint _ hs2).2, mul_inv_cancel₀ hρy.ne', zero_mul, zero_add, ← hI] at h2
  have h3 : √(s / 2) ≤ √s := Real.sqrt_le_sqrt (by linarith)
  refine h2.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hmv.trans (mul_le_mul_of_nonneg_left h3 hA10)) hLsq0

end Chart

/-- The approximate heat kernels at the points near the centre of one chart, with uniform constants.
-/
private lemma exists_heatAt_chart (p : M) : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 < C ∧
    ∀ y ∈ (extChartAt I p).source, extChartAt I p y ∈ Metric.closedBall (extChartAt I p p) r →
      ∀ C' : ℝ, C ≤ C' → ∃ g g' : ℝ → M → ℝ, HeatAt I C' y g g' := by
  set c := extChartAt I p p
  -- the radius
  obtain ⟨r, hr, hUt⟩ : ∃ r : ℝ, 0 < r ∧ Metric.closedBall c (4 * r) ⊆ (extChartAt I p).target := by
    obtain ⟨ε, hε, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target (I := I) p))
    refine ⟨ε / 4, by positivity, ?_⟩
    rwa [mul_div_cancel₀ ε four_ne_zero]
  set K := Metric.closedBall c r
  set U := Metric.closedBall c (4 * r)
  have hUm : MeasurableSet U := measurableSet_closedBall
  have hKU : K ⊆ U := Metric.closedBall_subset_closedBall (by linarith)
  have hKc : IsCompact K := isCompact_closedBall _ _
  obtain ⟨b, hbc, hlap⟩ := exists_laplaceBeltrami_chart (I := I) (M := M) p
  obtain ⟨χ, hχ⟩ := exists_isChartCutoff (E := E) hr
  -- uniform constants
  obtain ⟨c0, C0, hc0, hC0, hΓ⟩ := exists_gaussian_le (e := finBasis ℝ E) (G := chartG I p) hKc
    (continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
      (contDiffOn_chartG i j).continuousOn.mono (hKU.trans hUt))
    fun y hy ↦ posDef_chartG (hUt (hKU hy))
  obtain ⟨cE, CE, hcE, hCE, hheat⟩ := exists_heat_error_le (e := finBasis ℝ E) (G := chartG I p)
    (b := b) hKc hKU (isCompact_closedBall _ _) (convex_closedBall _ _)
    (fun y hy ↦ posDef_chartG (hUt hy))
    (fun i j ↦ ⟨_, isOpen_extChartAt_target p, hUt, contDiffOn_chartG i j⟩) (hbc.mono hUt)
    hχ.contDiff hχ.compactSupport
  obtain ⟨R, m, L, hR0, hm0, hL0, hρR, hm, hρL⟩ := exists_chartRho_bounds hr hUt
  obtain ⟨A1, hA10, hmom⟩ := integral_norm_mul_le (E := E) hc0 hC0
  have hJ1 := gaussMass_nonneg (E := E) cE
  have hJ2 := gaussMass_nonneg (E := E) (2 * cE)
  set C1 : ℝ := R / m
  set C2 : ℝ := R * CE * gaussMass E cE
  set C3 : ℝ := R * CE ^ 2 * gaussMass E (2 * cE)
  set C4 : ℝ := (L + 2 * R / r) * A1
  have hC10 : 0 ≤ C1 := by positivity
  have hC20 : 0 ≤ C2 := by positivity
  have hC30 : 0 ≤ C3 := by positivity
  have hC40 : 0 ≤ C4 := by positivity
  refine ⟨r, hr, C0 + C1 + C2 + C3 + C4, by linarith, fun y hy hyK C' hC' ↦ ?_⟩
  have hyy : (extChartAt I p).symm (extChartAt I p y) = y := (extChartAt I p).left_inv hy
  set ŷ := extChartAt I p y
  change ŷ ∈ K at hyK
  have hŷc : ‖ŷ - c‖ ≤ r := by rwa [← dist_eq_norm]
  have hball : Metric.closedBall ŷ (2 * r) ⊆ U :=
    Metric.closedBall_subset_closedBall' (by rw [dist_eq_norm]; linarith)
  have hballt := hball.trans hUt
  have hρy : m ≤ chartRho I p ŷ := hm ŷ hyK
  have herr : ∀ s, 0 < s → s < 1 → ∀ x ∈ U, |chartErr I p ŷ χ s ((extChartAt I p).symm x)| ≤
      CE * s ^ (-(1 : ℝ) / 2) * s ^ (-(finrank ℝ E : ℝ) / 2) *
        Real.exp (-cE * ‖x - ŷ‖ ^ 2 / s) := fun s hs hs1 x hx ↦
    abs_chartErr_le hχ hballt hlap (hUt hx) (hheat ŷ hyK s hs hs1.le x hx)
  have hC'0 : C0 ≤ C' ∧ C1 ≤ C' ∧ C2 ≤ C' ∧ C3 ≤ C' ∧ C4 ≤ C' :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨hC'0, hC'1, hC'2, hC'3, hC'4⟩ := hC'0
  refine ⟨chartTest I p ŷ χ, chartTest' I p ŷ χ,
    { contMDiff := fun s _ _ ↦ contMDiff_chartTest hχ hballt s
      continuousOn := (continuousOn_chartTest hχ hballt).1
      continuousOn' := (continuousOn_chartTest hχ hballt).2
      hasDerivAt := fun s hs _ x ↦ hasDerivAt_chartTest hs x
      nonneg := fun s hs _ x ↦ chartTest_nonneg hχ hs x
      le := fun s hs _ x ↦ (chartTest_le hχ hc0 hC0 (hΓ ŷ hyK) hs x).trans
        (mul_le_mul_of_nonneg_right hC'0 (Real.rpow_nonneg hs.le _))
      integral_le := fun s hs _ ↦ (integral_chartTest_le hχ hUm hUt hball
        (posDef_chartG (hUt (hKU hyK))) hR0 hρR hm0 hρy hs).trans hC'1
      integral_error := fun s hs hs1 ↦ (integral_abs_chartErr_le hχ hUm hUt hball hR0 hρR hcE hCE
        hs (herr s hs hs1)).trans (mul_le_mul_of_nonneg_right hC'2 (Real.rpow_nonneg hs.le _))
      integral_error_sq := fun s hs hs1 ↦ (integral_sq_chartErr_le hχ hUm hUt hball hR0 hρR hcE
        hs (herr s hs hs1)).trans (mul_le_mul_of_nonneg_right hC'3 (Real.rpow_nonneg hs.le _))
      tendsto := fun f hf ↦ ?_
      integral_sq := fun s hs _ ↦ (abs_integral_sq_chartTest_le hχ hr hUt hyK hball hR0 hρR
        (hm0.trans_le hρy) hL0 hρL hA10 hmom (hΓ ŷ hyK) hs).trans
        (mul_le_mul_of_nonneg_right hC'4 (Real.sqrt_nonneg _)) }⟩
  have h := tendsto_chartTest hχ hr hUt hyK hball hR0 hρR hm0 hρy hmom (hΓ ŷ hyK) hf
  rwa [hyy] at h

variable (I M) in
/-- A compact Riemannian manifold has approximate heat kernels. -/
theorem exists_isHeatTest : ∃ (C s₀ : ℝ) (g g' : M → ℝ → M → ℝ), IsHeatTest I C s₀ g g' := by
  choose r hr C hC h using exists_heatAt_chart (I := I) (M := M)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun p : M ↦ (extChartAt I p).source ∩
      extChartAt I p ⁻¹' Metric.ball (extChartAt I p p) (r p)) fun p _ ↦
    (isOpen_extChartAt_preimage' p Metric.isOpen_ball).mem_nhds
      ⟨mem_extChartAt_source p, Metric.mem_ball_self (hr p)⟩
  set C' : ℝ := 1 + ∑ p ∈ t, C p
  have hC'0 : 0 < C' := by
    have := Finset.sum_nonneg (s := t) fun p _ ↦ (hC p).le
    linarith
  have hy : ∀ y : M, ∃ g g' : ℝ → M → ℝ, HeatAt I C' y g g' := fun y ↦ by
    obtain ⟨p, hp, hyp⟩ := Set.mem_iUnion₂.1 (ht.2 (Set.mem_univ y))
    refine h p y hyp.1 (Metric.ball_subset_closedBall hyp.2) C' ?_
    have := Finset.single_le_sum (f := C) (fun p _ ↦ (hC p).le) hp
    linarith
  choose g g' hg using hy
  refine ⟨C', 1, g, g',
    { C_pos := hC'0
      s₀_pos := one_pos
      s₀_le := le_rfl
      contMDiff := fun y ↦ (hg y).contMDiff
      continuousOn := fun y ↦ (hg y).continuousOn
      continuousOn' := fun y ↦ (hg y).continuousOn'
      hasDerivAt := fun y ↦ (hg y).hasDerivAt
      nonneg := fun y ↦ (hg y).nonneg
      le := fun y ↦ (hg y).le
      integral_le := fun y ↦ (hg y).integral_le
      integral_error := fun y ↦ (hg y).integral_error
      integral_error_sq := fun y ↦ (hg y).integral_error_sq
      tendsto := fun y ↦ (hg y).tendsto
      integral_sq := fun η hη ↦ ?_ }⟩
  refine ⟨min 1 ((η / C') ^ 2), lt_min one_pos (by positivity), fun s hs hs1 y ↦ ?_⟩
  refine ((hg y).integral_sq s hs (hs1.trans_le (min_le_left _ _))).trans ?_
  have h1 : √s ≤ η / C' := by
    rw [Real.sqrt_le_left (by positivity)]
    exact (hs1.trans_le (min_le_right _ _)).le
  refine (mul_le_mul_of_nonneg_left h1 hC'0.le).trans_eq ?_
  rw [mul_div_cancel₀ η hC'0.ne']

end BL
