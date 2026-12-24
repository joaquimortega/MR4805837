/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Defs

/-!
# The Riemann-Lebesgue lemma for functions of the distance

If `F` is integrable and the image of the measure under `δ` has a density, the integrals of
`F cos (Λ δ - φ)` tend to zero when `Λ → ∞`, uniformly in the phase `φ`.

## Implementation notes

The positive and the negative parts of `F` are treated separately: the image under `δ` of the
finite measure `F^± μ` has a density, and the Riemann-Lebesgue lemma of Mathlib applies to it.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

namespace LinearStatistics

/-- The Riemann-Lebesgue lemma on `ℝ` for the complex exponential. -/
private lemma tendsto_integral_ofReal_mul_cexp {ι : Type*} {l : Filter ι} (G : ℝ → ℝ)
    {Λ : ι → ℝ} (hΛ : Tendsto Λ l atTop) :
    Tendsto (fun i ↦ ∫ t, (G t : ℂ) * Complex.exp ((Λ i * t : ℝ) * Complex.I)) l (𝓝 0) := by
  have h : Tendsto (fun i ↦ -(Λ i / (2 * Real.pi))) l (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp (hΛ.atTop_div_const Real.two_pi_pos)).mono_right
      atBot_le_cocompact
  refine ((Real.tendsto_integral_exp_smul_cocompact fun t ↦ (G t : ℂ)).comp h).congr fun i ↦ ?_
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm (G t : ℂ),
    show 2 * Real.pi * -(t * -(Λ i / (2 * Real.pi))) = Λ i * t by field_simp]

/-- The Riemann-Lebesgue lemma on `ℝ` for a cosine with an arbitrary phase. -/
private lemma tendsto_integral_mul_cos_real {ι : Type*} {l : Filter ι} {G : ℝ → ℝ}
    (hG : Integrable G) {Λ φ : ι → ℝ} (hΛ : Tendsto Λ l atTop) :
    Tendsto (fun i ↦ ∫ t, G t * Real.cos (Λ i * t - φ i)) l (𝓝 0) := by
  set z : ι → ℂ := fun i ↦ ∫ t, (G t : ℂ) * Complex.exp ((Λ i * t : ℝ) * Complex.I) with hz
  have h0 : Tendsto (fun i ↦ ‖z i‖) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_integral_ofReal_mul_cexp G hΛ)
  refine squeeze_zero_norm (fun i ↦ ?_) h0
  have hi : Integrable (fun t ↦ (G t : ℂ) * Complex.exp ((Λ i * t : ℝ) * Complex.I)) := by
    refine hG.ofReal.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun t ↦ ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have e : ∫ t, G t * Real.cos (Λ i * t - φ i) =
      (Complex.exp ((-(φ i) : ℝ) * Complex.I) * z i).re := by
    rw [hz, ← integral_const_mul, ← RCLike.re_eq_complex_re, ← integral_re (hi.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [RCLike.re_eq_complex_re, mul_left_comm, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, neg_add_eq_sub]
  rw [e, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The case of a nonnegative function: the image of `F μ` under `δ` has a density. -/
private lemma tendsto_integral_toReal_mul_cos {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {l : Filter ι} {g : X → ℝ≥0∞} (hg : AEMeasurable g μ) (hg' : ∫⁻ x, g x ∂μ ≠ ∞) {δ : X → ℝ}
    (hδ : Measurable δ) (hac : μ.map δ ≪ volume) {Λ φ : ι → ℝ} (hΛ : Tendsto Λ l atTop) :
    Tendsto (fun i ↦ ∫ x, (g x).toReal * Real.cos (Λ i * δ x - φ i) ∂μ) l (𝓝 0) := by
  set m := (μ.withDensity g).map δ with hm
  have : IsFiniteMeasure (μ.withDensity g) := isFiniteMeasure_withDensity hg'
  have hmac : m ≪ volume := ((withDensity_absolutelyContinuous μ g).map hδ).trans hac
  refine (tendsto_integral_mul_cos_real (G := fun t ↦ (m.rnDeriv volume t).toReal)
    Measure.integrable_toReal_rnDeriv hΛ (φ := φ)).congr fun i ↦ ?_
  have h1 : ∫ t, (m.rnDeriv volume t).toReal * Real.cos (Λ i * t - φ i) =
      ∫ t, Real.cos (Λ i * t - φ i) ∂m := by
    simpa only [smul_eq_mul] using integral_rnDeriv_smul hmac
      (f := fun t ↦ Real.cos (Λ i * t - φ i))
  rw [h1, hm, integral_map hδ.aemeasurable (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul₀ hg (ae_lt_top' hg hg')]
  simp only [smul_eq_mul]

/-- `∫ F(x) cos (Λ_i δ(x) - φ_i) dμ(x) → 0` if `Λ_i → ∞` and the image of `μ` under `δ` is
absolutely continuous. The phases `φ_i` are arbitrary. -/
theorem tendsto_integral_mul_cos {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {l : Filter ι} {F : X → ℝ} (hF : Integrable F μ) {δ : X → ℝ} (hδ : Measurable δ)
    (hac : μ.map δ ≪ volume) {Λ φ : ι → ℝ} (hΛ : Tendsto Λ l atTop) :
    Tendsto (fun i ↦ ∫ x, F x * Real.cos (Λ i * δ x - φ i) ∂μ) l (𝓝 0) := by
  have hp : ∫⁻ x, ENNReal.ofReal (F x) ∂μ ≠ ∞ := hF.lintegral_lt_top.ne
  have hn : ∫⁻ x, ENNReal.ofReal (-F x) ∂μ ≠ ∞ := hF.neg.lintegral_lt_top.ne
  have h := (tendsto_integral_toReal_mul_cos hF.aemeasurable.ennreal_ofReal hp hδ hac hΛ
    (φ := φ)).sub (tendsto_integral_toReal_mul_cos hF.aemeasurable.neg.ennreal_ofReal hn hδ hac hΛ
    (φ := φ))
  rw [sub_zero] at h
  refine h.congr fun i ↦ ?_
  have hi : ∀ G : X → ℝ, Integrable G μ → Integrable
      (fun x ↦ (ENNReal.ofReal (G x)).toReal * Real.cos (Λ i * δ x - φ i)) μ := by
    intro G hG
    refine Integrable.mul_bdd (c := 1) ?_ (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    · simpa only [ENNReal.toReal_ofReal'] using hG.pos_part
    · exact Real.abs_cos_le_one _
  rw [← integral_sub (hi F hF) (hi _ hF.neg)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.neg_apply]
  rw [← sub_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', max_zero_sub_max_neg_zero_eq_self]

/-- A null set of radii gives a null set of `ℝ^d`: polar coordinates. -/
private lemma volume_preimage_norm_eq_zero {d : ℕ} (hd : 1 ≤ d) {T : Set ℝ}
    (hT : MeasurableSet T) (h0 : volume T = 0) :
    volume ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) ⁻¹' T) = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hn : ∀ n : ℕ, volume ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) ⁻¹' (T ∩ Iio (n : ℝ)))
      = 0 := by
    intro n
    set A := (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) ⁻¹' (T ∩ Iio (n : ℝ))
    have hAm : MeasurableSet A := measurable_norm (hT.inter measurableSet_Iio)
    have hAt : volume A ≠ ∞ := by
      refine measure_ne_top_of_subset (fun x hx ↦ ?_)
        (measure_ball_lt_top (μ := volume) (x := (0 : EuclideanSpace ℝ (Fin d)))
          (r := (n : ℝ))).ne
      rw [mem_ball_zero_iff]
      exact (show ‖x‖ ∈ T ∩ Iio (n : ℝ) from hx).2
    have h := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d)))
      ((T ∩ Iio (n : ℝ)).indicator (1 : ℝ → ℝ))
    have h1 : ∫ x : EuclideanSpace ℝ (Fin d), (T ∩ Iio (n : ℝ)).indicator (1 : ℝ → ℝ) ‖x‖ =
        volume.real A := integral_indicator_one hAm
    have h2 : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) •
        (T ∩ Iio (n : ℝ)).indicator (1 : ℝ → ℝ) y = 0 := by
      refine integral_eq_zero_of_ae (ae_restrict_of_ae ?_)
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy
      rw [indicator_of_notMem (fun hm : y ∈ T ∩ Iio (n : ℝ) ↦ hy hm.1), smul_zero, Pi.zero_apply]
    rw [h1, h2, smul_zero, smul_zero] at h
    exact (measureReal_eq_zero_iff hAt).1 h
  refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hn)
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact mem_iUnion.2 ⟨n, hx, hn⟩

/-- The image of the Lebesgue measure of `ℝ^d × ℝ^d` under the distance is absolutely continuous. -/
theorem map_dist_absolutelyContinuous {d : ℕ} (hd : 1 ≤ d) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume).map (fun p ↦ dist p.1 p.2) ≪
      volume := by
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 ↦ ?_
  have hm : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      dist p.1 p.2 := by fun_prop
  rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS)]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x ↦ ?_)
  have e : Prod.mk x ⁻¹' ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      dist p.1 p.2) ⁻¹' S) = (fun y ↦ -x + y) ⁻¹' ((fun z ↦ ‖z‖) ⁻¹' S) := by
    ext y
    simp only [mem_preimage, dist_eq_norm']
    rw [neg_add_eq_sub]
  dsimp only
  rw [e, measure_preimage_add, volume_preimage_norm_eq_zero hd hS h0, Pi.zero_apply]

end LinearStatistics
