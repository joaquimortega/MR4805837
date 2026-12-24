/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Constants
public import LinearStatistics.Regularization
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Norm representations in Euclidean spaces

The theorems of Bourgain, Brezis and Mironescu and of Dávila for radial mollifiers in `ℝ^d`, their
version for radial functions of infinite mass at infinity, and Theorem 2.9 of M. Levi, J. Marzo
and J. Ortega-Cerdà, *Linear statistics of determinantal point processes and norm
representations*, for asymptotically radial mollifiers.

## Main results

* `tendsto_interaction`, `tendsto_interaction_one`: the norm representations, for `p > 1` and for
  `p = 1`.
* `tendsto_interaction_of_weak`, `tendsto_interaction_one_of_weak`: radial functions that need not
  be integrable at infinity.
* `tendsto_interaction_asympRadial`, `tendsto_interaction_one_asympRadial`: Theorem 2.9.

The first two are quoted in the paper; see item 2.1 of `NOTEBOOK.md`. The upper bound is exact for
smooth functions (Jensen's inequality, Fubini, polar coordinates) and passes to the regularizations
of `LinearStatistics.Regularization`; the lower bound for smooth functions follows from Fatou's
lemma. For Theorem 2.9 the mollifiers are replaced near the diagonal by radial ones (see item 2.3
of `NOTEBOOK.md`); the set `Ω` need not be open.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace LinearStatistics

open TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [Nontrivial E] in
/-- The change of variables `y = x + h` in the double integral with a radial weight. -/
private lemma interaction_radial_eq (p : ℝ) (g : ℝ → ℝ≥0∞) (f : E → ℝ) :
    interaction p (fun x y ↦ g (dist x y)) f =
      ∫⁻ x, ∫⁻ h : E, ‖f x - f (x + h)‖ₑ ^ p / ‖h‖ₑ ^ p * g ‖h‖ := by
  refine lintegral_congr fun x ↦ ?_
  rw [← lintegral_add_left_eq_self (μ := volume) _ x]
  simp only [edist_dist, dist_self_add_right, ofReal_norm]

/-- The integral of a radial weight against the `p`-th power of a linear form of the direction. -/
private lemma lintegral_radial_mul_inner {p : ℝ} (hp : 0 < p) {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (v : E) :
    ∫⁻ h : E, g ‖h‖ * ‖⟪v, ‖h‖⁻¹ • h⟫_ℝ‖ₑ ^ p =
      (∫⁻ h : E, g ‖h‖) *
        (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * ‖v‖ₑ ^ p) := by
  rw [lintegral_mul_comp_direction hg (F := fun w : E ↦ ‖⟪v, w⟫_ℝ‖ₑ ^ p) (by fun_prop),
    lintegral_enorm_inner_rpow hp v]

/-- The upper bound for a smooth function:
`∬ |F(x)-F(y)|^p / |x-y|^p g(|x-y|) ≤ K_{d,p} (∫ g(|x|) dx) ∫ |∇F|^p`. -/
theorem interaction_le_of_contDiff {F : E → ℝ} (hF : ContDiff ℝ 1 F) {p : ℝ} (hp : 1 ≤ p)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    interaction p (fun x y ↦ g (dist x y)) F ≤
      ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * (∫⁻ x : E, g ‖x‖) *
        ∫⁻ x, ‖gradient F x‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hgr : Continuous (gradient F) := hF.continuous_gradient one_ne_zero
  have hFm : Measurable F := hF.continuous.measurable
  have hm1 : Measurable (Function.uncurry fun x h : E ↦
      ‖F x - F (x + h)‖ₑ ^ p / ‖h‖ₑ ^ p * g ‖h‖) :=
    ((((hFm.comp measurable_fst).sub (hFm.comp (measurable_fst.add measurable_snd))).eNorm.pow_const
      p).div (measurable_snd.eNorm.pow_const p)).mul (hg.comp measurable_snd.norm)
  have hm2 : Measurable (Function.uncurry fun h x : E ↦
      g ‖h‖ * ‖⟪gradient F x, ‖h‖⁻¹ • h⟫_ℝ‖ₑ ^ p) :=
    (hg.comp measurable_fst.norm).mul
      (((hgr.measurable.comp measurable_snd).inner
        (measurable_fst.norm.inv.smul measurable_fst)).eNorm.pow_const p)
  have key (h : E) : ∫⁻ x, ‖F x - F (x + h)‖ₑ ^ p / ‖h‖ₑ ^ p * g ‖h‖ ≤
      ∫⁻ x, g ‖h‖ * ‖⟪gradient F x, ‖h‖⁻¹ • h⟫_ℝ‖ₑ ^ p := by
    rcases eq_or_ne h 0 with rfl | hh
    · simp [ENNReal.zero_rpow_of_pos hp0]
    have hdir (x : E) : ‖⟪gradient F x, ‖h‖⁻¹ • h⟫_ℝ‖ₑ ^ p =
        ‖⟪gradient F x, h⟫_ℝ‖ₑ ^ p * (‖h‖ₑ ^ p)⁻¹ := by
      rw [real_inner_smul_right, eNorm_mul, eNorm_inv (norm_ne_zero_iff.2 hh), eNorm_norm,
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.inv_rpow, mul_comm]
    calc ∫⁻ x, ‖F x - F (x + h)‖ₑ ^ p / ‖h‖ₑ ^ p * g ‖h‖
        = (∫⁻ x, ‖F x - F (x + h)‖ₑ ^ p) * ((‖h‖ₑ ^ p)⁻¹ * g ‖h‖) := by
          rw [← lintegral_mul_const]
          · simp only [div_eq_mul_inv, mul_assoc]
          · fun_prop
      _ ≤ (∫⁻ x, ‖⟪gradient F x, h⟫_ℝ‖ₑ ^ p) * ((‖h‖ₑ ^ p)⁻¹ * g ‖h‖) := by
          gcongr ?_ * _
          simp_rw [inner_gradient_left]
          refine (lintegral_congr fun x ↦ by rw [eNorm_sub_rev]).trans_le ?_
          simpa only [Measure.restrict_univ] using
            hF.setLIntegral_enorm_comp_add_sub_rpow_le (mu := volume) (K := univ) hp h .univ
              fun _ _ _ _ ↦ mem_univ _
      _ = ∫⁻ x, g ‖h‖ * ‖⟪gradient F x, ‖h‖⁻¹ • h⟫_ℝ‖ₑ ^ p := by
          rw [← lintegral_mul_const]
          · exact lintegral_congr fun x ↦ by rw [hdir]; ring
          · exact ((hgr.measurable.inner_const).eNorm.pow_const p)
  rw [interaction_radial_eq, lintegral_lintegral_swap hm1.aemeasurable]
  refine (lintegral_mono key).trans_eq ?_
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  simp only [lintegral_radial_mul_inner hp0 hg]
  rw [lintegral_const_mul, lintegral_const_mul]
  · ring
  · exact hgr.measurable.eNorm.pow_const p
  · exact (hgr.measurable.eNorm.pow_const p).const_mul _

/-- The upper bound for a locally integrable function:
`∬ |f(x)-f(y)|^p / |x-y|^p g(|x-y|) ≤ K_{d,p} (∫ g(|x|) dx) ∫ |∇f|^p`. -/
theorem interaction_le {f : E → ℝ} (hf : LocallyIntegrable f) {p : ℝ} (hp : 1 ≤ p)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    interaction p (fun x y ↦ g (dist x y)) f ≤
      ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * (∫⁻ x : E, g ‖x‖) * gradEnergy p f := by
  refine (interaction_le_liminf_regularize hf hg).trans (liminf_le_of_frequently_le'
    (.of_forall fun n ↦ ?_))
  have hF : ContDiff ℝ 1 (regularize f n) :=
    (contDiff_regularize hf n).of_le (by exact_mod_cast le_top)
  refine (interaction_le_of_contDiff hF hp hg).trans ?_
  gcongr
  exact lintegral_gradient_regularize_le hp n

/-- The upper bound for `p = 1`, with the total variation. -/
theorem interaction_one_le {f : E → ℝ} (hf : LocallyIntegrable f) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    interaction 1 (fun x y ↦ g (dist x y)) f ≤
      ENNReal.ofReal (bbmConst (Module.finrank ℝ E) 1) * (∫⁻ x : E, g ‖x‖) * totalVar f := by
  refine (interaction_le_liminf_regularize hf hg).trans (liminf_le_of_frequently_le'
    (.of_forall fun n ↦ ?_))
  have hF : ContDiff ℝ 1 (regularize f n) :=
    (contDiff_regularize hf n).of_le (by exact_mod_cast le_top)
  refine (interaction_le_of_contDiff hF le_rfl hg).trans ?_
  gcongr
  simpa only [ENNReal.rpow_one] using lintegral_gradient_regularize_le_totalVar hf n

variable {ι : Type*} {l : Filter ι}

omit [Nontrivial E] in
/-- The mass of a radial mollifier in a ball around the origin tends to one. -/
private lemma tendsto_setLIntegral_ball {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsRadialMollifier E l ϱ)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i ↦ ∫⁻ x in Metric.ball (0 : E) δ, ϱ i ‖x‖) l (𝓝 1) := by
  have h0 := hϱ.tendsto_compl_ball δ hδ
  have h := ENNReal.Tendsto.sub hϱ.tendsto_lintegral h0 (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at h
  refine h.congr' ?_
  filter_upwards [h0.eventually_lt_const zero_lt_one] with i hi
  rw [← lintegral_add_compl (μ := volume) (fun x : E ↦ ϱ i ‖x‖)
    (measurableSet_ball (x := (0 : E)) (ε := δ)),
    ENNReal.add_sub_cancel_right (hi.trans ENNReal.one_lt_top).ne]

/-- The lower bound at a point of differentiability, for one direction defect `η`. -/
private lemma ofReal_le_liminf_lintegral {F : E → ℝ} {x v : E} (hv : HasGradientAt F v x)
    {p : ℝ} (hp : 0 < p) {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsRadialMollifier E l ϱ) {η : ℝ} (hη : 0 < η) :
    ∫⁻ ξ : Metric.sphere (0 : E) 1,
        ENNReal.ofReal (|⟪v, (ξ : E)⟫_ℝ| - η) ^ p ∂uniformSphereMeasure E ≤
      liminf (fun i ↦ ∫⁻ h : E, ‖F x - F (x + h)‖ₑ ^ p / ‖h‖ₑ ^ p * ϱ i ‖h‖) l := by
  set Φ : E → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (|⟪v, w⟫_ℝ| - η) ^ p with hΦ
  set c := ∫⁻ ξ : Metric.sphere (0 : E) 1, Φ ξ ∂uniformSphereMeasure E with hc
  change c ≤ _
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hasGradientAt_iff_isLittleO_nhds_zero.1 hv).def hη)
  have hΦm : Measurable Φ := by
    simp only [hΦ]
    fun_prop
  have hle (i : ι) : (∫⁻ h in Metric.ball (0 : E) δ, ϱ i ‖h‖) * c ≤
      ∫⁻ h : E, ‖F x - F (x + h)‖ₑ ^ p / ‖h‖ₑ ^ p * ϱ i ‖h‖ := by
    have hgm : Measurable ((Iio δ).indicator (ϱ i)) :=
      (hϱ.measurable i).indicator measurableSet_Iio
    have hind (h : E) : (Iio δ).indicator (ϱ i) ‖h‖ =
        (Metric.ball (0 : E) δ).indicator (fun h ↦ ϱ i ‖h‖) h := by
      by_cases hh : ‖h‖ < δ <;> simp [hh]
    have h1 := lintegral_mul_comp_direction (E := E) hgm hΦm
    rw [← hc] at h1
    simp only [hind] at h1
    rw [lintegral_indicator measurableSet_ball] at h1
    rw [← h1]
    refine lintegral_mono fun h ↦ ?_
    rcases eq_or_ne h 0 with rfl | hh
    · simp [hΦ, ENNReal.ofReal_of_nonpos, hη.le, ENNReal.zero_rpow_of_pos hp]
    by_cases hmem : h ∈ Metric.ball (0 : E) δ
    swap
    · simp [indicator_of_notMem hmem]
    rw [indicator_of_mem hmem, mul_comm]
    gcongr ?_ * _
    have hh' : 0 < ‖h‖ := norm_pos_iff.2 hh
    have h2 : |⟪v, ‖h‖⁻¹ • h⟫_ℝ| - η ≤ ‖F x - F (x + h)‖ / ‖h‖ := by
      have h3 : |⟪v, h⟫_ℝ| - ‖F x - F (x + h)‖ ≤ η * ‖h‖ := by
        refine le_trans ?_ (hball h hmem)
        rw [← Real.norm_eq_abs, norm_sub_rev (F x), norm_sub_rev (F (x + h) - F x)]
        exact norm_sub_norm_le _ _
      rw [real_inner_smul_right, abs_mul, abs_inv, abs_norm, le_div_iff₀ hh', sub_mul,
        mul_right_comm, inv_mul_cancel₀ hh'.ne', one_mul]
      linarith
    have h4 : ‖F x - F (x + h)‖ₑ ^ p / ‖h‖ₑ ^ p =
        ENNReal.ofReal (‖F x - F (x + h)‖ / ‖h‖) ^ p := by
      rw [ENNReal.ofReal_div_of_pos hh', ofReal_norm, ofReal_norm,
        ENNReal.div_rpow_of_nonneg _ _ hp.le]
    rw [h4]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h2) hp.le
  rcases l.eq_or_neBot with rfl | _
  · simp
  have hlim : Tendsto (fun i ↦ (∫⁻ h in Metric.ball (0 : E) δ, ϱ i ‖h‖) * c) l (𝓝 (1 * c)) :=
    ENNReal.Tendsto.mul_const (tendsto_setLIntegral_ball hϱ hδ) (Or.inl one_ne_zero)
  rw [one_mul] at hlim
  exact hlim.liminf_eq.ge.trans (liminf_le_liminf (.of_forall hle))

/-- The lower bound for a smooth function:
`K_{d,p} ∫ |∇F|^p ≤ liminf ∬ |F(x)-F(y)|^p / |x-y|^p ϱ_i(|x-y|)`. -/
theorem lintegral_gradient_le_liminf_interaction [l.IsCountablyGenerated] {F : E → ℝ}
    (hF : ContDiff ℝ 1 F) {p : ℝ} (hp : 1 ≤ p) {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsRadialMollifier E l ϱ) :
    ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * ∫⁻ x, ‖gradient F x‖ₑ ^ p ≤
      liminf (fun i ↦ interaction p (fun x y ↦ ϱ i (dist x y)) F) l := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hgr : Continuous (gradient F) := hF.continuous_gradient one_ne_zero
  have hFm : Measurable F := hF.continuous.measurable
  set I : ι → E → ℝ≥0∞ := fun i x ↦ ∫⁻ h : E, ‖F x - F (x + h)‖ₑ ^ p / ‖h‖ₑ ^ p * ϱ i ‖h‖
  have hIm (i : ι) : Measurable (I i) := by
    refine Measurable.lintegral_prod_right' (f := fun q : E × E ↦
      ‖F q.1 - F (q.1 + q.2)‖ₑ ^ p / ‖q.2‖ₑ ^ p * ϱ i ‖q.2‖) ?_
    exact ((((hFm.comp measurable_fst).sub (hFm.comp
      (measurable_fst.add measurable_snd))).eNorm.pow_const p).div
      (measurable_snd.eNorm.pow_const p)).mul ((hϱ.measurable i).comp measurable_snd.norm)
  have key (x : E) : ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * ‖gradient F x‖ₑ ^ p ≤
      liminf (fun i ↦ I i x) l := by
    refine le_of_tendsto (tendsto_lintegral_ofReal_inner_sub_rpow hp0 (gradient F x)) ?_
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    exact ofReal_le_liminf_lintegral (hF.differentiable one_ne_zero x).hasGradientAt hp0 hϱ hη
  simp only [interaction_radial_eq]
  rw [← lintegral_const_mul _ (hgr.measurable.eNorm.pow_const p)]
  exact (lintegral_mono key).trans (lintegral_liminf_le' fun i ↦ (hIm i).aemeasurable)

/-- The common part of the theorems of Bourgain, Brezis and Mironescu and of Dávila: an energy
`En` with an exact upper bound, a lower bound at the level of the regularizations and lower
semicontinuity along them is represented by the double integrals. -/
private lemma tendsto_interaction_of_regularize {p : ℝ} (hp : 1 ≤ p) {f : E → ℝ}
    (hf : LocallyIntegrable f) {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsRadialMollifier E l ϱ) {En : ℝ≥0∞}
    {Enₙ : ℕ → ℝ≥0∞} (hsc : En ≤ liminf Enₙ atTop)
    (hlow : ∀ n, ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * Enₙ n ≤
      liminf (fun i ↦ interaction p (fun x y ↦ ϱ i (dist x y)) (regularize f n)) l)
    (hup : ∀ i, interaction p (fun x y ↦ ϱ i (dist x y)) f ≤
      ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * (∫⁻ x : E, ϱ i ‖x‖) * En) :
    Tendsto (fun i ↦ interaction p (fun x y ↦ ϱ i (dist x y)) f) l
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * En)) := by
  set K := ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p)
  have hK0 : K ≠ 0 :=
    (ENNReal.ofReal_pos.2 (bbmConst_pos Module.finrank_pos (zero_lt_one.trans_le hp))).ne'
  have hKt : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hlim : Tendsto (fun i ↦ K * (∫⁻ x : E, ϱ i ‖x‖) * En) l (𝓝 (K * En)) := by
    have h := ENNReal.Tendsto.const_mul hϱ.tendsto_lintegral (Or.inr hKt)
    rw [mul_one] at h
    exact ENNReal.Tendsto.mul_const h (Or.inl hK0)
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · refine (mul_le_mul_right hsc K).trans ?_
    rw [← ENNReal.liminf_const_mul_of_ne_top hKt]
    exact liminf_le_of_frequently_le' (.of_forall fun n ↦ (hlow n).trans (liminf_le_liminf
      (.of_forall fun i ↦ interaction_regularize_le hf hp (hϱ.measurable i) n)))
  · rw [← hlim.limsup_eq]
    exact limsup_le_limsup (.of_forall hup)

/-- **Theorem of Bourgain, Brezis and Mironescu** in `ℝ^d`, `1 < p < ∞`; the limit is `∞` if `f` is
not in the Sobolev space. -/
theorem tendsto_interaction [l.IsCountablyGenerated] {f : E → ℝ} (hf : LocallyIntegrable f) {p : ℝ}
    (hp : 1 < p) {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsRadialMollifier E l ϱ) :
    Tendsto (fun i ↦ interaction p (fun x y ↦ ϱ i (dist x y)) f) l
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * gradEnergy p f)) :=
  tendsto_interaction_of_regularize hp.le hf hϱ (gradEnergy_le_liminf_regularize hf hp)
    (fun n ↦ lintegral_gradient_le_liminf_interaction
      ((contDiff_regularize hf n).of_le (by exact_mod_cast le_top)) hp.le hϱ)
    fun i ↦ interaction_le hf hp.le (hϱ.measurable i)

/-- **Theorem of Dávila** in `ℝ^d`; the limit is `∞` if `f` is not of bounded variation. -/
theorem tendsto_interaction_one [l.IsCountablyGenerated] {f : E → ℝ} (hf : LocallyIntegrable f)
    {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsRadialMollifier E l ϱ) :
    Tendsto (fun i ↦ interaction 1 (fun x y ↦ ϱ i (dist x y)) f) l
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) 1) * totalVar f)) := by
  refine tendsto_interaction_of_regularize le_rfl hf hϱ (totalVar_le_liminf_regularize hf)
    (fun n ↦ ?_) fun i ↦ interaction_one_le hf (hϱ.measurable i)
  simpa only [ENNReal.rpow_one] using lintegral_gradient_le_liminf_interaction
    ((contDiff_regularize hf n).of_le (by exact_mod_cast le_top)) le_rfl hϱ

omit [Nontrivial E] in
/-- The `p`-th power of the increments against a symmetric weight. -/
private lemma lintegral_enorm_sub_rpow_mul_le {f : E → ℝ} (hf : Measurable f) {p : ℝ}
    (hp : 1 ≤ p) {w : E → E → ℝ≥0∞} (hw : Measurable (Function.uncurry w))
    (hs : ∀ x y, w x y = w y x) :
    ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p * w x y ≤
      (2 : ℝ≥0∞) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p * ∫⁻ y, w x y := by
  have hm1 : Measurable (Function.uncurry fun x y ↦ ‖f x‖ₑ ^ p * w x y) :=
    ((hf.comp measurable_fst).eNorm.pow_const p).mul hw
  have hm2 : Measurable (Function.uncurry fun x y ↦ ‖f y‖ₑ ^ p * w x y) :=
    ((hf.comp measurable_snd).eNorm.pow_const p).mul hw
  have h1 : ∫⁻ x, ∫⁻ y, ‖f x‖ₑ ^ p * w x y = ∫⁻ x, ‖f x‖ₑ ^ p * ∫⁻ y, w x y :=
    lintegral_congr fun x ↦ lintegral_const_mul _ (hw.comp measurable_prodMk_left)
  have h2 : ∫⁻ x, ∫⁻ y, ‖f y‖ₑ ^ p * w x y = ∫⁻ x, ‖f x‖ₑ ^ p * ∫⁻ y, w x y := by
    rw [lintegral_lintegral_swap hm2.aemeasurable, ← h1]
    simp only [hs]
  have hle (x y : E) : ‖f x - f y‖ₑ ^ p * w x y ≤
      (2 : ℝ≥0∞) ^ (p - 1) * (‖f x‖ₑ ^ p * w x y + ‖f y‖ₑ ^ p * w x y) := by
    rw [← add_mul, ← mul_assoc]
    gcongr
    refine (ENNReal.rpow_le_rpow ?_ (zero_le_one.trans hp)).trans
      (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
    exact eNorm_sub_le
  have h2p : (2 : ℝ≥0∞) ^ p = 2 ^ (p - 1) * 2 := by
    conv_rhs => arg 2; rw [← ENNReal.rpow_one 2]
    rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, sub_add_cancel]
  refine (lintegral_mono fun x ↦ lintegral_mono (hle x)).trans_eq ?_
  have h3 (x : E) : ∫⁻ y, (2 : ℝ≥0∞) ^ (p - 1) * (‖f x‖ₑ ^ p * w x y + ‖f y‖ₑ ^ p * w x y) =
      2 ^ (p - 1) * ((∫⁻ y, ‖f x‖ₑ ^ p * w x y) + ∫⁻ y, ‖f y‖ₑ ^ p * w x y) := by
    rw [lintegral_const_mul, lintegral_add_left]
    · exact hm1.comp measurable_prodMk_left
    · exact (hm1.comp measurable_prodMk_left).add (hm2.comp measurable_prodMk_left)
  simp only [h3]
  rw [lintegral_const_mul, lintegral_add_left, h1, h2, h2p]
  · ring
  · exact hm1.lintegral_prod_right'
  · exact hm1.lintegral_prod_right'.add hm2.lintegral_prod_right'

omit [Nontrivial E] in
private lemma lintegral_enorm_rpow_ne_top {f : E → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p)) : ∫⁻ x, ‖f x‖ₑ ^ p ≠ ⊤ := by
  have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := ENNReal.ofReal p)
    (by simpa using hp) ENNReal.ofReal_ne_top hf.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hp.le] at h
  exact h.ne

omit [Nontrivial E] in
/-- Error terms: if the symmetric weights `w_i` have mass at most `S_i → 0` around every point
where `f ≠ 0`, then `∬ |f(x) - f(y)|^p w_i(x, y) → 0` for `f ∈ L^p`. -/
private lemma tendsto_lintegral_enorm_sub_rpow_mul {f : E → ℝ} (hf : Measurable f) {p : ℝ}
    (hp : 1 ≤ p) (hN : ∫⁻ x, ‖f x‖ₑ ^ p ≠ ⊤) {w : ι → E → E → ℝ≥0∞}
    (hw : ∀ i, Measurable (Function.uncurry (w i))) (hs : ∀ i x y, w i x y = w i y x)
    {S : ι → ℝ≥0∞} (hS : Tendsto S l (𝓝 0)) (hwS : ∀ i x, f x ≠ 0 → ∫⁻ y, w i x y ≤ S i) :
    Tendsto (fun i ↦ ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p * w i x y) l (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h2 : (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofNat_ne_top
  have hlim : Tendsto (fun i ↦ (2 : ℝ≥0∞) ^ p * ((∫⁻ x, ‖f x‖ₑ ^ p) * S i)) l
      (𝓝 (2 ^ p * ((∫⁻ x, ‖f x‖ₑ ^ p) * 0))) :=
    ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hS (Or.inr hN)) (Or.inr h2)
  rw [mul_zero, mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun i ↦ ?_
  refine (lintegral_enorm_sub_rpow_mul_le hf hp (hw i) (hs i)).trans ?_
  gcongr
  rw [← lintegral_mul_const _ (hf.eNorm.pow_const p)]
  refine lintegral_mono fun x ↦ ?_
  by_cases h : f x = 0
  · simp [h, ENNReal.zero_rpow_of_pos hp0]
  · gcongr
    exact hwS i x h

omit [Nontrivial E] in
/-- Comparison of two double integrals: a pointwise bound of the weights with an error `c` gives a
bound of the integrals with the error `∬ |f(x) - f(y)|^p c(x, y)`. -/
private lemma interaction_le_add {f : E → ℝ} (hf : Measurable f) {p : ℝ} {a b c : E → E → ℝ≥0∞}
    (hb : Measurable (Function.uncurry b))
    (h : ∀ x y, a x y / edist x y ^ p ≤ b x y / edist x y ^ p + c x y) :
    interaction p a f ≤ interaction p b f + ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p * c x y := by
  have hd : Measurable (Function.uncurry fun x y : E ↦ ‖f x - f y‖ₑ ^ p) :=
    ((hf.comp measurable_fst).sub (hf.comp measurable_snd)).eNorm.pow_const p
  have hbm : Measurable (Function.uncurry fun x y : E ↦
      ‖f x - f y‖ₑ ^ p / edist x y ^ p * b x y) :=
    (hd.div ((measurable_fst.edist measurable_snd).pow_const p)).mul hb
  have hbi : Measurable fun x ↦ ∫⁻ y, ‖f x - f y‖ₑ ^ p / edist x y ^ p * b x y :=
    hbm.lintegral_prod_right'
  unfold interaction
  rw [← lintegral_add_left hbi]
  refine lintegral_mono fun x ↦ ?_
  have hbx : Measurable fun y ↦ ‖f x - f y‖ₑ ^ p / edist x y ^ p * b x y := hbm.of_uncurry_left
  rw [← lintegral_add_left hbx]
  refine lintegral_mono fun y ↦ ?_
  have hmul (d : ℝ≥0∞) : ‖f x - f y‖ₑ ^ p / edist x y ^ p * d =
      ‖f x - f y‖ₑ ^ p * (d / edist x y ^ p) := by
    simp only [div_eq_mul_inv]
    ring
  rw [hmul, hmul, ← mul_add]
  gcongr
  exact h x y

/-- Radial functions `ϱ_i(|x|)` with (a) and (b) of Section 2.5 of the paper: they need not be
integrable at infinity. -/
structure IsWeakRadialMollifier (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] {ι : Type*} (l : Filter ι) (p : ℝ)
    (ϱ : ι → ℝ → ℝ≥0∞) : Prop where
  /-- The functions are measurable. -/
  measurable (i : ι) : Measurable (ϱ i)
  /-- Condition (a). -/
  tendsto_compl_ball (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun i ↦ ∫⁻ x in (Metric.ball (0 : E) δ)ᶜ, ϱ i ‖x‖ / ‖x‖ₑ ^ p) l (𝓝 0)
  /-- Condition (b). -/
  tendsto_ball : Tendsto (fun i ↦ ∫⁻ x in Metric.ball (0 : E) 1, ϱ i ‖x‖) l (𝓝 1)

omit [Nontrivial E] in
/-- The truncation at distance one of a weak radial mollifier is a radial mollifier. -/
private lemma IsWeakRadialMollifier.isRadialMollifier {p : ℝ} (hp : 0 ≤ p) {ϱ : ι → ℝ → ℝ≥0∞}
    (hϱ : IsWeakRadialMollifier E l p ϱ) :
    IsRadialMollifier E l fun i ↦ (Iio 1).indicator (ϱ i) := by
  have hind (i : ι) (x : E) : (Iio (1 : ℝ)).indicator (ϱ i) ‖x‖ =
      (Metric.ball (0 : E) 1).indicator (fun x ↦ ϱ i ‖x‖) x := by
    by_cases h : ‖x‖ < 1 <;> simp [h]
  refine ⟨fun i ↦ (hϱ.measurable i).indicator measurableSet_Iio, ?_, fun δ hδ ↦ ?_⟩
  · simp only [hind, lintegral_indicator measurableSet_ball]
    exact hϱ.tendsto_ball
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hϱ.tendsto_compl_ball δ hδ) (fun _ ↦ zero_le) fun i ↦ lintegral_mono fun x ↦ ?_
    simp only [indicator_apply, mem_Iio]
    split_ifs with h
    · have h1 : ‖x‖ₑ ^ p ≤ 1 := by
        refine ENNReal.rpow_le_one ?_ hp
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_one.2 h.le
      simpa using ENNReal.div_le_div_left h1 (ϱ i ‖x‖)
    · exact zero_le

omit [Nontrivial E] in
/-- The norm representation for radial functions with (a), (b), from the one for radial
mollifiers. -/
private lemma tendsto_interaction_of_weak_of_forall {p : ℝ} (hp : 1 ≤ p) {f : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p)) {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsWeakRadialMollifier E l p ϱ)
    {L : ℝ≥0∞} (hL : ∀ ψ : ι → ℝ → ℝ≥0∞, IsRadialMollifier E l ψ →
      Tendsto (fun i ↦ interaction p (fun x y ↦ ψ i (dist x y)) f) l (𝓝 L)) :
    Tendsto (fun i ↦ interaction p (fun x y ↦ ϱ i (dist x y)) f) l (𝓝 L) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set f' := hf.aestronglyMeasurable.mk f
  have hae : f =ᵐ[volume] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hfm : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  simp only [interaction_congr_ae p _ hae] at hL ⊢
  have hNt := lintegral_enorm_rpow_ne_top hp0 (hf.ae_eq hae)
  set ψ : ι → ℝ → ℝ≥0∞ := fun i ↦ (Iio 1).indicator (ϱ i)
  have hψ : IsRadialMollifier E l ψ := hϱ.isRadialMollifier hp0.le
  set W : ι → E → ℝ≥0∞ := fun i ↦
    (Metric.ball (0 : E) 1)ᶜ.indicator fun h ↦ ϱ i ‖h‖ / ‖h‖ₑ ^ p with hW
  have hWm (i : ι) : Measurable (W i) :=
    (((hϱ.measurable i).comp measurable_norm).div
      (measurable_eNorm.pow_const p)).indicator measurableSet_ball.compl
  have hwm (i : ι) : Measurable (Function.uncurry fun x y : E ↦ W i (x - y)) :=
    (hWm i).comp measurable_sub
  have hWe (i : ι) (h : E) : W i (-h) = W i h := by
    simp only [hW, indicator, mem_compl_iff, Metric.mem_ball, dist_zero_right, norm_neg,
      eNorm_neg]
  have hws (i : ι) (x y : E) : W i (x - y) = W i (y - x) := by
    rw [← neg_sub, hWe]
  set R : ι → ℝ≥0∞ := fun i ↦ ∫⁻ x, ∫⁻ y, ‖f' x - f' y‖ₑ ^ p * W i (x - y)
  have hR : Tendsto R l (𝓝 0) := by
    refine tendsto_lintegral_enorm_sub_rpow_mul hfm hp hNt hwm hws
      (S := fun i ↦ ∫⁻ h, W i h) ?_ fun i x _ ↦ (lintegral_sub_left_eq_self (W i) x).le
    simp only [hW, lintegral_indicator measurableSet_ball.compl]
    exact hϱ.tendsto_compl_ball 1 one_pos
  have hsplit (i : ι) : interaction p (fun x y ↦ ϱ i (dist x y)) f' =
      interaction p (fun x y ↦ ψ i (dist x y)) f' + R i := by
    have hm : Measurable (Function.uncurry fun x y : E ↦
        ‖f' x - f' y‖ₑ ^ p / edist x y ^ p * ψ i (dist x y)) :=
      ((((hfm.comp measurable_fst).sub (hfm.comp measurable_snd)).eNorm.pow_const p).div
        ((measurable_fst.edist measurable_snd).pow_const p)).mul
        ((hψ.measurable i).comp (measurable_fst.dist measurable_snd))
    have hmi : Measurable fun x : E ↦
        ∫⁻ y, ‖f' x - f' y‖ₑ ^ p / edist x y ^ p * ψ i (dist x y) := hm.lintegral_prod_right'
    unfold interaction R
    beta_reduce
    rw [← lintegral_add_left hmi]
    refine lintegral_congr fun x ↦ ?_
    have hmx : Measurable fun y : E ↦
        ‖f' x - f' y‖ₑ ^ p / edist x y ^ p * ψ i (dist x y) := hm.of_uncurry_left
    rw [← lintegral_add_left hmx]
    refine lintegral_congr fun y ↦ ?_
    have hd : ‖x - y‖ₑ = edist x y := by
      rw [edist_dist, dist_eq_norm, ofReal_norm]
    have hmem : x - y ∈ Metric.ball (0 : E) 1 ↔ dist x y < 1 := by
      rw [mem_ball_zero_iff, dist_eq_norm]
    by_cases h : dist x y < 1
    · have h' : x - y ∉ (Metric.ball (0 : E) 1)ᶜ := not_not_intro (hmem.2 h)
      simp only [ψ, W, indicator_of_notMem h', indicator_of_mem (show dist x y ∈ Iio 1 from h),
        mul_zero, add_zero]
    · have h' : x - y ∈ (Metric.ball (0 : E) 1)ᶜ := mt hmem.1 h
      simp only [ψ, W, indicator_of_mem h', indicator_of_notMem (show dist x y ∉ Iio 1 from h),
        mul_zero, zero_add, ← dist_eq_norm, hd, div_eq_mul_inv]
      ring
  have h := (hL ψ hψ).add hR
  rw [add_zero] at h
  exact h.congr fun i ↦ (hsplit i).symm

/-- The norm representation for `f ∈ L^p(ℝ^d)`, `1 < p < ∞`, and radial functions with (a), (b). -/
theorem tendsto_interaction_of_weak [l.IsCountablyGenerated] {p : ℝ} (hp : 1 < p) {f : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p)) {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsWeakRadialMollifier E l p ϱ) :
    Tendsto (fun i ↦ interaction p (fun x y ↦ ϱ i (dist x y)) f) l
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * gradEnergy p f)) :=
  tendsto_interaction_of_weak_of_forall hp.le hf hϱ fun _ hψ ↦
    tendsto_interaction (hf.locallyIntegrable (ENNReal.one_le_ofReal.2 hp.le)) hp hψ

/-- The norm representation for `p = 1`, `f ∈ L¹(ℝ^d)`, and radial functions with (a), (b). -/
theorem tendsto_interaction_one_of_weak [l.IsCountablyGenerated] {f : E → ℝ} (hf : Integrable f)
    {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsWeakRadialMollifier E l 1 ϱ) :
    Tendsto (fun i ↦ interaction 1 (fun x y ↦ ϱ i (dist x y)) f) l
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) 1) * totalVar f)) :=
  tendsto_interaction_of_weak_of_forall le_rfl
    (by rwa [ENNReal.ofReal_one, memLp_one_iff_integrable]) hϱ fun _ hψ ↦
    tendsto_interaction_one hf.locallyIntegrable hψ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] in
/-- Inside the unit ball, dividing by the distance to the centre increases. -/
private lemma le_div_edist_rpow {p : ℝ} (hp : 0 ≤ p) {x y : E} (hy : y ∈ Metric.ball x 1)
    (a : ℝ≥0∞) : a ≤ a / edist x y ^ p := by
  have h1 : edist x y ^ p ≤ 1 := by
    refine ENNReal.rpow_le_one ?_ hp
    rw [edist_dist, dist_comm]
    exact ENNReal.ofReal_le_one.2 (Metric.mem_ball.1 hy).le
  simpa using ENNReal.div_le_div_left h1 a

/-- A finite number of `[0, ∞]` and a real number differ by at most the distance of their real
values. -/
private lemma ofReal_le_add_enorm_sub {a : ℝ≥0∞} (ha : a ≠ ⊤) (b : ℝ) :
    ENNReal.ofReal b ≤ a + ‖a.toReal - b‖ₑ ∧ a ≤ ENNReal.ofReal b + ‖a.toReal - b‖ₑ := by
  have hr : a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha).symm
  set c := a.toReal
  rw [hr, Real.eNorm_eq_ofReal_abs]
  constructor
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    linarith [neg_abs_le (c - b)]
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    linarith [le_abs_self (c - b)]

/-- If `∫ a_i → 1` and `∫ |a_i - b_i| → 0` with finite `a_i` and real `b_i`, then
`∫ b_i₊ → 1`. -/
private lemma tendsto_lintegral_ofReal_of_enorm_sub {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {a : ι → X → ℝ≥0∞} {b : ι → X → ℝ} (ha : ∀ i, Measurable (a i))
    (hb : ∀ i, Measurable (b i)) (hat : ∀ i x, a i x ≠ ⊤)
    (h1 : Tendsto (fun i ↦ ∫⁻ x, a i x ∂μ) l (𝓝 1))
    (h0 : Tendsto (fun i ↦ ∫⁻ x, ‖(a i x).toReal - b i x‖ₑ ∂μ) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫⁻ x, ENNReal.ofReal (b i x) ∂μ) l (𝓝 1) := by
  have hm (i : ι) : Measurable fun x ↦ ‖(a i x).toReal - b i x‖ₑ :=
    ((ha i).ennreal_toReal.sub (hb i)).eNorm
  have hlow := ENNReal.Tendsto.sub h1 h0 (Or.inl ENNReal.one_ne_top)
  have hupp := h1.add h0
  rw [tsub_zero] at hlow
  rw [add_zero] at hupp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hupp (fun i ↦ ?_) fun i ↦ ?_
  · rw [tsub_le_iff_right]
    refine (lintegral_mono fun x ↦ (ofReal_le_add_enorm_sub (hat i x) (b i x)).2).trans_eq ?_
    exact lintegral_add_right _ (hm i)
  · refine (lintegral_mono fun x ↦ (ofReal_le_add_enorm_sub (hat i x) (b i x)).1).trans_eq ?_
    exact lintegral_add_left (ha i) _

omit [Nontrivial E] in
/-- The translation `y = x₀ + v` for a radial function on a set of radii. -/
private lemma setLIntegral_preimage_norm_eq_dist (x₀ : E) (g : ℝ → ℝ≥0∞) (s : Set ℝ) :
    ∫⁻ v : E in (fun v ↦ ‖v‖) ⁻¹' s, g ‖v‖ = ∫⁻ y in (dist x₀) ⁻¹' s, g (dist x₀ y) := by
  have h := (measurePreserving_add_left volume x₀).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addLeft x₀).measurableEmbedding (fun y ↦ g (dist x₀ y)) ((dist x₀) ⁻¹' s)
  simpa only [preimage, mem_ofPred_eq, dist_self_add_right] using h

omit [Nontrivial E] in
/-- The radial functions of condition (c) carry asymptotically the whole mass in the unit ball
around a point of `K`, and none of it away from its centre. -/
private lemma tendsto_lintegral_ball_of_asymp {p : ℝ} (hp0 : 0 < p) {Ω : Set E}
    {ϱ : ι → E → E → ℝ≥0∞} (hϱ : IsAsympRadialMollifier l p Ω ϱ) {K : Set E} (hK : IsCompact K)
    (hs : K ⊆ Ω) {x₀ : E} (hx₀ : x₀ ∈ K) {H : ι → ℝ → ℝ} (hHm : ∀ i, Measurable (H i))
    (hD : Tendsto (fun i ↦ ⨆ x ∈ K, ∫⁻ y in Metric.ball x 1,
      ‖(ϱ i x y).toReal - H i (dist x y)‖ₑ / edist x y ^ p) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫⁻ y in Metric.ball x₀ 1, ENNReal.ofReal (H i (dist x₀ y))) l (𝓝 1) ∧
      ∀ δ, 0 < δ → Tendsto (fun i ↦ ∫⁻ y in Metric.ball x₀ 1 \ Metric.ball x₀ δ,
        ENNReal.ofReal (H i (dist x₀ y))) l (𝓝 0) := by
  have hHd (i : ι) : Measurable fun y ↦ H i (dist x₀ y) :=
    (hHm i).comp (measurable_const.dist measurable_id)
  have hϱd (i : ι) : Measurable fun y ↦ ϱ i x₀ y :=
    (hϱ.measurable i).comp measurable_prodMk_left
  have hB : Tendsto (fun i ↦ ∫⁻ y in Metric.ball x₀ 1, ϱ i x₀ y) l (𝓝 1) := by
    have h := (hϱ.tendsto_ball K hK hs).tendsto_at hx₀
    have h' := ENNReal.tendsto_ofReal h
    rw [ENNReal.ofReal_one] at h'
    refine h'.congr' ?_
    filter_upwards [h.eventually_const_lt zero_lt_one] with i hi
    exact ENNReal.ofReal_toReal (ENNReal.toReal_pos_iff.1 hi).2.ne
  have hD' : Tendsto (fun i ↦ ∫⁻ y in Metric.ball x₀ 1,
      ‖(ϱ i x₀ y).toReal - H i (dist x₀ y)‖ₑ) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD (fun _ ↦ zero_le)
      fun i ↦ ?_
    refine le_trans ?_ (le_iSup₂ x₀ hx₀)
    exact setLIntegral_mono' measurableSet_ball fun y hy ↦ le_div_edist_rpow hp0.le hy _
  refine ⟨tendsto_lintegral_ofReal_of_enorm_sub hϱd hHd (fun i ↦ hϱ.ne_top i x₀) hB hD',
    fun δ hδ ↦ ?_⟩
  have hlim := (hϱ.tendsto_compl_ball δ hδ K hK hs).add hD'
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun i ↦ ?_
  have h1 : ∫⁻ y in Metric.ball x₀ 1 \ Metric.ball x₀ δ, ENNReal.ofReal (H i (dist x₀ y)) ≤
      ∫⁻ y in Metric.ball x₀ 1 \ Metric.ball x₀ δ,
        (ϱ i x₀ y / edist x₀ y ^ p + ‖(ϱ i x₀ y).toReal - H i (dist x₀ y)‖ₑ) := by
    refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun y hy ↦ ?_
    refine (ofReal_le_add_enorm_sub (hϱ.ne_top i x₀ y) (H i (dist x₀ y))).1.trans ?_
    gcongr
    exact le_div_edist_rpow hp0.le hy.1 _
  have hm : Measurable fun y ↦ ‖(ϱ i x₀ y).toReal - H i (dist x₀ y)‖ₑ :=
    ((hϱd i).ennreal_toReal.sub (hHd i)).eNorm
  refine h1.trans ?_
  rw [lintegral_add_right _ hm]
  gcongr
  · refine le_trans (lintegral_mono_set fun y hy ↦ hy.2)
      (le_iSup₂ (f := fun x _ ↦ ∫⁻ y in (Metric.ball x δ)ᶜ, ϱ i x y / edist x y ^ p) x₀ hx₀)
  · exact sdiff_subset

omit [Nontrivial E] in
/-- The radial functions of condition (c), cut off at a radius `δ < 1`, are radial mollifiers. -/
private lemma isRadialMollifier_of_asymp {p : ℝ} (hp0 : 0 < p) {Ω : Set E}
    {ϱ : ι → E → E → ℝ≥0∞} (hϱ : IsAsympRadialMollifier l p Ω ϱ) {K : Set E} (hK : IsCompact K)
    (hs : K ⊆ Ω) {x₀ : E} (hx₀ : x₀ ∈ K) {H : ι → ℝ → ℝ} (hHm : ∀ i, Measurable (H i))
    (hD : Tendsto (fun i ↦ ⨆ x ∈ K, ∫⁻ y in Metric.ball x 1,
      ‖(ϱ i x y).toReal - H i (dist x y)‖ₑ / edist x y ^ p) l (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    IsRadialMollifier E l fun i ↦ (Iio δ).indicator fun t ↦ ENNReal.ofReal (H i t) := by
  classical
  obtain ⟨hM, hT⟩ := tendsto_lintegral_ball_of_asymp hp0 hϱ hK hs hx₀ hHm hD
  have hball (δ' : ℝ) (h1 : δ' ≤ 1) (i : ι) :
      (∫⁻ y in Metric.ball x₀ δ', ENNReal.ofReal (H i (dist x₀ y))) +
        (∫⁻ y in Metric.ball x₀ 1 \ Metric.ball x₀ δ', ENNReal.ofReal (H i (dist x₀ y))) =
      ∫⁻ y in Metric.ball x₀ 1, ENNReal.ofReal (H i (dist x₀ y)) := by
    have h := lintegral_inter_add_sdiff (μ := volume)
      (fun y ↦ ENNReal.ofReal (H i (dist x₀ y))) (Metric.ball x₀ 1)
      (measurableSet_ball (x := x₀) (ε := δ'))
    rwa [inter_eq_self_of_subset_right (Metric.ball_subset_ball h1)] at h
  have hpre : (dist x₀) ⁻¹' Iio δ = Metric.ball x₀ δ := by
    ext y
    simp [dist_comm]
  have hpre0 : (fun v : E ↦ ‖v‖) ⁻¹' Iio δ = Metric.ball 0 δ := by
    ext y
    simp
  refine ⟨fun i ↦ (hHm i).ennreal_ofReal.indicator measurableSet_Iio, ?_, fun δ' hδ' ↦ ?_⟩
  · have hlim := ENNReal.Tendsto.sub hM (hT δ hδ) (Or.inl ENNReal.one_ne_top)
    rw [tsub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [(hT δ hδ).eventually_lt_const zero_lt_one] with i hi
    rw [← hball δ hδ1.le i, ENNReal.add_sub_cancel_right (hi.trans ENNReal.one_lt_top).ne,
      ← hpre, ← setLIntegral_preimage_norm_eq_dist x₀ (fun t ↦ ENNReal.ofReal (H i t)), hpre0,
      ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun v ↦ ?_
    simp only [indicator_apply, mem_Iio, Metric.mem_ball, dist_zero_right]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hT δ' hδ')
      (fun _ ↦ zero_le) fun i ↦ ?_
    have hset : (dist x₀) ⁻¹' Ico δ' 1 = Metric.ball x₀ 1 \ Metric.ball x₀ δ' := by
      ext y
      simp [dist_comm, and_comm]
    rw [← hset, ← setLIntegral_preimage_norm_eq_dist x₀ (fun t ↦ ENNReal.ofReal (H i t)),
      ← lintegral_indicator measurableSet_ball.compl,
      ← lintegral_indicator (measurable_norm measurableSet_Ico)]
    refine lintegral_mono fun v ↦ ?_
    simp only [indicator_apply, mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt,
      mem_preimage, mem_Ico, mem_Iio]
    split_ifs with ha hb hc
    · exact le_rfl
    · exact absurd ⟨ha, hb.trans hδ1⟩ hc
    all_goals exact zero_le

omit [Nontrivial E] in
/-- Replacement of the mollifiers near the diagonal: if the weights `ϱ_i` are concentrated on the
diagonal and close to `h_i(|x - y|)` for `|x - y| < δ`, around the points of a set that contains
the support of `f ∈ L^p`, then the double integrals with `ϱ_i` and with `h_i 1_{r < δ}` have the
same limit. -/
private lemma tendsto_interaction_of_close_to_radial {p : ℝ} (hp : 1 ≤ p) {f : E → ℝ}
    (hf : Measurable f) (hN : ∫⁻ x, ‖f x‖ₑ ^ p ≠ ⊤) {K : Set E} (hfK : ∀ x, f x ≠ 0 → x ∈ K)
    {ϱ : ι → E → E → ℝ≥0∞} (hm : ∀ i, Measurable (Function.uncurry (ϱ i)))
    (hsym : ∀ i x y, ϱ i x y = ϱ i y x) (hne : ∀ i x y, ϱ i x y ≠ ⊤) {H : ι → ℝ → ℝ}
    (hHm : ∀ i, Measurable (H i)) {δ : ℝ}
    (hfar : Tendsto (fun i ↦ ⨆ x ∈ K, ∫⁻ y in (Metric.ball x δ)ᶜ, ϱ i x y / edist x y ^ p) l
      (𝓝 0))
    (hnear : Tendsto (fun i ↦ ⨆ x ∈ K, ∫⁻ y in Metric.ball x δ,
      ‖(ϱ i x y).toReal - H i (dist x y)‖ₑ / edist x y ^ p) l (𝓝 0)) {L : ℝ≥0∞}
    (hL : Tendsto (fun i ↦ interaction p
      (fun x y ↦ (Iio δ).indicator (fun t ↦ ENNReal.ofReal (H i t)) (dist x y)) f) l (𝓝 L)) :
    Tendsto (fun i ↦ interaction p (ϱ i) f) l (𝓝 L) := by
  classical
  set ψ : ι → ℝ → ℝ≥0∞ := fun i ↦ (Iio δ).indicator fun t ↦ ENNReal.ofReal (H i t)
  -- the weights of the two error terms
  set F : ι → E → E → ℝ≥0∞ := fun i x y ↦
    (Metric.ball x δ)ᶜ.indicator (fun y ↦ ϱ i x y / edist x y ^ p) y
  set G : ι → E → E → ℝ≥0∞ := fun i x y ↦ (Metric.ball x δ).indicator
    (fun y ↦ ‖(ϱ i x y).toReal - H i (dist x y)‖ₑ / edist x y ^ p) y
  have hball_set : MeasurableSet {q : E × E | q.2 ∈ Metric.ball q.1 δ} :=
    measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
  have hed : Measurable fun q : E × E ↦ edist q.1 q.2 ^ p :=
    (measurable_fst.edist measurable_snd).pow_const p
  have hdm : Measurable fun q : E × E ↦ dist q.1 q.2 := measurable_fst.dist measurable_snd
  have hψm (i : ι) : Measurable (Function.uncurry fun x y : E ↦ ψ i (dist x y)) :=
    ((hHm i).ennreal_ofReal.indicator measurableSet_Iio).comp hdm
  have hFm (i : ι) : Measurable (Function.uncurry (F i)) :=
    ((hm i).div hed).indicator hball_set.compl
  have hGm (i : ι) : Measurable (Function.uncurry (G i)) :=
    ((((hm i).ennreal_toReal.sub ((hHm i).comp hdm)).eNorm).div hed).indicator hball_set
  have hFs (i : ι) (x y : E) : F i x y = F i y x := by
    simp only [F, indicator_apply, mem_compl_iff, Metric.mem_ball, dist_comm y x, edist_comm y x,
      hsym i y x]
  have hGs (i : ι) (x y : E) : G i x y = G i y x := by
    simp only [G, indicator_apply, Metric.mem_ball, dist_comm y x, edist_comm y x, hsym i y x]
  have hEF : Tendsto (fun i ↦ ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p * F i x y) l (𝓝 0) := by
    refine tendsto_lintegral_enorm_sub_rpow_mul hf hp hN hFm hFs hfar fun i x hx ↦ ?_
    simp only [F, lintegral_indicator measurableSet_ball.compl]
    exact le_iSup₂ (f := fun x _ ↦ ∫⁻ y in (Metric.ball x δ)ᶜ, ϱ i x y / edist x y ^ p) x
      (hfK x hx)
  have hEG : Tendsto (fun i ↦ ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p * G i x y) l (𝓝 0) := by
    refine tendsto_lintegral_enorm_sub_rpow_mul hf hp hN hGm hGs hnear fun i x hx ↦ ?_
    simp only [G, lintegral_indicator measurableSet_ball]
    exact le_iSup₂ (f := fun x _ ↦ ∫⁻ y in Metric.ball x δ,
      ‖(ϱ i x y).toReal - H i (dist x y)‖ₑ / edist x y ^ p) x (hfK x hx)
  -- the pointwise comparison of the weights
  have hpt (i : ι) (x y : E) :
      ψ i (dist x y) / edist x y ^ p ≤ ϱ i x y / edist x y ^ p + G i x y ∧
      ϱ i x y / edist x y ^ p ≤ ψ i (dist x y) / edist x y ^ p + (F i x y + G i x y) := by
    have hab := ofReal_le_add_enorm_sub (hne i x y) (H i (dist x y))
    by_cases h : dist x y < δ
    · have h' : y ∈ Metric.ball x δ := by rwa [Metric.mem_ball, dist_comm]
      simp only [ψ, F, G, indicator_of_mem (show dist x y ∈ Iio δ from h), indicator_of_mem h',
        indicator_of_notMem (show y ∉ (Metric.ball x δ)ᶜ from not_not_intro h'), zero_add,
        ← ENNReal.add_div]
      exact ⟨ENNReal.div_le_div_right hab.1 _, ENNReal.div_le_div_right hab.2 _⟩
    · have h' : y ∉ Metric.ball x δ := by rwa [Metric.mem_ball, dist_comm]
      simp only [ψ, F, G, indicator_of_notMem (show dist x y ∉ Iio δ from h),
        indicator_of_notMem h', indicator_of_mem (show y ∈ (Metric.ball x δ)ᶜ from h'),
        add_zero, ENNReal.zero_div, zero_add]
      exact ⟨zero_le, le_rfl⟩
  have hBA (i : ι) : interaction p (fun x y ↦ ψ i (dist x y)) f ≤
      interaction p (ϱ i) f + ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p * G i x y :=
    interaction_le_add hf (hm i) fun x y ↦ (hpt i x y).1
  have hAB (i : ι) : interaction p (ϱ i) f ≤ interaction p (fun x y ↦ ψ i (dist x y)) f +
      ((∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p * F i x y) +
        ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p * G i x y) := by
    refine (interaction_le_add hf (c := fun x y ↦ F i x y + G i x y) (hψm i)
      fun x y ↦ (hpt i x y).2).trans_eq ?_
    have h3 : Measurable (Function.uncurry fun x y ↦ ‖f x - f y‖ₑ ^ p * F i x y) :=
      (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).eNorm.pow_const p).mul (hFm i)
    have h4 (x : E) : ∫⁻ y, ‖f x - f y‖ₑ ^ p * (F i x y + G i x y) =
        (∫⁻ y, ‖f x - f y‖ₑ ^ p * F i x y) + ∫⁻ y, ‖f x - f y‖ₑ ^ p * G i x y := by
      simp only [mul_add]
      exact lintegral_add_left (h3.comp measurable_prodMk_left) _
    have h5 : Measurable fun x ↦ ∫⁻ y, ‖f x - f y‖ₑ ^ p * F i x y := h3.lintegral_prod_right'
    simp only [h4]
    rw [lintegral_add_left h5]
  have hlow := ENNReal.Tendsto.sub hL hEG (Or.inr ENNReal.zero_ne_top)
  have hupp := hL.add (hEF.add hEG)
  rw [tsub_zero] at hlow
  rw [add_zero, add_zero] at hupp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hupp
    (fun i ↦ tsub_le_iff_right.2 (hBA i)) hAB

omit [Nontrivial E] in
/-- Theorem 2.9 from the norm representation for radial mollifiers: near the diagonal the
asymptotically radial mollifiers are replaced by radial ones. -/
private lemma tendsto_interaction_asympRadial_of_forall {p : ℝ} (hp : 1 ≤ p) {f : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p)) (hc : HasCompactSupport f) {Ω : Set E}
    (hs : tsupport f ⊆ Ω) {ϱ : ι → E → E → ℝ≥0∞} (hϱ : IsAsympRadialMollifier l p Ω ϱ)
    {x₀ : E} (hx₀ : x₀ ∈ tsupport f) {L : ℝ≥0∞}
    (hL : ∀ ψ : ι → ℝ → ℝ≥0∞, IsRadialMollifier E l ψ →
      Tendsto (fun i ↦ interaction p (fun x y ↦ ψ i (dist x y)) f) l (𝓝 L)) :
    Tendsto (fun i ↦ interaction p (ϱ i) f) l (𝓝 L) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set K := tsupport f
  have hK : IsCompact K := hc
  -- a measurable representative that vanishes outside the support
  set f' := K.indicator (hf.aestronglyMeasurable.mk f)
  have hae : f =ᵐ[volume] f' := by
    filter_upwards [hf.aestronglyMeasurable.ae_eq_mk] with x hx
    by_cases h : x ∈ K
    · simp only [f', indicator_of_mem h, ← hx]
    · simp only [f', indicator_of_notMem h, image_eq_zero_of_notMem_tsupport h]
  have hfm : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator
    (isClosed_tsupport f).measurableSet
  simp only [interaction_congr_ae p _ hae] at hL ⊢
  obtain ⟨H, hHm, -, hHc⟩ := hϱ.exists_radial
  -- the cut-off radius; any number in `(0, 1)` works
  have hδ : (0 : ℝ) < 1 / 2 := by norm_num
  have hδ1 : (1 / 2 : ℝ) < 1 := by norm_num
  refine tendsto_interaction_of_close_to_radial hp hfm
    (lintegral_enorm_rpow_ne_top hp0 (hf.ae_eq hae)) (fun x hx ↦ mem_of_indicator_ne_zero hx)
    hϱ.measurable hϱ.symm hϱ.ne_top hHm (hϱ.tendsto_compl_ball _ hδ K hK hs) ?_
    (hL _ (isRadialMollifier_of_asymp hp0 hϱ hK hs hx₀ hHm (hHc K hK hs) hδ hδ1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hHc K hK hs)
    (fun _ ↦ zero_le) fun i ↦ iSup₂_mono fun x _ ↦ ?_
  exact lintegral_mono_set (Metric.ball_subset_ball hδ1.le)

omit [Nontrivial E] in
/-- A function with empty support has no interaction and no energy. -/
private lemma eq_zero_of_tsupport_eq_empty {p : ℝ} (hp : 0 < p) {f : E → ℝ}
    (h : tsupport f = ∅) (ϱ : E → E → ℝ≥0∞) :
    interaction p ϱ f = 0 ∧ gradEnergy p f = 0 ∧ totalVar f = 0 := by
  obtain rfl : f = 0 := tsupport_eq_empty_iff.1 h
  have h0 : IsWeakGradient (0 : E → ℝ) 0 :=
    ⟨locallyIntegrable_zero, locallyIntegrable_zero, fun φ _ _ ↦ by simp⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [interaction, ENNReal.zero_rpow_of_pos hp]
  · simp [h0.gradEnergy_eq, ENNReal.zero_rpow_of_pos hp]
  · simp [h0.totalVar_eq]

/-- **Theorem 2.9**, `1 < p < ∞`: asymptotically radial `p`-mollifiers in an open neighbourhood `Ω`
of the support of `f`. The limit is `∞` if `f` is not in `W^{1,p}`. -/
theorem tendsto_interaction_asympRadial [l.IsCountablyGenerated] {p : ℝ} (hp : 1 < p) {f : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p)) (hc : HasCompactSupport f) {Ω : Set E}
    (hs : tsupport f ⊆ Ω) {ϱ : ι → E → E → ℝ≥0∞} (hϱ : IsAsympRadialMollifier l p Ω ϱ) :
    Tendsto (fun i ↦ interaction p (ϱ i) f) l
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * gradEnergy p f)) := by
  rcases (tsupport f).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · have h0 := eq_zero_of_tsupport_eq_empty (zero_lt_one.trans hp) h
    simp only [(h0 _).1, (h0 (fun _ _ ↦ 0)).2.1, mul_zero]
    exact tendsto_const_nhds
  exact tendsto_interaction_asympRadial_of_forall hp.le hf hc hs hϱ hx₀ fun _ hψ ↦
    tendsto_interaction (hf.locallyIntegrable (ENNReal.one_le_ofReal.2 hp.le)) hp hψ

/-- **Theorem 2.9**, `p = 1`: the limit is `K_d [f]_{BV}`. -/
theorem tendsto_interaction_one_asympRadial [l.IsCountablyGenerated] {f : E → ℝ}
    (hf : Integrable f) (hc : HasCompactSupport f) {Ω : Set E}
    (hs : tsupport f ⊆ Ω) {ϱ : ι → E → E → ℝ≥0∞} (hϱ : IsAsympRadialMollifier l 1 Ω ϱ) :
    Tendsto (fun i ↦ interaction 1 (ϱ i) f) l
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) 1) * totalVar f)) := by
  rcases (tsupport f).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · have h0 := eq_zero_of_tsupport_eq_empty one_pos h
    simp only [(h0 _).1, (h0 (fun _ _ ↦ 0)).2.2, mul_zero]
    exact tendsto_const_nhds
  exact tendsto_interaction_asympRadial_of_forall le_rfl
    (by rwa [ENNReal.ofReal_one, memLp_one_iff_integrable]) hc hs hϱ hx₀ fun _ hψ ↦
    tendsto_interaction_one hf.locallyIntegrable hψ

/-- **Theorem 2.9**, `p = 1` and `f ∈ W^{1,1}`: the limit is `K_d ∫ |∇f|`. -/
theorem tendsto_interaction_one_asympRadial_of_isWeakGradient [l.IsCountablyGenerated] {f : E → ℝ}
    (hf : Integrable f) (hc : HasCompactSupport f) {G : E → E} (hG : IsWeakGradient f G)
    {Ω : Set E} (hs : tsupport f ⊆ Ω) {ϱ : ι → E → E → ℝ≥0∞}
    (hϱ : IsAsympRadialMollifier l 1 Ω ϱ) :
    Tendsto (fun i ↦ interaction 1 (ϱ i) f) l
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) 1) * gradEnergy 1 f)) := by
  have h : totalVar f = gradEnergy 1 f := by
    simp only [hG.totalVar_eq, hG.gradEnergy_eq, ENNReal.rpow_one]
  exact h ▸ tendsto_interaction_one_asympRadial hf hc hs hϱ

end LinearStatistics
