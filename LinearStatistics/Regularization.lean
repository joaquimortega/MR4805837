/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Defs
import LinearStatistics.EssentialBoundary
import TauCeti.Analysis.BoundedVariation.Convolution
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.Dual

/-!
# Regularization in Euclidean spaces

The convolution `f_ε = f ⋆ φ_ε` with a smooth bump does not increase the energies. This replaces the
density theorems that the paper quotes, (8).

## Implementation notes

* SIMPLIFICATION: the limit `∫ |∇f_n| → [f]_{BV}` comes from Tau Ceti. With it, the inequality
  `∫ |∇f| ≤ [f]_{BV}` of `IsWeakGradient.totalVar_eq` is Fatou's lemma, as `∇f_n → ∇f` a.e.; no
  approximation of `∇f / |∇f|` by test fields is needed.
* SIMPLIFICATION: `lintegral_gradient_regularize_le_totalVar` and
  `tendsto_lintegral_regularize_sub` are lemmas of Tau Ceti.
* The hypothesis `hp : 1 ≤ p` of `interaction_le_liminf_regularize` is not needed: the proof holds
  for every `p`. The linter for unused variables reports it.
* The hypothesis `hf` of `lintegral_gradient_regularize_le` is redundant: if `f` has no weak
  gradient the right-hand side is `∞`, and a weak gradient contains the local integrability of `f`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal ContDiff InnerProductSpace Convolution
open ContinuousLinearMap (lsmul)

namespace LinearStatistics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The smooth bump of radius `1/(n+1)` at the origin. -/
def bump (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) :
    ContDiffBump (0 : E) :=
  ⟨1 / (2 * (n + 1)), 1 / (n + 1), by positivity, by
    apply one_div_lt_one_div_of_lt <;> [positivity; linarith [n.cast_nonneg (α := ℝ)]]⟩

/-- The regularization `f_n(x) = ∫ φ_n(z) f(x - z) dz`. -/
def regularize (f : E → ℝ) (n : ℕ) (x : E) : ℝ :=
  ∫ z, (bump E n).normed volume z * f (x - z)

private lemma regularize_eq_convolution (f : E → ℝ) (n : ℕ) :
    regularize f n = (bump E n).normed volume ⋆[lsmul ℝ ℝ, volume] f := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma tendsto_rOut_bump : Tendsto (fun n ↦ (bump E n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The regularization of a locally integrable function is smooth. -/
theorem contDiff_regularize {f : E → ℝ} (hf : LocallyIntegrable f) (n : ℕ) :
    ContDiff ℝ ∞ (regularize f n) := by
  have h : HasCompactSupport ((bump E n).normed (volume : Measure E)) :=
    (bump E n).hasCompactSupport_normed
  rw [regularize_eq_convolution]
  exact h.contDiff_convolution_left (lsmul ℝ ℝ) (bump E n).contDiff_normed hf

/-- The regularizations converge almost everywhere. -/
theorem ae_tendsto_regularize {f : E → ℝ} (hf : LocallyIntegrable f) :
    ∀ᵐ x, Tendsto (fun n ↦ regularize f n x) atTop (𝓝 (f x)) := by
  refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
    tendsto_rOut_bump (.of_forall fun n ↦ le_of_eq ?_) hf
  simp only [bump]
  field_simp

/-- The regularizations converge in `L¹` of every compact set. -/
theorem tendsto_lintegral_regularize_sub {f : E → ℝ} (hf : LocallyIntegrable f) {K : Set E}
    (hK : IsCompact K) :
    Tendsto (fun n ↦ ∫⁻ x in K, ‖regularize f n x - f x‖ₑ) atTop (𝓝 0) := by
  exact TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub tendsto_rOut_bump hf hK

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma divergence_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (φ : E → E) (x : E) : divergence φ x = ∑ i, ⟪b i, fderiv ℝ φ x (b i)⟫_ℝ := by
  rw [divergence, LinearMap.trace_eq_sum_inner _ b]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_divergence {φ : E → E} (hφ : ContDiff ℝ 1 φ) :
    Continuous (divergence φ) := by
  rw [funext (divergence_eq_sum (stdOrthonormalBasis ℝ E) φ)]
  exact continuous_finsetSum _ fun i _ ↦
    continuous_const.inner ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasCompactSupport_divergence {φ : E → E} (hc : HasCompactSupport φ) :
    HasCompactSupport (divergence φ) :=
  (hc.fderiv ℝ).mono fun x hx h ↦ hx (by simp [divergence, h])

/-- For a smooth function the weak gradient is the gradient. -/
theorem isWeakGradient_gradient {F : E → ℝ} (hF : ContDiff ℝ 1 F) :
    IsWeakGradient F (gradient F) := by
  have hg : Continuous (gradient F) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hF.continuous_fderiv one_ne_zero)
  refine ⟨hF.continuous.locallyIntegrable, hg.locallyIntegrable, fun φ hφ hc ↦ ?_⟩
  set b := stdOrthonormalBasis ℝ E
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  set ψ := fun i x ↦ ⟪b i, φ x⟫_ℝ with hψ
  have hψ1 (i) : ContDiff ℝ 1 (ψ i) := contDiff_const.inner ℝ hφ1
  have hψc (i) : HasCompactSupport (ψ i) := hc.comp_left (inner_zero_right (b i))
  have hd (i) (x : E) : fderiv ℝ (ψ i) x (b i) = ⟪b i, fderiv ℝ φ x (b i)⟫_ℝ := by
    rw [hψ, fderiv_inner_apply ℝ (differentiableAt_const _)
      (hφ1.differentiable one_ne_zero x)]
    simp
  have hcd (i) : Continuous fun x ↦ fderiv ℝ (ψ i) x (b i) :=
    ((hψ1 i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcF (i) : Continuous fun x ↦ fderiv ℝ F x (b i) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h1 (i) : Integrable fun x ↦ F x * fderiv ℝ (ψ i) x (b i) :=
    (hF.continuous.mul (hcd i)).integrable_of_hasCompactSupport
      (((hψc i).fderiv_apply ℝ (b i)).mul_left)
  have h2 (i) : Integrable fun x ↦ fderiv ℝ F x (b i) * ψ i x :=
    ((hcF i).mul (hψ1 i).continuous).integrable_of_hasCompactSupport (hψc i).mul_left
  have h3 (i) : Integrable fun x ↦ F x * ψ i x :=
    (hF.continuous.mul (hψ1 i).continuous).integrable_of_hasCompactSupport (hψc i).mul_left
  have hparts (i) : ∫ x, F x * fderiv ℝ (ψ i) x (b i) = -∫ x, fderiv ℝ F x (b i) * ψ i x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (h2 i) (h1 i) (h3 i)
      (fun x _ ↦ hF.differentiable one_ne_zero x) fun x _ ↦ (hψ1 i).differentiable one_ne_zero x
  have hL : (fun x ↦ F x * divergence φ x) = fun x ↦ ∑ i, F x * fderiv ℝ (ψ i) x (b i) := by
    ext x
    simp_rw [divergence_eq_sum b, Finset.mul_sum, hd]
  have hR : (fun x ↦ ⟪gradient F x, φ x⟫_ℝ) = fun x ↦ ∑ i, fderiv ℝ F x (b i) * ψ i x := by
    ext x
    rw [← b.sum_inner_mul_inner]
    simp only [gradient, InnerProductSpace.toDual_symm_apply, hψ]
  rw [hL, hR, integral_finsetSum _ fun i _ ↦ h1 i, integral_finsetSum _ fun i _ ↦ h2 i,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hparts i

/-- Weak gradients are unique. -/
theorem IsWeakGradient.ae_eq {f : E → ℝ} {G G' : E → E} (h : IsWeakGradient f G)
    (h' : IsWeakGradient f G') : G =ᵐ[volume] G' := by
  have hint := h.locallyIntegrable_gradient.sub h'.locallyIntegrable_gradient
  have key : ∀ᵐ x, (G - G') x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hint fun g hg hgc ↦
      ext_inner_left ℝ fun v ↦ ?_
    have hgv : ContDiff ℝ ∞ fun x ↦ g x • v := hg.smul contDiff_const
    have hgvc : HasCompactSupport fun x ↦ g x • v := hgc.smul_right
    have hi (H : E → E) (hH : LocallyIntegrable H) : Integrable fun x ↦ ⟪H x, g x • v⟫_ℝ := by
      have := (hH.integrable_smul_left_of_hasCompactSupport hg.continuous hgc).inner_const
        (𝕜 := ℝ) v
      refine this.congr (ae_of_all _ fun x ↦ ?_)
      simp only [real_inner_smul_left, real_inner_smul_right]
    have he := neg_injective ((h.integral_mul_divergence _ hgv hgvc).symm.trans
      (h'.integral_mul_divergence _ hgv hgvc))
    rw [inner_zero_right, ← integral_inner
      (hint.integrable_smul_left_of_hasCompactSupport hg.continuous hgc)]
    calc ∫ x, ⟪v, g x • (G - G') x⟫_ℝ
        = ∫ x, (⟪G x, g x • v⟫_ℝ - ⟪G' x, g x • v⟫_ℝ) := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          simp only [Pi.sub_apply, real_inner_smul_right, inner_sub_right, real_inner_comm v]
          ring
      _ = 0 := by
          rw [integral_sub (hi G h.locallyIntegrable_gradient)
            (hi G' h'.locallyIntegrable_gradient), he, sub_self]
  exact key.mono fun x hx ↦ sub_eq_zero.1 hx

/-- The energy of a function with weak gradient `G` is `∫ |G|^p`. -/
theorem IsWeakGradient.gradEnergy_eq {f : E → ℝ} {G : E → E} (h : IsWeakGradient f G) (p : ℝ) :
    gradEnergy p f = ∫⁻ x, ‖G x‖ₑ ^ p := by
  refine le_antisymm (iInf₂_le G h) (le_iInf₂ fun G' h' ↦ le_of_eq ?_)
  exact lintegral_congr_ae ((h.ae_eq h').fun_comp fun v ↦ ‖v‖ₑ ^ p)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma norm_gradient_eq (F : E → ℝ) (x : E) : ‖gradient F x‖ₑ = ‖fderiv ℝ F x‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, gradient, LinearIsometryEquiv.norm_map]

/-- The integrals `∫ |∇f_n|` tend to the total variation. -/
private lemma tendsto_lintegral_enorm_gradient_regularize {f : E → ℝ} (hf : LocallyIntegrable f) :
    Tendsto (fun n ↦ ∫⁻ x, ‖gradient (regularize f n) x‖ₑ) atTop (𝓝 (totalVar f)) := by
  rw [totalVar_eq_totalVariationOn]
  simp_rw [norm_gradient_eq]
  exact TauCeti.tendsto_lintegral_enorm_fderiv_normed_convolution tendsto_rOut_bump hf

/-- **Jensen's inequality** for a weight of integral one. -/
private lemma rpow_lintegral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w g : α → ℝ≥0∞} (hw : Measurable w) (hg : AEMeasurable g μ) (h1 : ∫⁻ x, w x ∂μ = 1)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, w x * g x ∂μ) ^ p ≤ ∫⁻ x, w x * g x ^ p ∂μ := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hν : IsProbabilityMeasure (μ.withDensity w) := ⟨by
    rw [withDensity_apply _ .univ, Measure.restrict_univ, h1]⟩
  have hg' : AEMeasurable g (μ.withDensity w) :=
    hg.mono_ac (withDensity_absolutelyContinuous _ _)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.withDensity w)
    (Real.HolderConjugate.conjExponent hp) hg' (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  rw [lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable hg,
    lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable (hg.pow_const p)] at h
  refine (ENNReal.rpow_le_rpow h hp0.le).trans_eq ?_
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  rfl

/-- The weight `φ_n` of the regularization. -/
private lemma lintegral_enorm_normed_bump (n : ℕ) :
    ∫⁻ z : E, ‖(bump E n).normed volume z‖ₑ = 1 := by
  simp_rw [Real.eNorm_of_nonneg ((bump E n).nonneg_normed _)]
  rw [← ofReal_integral_eq_lintegral_ofReal (bump E n).integrable_normed
    (.of_forall (bump E n).nonneg_normed), (bump E n).integral_normed, ENNReal.ofReal_one]

private lemma measurable_enorm_normed_bump (n : ℕ) :
    Measurable fun z : E ↦ ‖(bump E n).normed volume z‖ₑ :=
  (bump E n).continuous_normed.eNorm.measurable

/-- A weak gradient may be chosen strongly measurable. -/
private lemma IsWeakGradient.exists_stronglyMeasurable {f : E → ℝ} {G : E → E}
    (h : IsWeakGradient f G) :
    ∃ G' : E → E, StronglyMeasurable G' ∧ G =ᵐ[volume] G' ∧ IsWeakGradient f G' := by
  have hm := h.locallyIntegrable_gradient.aestronglyMeasurable
  refine ⟨hm.mk G, hm.stronglyMeasurable_mk, hm.ae_eq_mk, h.locallyIntegrable,
    fun x ↦ ?_, fun φ hφ hc ↦ ?_⟩
  · obtain ⟨U, hU, hi⟩ := h.locallyIntegrable_gradient x
    exact ⟨U, hU, hi.congr_fun_ae (ae_restrict_of_ae hm.ae_eq_mk)⟩
  · rw [h.integral_mul_divergence φ hφ hc]
    exact congrArg Neg.neg (integral_congr_ae (hm.ae_eq_mk.mono fun x hx ↦ by simp only [hx]))

/-- The gradient of the regularization is the regularization of the weak gradient. -/
private lemma gradient_regularize {f : E → ℝ} {G : E → E} (hf : LocallyIntegrable f)
    (h : IsWeakGradient f G) (n : ℕ) (x : E) :
    gradient (regularize f n) x = ∫ z, (bump E n).normed volume z • G (x - z) := by
  set φ := (bump E n).normed volume
  have hφ : ContDiff ℝ ∞ φ := (bump E n).contDiff_normed
  have hφc : HasCompactSupport φ := (bump E n).hasCompactSupport_normed
  have hφ1 : ContDiff ℝ 1 φ := (bump E n).contDiff_normed
  refine ext_inner_right ℝ fun v ↦ ?_
  -- the test field `y ↦ φ (x - y) v`
  set ψ : E → E := fun y ↦ φ (x - y) • v with hψ
  have hψs : ContDiff ℝ ∞ ψ := (hφ.comp (contDiff_const.sub contDiff_id)).smul contDiff_const
  have hψc : HasCompactSupport ψ :=
    (hφc.comp_homeomorph (Homeomorph.subLeft x)).smul_right
  have hdiv (y : E) : divergence ψ y = -fderiv ℝ φ (x - y) v := by
    have hd : HasFDerivAt ψ
        (((fderiv ℝ φ (x - y)).comp (-ContinuousLinearMap.id ℝ E)).smulRight v) y :=
      (((hφ1.differentiable one_ne_zero (x - y)).hasFDerivAt).comp y
        ((hasFDerivAt_id y).const_sub x)).smul_const v
    rw [divergence, hd.fderiv, ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight]
    simp
  have hderiv : fderiv ℝ (regularize f n) x v = ∫ t, fderiv ℝ φ t v * f (x - t) := by
    have hd := hφc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hφ1 hf x (μ := volume)
    rw [regularize_eq_convolution, hd.fderiv]
    have hex : ConvolutionExistsAt (fderiv ℝ φ) f x ((lsmul ℝ ℝ).precompL E) volume :=
      (hφc.fderiv ℝ).convolutionExists_left _ (hφ1.continuous_fderiv one_ne_zero) hf x
    rw [convolution_def, ContinuousLinearMap.integral_apply hex.integrable]
    simp
  have hex : ConvolutionExistsAt φ G x (lsmul ℝ ℝ) volume :=
    hφc.convolutionExists_left _ hφ1.continuous h.locallyIntegrable_gradient x
  have hex' : Integrable fun t ↦ φ t • G (x - t) := hex.integrable
  rw [gradient, InnerProductSpace.toDual_symm_apply, hderiv, real_inner_comm,
    ← integral_inner hex']
  have hw := h.integral_mul_divergence ψ hψs hψc
  simp only [hdiv, mul_neg, integral_neg, neg_inj] at hw
  rw [← integral_sub_left_eq_self (fun t ↦ fderiv ℝ φ t v * f (x - t)) volume x,
    ← integral_sub_left_eq_self (fun t ↦ ⟪v, φ t • G (x - t)⟫_ℝ) volume x]
  simp only [sub_sub_cancel]
  rw [show (fun y ↦ fderiv ℝ φ (x - y) v * f y) = fun y ↦ f y * fderiv ℝ φ (x - y) v from
    funext fun y ↦ mul_comm _ _, hw]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [hψ, real_inner_smul_right, real_inner_comm v]

/-- If `f` has a weak gradient, then `[f]_{BV} = ∫ |∇f|`. -/
theorem IsWeakGradient.totalVar_eq {f : E → ℝ} {G : E → E} (h : IsWeakGradient f G) :
    totalVar f = ∫⁻ x, ‖G x‖ₑ := by
  refine le_antisymm (iSup_le fun φ ↦ iSup_le fun h1 ↦ iSup_le fun h2 ↦ iSup_le fun h3 ↦ ?_)
    ?_
  · rw [h.integral_mul_divergence φ h1 h2]
    refine (Real.ofReal_le_eNorm _).trans ?_
    rw [eNorm_neg]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
    refine eNorm_le_iff_norm_le.2 ((norm_inner_le_norm _ _).trans ?_)
    exact mul_le_of_le_one_right (norm_nonneg _) (h3 x)
  · rw [totalVar_eq_totalVariationOn]
    have hlim : ∀ᵐ x, Tendsto (fun n ↦ gradient (regularize f n) x) atTop (𝓝 (G x)) := by
      have := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume) (K := 2)
        (φ := fun n ↦ bump E n) tendsto_rOut_bump
        (.of_forall fun n ↦ le_of_eq (by simp only [bump]; field_simp))
        h.locallyIntegrable_gradient
      exact this.mono fun x hx ↦
        hx.congr fun n ↦ (gradient_regularize h.locallyIntegrable h n x).symm
    have hmeas (n : ℕ) : Measurable fun x ↦ ‖gradient (regularize f n) x‖ₑ :=
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        ((contDiff_regularize h.locallyIntegrable n).continuous_fderiv
          (by simp))).eNorm.measurable
    calc ∫⁻ x, ‖G x‖ₑ
        = ∫⁻ x, liminf (fun n ↦ ‖gradient (regularize f n) x‖ₑ) atTop :=
          lintegral_congr_ae (hlim.mono fun x hx ↦ hx.eNorm.liminf_eq.symm)
      _ ≤ liminf (fun n ↦ ∫⁻ x, ‖gradient (regularize f n) x‖ₑ) atTop := lintegral_liminf_le hmeas
      _ = _ := by
        rw [← totalVar_eq_totalVariationOn]
        exact (tendsto_lintegral_enorm_gradient_regularize h.locallyIntegrable).liminf_eq

/-- The regularization does not increase the energy. -/
theorem lintegral_gradient_regularize_le {f : E → ℝ} (hf : LocallyIntegrable f) {p : ℝ}
    (hp : 1 ≤ p) (n : ℕ) :
    ∫⁻ x, ‖gradient (regularize f n) x‖ₑ ^ p ≤ gradEnergy p f := by
  refine le_iInf₂ fun G hG ↦ ?_
  obtain ⟨G', hG', hae, h'⟩ := hG.exists_stronglyMeasurable
  have hGG' : ∫⁻ x, ‖G x‖ₑ ^ p = ∫⁻ x, ‖G' x‖ₑ ^ p :=
    lintegral_congr_ae (hae.mono fun x hx ↦ by simp only [hx])
  rw [hGG']
  set w : E → ℝ≥0∞ := fun z ↦ ‖(bump E n).normed volume z‖ₑ
  have hw : Measurable w := measurable_enorm_normed_bump n
  have hGm : Measurable fun q : E × E ↦ ‖G' (q.1 - q.2)‖ₑ :=
    (hG'.comp_measurable (measurable_fst.sub measurable_snd)).eNorm
  have hpt (x : E) : ‖gradient (regularize f n) x‖ₑ ^ p ≤ ∫⁻ z, w z * ‖G' (x - z)‖ₑ ^ p := by
    refine le_trans (ENNReal.rpow_le_rpow ?_ (zero_le_one.trans hp))
      (rpow_lintegral_mul_le hw (show AEMeasurable (fun z ↦ ‖G' (x - z)‖ₑ) volume from
        (hGm.comp measurable_prodMk_left).aemeasurable)
        (lintegral_enorm_normed_bump n) hp)
    rw [gradient_regularize hf h' n x]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun z ↦ ?_)
    rw [eNorm_smul]
  refine (lintegral_mono hpt).trans_eq ?_
  have hm : Measurable (Function.uncurry fun x z : E ↦ w z * ‖G' (x - z)‖ₑ ^ p) :=
    (hw.comp measurable_snd).mul (hGm.pow_const p)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have (z : E) : ∫⁻ x, w z * ‖G' (x - z)‖ₑ ^ p = w z * ∫⁻ x, ‖G' x‖ₑ ^ p := by
    rw [lintegral_const_mul _ (show Measurable fun x ↦ ‖G' (x - z)‖ₑ ^ p from
        (hGm.comp measurable_prodMk_right).pow_const p),
      lintegral_sub_right_eq_self (fun x ↦ ‖G' x‖ₑ ^ p)]
  simp_rw [this]
  rw [lintegral_mul_const _ hw, lintegral_enorm_normed_bump, one_mul]

/-- The regularization does not increase the total variation. -/
theorem lintegral_gradient_regularize_le_totalVar {f : E → ℝ} (hf : LocallyIntegrable f) (n : ℕ) :
    ∫⁻ x, ‖gradient (regularize f n) x‖ₑ ≤ totalVar f := by
  have hF : ContDiff ℝ 1 (regularize f n) :=
    (contDiff_regularize hf n).of_le (by exact_mod_cast le_top)
  rw [← (isWeakGradient_gradient hF).totalVar_eq, totalVar_eq_totalVariationOn,
    totalVar_eq_totalVariationOn]
  exact (bump E n).totalVariationOn_normed_convolution_le (hf.locallyIntegrableOn _)
    fun _ _ ↦ subset_univ _

/-- Lower semicontinuity of the total variation. -/
theorem totalVar_le_liminf_regularize {f : E → ℝ} (hf : LocallyIntegrable f) :
    totalVar f ≤ liminf (fun n ↦ ∫⁻ x, ‖gradient (regularize f n) x‖ₑ) atTop := by
  exact (tendsto_lintegral_enorm_gradient_regularize hf).liminf_eq.ge

/-- Lower semicontinuity of the energy, for `p > 1`. -/
theorem gradEnergy_le_liminf_regularize {f : E → ℝ} (hf : LocallyIntegrable f) {p : ℝ}
    (hp : 1 < p) :
    gradEnergy p f ≤ liminf (fun n ↦ ∫⁻ x, ‖gradient (regularize f n) x‖ₑ ^ p) atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  rcases eq_or_ne c ⊤ with rfl | hctop
  · exact le_top
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨ns, hns, hle⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt
    (by isBoundedDefault) hc)
  set P : ℝ≥0∞ := ENNReal.ofReal p
  set Q : ℝ≥0∞ := ENNReal.ofReal p.conjExponent
  have hpq := Real.HolderConjugate.conjExponent hp
  have : P.HolderConjugate Q := hpq.ennrealOfReal
  have : Fact (1 ≤ P) := ⟨ENNReal.one_le_ofReal.2 hp.le⟩
  have : Fact (1 ≤ Q) := ⟨ENNReal.one_le_ofReal.2 hpq.symm.lt.le⟩
  have hPr : P.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hP0 : P ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have heL (u : E → E) (hum : AEStronglyMeasurable u volume) :
      eLpNorm u P volume = (∫⁻ x, ‖u x‖ₑ ^ p) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 ENNReal.ofReal_ne_top hum, hPr]
  have hF (n : ℕ) : ContDiff ℝ 1 (regularize f n) :=
    (contDiff_regularize hf n).of_le (by exact_mod_cast le_top)
  set C : ℝ≥0 := (c ^ (1 / p)).toNNReal
  have hC : (C : ℝ≥0∞) = c ^ (1 / p) :=
    ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hctop)
  have hu (k : ℕ) : eLpNorm (gradient (regularize f (ns k))) P volume ≤ C := by
    have hgc : Continuous (gradient (regularize f (ns k))) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp
        ((hF (ns k)).continuous_fderiv one_ne_zero)
    rw [heL _ hgc.aestronglyMeasurable, hC]
    exact ENNReal.rpow_le_rpow (hle k).le (by positivity)
  obtain ⟨H, hH, hHC, σ, hσ, hlim⟩ :=
    MeasureTheory.Lp.exists_strictMono_tendsto_integral_inner_of_eLpNorm_le
      (μ := (volume : Measure E)) (p := P) (q := Q) ENNReal.ofReal_ne_top C hu
  have hHw : IsWeakGradient f H := by
    refine ⟨hf, hH.locallyIntegrable Fact.out, fun φ hφ hc ↦ ?_⟩
    have hφQ : MemLp φ Q volume := hφ.continuous.memLp_of_hasCompactSupport hc
    have h1 := hlim (hφQ.toLp φ)
    have hcongr (u : E → E) : ∫ x, ⟪u x, hφQ.toLp φ x⟫_ℝ = ∫ x, ⟪u x, φ x⟫_ℝ :=
      integral_congr_ae (hφQ.coeFn_toLp.mono fun x hx ↦ by simp only [hx])
    simp only [hcongr] at h1
    have hdc : Continuous (divergence φ) :=
      continuous_divergence (hφ.of_le (by exact_mod_cast le_top))
    have hds := hasCompactSupport_divergence hc
    have hfd (g : E → ℝ) (hg : LocallyIntegrable g) :
        Integrable fun x ↦ g x * divergence φ x := by
      simpa only [smul_eq_mul, mul_comm] using
        hg.integrable_smul_left_of_hasCompactSupport hdc hds
    have h2 : Tendsto (fun n ↦ ∫ x, regularize f n x * divergence φ x) atTop
        (𝓝 (∫ x, f x * divergence φ x)) := by
      obtain ⟨M, hM⟩ := hds.exists_bound_of_continuous hdc
      refine tendsto_integral_of_L1 _ (hfd f hf).aestronglyMeasurable
        (.of_forall fun n ↦ hfd _ (hF n).continuous.locallyIntegrable) ?_
      have h0 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M)
        (tendsto_lintegral_regularize_sub hf hds) (.inr ENNReal.ofReal_ne_top)
      rw [mul_zero] at h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
        fun n ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← setLIntegral_eq_of_support_subset (s := tsupport (divergence φ))]
      · refine lintegral_mono fun x ↦ ?_
        rw [← sub_mul, eNorm_mul, mul_comm (ENNReal.ofReal M)]
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hM x)
      · refine Function.support_subset_iff'.2 fun x hx ↦ ?_
        simp [image_eq_zero_of_notMem_tsupport hx]
    have h3 := (h2.comp (hns.tendsto_atTop.comp hσ.tendsto_atTop))
    have h4 : Tendsto (fun k ↦ ∫ x, regularize f (ns (σ k)) x * divergence φ x) atTop
        (𝓝 (-∫ x, ⟪H x, φ x⟫_ℝ)) :=
      h1.neg.congr fun k ↦
        ((isWeakGradient_gradient (hF _)).integral_mul_divergence φ hφ hc).symm
    exact tendsto_nhds_unique h3 h4
  rw [hHw.gradEnergy_eq]
  have h5 := hHC
  rw [heL _ hH.aestronglyMeasurable, hC] at h5
  exact (ENNReal.rpow_le_rpow_iff (by positivity : (0 : ℝ) < 1 / p)).1 h5

/-- The interaction with a radial weight only depends on the a.e. class of the function. -/
private lemma interaction_congr {f f' : E → ℝ} (h : f =ᵐ[volume] f') (p : ℝ)
    (ϱ : E → E → ℝ≥0∞) : interaction p ϱ f = interaction p ϱ f' := by
  refine lintegral_congr_ae (h.mono fun x hx ↦ lintegral_congr_ae (h.mono fun y hy ↦ ?_))
  simp only [hx, hy]

private lemma regularize_congr {f f' : E → ℝ} (h : f =ᵐ[volume] f') (n : ℕ) :
    regularize f n = regularize f' n := by
  funext x
  refine integral_congr_ae ?_
  have := (Measure.measurePreserving_sub_left
    (volume : Measure E) x).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [this] with z hz
  simp only [Function.comp_apply] at hz
  rw [hz]

/-- The regularization does not increase the interaction with a radial weight. -/
theorem interaction_regularize_le {f : E → ℝ} (hf : LocallyIntegrable f) {p : ℝ} (hp : 1 ≤ p)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) (n : ℕ) :
    interaction p (fun x y ↦ g (dist x y)) (regularize f n) ≤
      interaction p (fun x y ↦ g (dist x y)) f := by
  have hm := hf.aestronglyMeasurable
  set f' := hm.mk f
  have hae : f =ᵐ[volume] f' := hm.ae_eq_mk
  have hf' : LocallyIntegrable f' := fun x ↦ by
    obtain ⟨U, hU, hi⟩ := hf x
    exact ⟨U, hU, hi.congr_fun_ae (ae_restrict_of_ae hae)⟩
  have hfm : Measurable f' := hm.stronglyMeasurable_mk.measurable
  rw [regularize_congr hae, interaction_congr hae]
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  set w : E → ℝ≥0∞ := fun z ↦ ‖(bump E n).normed volume z‖ₑ
  have hw : Measurable w := measurable_enorm_normed_bump n
  set c : E → E → ℝ≥0∞ := fun x y ↦ (edist x y ^ p)⁻¹ * g (dist x y) with hc
  have hcm : Measurable (Function.uncurry c) := by
    refine Measurable.mul ?_ (hg.comp (measurable_fst.dist measurable_snd))
    exact ((measurable_fst.edist measurable_snd).pow_const p).inv
  set F : E → E → ℝ≥0∞ := fun x y ↦ ‖f' x - f' y‖ₑ ^ p * c x y with hF
  have hFm : Measurable (Function.uncurry F) :=
    (((hfm.comp measurable_fst).sub (hfm.comp measurable_snd)).eNorm.pow_const p).mul hcm
  have hint (u : E → ℝ) : interaction p (fun x y ↦ g (dist x y)) u =
      ∫⁻ x, ∫⁻ y, ‖u x - u y‖ₑ ^ p * c x y := by
    simp only [interaction, hc, div_eq_mul_inv, mul_assoc]
  rw [hint, hint]
  have hex (x : E) : Integrable fun z ↦ (bump E n).normed volume z * f' (x - z) := by
    have h : ConvolutionExistsAt ((bump E n).normed volume) f' x (lsmul ℝ ℝ) volume :=
      (bump E n).hasCompactSupport_normed.convolutionExists_left _
        (bump E n).continuous_normed hf' x
    exact h.integrable
  have htrans (x y z : E) : F (x - z) (y - z) = ‖f' (x - z) - f' (y - z)‖ₑ ^ p * c x y := by
    simp only [hF, hc, edist_sub_right, dist_sub_right]
  have hpt (x y : E) : ‖regularize f' n x - regularize f' n y‖ₑ ^ p * c x y ≤
      ∫⁻ z, w z * F (x - z) (y - z) := by
    have hdm : Measurable fun z ↦ ‖f' (x - z) - f' (y - z)‖ₑ :=
      ((hfm.comp (measurable_const.sub measurable_id)).sub
        (hfm.comp (measurable_const.sub measurable_id))).eNorm
    have hle : ‖regularize f' n x - regularize f' n y‖ₑ ≤
        ∫⁻ z, w z * ‖f' (x - z) - f' (y - z)‖ₑ := by
      rw [regularize, regularize, ← integral_sub (hex x) (hex y)]
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun z ↦ ?_)
      rw [← mul_sub, eNorm_mul]
    have hj := (ENNReal.rpow_le_rpow hle hp0).trans
      (rpow_lintegral_mul_le hw hdm.aemeasurable (lintegral_enorm_normed_bump n) hp)
    refine (mul_le_mul_left hj (c x y)).trans_eq ?_
    rw [← lintegral_mul_const'' _ (by fun_prop)]
    simp_rw [htrans, mul_assoc]
  have hmeas : Measurable fun q : (E × E) × E ↦ w q.2 * F (q.1.1 - q.2) (q.1.2 - q.2) :=
    (hw.comp measurable_snd).mul (hFm.comp (f := fun q : (E × E) × E ↦
      (q.1.1 - q.2, q.1.2 - q.2)) (by fun_prop))
  refine (lintegral_mono fun x ↦ lintegral_mono fun y ↦ hpt x y).trans_eq ?_
  have hswap (x : E) : ∫⁻ y, ∫⁻ z, w z * F (x - z) (y - z) =
      ∫⁻ z, ∫⁻ y, w z * F (x - z) (y - z) :=
    lintegral_lintegral_swap (hmeas.comp (f := fun q : E × E ↦ ((x, q.1), q.2))
      (by fun_prop)).aemeasurable
  simp_rw [hswap]
  have hm3 : Measurable (Function.uncurry fun x z ↦ ∫⁻ y, w z * F (x - z) (y - z)) :=
    Measurable.lintegral_prod_right' (f := fun q : (E × E) × E ↦
      w q.1.2 * F (q.1.1 - q.1.2) (q.2 - q.1.2))
      (hmeas.comp (f := fun q : (E × E) × E ↦ ((q.1.1, q.2), q.1.2)) (by fun_prop))
  rw [lintegral_lintegral_swap hm3.aemeasurable]
  have hz (z : E) : ∫⁻ x, ∫⁻ y, w z * F (x - z) (y - z) = w z * ∫⁻ x, ∫⁻ y, F x y := by
    have h1 (x : E) : ∫⁻ y, w z * F (x - z) (y - z) = w z * ∫⁻ y, F (x - z) y := by
      rw [lintegral_const_mul _ (show Measurable fun y ↦ F (x - z) (y - z) from
        hFm.comp (f := fun y ↦ (x - z, y - z)) (by fun_prop)),
        lintegral_sub_right_eq_self (fun y ↦ F (x - z) y)]
    simp_rw [h1]
    have hm1 : Measurable fun x ↦ ∫⁻ y, F x y := Measurable.lintegral_prod_right' hFm
    rw [lintegral_const_mul _ (show Measurable fun x ↦ ∫⁻ y, F (x - z) y from
        hm1.comp (measurable_id.sub_const z)),
      lintegral_sub_right_eq_self (fun x ↦ ∫⁻ y, F x y)]
  simp_rw [hz]
  rw [lintegral_mul_const _ hw, lintegral_enorm_normed_bump, one_mul]

/-- The interaction is lower semicontinuous along the regularizations. -/
theorem interaction_le_liminf_regularize {f : E → ℝ} (hf : LocallyIntegrable f) {p : ℝ}
    (hp : 1 ≤ p) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    interaction p (fun x y ↦ g (dist x y)) f ≤
      liminf (fun n ↦ interaction p (fun x y ↦ g (dist x y)) (regularize f n)) atTop := by
  set c : E → E → ℝ≥0∞ := fun x y ↦ (edist x y ^ p)⁻¹ * g (dist x y) with hc
  have hcm : Measurable (Function.uncurry c) := by
    refine Measurable.mul ?_ (hg.comp (measurable_fst.dist measurable_snd))
    exact ((measurable_fst.edist measurable_snd).pow_const p).inv
  have hint (u : E → ℝ) : interaction p (fun x y ↦ g (dist x y)) u =
      ∫⁻ x, ∫⁻ y, ‖u x - u y‖ₑ ^ p * c x y := by
    simp only [interaction, hc, div_eq_mul_inv, mul_assoc]
  simp_rw [hint]
  have hr (n : ℕ) : Measurable (regularize f n) := (contDiff_regularize hf n).continuous.measurable
  have hlim := ae_tendsto_regularize hf
  generalize regularize f = u at hr hlim ⊢
  set F : ℕ → E → E → ℝ≥0∞ := fun n x y ↦ ‖u n x - u n y‖ₑ ^ p * c x y
  have hFm (n : ℕ) : Measurable (Function.uncurry (F n)) := by
    exact ((((hr n).comp measurable_fst).sub
      ((hr n).comp measurable_snd)).eNorm.pow_const p).mul hcm
  have hpt : ∀ᵐ x, ∀ᵐ y, ‖f x - f y‖ₑ ^ p * c x y ≤ liminf (fun n ↦ F n x y) atTop := by
    filter_upwards [hlim] with x hx
    filter_upwards [hlim] with y hy
    have h : Tendsto (fun n ↦ ‖u n x - u n y‖ₑ ^ p) atTop
        (𝓝 (‖f x - f y‖ₑ ^ p)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp (hx.sub hy).eNorm
    rcases eq_or_ne (‖f x - f y‖ₑ ^ p) 0 with h0 | h0
    · simp [h0]
    · exact (ENNReal.Tendsto.mul_const h (.inl h0)).liminf_eq.ge
  calc ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p * c x y
      ≤ ∫⁻ x, liminf (fun n ↦ ∫⁻ y, F n x y) atTop := by
        refine lintegral_mono_ae (hpt.mono fun x hx ↦ (lintegral_mono_ae hx).trans ?_)
        exact lintegral_liminf_le fun n ↦ (hFm n).comp measurable_prodMk_left
    _ ≤ liminf (fun n ↦ ∫⁻ x, ∫⁻ y, F n x y) atTop :=
        lintegral_liminf_le fun n ↦ Measurable.lintegral_prod_right' (hFm n)

end LinearStatistics
