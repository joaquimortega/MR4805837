/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Manifold.Setup
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.LocalBallComparison
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.InnerProductSpace

/-!
# The volume of balls

The volume of small balls, uniformly in the centre, and the volume of annuli.

## Implementation notes

The bounds on small balls follow from the norm bounds on the differential of the exponential map
near each centre and `IsLocalDiffeomorphOn.riemannianVolume_eball_bounds_of_norm_mfderiv`. For the
annuli no orthonormal frame is used: the exponential map is read in the trivialization of the
tangent bundle, and the Haar measure of the annuli of the (varying) norms of the tangent spaces is
computed by scaling.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle Set TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal NNReal Topology Manifold InnerProductSpace Pointwise

namespace BL

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]

/-- Near each point, small balls have volume between `C ^ (-2m)` and `C ^ (2m)` times the Euclidean
volume. -/
private theorem exists_nhds_volume_ball (p : M) {C : ℝ≥0} (hC : 1 < C) :
    ∃ U ∈ 𝓝 p, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ y ∈ U, ∀ r : ℝ, 0 < r → r < r₀ →
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 1)).toReal * r ^ finrank ℝ E
          ≤ (C : ℝ) ^ (2 * finrank ℝ E) * (riemannianVolume I M).real (Metric.ball y r) ∧
      (riemannianVolume I M).real (Metric.ball y r) ≤ (C : ℝ) ^ (2 * finrank ℝ E) *
        ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 1)).toReal
          * r ^ finrank ℝ E) := by
  let : MeasurableSpace (TangentSpace I p) := borel _
  have : BorelSpace (TangentSpace I p) := ⟨rfl⟩
  have : ProperSpace (TangentSpace I p) := FiniteDimensional.proper_real _
  obtain ⟨R, hR, hn, hb, -⟩ := exists_isNormalDomain_ball_norm_mfderiv_bounds (I := I) p
    (c := (C : ℝ)) (by exact_mod_cast hC)
  have hC0 : (0 : ℝ) < C := by exact_mod_cast zero_lt_one.trans hC
  refine ⟨riemannianExp I M p '' Metric.ball 0 (R / 2),
    (hn.ball (Metric.ball_subset_ball (by linarith)) (half_pos hR)).image_mem_nhds,
    R / (2 * C), by positivity, ?_⟩
  rintro _ ⟨w, hw, rfl⟩ r hr hr0
  have hrR : (C : ℝ) * r < R / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hr0
    linarith
  rw [mem_ball_zero_iff] at hw
  have hsub : Metric.closedEBall w ((C : ℝ≥0∞) * ENNReal.ofReal r) ⊆ Metric.ball 0 R := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
      Metric.closedEBall_ofReal (by positivity)]
    exact Metric.closedBall_subset_ball' (by rw [dist_zero_right]; linarith)
  have hd : IsLocalDiffeomorphOn 𝓘(ℝ, TangentSpace I p) I 1 (riemannianExp I M p)
      (Metric.closedEBall w ((C : ℝ≥0∞) * ENNReal.ofReal r)) := by
    rintro ⟨x, hx⟩
    exact (hn.isLocalDiffeomorphOn ⟨x, hsub hx⟩).of_le (by simp)
  have hcpt : IsCompact (Metric.closedEBall w ((C : ℝ≥0∞) * ENNReal.ofReal r)) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
      Metric.closedEBall_ofReal (by positivity)]
    exact isCompact_closedBall _ _
  have key := hd.riemannianVolume_eball_bounds_of_norm_mfderiv (hn.injOn.mono hsub) hcpt hC.le
    (fun x hx v ↦ (hb x (hsub (Metric.eball_subset_closedEBall hx)) v).2)
    (fun x hx v ↦ by
      have := (hb x (hsub (Metric.eball_subset_closedEBall hx)) v).1
      rwa [inv_mul_le_iff₀ hC0] at this)
  have hdim : finrank ℝ (TangentSpace I p) = finrank ℝ E := rfl
  have hvol (s : ℝ) (hs : 0 < s) :
      riemannianVolume 𝓘(ℝ, TangentSpace I p) (TangentSpace I p)
          (Metric.eball w (ENNReal.ofReal s)) =
        ENNReal.ofReal (s ^ finrank ℝ E) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 1) := by
    rw [riemannianVolume_eq_volume, Metric.eball_ofReal, Measure.addHaar_ball_of_pos _ _ hs, hdim]
    congr 1
    let b := (stdOrthonormalBasis ℝ (TangentSpace I p)).reindex (finCongr hdim)
    have h := b.measurePreserving_repr.measure_preimage
      (s := Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 1)
      Metric.isOpen_ball.measurableSet.nullMeasurableSet
    rwa [LinearIsometryEquiv.preimage_ball, map_zero] at h
  have hCr : (C : ℝ≥0∞) * ENNReal.ofReal r = ENNReal.ofReal (C * r) := by
    rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hdiv : ENNReal.ofReal r / (C : ℝ≥0∞) = ENNReal.ofReal (r / C) := by
    rw [ENNReal.ofReal_div_of_pos hC0, ENNReal.ofReal_coe_nnreal]
  rw [hdim, hCr, hdiv, hvol _ (by positivity), hvol _ (by positivity),
    Metric.eball_ofReal] at key
  set V := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 1)
  have hVtop : V ≠ ⊤ := measure_ball_lt_top.ne
  set W := riemannianVolume I M (Metric.ball (riemannianExp I M p w) r) with hW
  have hWtop : W ≠ ⊤ := measure_ne_top _ _
  have h1 := ENNReal.toReal_mono (by finiteness) key.1
  have h2 := ENNReal.toReal_mono (by finiteness) key.2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (show 0 ≤ (C * r : ℝ) ^ finrank ℝ E by positivity),
    ENNReal.toReal_ofReal (show 0 ≤ (r / C : ℝ) ^ finrank ℝ E by positivity)] at h1 h2
  rw [measureReal_def, ← hW]
  have hpow : (C : ℝ) ^ (2 * finrank ℝ E) = (C : ℝ) ^ finrank ℝ E * (C : ℝ) ^ finrank ℝ E := by
    rw [two_mul, pow_add]
  constructor
  · rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2
    rw [hpow]
    linarith
  · rw [mul_pow] at h1
    rw [hpow]
    linarith

variable (I M) in
/-- `vol (B(z, r)) = c₀ r^m + o(r^m)`, uniformly in `z`. -/
theorem exists_volume_ball :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ η : ℝ, 0 < η → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ → ∀ z : M,
      |(riemannianVolume I M).real (Metric.ball z r) - c₀ * r ^ finrank ℝ E| ≤
        η * r ^ finrank ℝ E := by
  set c₀ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 1)).toReal with hc₀
  have hc₀pos : 0 < c₀ :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨c₀, hc₀pos, fun η hη ↦ ?_⟩
  set m := finrank ℝ E with hm
  have hlim : Tendsto (fun C : ℝ≥0 ↦ (C : ℝ) ^ (2 * m)) (𝓝[>] 1) (𝓝 1) := by
    have : Continuous fun C : ℝ≥0 ↦ (C : ℝ) ^ (2 * m) := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ C : ℝ≥0 in 𝓝[>] 1, (C : ℝ) ^ (2 * m) * c₀ < c₀ + η ∧ 1 < C := by
    refine ((hlim.mul_const c₀).eventually_lt_const ?_).and self_mem_nhdsWithin
    linarith
  obtain ⟨C, hCη, hC⟩ := hev.exists
  choose U hU r₀ hr₀ hbound using fun p : M ↦ exists_nhds_volume_ball (I := I) p hC
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover U fun p _ ↦ hU p
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p ∈ t, r < r₀ p := by
    rw [eventually_all_finset]
    exact fun p _ ↦ (gt_mem_nhds (hr₀ p)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ρ, hρ, hρsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hsmall
  refine ⟨ρ, hρ, fun r hr hrρ z ↦ ?_⟩
  obtain ⟨p, hp, hz⟩ := mem_iUnion₂.1 (ht (mem_univ z))
  obtain ⟨h1, h2⟩ := hbound p z hz r hr (hρsub ⟨hr, hrρ⟩ p hp)
  rw [← hm, ← hc₀] at h1 h2
  set W := (riemannianVolume I M).real (Metric.ball z r)
  set K := (C : ℝ) ^ (2 * m)
  have hK1 : 1 ≤ K := one_le_pow₀ (by exact_mod_cast hC.le)
  have hrm : 0 < r ^ m := pow_pos hr m
  have hup : W ≤ (c₀ + η) * r ^ m := by
    refine h2.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hCη.le hrm.le
  have hlow : (c₀ - η) * r ^ m ≤ W := by
    refine le_of_mul_le_mul_left ?_ (zero_lt_one.trans_le hK1)
    refine le_trans ?_ h1
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hrm.le
    nlinarith [mul_nonneg (sub_nonneg.2 hK1) hη.le, mul_le_mul_of_nonneg_left hK1 hc₀pos.le]
  rw [abs_le]
  constructor <;> linarith

omit [IsRiemannianManifold I M] [I.Boundaryless] in
/-- The volume of a part of a compact subset of a chart source is controlled by the Haar measure of
its image in the chart. -/
private theorem exists_volume_le_addHaar_image [MeasurableSpace E] [BorelSpace E] (α : M)
    {K : Set M} (hK : IsCompact K) (hKs : K ⊆ (chartAt H α).source) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ S : Set M, MeasurableSet S → S ⊆ K →
      riemannianVolume I M S ≤
        ENNReal.ofReal D * (finBasis ℝ E).addHaar (extChartAt I α '' S) := by
  have hKs' : K ⊆ (extChartAt I α).source := by rwa [extChartAt_source]
  have hcpt : IsCompact (extChartAt I α '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt α).mono hKs')
  obtain ⟨D, hD⟩ := hcpt.exists_bound_of_continuousOn
    ((continuousOn_chartVolumeDensity_extChartAt_symm (I := I) α).mono
      (image_subset_iff.2 fun x hx ↦ (extChartAt I α).map_source (hKs' hx)))
  refine ⟨max D 0, le_max_right _ _, fun S hS hSK ↦ ?_⟩
  have hmeas : (‹MeasurableSpace E› : MeasurableSpace E) = borel E := BorelSpace.measurable_eq
  subst hmeas
  rw [riemannianVolume_apply_eq_setLIntegral_of_subset (I := I) (hSK.trans hKs) hS,
    ← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
  exact ((Real.le_norm_self _).trans (hD y (image_mono hSK hy))).trans (le_max_left _ _)

/-- The Haar measure of an annulus for the norm `a ↦ ‖L a‖`. -/
private theorem addHaar_annulus_le [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {B : ℝ} (hB : 0 < B) (hL : ∀ a, ‖a‖ ≤ B * ‖L a‖) (hm : 1 ≤ finrank ℝ E)
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    μ {a | r ≤ ‖L a‖ ∧ ‖L a‖ < r + t} ≤ ENNReal.ofReal
      (finrank ℝ E * t * (r + t) ^ (finrank ℝ E - 1) * μ.real (Metric.ball 0 B)) := by
  set m := finrank ℝ E
  set S : ℝ → Set E := fun s ↦ {a | ‖L a‖ < s} with hS
  have hSsub (s : ℝ) : S s ⊆ Metric.ball 0 (B * s) := fun a ha ↦ by
    rw [mem_ball_zero_iff]
    exact (hL a).trans_lt (mul_lt_mul_of_pos_left ha hB)
  have hSfin (s : ℝ) : μ (S s) ≠ ⊤ := ((measure_mono (hSsub s)).trans_lt measure_ball_lt_top).ne
  have hSmeas (s : ℝ) : MeasurableSet (S s) :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hS1 : μ.real (S 1) ≤ μ.real (Metric.ball 0 B) := by
    have := hSsub 1
    rw [mul_one] at this
    exact measureReal_mono this measure_ball_lt_top.ne
  have hscale (s : ℝ) (hs : 0 ≤ s) : μ.real (S s) = s ^ m * μ.real (S 1) := by
    rcases hs.eq_or_lt with rfl | hs
    · have : S 0 = ∅ := eq_empty_of_forall_notMem fun a ha ↦ not_lt_of_ge (norm_nonneg _) ha
      rw [this, measureReal_empty, zero_pow (by lia), zero_mul]
    · have : S s = s • S 1 := by
        ext a
        rw [mem_smul_set_iff_inv_smul_mem₀ hs.ne']
        simp only [hS, mem_ofPred_eq, map_smul, norm_smul, norm_inv, Real.norm_of_nonneg hs.le]
        rw [inv_mul_lt_iff₀ hs, mul_one]
      rw [measureReal_def, this, Measure.addHaar_smul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (pow_nonneg hs.le _), ← measureReal_def]
  have hset : {a | r ≤ ‖L a‖ ∧ ‖L a‖ < r + t} = S (r + t) \ S r := by
    ext a
    simp only [hS, mem_ofPred_eq, Set.mem_sdiff, not_lt, and_comm]
  have hsub : S r ⊆ S (r + t) := fun a (ha : ‖L a‖ < r) ↦ show ‖L a‖ < r + t by linarith
  have hfin : μ (S (r + t) \ S r) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset (hSfin _)
  rw [hset, ← ENNReal.ofReal_toReal hfin, ← measureReal_def,
    measureReal_sdiff hsub (hSmeas r) (hSfin _), hscale _ (by linarith), hscale _ hr, ← sub_mul]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ hS1 measureReal_nonneg (by positivity))
  have h := abs_pow_sub_pow_le (r + t) r m
  rw [add_sub_cancel_left, abs_of_pos ht, abs_of_nonneg (add_nonneg hr ht.le), abs_of_nonneg hr,
    max_eq_left (by linarith)] at h
  calc (r + t) ^ m - r ^ m ≤ t * m * (r + t) ^ (m - 1) := (le_abs_self _).trans h
    _ = m * t * (r + t) ^ (m - 1) := by ring

omit [MeasurableSpace M] [BorelSpace M] in
/-- The exponential map, read in the frame of the trivialization of the tangent bundle at `z₀`, is
smooth. -/
private theorem contMDiffOn_riemannianExp_symmL (z₀ : M) :
    ContMDiffOn (I.prod 𝓘(ℝ, E)) I ∞
      (fun q : M × E ↦ riemannianExp I M q.1
        ((trivializationAt E (TangentSpace I : M → Type _) z₀).symmL ℝ q.1 q.2))
      ((trivializationAt E (TangentSpace I : M → Type _) z₀).baseSet ×ˢ univ) := by
  set e := trivializationAt E (TangentSpace I : M → Type _) z₀
  have h1 : ContMDiffOn (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E)) ∞
      e.toOpenPartialHomeomorph.symm e.target := e.contMDiffOn_symm
  rw [e.target_eq] at h1
  refine (((contMDiffOn_riemannianExp_tangentBundle (I := I) (M := M)).comp h1
    fun q _ ↦ ?_)).congr fun q hq ↦ ?_
  · simp only [mem_preimage, mem_ofPred_eq, expDomain_eq_univ_of_completeSpace, mem_univ]
  · have : e.toOpenPartialHomeomorph.symm q = ⟨q.1, e.symm q.1 q.2⟩ :=
      (e.mk_symm hq.1 q.2).symm
    rw [Function.comp_apply, this]
    exact congrArg (riemannianExp I M q.1) (e.symmL_apply hq.1 q.2)

/-- A uniform bound for the Haar measure of the images of a smooth family of maps, on a compact set
of parameters and points. -/
private theorem exists_addHaar_image_prodMk_le [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {G : E × E → E} {W Q : Set (E × E)} (hW : IsOpen W)
    (hG : ContDiffOn ℝ ∞ G W) (hQ : IsCompact Q) (hQW : Q ⊆ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : E) (A : Set E), MeasurableSet A → (∀ a ∈ A, (y, a) ∈ Q) →
      μ ((fun a ↦ G (y, a)) '' A) ≤ ENNReal.ofReal C * μ A := by
  set δ : E × E → ℝ := fun q ↦
    |((fderiv ℝ G q).comp (ContinuousLinearMap.inr ℝ E E)).det|
  have hδc : ContinuousOn δ W := by
    have h1 := hG.continuousOn_fderiv_of_isOpen hW (by simp)
    have h2 : Continuous fun T : E × E →L[ℝ] E ↦
        |(T.comp (ContinuousLinearMap.inr ℝ E E)).det| :=
      (ContinuousLinearMap.continuous_det.comp
        (continuous_id.clm_comp continuous_const)).abs
    exact h2.comp_continuousOn h1
  obtain ⟨Δ, hΔ⟩ := hQ.exists_bound_of_continuousOn (hδc.mono hQW)
  refine ⟨max Δ 0, le_max_right _ _, fun y A hA hAQ ↦ ?_⟩
  have hderiv (a : E) (ha : a ∈ A) : HasFDerivWithinAt (fun a ↦ G (y, a))
      ((fderiv ℝ G (y, a)).comp (ContinuousLinearMap.inr ℝ E E)) A a := by
    have h1 : HasFDerivAt G (fderiv ℝ G (y, a)) (y, a) :=
      ((hG.contDiffAt (hW.mem_nhds (hQW (hAQ a ha)))).differentiableAt (by simp)).hasFDerivAt
    exact (h1.comp a (hasFDerivAt_prodMk_right y a)).hasFDerivWithinAt
  refine (MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv μ hA hderiv).trans ?_
  rw [← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun a ha ↦ ENNReal.ofReal_le_ofReal ?_
  exact ((Real.le_norm_self _).trans (hΔ _ (hAQ a ha))).trans (le_max_left _ _)

omit [MeasurableSpace M] [BorelSpace M] in
/-- Every point is the image, under the exponential map at `z` read in the frame of the
trivialization at `z₀`, of a vector whose norm is the distance to `z`. -/
private theorem exists_norm_symmL_eq_dist (z₀ : M) {z : M}
    (hz : z ∈ (trivializationAt E (TangentSpace I : M → Type _) z₀).baseSet) {B : ℝ} (hB : 0 ≤ B)
    (hnorm : ∀ a : E,
      ‖a‖ ≤ B * ‖(trivializationAt E (TangentSpace I : M → Type _) z₀).symmL ℝ z a‖) (x : M) :
    ∃ a : E, ‖(trivializationAt E (TangentSpace I : M → Type _) z₀).symmL ℝ z a‖ = dist z x ∧
      a ∈ Metric.closedBall 0 (B * Metric.diam (univ : Set M)) ∧
      riemannianExp I M z ((trivializationAt E (TangentSpace I : M → Type _) z₀).symmL ℝ z a) =
        x := by
  set e := trivializationAt E (TangentSpace I : M → Type _) z₀
  obtain ⟨v, hv, hvn⟩ := exists_riemannianExp_eq_and_norm_eq_dist (I := I) (p := z)
    (expDomain_eq_univ_of_completeSpace z) x
  set a := e.continuousLinearMapAt ℝ z v
  have hav : e.symmL ℝ z a = v := e.symmL_continuousLinearMapAt hz v
  refine ⟨a, by rw [hav, hvn], ?_, by rw [hav, hv]⟩
  rw [mem_closedBall_zero_iff]
  refine (hnorm a).trans (mul_le_mul_of_nonneg_left ?_ hB)
  rw [hav, hvn]
  exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)

/-- The part of an annulus centred near `z₀` that lies in a compact ball around `α` has volume
bounded by the Haar measure of the corresponding annulus in the tangent space. -/
private theorem exists_volume_annulus_inter_le [MeasurableSpace E] [BorelSpace E] (z₀ α : M)
    {σ : ℝ} (hσ : Metric.closedBall α σ ⊆ (chartAt H α).source) {N : Set M} (hNcpt : IsCompact N)
    (hNbase : N ⊆ (trivializationAt E (TangentSpace I : M → Type _) z₀).baseSet)
    (hNφ : N ⊆ (extChartAt I z₀).source) {B : ℝ} (hB : 0 < B)
    (hnorm : ∀ z ∈ N, ∀ a : E,
      ‖a‖ ≤ B * ‖(trivializationAt E (TangentSpace I : M → Type _) z₀).symmL ℝ z a‖) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ N, ∀ r t : ℝ, 0 ≤ r → 0 < t →
      riemannianVolume I M ((Metric.ball z (r + t) \ Metric.ball z r) ∩ Metric.closedBall α σ) ≤
        ENNReal.ofReal c * (finBasis ℝ E).addHaar
          {a | r ≤ ‖(trivializationAt E (TangentSpace I : M → Type _) z₀).symmL ℝ z a‖ ∧
            ‖(trivializationAt E (TangentSpace I : M → Type _) z₀).symmL ℝ z a‖ < r + t} := by
  set e := trivializationAt E (TangentSpace I : M → Type _) z₀
  set φ := extChartAt I z₀
  set μ := (finBasis ℝ E).addHaar
  -- the exponential map in the frame of the trivialization
  set F : M × E → M := fun q ↦ riemannianExp I M q.1 (e.symmL ℝ q.1 q.2)
  have hFsm : ContMDiffOn (I.prod 𝓘(ℝ, E)) I ∞ F (e.baseSet ×ˢ univ) :=
    contMDiffOn_riemannianExp_symmL z₀
  set R := B * Metric.diam (univ : Set M)
  set K := Metric.closedBall α σ
  have hKcpt : IsCompact K := Metric.isClosed_closedBall.isCompact
  set ψ := extChartAt I α with hψ
  obtain ⟨D, hD0, hD⟩ := exists_volume_le_addHaar_image (I := I) α hKcpt hσ
  have hKψ : K ⊆ ψ.source := by
    rw [hψ, extChartAt_source]
    exact hσ
  -- the exponential map read in the charts
  set G : E × E → E := fun q ↦ ψ (F (φ.symm q.1, q.2)) with hG
  set W : Set (E × E) := (φ.target ∩ φ.symm ⁻¹' e.baseSet) ×ˢ univ ∩
    (fun q ↦ F (φ.symm q.1, q.2)) ⁻¹' ψ.source with hW
  set V : Set (E × E) := (φ.target ∩ φ.symm ⁻¹' e.baseSet) ×ˢ univ
  have hVo : IsOpen V :=
    ((continuousOn_extChartAt_symm z₀).isOpen_inter_preimage (isOpen_extChartAt_target z₀)
      e.open_baseSet).prod isOpen_univ
  have hin : ContMDiffOn 𝓘(ℝ, E × E) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : E × E ↦ (φ.symm q.1, q.2)) V := by
    refine ContMDiffOn.prodMk ?_ ?_
    · exact (contMDiffOn_extChartAt_symm (I := I) z₀).comp
        contDiff_fst.contMDiff.contMDiffOn fun q hq ↦ hq.1.1
    · exact contDiff_snd.contMDiff.contMDiffOn
  have hFG : ContMDiffOn 𝓘(ℝ, E × E) I ∞ (fun q ↦ F (φ.symm q.1, q.2)) V :=
    hFsm.comp hin fun q hq ↦ ⟨hq.1.2, mem_univ _⟩
  have hWo : IsOpen W :=
    hFG.continuousOn.isOpen_inter_preimage hVo (isOpen_extChartAt_source α)
  have hGsm : ContDiffOn ℝ ∞ G W := by
    rw [← contMDiffOn_iff_contDiffOn]
    refine (contMDiffOn_extChartAt (I := I) (x := α)).comp (hFG.mono inter_subset_left)
      fun q hq ↦ ?_
    have := hq.2
    rwa [mem_preimage, hψ, extChartAt_source] at this
  set Q : Set (E × E) := (φ '' N) ×ˢ Metric.closedBall 0 R ∩
    (fun q ↦ F (φ.symm q.1, q.2)) ⁻¹' K
  have hφN : IsCompact (φ '' N) :=
    hNcpt.image_of_continuousOn ((continuousOn_extChartAt z₀).mono hNφ)
  have hsubV : (φ '' N) ×ˢ Metric.closedBall (0 : E) R ⊆ V := by
    rintro ⟨y, a⟩ ⟨⟨z, hz, rfl⟩, -⟩
    refine ⟨⟨φ.map_source (hNφ hz), ?_⟩, mem_univ _⟩
    rw [mem_preimage, φ.left_inv (hNφ hz)]
    exact hNbase hz
  have hQcpt : IsCompact Q := by
    have h1 : IsCompact ((φ '' N) ×ˢ Metric.closedBall (0 : E) R) :=
      hφN.prod (isCompact_closedBall _ _)
    exact h1.of_isClosed_subset ((hFG.continuousOn.mono hsubV).preimage_isClosed_of_isClosed
      h1.isClosed Metric.isClosed_closedBall) inter_subset_left
  have hQW : Q ⊆ W := fun q hq ↦ ⟨hsubV hq.1, hKψ hq.2⟩
  obtain ⟨Δ, hΔ0, hΔ⟩ := exists_addHaar_image_prodMk_le μ hWo hGsm hQcpt hQW
  refine ⟨D * Δ, mul_nonneg hD0 hΔ0, fun z hz r t _ _ ↦ ?_⟩
  set S := (Metric.ball z (r + t) \ Metric.ball z r) ∩ K
  set A : Set E := {a | r ≤ ‖e.symmL ℝ z a‖ ∧ ‖e.symmL ℝ z a‖ < r + t} with hA
  set A' : Set E := A ∩ Metric.closedBall 0 R ∩ (fun a ↦ F (z, a)) ⁻¹' K
  have hFz : Continuous fun a ↦ F (z, a) :=
    hFsm.continuousOn.comp_continuous (Continuous.prodMk_right z)
      fun a ↦ ⟨hNbase hz, mem_univ _⟩
  have hA'meas : MeasurableSet A' := by
    refine (MeasurableSet.inter ?_ Metric.isClosed_closedBall.measurableSet).inter
      (Metric.isClosed_closedBall.preimage hFz).measurableSet
    have hc : Continuous fun a ↦ ‖e.symmL ℝ z a‖ := (e.symmL ℝ z).continuous.norm
    exact (measurableSet_le measurable_const hc.measurable).inter
      (measurableSet_lt hc.measurable measurable_const)
  have hSmeas : MeasurableSet S :=
    (measurableSet_ball.diff measurableSet_ball).inter Metric.isClosed_closedBall.measurableSet
  have himage : ψ '' S ⊆ (fun a ↦ G (φ z, a)) '' A' := by
    rintro _ ⟨x, ⟨⟨hx1, hx2⟩, hxK⟩, rfl⟩
    rw [Metric.mem_ball, dist_comm] at hx1 hx2
    obtain ⟨a, ha, haB, hFa⟩ := exists_norm_symmL_eq_dist (I := I) z₀ (hNbase hz) hB.le
      (hnorm z hz) x
    change F (z, a) = x at hFa
    refine ⟨a, ⟨⟨?_, haB⟩, by rwa [mem_preimage, hFa]⟩, by simp only [hG, φ.left_inv (hNφ hz), hFa]⟩
    rw [hA, mem_ofPred_eq, ha]
    exact ⟨not_lt.1 hx2, hx1⟩
  have hmemQ (a : E) (ha : a ∈ A') : (φ z, a) ∈ Q := by
    refine ⟨⟨mem_image_of_mem _ hz, ha.1.2⟩, ?_⟩
    rw [mem_preimage, φ.left_inv (hNφ hz)]
    exact ha.2
  have h2 := hΔ (φ z) A' hA'meas hmemQ
  rw [ENNReal.ofReal_mul hD0, mul_assoc]
  refine (hD S hSmeas inter_subset_right).trans (mul_le_mul_right ?_ _)
  exact (measure_mono himage).trans (h2.trans
    (mul_le_mul_right (measure_mono (inter_subset_left.trans inter_subset_left)) _))

/-- The volume of the annuli centred near a given point. -/
private theorem exists_nhds_volume_annulus_le (hm : 1 ≤ finrank ℝ E) (z₀ : M) :
    ∃ N ∈ 𝓝 z₀, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ N, ∀ r t : ℝ, 0 ≤ r → 0 < t →
      (riemannianVolume I M).real (Metric.ball z (r + t) \ Metric.ball z r) ≤
        C * t * (r + t) ^ (finrank ℝ E - 1) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  set e := trivializationAt E (TangentSpace I : M → Type _) z₀
  set φ := extChartAt I z₀
  set μ := (finBasis ℝ E).addHaar
  obtain ⟨B, hB, hBev⟩ :=
    eventually_norm_trivializationAt_lt E (TangentSpace I : M → Type _) z₀
  have hnhds : {z : M | ‖e.continuousLinearMapAt ℝ z‖ < B} ∩ e.baseSet ∩ φ.source ∈ 𝓝 z₀ :=
    inter_mem (inter_mem hBev (e.open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' z₀))) (extChartAt_source_mem_nhds z₀)
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnhds
  set N := Metric.closedBall z₀ ρ
  have hNcpt : IsCompact N := Metric.isClosed_closedBall.isCompact
  have hNbase : N ⊆ e.baseSet := fun z hz ↦ (hρsub hz).1.2
  have hNφ : N ⊆ φ.source := fun z hz ↦ (hρsub hz).2
  have hnorm (z : M) (hz : z ∈ N) (a : E) : ‖a‖ ≤ B * ‖e.symmL ℝ z a‖ := by
    calc ‖a‖ = ‖e.continuousLinearMapAt ℝ z (e.symmL ℝ z a)‖ := by
          rw [e.continuousLinearMapAt_symmL (hNbase hz)]
      _ ≤ ‖e.continuousLinearMapAt ℝ z‖ * ‖e.symmL ℝ z a‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ B * ‖e.symmL ℝ z a‖ :=
          mul_le_mul_of_nonneg_right (hρsub hz).1.1.le (norm_nonneg _)
  -- a finite cover by compact subsets of chart sources
  have hK (α : M) : ∃ σ > 0, Metric.closedBall α σ ⊆ (chartAt H α).source :=
    Metric.nhds_basis_closedBall.mem_iff.1 (chart_source_mem_nhds H α)
  choose σ hσ hσsub using hK
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover (fun α : M ↦ Metric.closedBall α (σ α))
    fun α _ ↦ Metric.closedBall_mem_nhds _ (hσ α)
  have hpiece (α : M) := exists_volume_annulus_inter_le (I := I) z₀ α (hσsub α) hNcpt hNbase hNφ
    hB hnorm
  choose c hc0 hc using hpiece
  refine ⟨N, Metric.closedBall_mem_nhds _ hρ,
    (∑ α ∈ s, c α) * (finrank ℝ E * μ.real (Metric.ball 0 B)),
    mul_nonneg (Finset.sum_nonneg fun α _ ↦ hc0 α) (by positivity), fun z hz r t hr ht ↦ ?_⟩
  set X := Metric.ball z (r + t) \ Metric.ball z r
  set Y := (finrank ℝ E : ℝ) * t * (r + t) ^ (finrank ℝ E - 1) * μ.real (Metric.ball 0 B) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hsum : riemannianVolume I M X ≤ ENNReal.ofReal ((∑ α ∈ s, c α) * Y) := by
    have hcov : X ⊆ ⋃ α ∈ s, X ∩ Metric.closedBall α (σ α) := fun x hx ↦ by
      obtain ⟨α, hα, hxα⟩ := mem_iUnion₂.1 (hs (mem_univ x))
      exact mem_iUnion₂.2 ⟨α, hα, hx, hxα⟩
    refine ((measure_mono hcov).trans (measure_biUnion_finset_le _ _)).trans ?_
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun α _ ↦ mul_nonneg (hc0 α) hY0]
    refine Finset.sum_le_sum fun α _ ↦ ?_
    rw [ENNReal.ofReal_mul (hc0 α)]
    exact (hc α z hz r t hr ht).trans
      (mul_le_mul_right (addHaar_annulus_le μ (e.symmL ℝ z) hB (hnorm z hz) hm hr ht) _)
  have h := ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (Finset.sum_nonneg fun α _ ↦ hc0 α) hY0) hsum
  rw [measureReal_def]
  refine h.trans_eq ?_
  rw [hY]
  ring

variable (I M) in
/-- The volume of the annuli, used in the proof of Lemma 5. -/
theorem exists_volume_annulus_le (hm : 1 ≤ finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : M) (r t : ℝ), 0 ≤ r → 0 < t →
      (riemannianVolume I M).real (Metric.ball z (r + t) \ Metric.ball z r) ≤
        C * t * (r + t) ^ (finrank ℝ E - 1) := by
  choose N hN C hC0 hC using fun z₀ : M ↦ exists_nhds_volume_annulus_le (I := I) hm z₀
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover N fun z _ ↦ hN z
  have hsum : 0 ≤ ∑ z ∈ s, C z := Finset.sum_nonneg fun z _ ↦ hC0 z
  refine ⟨(∑ z ∈ s, C z) + 1, by linarith, fun z r t hr ht ↦ ?_⟩
  obtain ⟨z₀, hz₀, hz⟩ := mem_iUnion₂.1 (hs (mem_univ z))
  refine (hC z₀ z hz r t hr ht).trans ?_
  have hle : C z₀ ≤ (∑ z ∈ s, C z) + 1 :=
    (Finset.single_le_sum (fun z _ ↦ hC0 z) hz₀).trans (le_add_of_nonneg_right zero_le_one)
  have : 0 ≤ (r + t) ^ (finrank ℝ E - 1) := pow_nonneg (by linarith) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle ht.le) this

end BL
