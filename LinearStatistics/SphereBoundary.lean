/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.SphereBoundary.PullBack

/-!
# Perimeter and the measure theoretic boundary on the sphere

The theorem of De Giorgi and Federer on `𝕊^d`, `d ≥ 2`, from the one of `ℝ^d` by the stereographic
projection, which is conformal.

## Implementation notes

* The definitions `invStereo` and `confFactor` are in `SphereBoundary/Stereo.lean`.
* The formulas are explicit: `Y = λ^{d-1} (Φ' - Φ₀ z)` replaces `λ^d (Dφ)^{-1} Φ`.
* The identity `div Y = λ^d (div Φ) ∘ φ` is proved by testing against compactly supported smooth
  functions, with the integration by parts of `SphereCalculus`.
* SIMPLIFICATION: in the cut-off of `Y` no estimate of the integral on the annulus is needed: the
  error term is dominated by `C (1 + |z|²)^{-(2d-1)/2}`, integrable as `d ≥ 2`, and tends to zero
  at every point.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace LinearStatistics

variable {d : ℕ}

/-- `|φ(z) - φ(w)|² = λ(z) λ(w) |z - w|²` for the inverse `φ` of the stereographic projection. -/
theorem dist_invStereo_sq (z w : EuclideanSpace ℝ (Fin d)) :
    dist (invStereo d z) (invStereo d w) ^ 2 = confFactor z * confFactor w * dist z w ^ 2 :=
  dist_invStereo_sq_aux z w

/-- The change of the Hausdorff measure under the stereographic projection. -/
theorem euclideanHausdorffMeasure_image_invStereo (k : ℕ) (B : Set (EuclideanSpace ℝ (Fin d))) :
    μHE[k] (invStereo d '' B) = ∫⁻ z in B, ENNReal.ofReal (confFactor z ^ k) ∂μHE[k] :=
  euclideanHausdorffMeasure_image_invStereo_aux k B

/-- The image of the surface measure: `∫ F dσ = ω_d⁻¹ ∫ F(φ(z)) λ(z)^d dz`. -/
theorem lintegral_comp_invStereo (hd : 1 ≤ d) {F : Sph d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂normSphereMeasure d =
      ENNReal.ofReal (sphereArea d)⁻¹ * ∫⁻ z : EuclideanSpace ℝ (Fin d),
        F (invStereo d z) * ENNReal.ofReal (confFactor z ^ d) :=
  lintegral_comp_invStereo_aux hd hF

/-- The measure theoretic boundary is preserved by the stereographic projection. -/
theorem preimage_essentialBoundary_invStereo (hd : 1 ≤ d) {A : Set (Sph d)}
    (hA : MeasurableSet A) :
    invStereo d ⁻¹' TauCeti.essentialBoundary (normSphereMeasure d) A =
      TauCeti.essentialBoundary volume (invStereo d ⁻¹' A) :=
  preimage_essentialBoundary_invStereo_aux hd hA

/-- The perimeter on the sphere is a weighted perimeter in `ℝ^d`. -/
theorem spherePerimeter_eq_weightedPerimeter (hd : 2 ≤ d) {A : Set (Sph d)}
    (hA : MeasurableSet A) :
    spherePerimeter A = ENNReal.ofReal (sphereArea d)⁻¹ *
      TauCeti.weightedPerimeter
        (fun z : EuclideanSpace ℝ (Fin d) ↦ -((d : ℝ) - 1) * Real.log (confFactor z)) ⊤
        (invStereo d ⁻¹' A) := by
  have hd1 : 1 ≤ d := by omega
  set W : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ -((d : ℝ) - 1) * Real.log (confFactor z)
  have hW : ContDiff ℝ 1 W := contDiff_confWeight
  have hexp : ∀ z, Real.exp (-W z) = confFactor z ^ (d - 1) := exp_neg_confWeight hd1
  set u : EuclideanSpace ℝ (Fin d) → ℝ := (invStereo d ⁻¹' A).indicator 1
  have hBm : MeasurableSet (invStereo d ⁻¹' A) := hA.preimage continuous_invStereo.measurable
  have hu : LocallyIntegrableOn u (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :=
    ((locallyIntegrable_const (1 : ℝ)).indicator hBm).locallyIntegrableOn _
  have hum : AEStronglyMeasurable u := (aestronglyMeasurable_const (b := (1 : ℝ))).indicator hBm
  have hu1 (z : EuclideanSpace ℝ (Fin d)) : ‖u z‖ ≤ 1 :=
    (norm_indicator_le_norm_self _ _).trans_eq norm_one
  have hpos : 0 ≤ (sphereArea d)⁻¹ := by
    unfold sphereArea
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((d : ℝ) + 1) / 2 by positivity)
    positivity
  have key {Φ : Amb d → Amb d} (hΦ : ContDiff ℝ ∞ Φ) (ht : IsTangent Φ) :
      ENNReal.ofReal (∫ x, A.indicator 1 x * sphereDiv Φ x ∂normSphereMeasure d) =
        ENNReal.ofReal (sphereArea d)⁻¹ *
          ENNReal.ofReal (∫ z, divergence (pullField Φ) z * u z) := by
    rw [integral_normSphereMeasure hd1, ENNReal.ofReal_mul hpos]
    congr 2
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have h : u z = A.indicator 1 (invStereo d z) := rfl
    simp only [divergence_pullField hd hΦ ht, h]
    ring
  rw [TauCeti.weightedPerimeter_def]
  change sphereTotalVar (A.indicator 1) = _ * TauCeti.weightedVariation W ⊤ u
  refine le_antisymm ?_ ?_
  · refine iSup_le fun Φ ↦ iSup_le fun hΦ ↦ iSup_le fun ht ↦ iSup_le fun h1 ↦ ?_
    rw [key hΦ ht]
    gcongr
    exact ofReal_integral_divergence_pullField_le hd hΦ ht h1 hW hexp hu hum hu1
  · rw [TauCeti.weightedVariation_eq_iSup_norm_le_exp_neg hW hu, ENNReal.mul_iSup]
    refine iSup_le fun Y ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hY ↦ ?_
    obtain ⟨Φ, hΦ, ht, h1, hp⟩ := exists_pullField_eq (Y := Y) Y.contDiff Y.hasCompactSupport
      fun z ↦ (hY z).trans_eq (hexp z)
    have h : ∫ z, TestFunction.divergenceCLM Y z * u z =
        ∫ z, divergence (pullField Φ) z * u z := by
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [TestFunction.divergenceCLM_apply, hp]
      rfl
    rw [h, ← key hΦ ht]
    exact le_iSup_of_le Φ (le_iSup_of_le hΦ (le_iSup_of_le ht (le_iSup_of_le h1 le_rfl)))

/-- **De Giorgi and Federer** on the sphere, `d ≥ 2`: `[χ_A]_{BV(𝕊^d)} = H^{d-1}(∂_* A) / ω_d`. The
factor `1/ω_d` is there because the total variation is defined with the normalized measure. -/
theorem spherePerimeter_eq_euclideanHausdorffMeasure (hd : 2 ≤ d) {A : Set (Sph d)}
    (hA : MeasurableSet A) :
    spherePerimeter A = ENNReal.ofReal (sphereArea d)⁻¹ *
      μHE[d - 1] (TauCeti.essentialBoundary (normSphereMeasure d) A) := by
  have hd1 : 1 ≤ d := by omega
  set W : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ -((d : ℝ) - 1) * Real.log (confFactor z)
  have hW : ContDiff ℝ 1 W := contDiff_confWeight
  have hexp : ∀ z, Real.exp (-W z) = confFactor z ^ (d - 1) := exp_neg_confWeight hd1
  set B := invStereo d ⁻¹' A
  have hBm : MeasurableSet B := hA.preimage continuous_invStereo.measurable
  set E := TauCeti.essentialBoundary (normSphereMeasure d) A
  have hpre : invStereo d ⁻¹' E = TauCeti.essentialBoundary volume B :=
    preimage_essentialBoundary_invStereo_aux hd1 hA
  -- the south pole is negligible
  have hmeas : μHE[d - 1] E =
      ∫⁻ z in TauCeti.essentialBoundary volume B, ENNReal.ofReal (confFactor z ^ (d - 1))
        ∂μHE[d - 1] := by
    rw [← hpre, ← euclideanHausdorffMeasure_image_invStereo_aux, image_preimage_eq_inter_range]
    set S : Sph d := ⟨-EuclideanSpace.single 0 1, by simp⟩ with hS
    have hr : ({S}ᶜ : Set (Sph d)) ⊆ range (invStereo d) := by
      intro x hx
      have hn := norm_sq_eq_zero_add_tail (x : Amb d)
      rw [norm_eq_of_mem_sphere x] at hn
      refine ⟨stereoProj d x, invStereo_stereoProj fun h0 ↦ hx (Subtype.ext ?_)⟩
      have hx0 : (x : Amb d) 0 = -1 := by linarith
      rw [hx0] at hn
      have ht : tailCLM d (x : Amb d) = 0 := by
        rw [← norm_eq_zero, ← sq_eq_zero_iff]; linarith
      ext i
      cases i using Fin.cases with
      | zero => simp [hS, hx0]
      | succ i =>
        have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) ht
        simpa [hS, tailCLM_apply] using this
    refine (measure_inter_conull (measure_mono_null (compl_subset_comm.1 hr) ?_)).symm
    have : NullSingletonClass (μH[((d - 1 : ℕ) : ℝ)] : Measure (Sph d)) :=
      Measure.nullSingletonClass_hausdorff _ (by exact_mod_cast (by omega : 0 < d - 1))
    rw [Measure.euclideanHausdorffMeasure_def, _root_.smul_apply, measure_singleton, smul_zero]
  have hmain : (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      K ⊆ (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) →
      ∃ U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)),
        K ⊆ (U : Set (EuclideanSpace ℝ (Fin d))) ∧
        TauCeti.totalVariationOn volume U (B.indicator 1) ≠ (⊤ : ℝ≥0∞)) →
      TauCeti.weightedPerimeter W ⊤ B = μHE[d - 1] E := by
    intro hfin
    rw [TauCeti.weightedPerimeter_eq_lintegral_essentialBoundary_inter hW
      (by rwa [finrank_euclideanSpace_fin])
      (((locallyIntegrable_const (1 : ℝ)).indicator hBm).locallyIntegrableOn _) hfin, hmeas,
      finrank_euclideanSpace_fin]
    simp only [TopologicalSpace.Opens.coe_top, inter_univ, hexp]
  rw [spherePerimeter_eq_weightedPerimeter hd hA]
  change _ * TauCeti.weightedPerimeter W ⊤ B = _
  by_cases hP : TauCeti.weightedPerimeter W ⊤ B = (⊤ : ℝ≥0∞)
  swap
  · rw [hmain (TauCeti.exists_totalVariationOn_indicator_ne_top_of_weightedPerimeter_ne_top hW
      hBm.nullMeasurableSet hP)]
  by_cases hH : μHE[d - 1] E = (⊤ : ℝ≥0∞)
  · rw [hP, hH]
  rw [hmain]
  intro K hK hKtop
  have hcrit : ∀ L : Set (EuclideanSpace ℝ (Fin d)), IsCompact L →
      L ⊆ (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) →
      μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]
        (TauCeti.essentialBoundary volume B ∩ L) ≠ (⊤ : ℝ≥0∞) := by
    intro L hL _
    rw [finrank_euclideanSpace_fin]
    obtain ⟨m, hm0, hm⟩ : ∃ m > 0, ∀ z ∈ L, m ≤ confFactor z := by
      rcases L.eq_empty_or_nonempty with rfl | hne
      · exact ⟨1, one_pos, by simp⟩
      obtain ⟨z₀, _, hz₀⟩ := hL.exists_isMinOn hne continuous_confFactor.continuousOn
      exact ⟨_, confFactor_pos z₀, fun z hz ↦ hz₀ hz⟩
    have h : ENNReal.ofReal (m ^ (d - 1)) *
        μHE[d - 1] (TauCeti.essentialBoundary volume B ∩ L) ≤ μHE[d - 1] E := by
      rw [hmeas, ← setLIntegral_const]
      refine (setLIntegral_mono
        (continuous_confFactor.pow _).measurable.ennreal_ofReal fun z hz ↦
          ENNReal.ofReal_le_ofReal ?_).trans (lintegral_mono_set inter_subset_left)
      exact pow_le_pow_left₀ hm0.le (hm z hz.2) _
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (pow_pos hm0 _)).ne'] at h
    exact hH (top_le_iff.1 h)
  simpa only [TauCeti.perimeter_def] using
    TauCeti.exists_perimeter_ne_top_of_euclideanHausdorffMeasure_essentialBoundary_inter_ne_top
      hBm.nullMeasurableSet hcrit hK hKtop

end LinearStatistics
