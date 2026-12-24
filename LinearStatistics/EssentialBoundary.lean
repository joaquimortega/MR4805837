/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Defs
public import TauCeti.Analysis.BoundedVariation.EssentialBoundary
public import TauCeti.Analysis.BoundedVariation.Slicing.Criterion
public import TauCeti.Analysis.BoundedVariation.OneDimensional.EssentialBoundary
import TauCeti.Analysis.BoundedVariation.Isometry
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Perimeter and the measure theoretic boundary in Euclidean spaces

The theorem of De Giorgi and Federer, `[χ_A]_{BV} = H^{d-1}(∂_* A)`, which M. Levi, J. Marzo and
J. Ortega-Cerdà use in *Linear statistics of determinantal point processes and norm
representations*.

## Main results

* `totalVar_eq_totalVariationOn`: the total variation of this project is the one of Tau Ceti.
* `perimeter_eq_euclideanHausdorffMeasure`: the theorem, for every Borel set.

The theorem comes from Tau Ceti: the inequality `≤` in every dimension, the other one for
dimension at least `2`; in dimension `1` the line is identified isometrically with `ℝ`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open TopologicalSpace
open scoped ENNReal NNReal ContDiff InnerProductSpace Distributions

namespace LinearStatistics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The total variation of this project and the one of Tau Ceti are the same. -/
theorem totalVar_eq_totalVariationOn (f : E → ℝ) :
    totalVar f = TauCeti.totalVariationOn volume ⊤ f := by
  refine le_antisymm (iSup_le fun φ ↦ iSup_le fun h1 ↦ iSup_le fun h2 ↦ iSup_le fun h3 ↦ ?_)
    (TauCeti.totalVariationOn_le_iff.2 fun φ hφ ↦ ?_)
  · let ψ : 𝓓((⊤ : Opens E), E) := ⟨φ, h1, h2, subset_univ _⟩
    refine le_trans (le_of_eq ?_) (TauCeti.ofReal_integral_le_totalVariationOn ψ h3)
    congr 2 with x
    rw [mul_comm, TestFunction.divergenceCLM_apply]; rfl
  · refine le_trans (le_of_eq ?_) (le_iSup₂_of_le (φ : E → E) φ.contDiff
      (le_iSup₂_of_le φ.hasCompactSupport hφ le_rfl))
    congr 2 with x
    rw [mul_comm, TestFunction.divergenceCLM_apply]; rfl

open TauCeti in
/-- The measure theoretic boundary is preserved by linear isometries. -/
theorem essentialBoundary_preimage_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₗᵢ[ℝ] F) (A : Set F) :
    essentialBoundary volume (e ⁻¹' A) = e ⁻¹' essentialBoundary volume A := by
  have h (d : ℝ≥0∞) (x : E) : HasDensityAt volume (e ⁻¹' A) x d ↔
      HasDensityAt volume A (e x) d := by
    rw [hasDensityAt_iff, hasDensityAt_iff]
    refine tendsto_congr fun r ↦ ?_
    have hb : Metric.closedBall x r = e ⁻¹' Metric.closedBall (e x) r := by
      ext y; simp
    have hm (t : Set F) : volume (e ⁻¹' t) = volume t :=
      e.measurePreserving.measure_preimage_equiv (f := e.toHomeomorph.toMeasurableEquiv) t
    rw [hb, ← preimage_inter, hm, hm]
  ext x
  simp only [mem_essentialBoundary, mem_essentialInterior, mem_essentialExterior, mem_preimage, h]

/-- The perimeter is at most the Hausdorff measure `H^{d-1}` of the measure theoretic boundary. -/
theorem perimeter_le_euclideanHausdorffMeasure {A : Set E} (hA : MeasurableSet A) :
    perimeter A ≤ μHE[Module.finrank ℝ E - 1] (TauCeti.essentialBoundary volume A) := by
  have := TauCeti.perimeter_le_euclideanHausdorffMeasure_essentialBoundary_inter ⊤
    hA.nullMeasurableSet (E := E)
  rw [LinearStatistics.perimeter, totalVar_eq_totalVariationOn]
  simpa [TauCeti.perimeter_def] using this

/-- **De Giorgi and Federer**: the perimeter of a Borel set is the Hausdorff measure `H^{d-1}` of
its measure theoretic boundary, also when one of them is infinite. -/
theorem perimeter_eq_euclideanHausdorffMeasure [Nontrivial E] {A : Set E} (hA : MeasurableSet A) :
    perimeter A = μHE[Module.finrank ℝ E - 1] (TauCeti.essentialBoundary volume A) := by
  refine le_antisymm (perimeter_le_euclideanHausdorffMeasure hA) ?_
  have hP : perimeter A = TauCeti.perimeter volume ⊤ A := by
    rw [LinearStatistics.perimeter, totalVar_eq_totalVariationOn, TauCeti.perimeter_def]
  rw [hP]
  have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
  rcases (by omega : Module.finrank ℝ E = 1 ∨ 2 ≤ Module.finrank ℝ E) with h1 | h2
  · let e : ℝ ≃ₗᵢ[ℝ] E :=
      (stdOrthonormalBasis ℝ ℝ).equiv (stdOrthonormalBasis ℝ E) (finCongr (by simp [h1]))
    have h3 := e.perimeter_preimage (s := A) (V := ⊤) (Ω := ⊤) e.measurePreserving
      e.symm.continuous.measurable (mapsTo_univ _ _) (mapsTo_univ _ _)
    rw [← h3, TauCeti.Real.perimeter_eq_encard_essentialBoundary_inter
      (hA.preimage e.continuous.measurable).nullMeasurableSet, h1,
      essentialBoundary_preimage_linearIsometryEquiv,
      Nat.sub_self, TauCeti.euclideanHausdorffMeasure_zero_apply]
    have h4 : (e ⁻¹' TauCeti.essentialBoundary volume A).encard =
        (TauCeti.essentialBoundary volume A).encard :=
      Set.encard_preimage_of_bijective e.bijective _
    simp [h4]
  · by_cases ht : TauCeti.perimeter volume ⊤ A = (⊤ : ℝ≥0∞)
    · rw [ht]; exact le_top
    · refine (TauCeti.perimeter_eq_euclideanHausdorffMeasure_essentialBoundary_inter h2
        ((locallyIntegrable_const (1 : ℝ)).indicator hA |>.locallyIntegrableOn _)
        fun K _ _ ↦ ⟨⊤, by simp, by rwa [← TauCeti.perimeter_def]⟩).ge.trans' (by simp)

end LinearStatistics
