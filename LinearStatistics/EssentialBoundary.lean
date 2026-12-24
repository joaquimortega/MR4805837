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

/-!
# Perimeter and the measure theoretic boundary in Euclidean spaces

The theorem of De Giorgi and Federer: `[χ_A]_{BV} = H^{d-1}(∂_* A)`. It comes from Tau Ceti.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace LinearStatistics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The total variation of this project and the one of Tau Ceti are the same. -/
theorem totalVar_eq_totalVariationOn (f : E → ℝ) :
    totalVar f = TauCeti.totalVariationOn volume ⊤ f := by
  sorry

/-- **De Giorgi and Federer**: the perimeter of a Borel set is the Hausdorff measure `H^{d-1}` of
its measure theoretic boundary, also when one of them is infinite. -/
theorem perimeter_eq_euclideanHausdorffMeasure [Nontrivial E] {A : Set E} (hA : MeasurableSet A) :
    perimeter A = μHE[Module.finrank ℝ E - 1] (TauCeti.essentialBoundary volume A) := by
  sorry

end LinearStatistics
