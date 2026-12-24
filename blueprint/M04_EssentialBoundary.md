# M04 De Giorgi–Federer in ℝ^d
Proved in the scaffold. `≤` holds in every dimension (Tau Ceti `Slicing/Criterion.lean`); `≥` is trivial if the perimeter is `∞`, otherwise it is the theorem of Tau Ceti for `n≥2`, and for `n=1` the isometry with `ℝ` and `Real.perimeter_eq_encard_essentialBoundary_inter`.

## Implementation notes
* The names are `totalVar_eq_totalVariationOn`, `essentialBoundary_preimage_linearIsometryEquiv`, `perimeter_le_euclideanHausdorffMeasure`, `perimeter_eq_euclideanHausdorffMeasure`.
