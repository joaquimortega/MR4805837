/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Special.JacobiU
public import HarmonicEnsemble.Sphere.Jacobi.Sonin

/-!
# The differential equation of `u`, for all `d ≥ 1`

`u'' + (N² + q) u = 0` with `N = L + d/2`, written with natural powers only: `u² = G v²` and
`u u' = G v z`, where `v = P_L(cos t)`, `v' = z - W v` and `G' = 2 W G`. These functions and their
derivatives are in `HarmonicEnsemble.Sphere.Jacobi.Sonin`; here are the derivatives of the energy
`E = G (v² + z²/N²)` and of `G v z`.
-/

public section

open Set

namespace HarmonicEnsemble.JacobiMean

/-- The energy `E = u² + u'²/N²`. -/
@[expose] noncomputable def meanE (d L : ℕ) (t : ℝ) : ℝ :=
  meanG d t * (meanV d L t ^ 2 + meanZ d L t ^ 2 / meanN d L ^ 2)

variable {d L : ℕ} {t : ℝ}

/-- `N` is positive. -/
lemma meanN_pos (hd : 1 ≤ d) : 0 < meanN d L := by
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [meanN]
  linarith

/-- `L ≤ N`. -/
lemma natCast_le_meanN (d L : ℕ) : (L : ℝ) ≤ meanN d L :=
  le_add_of_nonneg_right (by positivity)

/-- `u² = G v²`. -/
lemma jacobiU_sq (hd : 1 ≤ d) (h0 : 0 ≤ t) (hπ : t ≤ Real.pi) :
    jacobiU d L t ^ 2 = meanG d t * meanV d L t ^ 2 :=
  _root_.HarmonicEnsemble.jacobiU_sq hd L h0 hπ

/-- `E' = -2 q G v z / N²`. -/
lemma hasDerivAt_meanE (hd : 1 ≤ d) (hs : Real.sin (t / 2) ≠ 0) (hk : Real.cos (t / 2) ≠ 0) :
    HasDerivAt (meanE d L)
      (-2 * meanQ d t * (meanG d t * meanV d L t * meanZ d L t) / meanN d L ^ 2) t := by
  have hN : meanN d L ≠ 0 := (meanN_pos hd).ne'
  refine ((hasDerivAt_meanG hd hs hk).mul (((hasDerivAt_meanV (d := d) (L := L)).pow 2).add
    (((hasDerivAt_meanZ hs hk).pow 2).div_const (meanN d L ^ 2)))).congr_deriv ?_
  simp only [Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  ring

/-- `(G v z)' = G (z² - (N² + q) v²)`. -/
lemma hasDerivAt_meanGVZ (hd : 1 ≤ d) (hs : Real.sin (t / 2) ≠ 0)
    (hk : Real.cos (t / 2) ≠ 0) :
    HasDerivAt (fun t => meanG d t * meanV d L t * meanZ d L t)
      (meanG d t * (meanZ d L t ^ 2 - (meanN d L ^ 2 + meanQ d t) * meanV d L t ^ 2)) t := by
  refine (((hasDerivAt_meanG hd hs hk).mul (hasDerivAt_meanV (d := d) (L := L))).mul
    (hasDerivAt_meanZ hs hk)).congr_deriv ?_
  simp only [Pi.mul_apply]
  ring

end HarmonicEnsemble.JacobiMean
