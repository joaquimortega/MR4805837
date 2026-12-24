/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Sphere.Surface
import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# Isometries of the sphere and the measure of the caps (M02)

The group of linear isometries of `ℝ^{d+1}` is transitive on `𝕊^d` and preserves the surface
measure `σ` and the space `Π_L`. The normalized measure `σ̃(B(u, r))` of a cap is comparable to
`r^d`, with constants that do not depend on the centre.

These are the facts on caps used in J. Marzo and J. Ortega-Cerdà, *Equidistribution of Fekete points
on the sphere*.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

namespace HarmonicEnsemble

variable {d : ℕ}

/-- The normalized surface measure `σ̃` is a probability measure. -/
instance isProbabilityMeasure_normSurface (d : ℕ) : IsProbabilityMeasure (normSurface d) := by
  have : NeZero (surface d) := ⟨surface_ne_zero d⟩
  unfold normSurface
  infer_instance

/-- `σ̃(s) = σ(s) / σ(𝕊^d)`. -/
private theorem normSurface_real_eq (s : Set (Sph d)) :
    (normSurface d).real s = (surface d).real s / (surface d).real univ := by
  simp [normSurface, measureReal_def, div_eq_inv_mul]

/-- The surface measure of the sphere is positive. -/
private theorem surface_real_univ_pos (d : ℕ) : 0 < (surface d).real univ := by
  have : NeZero (surface d) := ⟨surface_ne_zero d⟩
  exact measureReal_univ_pos

/-- A linear isometry of `ℝ^{d+1}` acts on the sphere. -/
def sphMap (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (u : Sph d) : Sph d := ⟨T u, by simp⟩

/-- The action of `T.symm` on the sphere is a left inverse of the action of `T`. -/
theorem sphMap_symm_sphMap
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (u : Sph d) :
    sphMap T.symm (sphMap T u) = u :=
  Subtype.ext (T.symm_apply_apply _)

/-- Isometries preserve the scalar product. -/
theorem sphInner_sphMap
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (x y : Sph d) :
    sphInner (sphMap T x) (sphMap T y) = sphInner x y :=
  T.inner_map_map _ _

/-- Isometries preserve the surface measure. -/
theorem measurePreserving_sphMap
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    MeasurePreserving (sphMap T) (surface d) (surface d) :=
  measurePreserving_sphereMap T _ fun _ ↦ rfl

/-- `Π_L` is invariant under isometries: if `Q ∈ Π_L` then `Q ∘ T ∈ Π_L`. -/
theorem exists_mem_polySpace_sphMap
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) {L : ℕ}
    {Q : C(Sph d, ℂ)} (hQ : Q ∈ polySpace d L) :
    ∃ R ∈ polySpace d L, ∀ u, R u = Q (sphMap T u) := by
  obtain ⟨q, hq, rfl⟩ := mem_polySpace.1 hQ
  set f : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℂ := fun i ↦
    ∑ j, MvPolynomial.C ((T (EuclideanSpace.single j 1) i : ℝ) : ℂ) * MvPolynomial.X j with hf
  have hdeg : ∀ i, (f i).totalDegree ≤ 1 := fun i ↦ by
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  refine ⟨evalSph d (MvPolynomial.aeval f q), mem_polySpace.2 ⟨_, ?_, rfl⟩, fun u ↦ ?_⟩
  · exact (MvPolynomial.totalDegree_aeval_le q fun i _ ↦ hdeg i).trans (by simpa using hq)
  set x : Fin (d + 1) → ℂ := fun i ↦ (((u : EuclideanSpace ℝ (Fin (d + 1))) i : ℝ) : ℂ) with hx
  have hT : ∀ i, MvPolynomial.aeval x (f i) =
      (((sphMap T u : EuclideanSpace ℝ (Fin (d + 1))) i : ℝ) : ℂ) := fun i ↦ by
    have hu : (u : EuclideanSpace ℝ (Fin (d + 1))) =
        ∑ j, (u : EuclideanSpace ℝ (Fin (d + 1))) j • EuclideanSpace.single j (1 : ℝ) := by
      have := (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).sum_repr
        (u : EuclideanSpace ℝ (Fin (d + 1)))
      simpa using this.symm
    have h : T u = ∑ j, (u : EuclideanSpace ℝ (Fin (d + 1))) j •
        T (EuclideanSpace.single j 1) := by
      conv_lhs => rw [hu]
      simp only [map_sum, map_smul]
    change _ = ((T u i : ℝ) : ℂ)
    rw [h]
    simp [hf, hx, mul_comm]
  rw [evalSph_apply, evalSph_apply, ← MvPolynomial.coe_aeval_eq_eval]
  change MvPolynomial.aeval x (MvPolynomial.aeval f q) = MvPolynomial.aeval _ q
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp only [hT]

/-- The isometries are transitive on the sphere. -/
theorem exists_sphMap_eq (u v : Sph d) :
    ∃ T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      sphMap T u = v := by
  refine ⟨(ℝ ∙ ((u : EuclideanSpace ℝ (Fin (d + 1))) - v))ᗮ.reflection, Subtype.ext ?_⟩
  exact Submodule.reflection_sub (by simp)

/-- A cap of radius larger than `π` is the whole sphere. -/
theorem cap_eq_univ (u : Sph d) {r : ℝ} (hr : Real.pi < r) : cap u r = univ :=
  eq_univ_of_forall fun w ↦ (geoDist_le_pi u w).trans_lt hr

/-- `σ̃(B(u, r)) ≃ r^d`. -/
theorem exists_normSurface_cap_bounds (hd : 1 ≤ d) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (u : Sph d) (r : ℝ), 0 < r → r ≤ 4 →
      c * r ^ d ≤ (normSurface d).real (cap u r) ∧ (normSurface d).real (cap u r) ≤ C * r ^ d := by
  obtain ⟨c, C, hc, h⟩ := exists_surface_ball_bounds hd
  obtain ⟨K, hK⟩ := exists_surface_ball_le hd
  have hS := surface_real_univ_pos d
  have : (0 : ℝ) < c := by exact_mod_cast hc
  refine ⟨c / 2 ^ d / (surface d).real univ, (K + 1) / (surface d).real univ, by positivity,
    by positivity, fun u r hr hr4 ↦ ?_⟩
  have h1 : (c : ℝ) * (r / 2) ^ d ≤ (surface d).real (cap u r) := by
    have := ENNReal.toReal_mono (measure_ne_top _ _)
      ((h u (r / 2) (by positivity) (by linarith)).1.trans
        (measure_mono (ball_half_subset_cap u r)))
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity)] at this
  have h2 : (surface d).real (cap u r) ≤ K * r ^ d := by
    have := ENNReal.toReal_mono (by finiteness)
      ((measure_mono (cap_subset_ball u r)).trans (hK u r hr))
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity)] at this
  have h3 : (c : ℝ) / 2 ^ d * r ^ d ≤ (surface d).real (cap u r) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
    exact h1
  have h4 : (surface d).real (cap u r) ≤ (K + 1) * r ^ d := h2.trans (by gcongr; linarith)
  rw [normSurface_real_eq]
  constructor
  · rw [div_mul_eq_mul_div]
    gcongr
  · rw [div_mul_eq_mul_div]
    gcongr

end HarmonicEnsemble
