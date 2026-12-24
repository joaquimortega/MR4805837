/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Sphere.CapMeasure
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Measure
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Integrals of zonal functions

Lemma 1 of the paper: the image of the normalized surface measure under `u ↦ ⟨u, v⟩` has the density
`(ω_{d-1} / ω_d) (1 - t²)^{d/2-1}` on `(-1, 1)`; and the area (7) of the sphere.

The density comes from Tau Ceti's law of a coordinate of a uniform point of the sphere, a symmetric
Beta law, by the change of variables `t = 2x - 1` and the duplication formula. The statements on
`∬ g(⟨x, y⟩)` follow by rotation invariance.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HarmonicEnsemble

variable {d : ℕ}

/-- The scalar product is symmetric. -/
theorem sphInner_comm (x y : Sph d) : sphInner x y = sphInner y x :=
  real_inner_comm _ _

/-- `⟨x, x⟩ = 1` on the sphere. -/
theorem sphInner_self (x : Sph d) : sphInner x x = 1 := by
  rw [sphInner, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]

/-- `-1 ≤ ⟨x, y⟩ ≤ 1` on the sphere. -/
theorem sphInner_mem_Icc (x y : Sph d) : sphInner x y ∈ Icc (-1 : ℝ) 1 := by
  have h := abs_real_inner_le_norm (x : EuclideanSpace ℝ (Fin (d + 1)))
    (y : EuclideanSpace ℝ (Fin (d + 1)))
  rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, one_mul] at h
  exact abs_le.1 h

/-- `‖x - y‖^{-s} = (2 - 2⟨x, y⟩)^{-s/2}`. -/
theorem inv_dist_rpow_eq (s : ℝ) (x y : Sph d) :
    (dist x y ^ s)⁻¹ = (2 - 2 * sphInner x y) ^ (-s / 2) := by
  have h : 0 ≤ 2 - 2 * sphInner x y := by linarith [(sphInner_mem_Icc x y).2]
  have h1 : dist x y = (2 - 2 * sphInner x y) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← dist_sq_eq, Real.sqrt_sq dist_nonneg]
  rw [h1, ← Real.rpow_mul h, ← Real.rpow_neg h]
  congr 1
  ring

/-- The scalar product is continuous. -/
theorem continuous_sphInner : Continuous fun p : Sph d × Sph d ↦ sphInner p.1 p.2 := by
  unfold sphInner
  fun_prop

/-- The function `u ↦ ⟨u, v⟩` is measurable. -/
theorem measurable_sphInner_left (v : Sph d) : Measurable fun u : Sph d ↦ sphInner u v :=
  (continuous_sphInner.comp (Continuous.prodMk_left v)).measurable

/-- The normalized surface measure charges the open sets. -/
theorem isOpenPosMeasure_normSurface (d : ℕ) : (normSurface d).IsOpenPosMeasure :=
  Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))

/-- Isometries preserve the normalized surface measure. -/
theorem measurePreserving_sphMap_normSurface
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    MeasurePreserving (sphMap T) (normSurface d) (normSurface d) :=
  (measurePreserving_sphMap T).smul_measure _

/-- The area `ω_d` is positive. -/
theorem sphereArea_pos (d : ℕ) : 0 < sphereArea d := by
  have : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  unfold sphereArea
  positivity

/-- Formula (7): `ω_d` is the area of the sphere `𝕊^d`. -/
theorem surface_real_univ (d : ℕ) : (surface d).real univ = sphereArea d := by
  have : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : Real.Gamma (((d : ℝ) + 1) / 2 + 1) =
      ((d : ℝ) + 1) / 2 * Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_add_one (by positivity)
  have h3 : √Real.pi ^ (d + 1) = Real.pi ^ (((d : ℝ) + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast Real.pi_pos.le]
    congr 1
    push_cast
    ring
  have h4 : ((d + 1 : ℕ) : ℝ) / 2 + 1 = ((d : ℝ) + 1) / 2 + 1 := by push_cast; ring
  rw [measureReal_def, Measure.toSphere_apply_univ, EuclideanSpace.volume_ball,
    finrank_euclideanSpace_fin, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by rw [h4, h2]; positivity),
    h4, h2, h3, sphereArea]
  push_cast
  field_simp

/-- `ω_{d-1} / ω_d = Γ((d+1)/2) / (√π Γ(d/2))`. -/
theorem sphereArea_div (hd : 1 ≤ d) : sphereArea (d - 1) / sphereArea d =
    Real.Gamma (((d : ℝ) + 1) / 2) / (√Real.pi * Real.Gamma ((d : ℝ) / 2)) := by
  have h1 : ((d - 1 : ℕ) : ℝ) + 1 = d := by
    rw [Nat.cast_sub hd]
    ring
  have : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have : 0 < Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                              positivity)
  have h2 : Real.pi ^ (((d : ℝ) + 1) / 2) = Real.pi ^ ((d : ℝ) / 2) * √Real.pi := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
    congr 1
    ring
  have : 0 < Real.pi ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  rw [sphereArea, sphereArea, h1, h2]
  field_simp

/-- The constant of Lemma 1 as the constant of the symmetric Beta density. -/
private theorem two_mul_four_rpow_mul_kappa (hd : 1 ≤ d) :
    2 * (4 : ℝ) ^ ((d : ℝ) / 2 - 1) * (sphereArea (d - 1) / sphereArea d) =
      1 / ProbabilityTheory.beta ((d : ℝ) / 2) ((d : ℝ) / 2) := by
  have hd' : (0 : ℝ) < (d : ℝ) / 2 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  have h4 : 2 * (4 : ℝ) ^ ((d : ℝ) / 2 - 1) = 2 ^ ((d : ℝ) - 1) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
    nth_rewrite 1 [← Real.rpow_one 2]
    rw [← Real.rpow_add two_pos]
    congr 1
    ring
  have hdup := Real.Gamma_mul_Gamma_add_half ((d : ℝ) / 2)
  rw [show (d : ℝ) / 2 + 1 / 2 = ((d : ℝ) + 1) / 2 by ring,
    show 2 * ((d : ℝ) / 2) = d by ring, show 1 - (d : ℝ) = -((d : ℝ) - 1) by ring,
    Real.rpow_neg two_pos.le] at hdup
  have hG : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos hd'
  have : 0 < Real.Gamma (d : ℝ) := Real.Gamma_pos_of_pos (by exact_mod_cast hd)
  have : 0 < (2 : ℝ) ^ ((d : ℝ) - 1) := Real.rpow_pos_of_pos two_pos _
  have : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hG1 : Real.Gamma (((d : ℝ) + 1) / 2) =
      Real.Gamma d * (2 ^ ((d : ℝ) - 1))⁻¹ * √Real.pi / Real.Gamma ((d : ℝ) / 2) := by
    rw [eq_div_iff hG.ne', mul_comm]
    exact hdup
  rw [h4, sphereArea_div hd, hG1, ProbabilityTheory.beta,
    show (d : ℝ) / 2 + (d : ℝ) / 2 = d by ring]
  field_simp

/-- The image of the symmetric Beta law under `x ↦ 2x - 1`, tested on a function. -/
private theorem lintegral_betaMeasure_affine (hd : 1 ≤ d) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (-1 + 2 * x) ∂ProbabilityTheory.betaMeasure ((d : ℝ) / 2) ((d : ℝ) / 2) =
      ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal (sphereArea (d - 1) / sphereArea d) *
        (ENNReal.ofReal ((1 - t) ^ ((d : ℝ) / 2 - 1) * (1 + t) ^ ((d : ℝ) / 2 - 1)) * f t) := by
  have himg : (fun x : ℝ ↦ -1 + 2 * x) '' Ioo 0 1 = Ioo (-1) 1 := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · intro ht
      exact ⟨(t + 1) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ ↦ -1 + 2 * x) 2 (Ioo 0 1) x := fun x _ ↦ by
    simpa using (((hasDerivAt_id x).const_mul 2).const_add (-1)).hasDerivWithinAt
  have hpdf : ∀ x, ProbabilityTheory.betaPDF ((d : ℝ) / 2) ((d : ℝ) / 2) x =
      (Ioo (0 : ℝ) 1).indicator (fun x ↦ ENNReal.ofReal
        (1 / ProbabilityTheory.beta ((d : ℝ) / 2) ((d : ℝ) / 2) *
          x ^ ((d : ℝ) / 2 - 1) * (1 - x) ^ ((d : ℝ) / 2 - 1))) x := fun x ↦ by
    by_cases h : x ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem h, ProbabilityTheory.betaPDF_eq, ite_eq_left (show 0 < x ∧ x < 1 from h)]
    · rw [indicator_of_notMem h, ProbabilityTheory.betaPDF_eq,
        ite_eq_right (show ¬(0 < x ∧ x < 1) from h), ENNReal.ofReal_zero]
  have hm : Measurable (ProbabilityTheory.betaPDF ((d : ℝ) / 2) ((d : ℝ) / 2)) :=
    (ProbabilityTheory.measurable_betaPDFReal _ _).ennreal_ofReal
  rw [ProbabilityTheory.betaMeasure, lintegral_withDensity_eq_lintegral_mul _ hm (by fun_prop),
    ← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv
      (fun x _ y _ h ↦ by simpa using h),
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun x ↦ ?_
  rw [Pi.mul_apply, hpdf]
  by_cases h : x ∈ Ioo (0 : ℝ) 1
  swap
  · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
  rw [indicator_of_mem h, indicator_of_mem h]
  have hx : 0 ≤ x := h.1.le
  have hx1 : 0 ≤ 1 - x := by linarith [h.2]
  have hw : (1 - (-1 + 2 * x)) ^ ((d : ℝ) / 2 - 1) * (1 + (-1 + 2 * x)) ^ ((d : ℝ) / 2 - 1) =
      4 ^ ((d : ℝ) / 2 - 1) * x ^ ((d : ℝ) / 2 - 1) * (1 - x) ^ ((d : ℝ) / 2 - 1) := by
    rw [show 1 - (-1 + 2 * x) = 2 * (1 - x) by ring, show 1 + (-1 + 2 * x) = 2 * x by ring,
      Real.mul_rpow two_pos.le hx1, Real.mul_rpow two_pos.le hx,
      show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow two_pos.le two_pos.le]
    ring
  have hk : 0 ≤ sphereArea (d - 1) / sphereArea d :=
    (div_pos (sphereArea_pos _) (sphereArea_pos _)).le
  rw [← two_mul_four_rpow_mul_kappa hd, hw, abs_two, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

/-- The image of the normalized surface measure under `u ↦ ⟨u, v⟩`. -/
theorem map_sphInner_normSurface (hd : 1 ≤ d) (v : Sph d) :
    (normSurface d).map (fun u ↦ sphInner u v) =
      ENNReal.ofReal (sphereArea (d - 1) / sphereArea d) •
        Polynomial.jacobiMeasure ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) := by
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 :=
    finrank_euclideanSpace_fin
  have hlaw := TauCeti.Probability.map_inner_uniformSphereMeasure
    (E := EuclideanSpace ℝ (Fin (d + 1))) (by omega) v
  have hmu : normSurface d =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
    rw [TauCeti.Probability.uniformSphereMeasure_def]
    rfl
  have hfun : (fun u : Sph d ↦ sphInner u v) = fun u : Sph d ↦
      inner ℝ (v : EuclideanSpace ℝ (Fin (d + 1))) (u : EuclideanSpace ℝ (Fin (d + 1))) :=
    funext fun u ↦ sphInner_comm u v
  rw [hmu, hfun, hlaw, hrank]
  have hdim : (((d + 1 : ℕ) : ℝ) - 1) / 2 = (d : ℝ) / 2 := by push_cast; ring
  simp only [hdim, norm_eq_of_mem_sphere v, one_mul]
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf (by fun_prop), lintegral_betaMeasure_affine hd hf,
    lintegral_smul_measure, Polynomial.jacobiMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf, smul_eq_mul,
    lintegral_const_mul _ (by fun_prop)]
  rfl

/-- **Lemma 1**, for functions with values in `[0, ∞]`. -/
theorem lintegral_sphInner (hd : 1 ≤ d) (v : Sph d) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u, g (sphInner u v) ∂normSurface d =
      ENNReal.ofReal (sphereArea (d - 1) / sphereArea d) *
        ∫⁻ t in Ioo (-1 : ℝ) 1, g t * ENNReal.ofReal ((1 - t ^ 2) ^ ((d : ℝ) / 2 - 1)) := by
  have hm := measurable_sphInner_left v
  rw [← lintegral_map hg hm, map_sphInner_normSurface hd v, lintegral_smul_measure, smul_eq_mul,
    Polynomial.jacobiMeasure_def, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  have h2 : 0 ≤ 1 + t := by linarith [ht.1]
  rw [Pi.mul_apply, mul_comm, ← Real.mul_rpow h1 h2, show (1 - t) * (1 + t) = 1 - t ^ 2 by ring]

/-- **Lemma 1.** `∫ g(⟨u, v⟩) dμ(u) = (ω_{d-1} / ω_d) ∫_{-1}^1 g(t) (1 - t²)^{d/2-1} dt`. -/
theorem integral_sphInner (hd : 1 ≤ d) (v : Sph d) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ u, g (sphInner u v) ∂normSurface d =
      sphereArea (d - 1) / sphereArea d *
        ∫ t in Ioo (-1 : ℝ) 1, g t * (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1) := by
  have hm := measurable_sphInner_left v
  have hk : 0 ≤ sphereArea (d - 1) / sphereArea d :=
    (div_pos (sphereArea_pos _) (sphereArea_pos _)).le
  rw [← integral_map hm.aemeasurable hg.aestronglyMeasurable, map_sphInner_normSurface hd v,
    integral_smul_measure, ENNReal.toReal_ofReal hk, smul_eq_mul, Polynomial.integral_jacobiMeasure]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  have h2 : 0 ≤ 1 + t := by linarith [ht.1]
  rw [smul_eq_mul, mul_comm, ← Real.mul_rpow h1 h2, show (1 - t) * (1 + t) = 1 - t ^ 2 by ring]

/-- Integrability of a zonal function. -/
theorem integrable_sphInner_iff (hd : 1 ≤ d) (v : Sph d) {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable (fun u ↦ g (sphInner u v)) (normSurface d) ↔
      IntegrableOn (fun t ↦ g t * (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1)) (Ioo (-1) 1) := by
  have hm := measurable_sphInner_left v
  have hk : 0 < sphereArea (d - 1) / sphereArea d :=
    div_pos (sphereArea_pos _) (sphereArea_pos _)
  change Integrable (g ∘ fun u : Sph d ↦ sphInner u v) (normSurface d) ↔ _
  rw [← integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable,
    map_sphInner_normSurface hd v,
    integrable_smul_measure (ENNReal.ofReal_pos.2 hk).ne' ENNReal.ofReal_ne_top,
    Polynomial.integrable_jacobiMeasure_iff]
  refine integrableOn_congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  have h2 : 0 ≤ 1 + t := by linarith [ht.1]
  rw [smul_eq_mul, mul_comm, ← Real.mul_rpow h1 h2, show (1 - t) * (1 + t) = 1 - t ^ 2 by ring]

/-- `∫ g(⟨x, y⟩) dμ(x)` does not depend on `y`. -/
private theorem lintegral_sphInner_eq (y v : Sph d) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (sphInner x y) ∂normSurface d = ∫⁻ u, g (sphInner u v) ∂normSurface d := by
  obtain ⟨T, hT⟩ := exists_sphMap_eq y v
  have hm : Measurable fun u : Sph d ↦ g (sphInner u v) :=
    hg.comp (measurable_sphInner_left v)
  rw [← (measurePreserving_sphMap_normSurface T).lintegral_comp hm]
  refine lintegral_congr fun x ↦ ?_
  rw [← hT]
  exact congrArg g (T.inner_map_map _ _).symm

/-- By rotation invariance, `∬ g(⟨x, y⟩) dμ dμ = ∫ g(⟨u, v⟩) dμ(u)` for each `v`. -/
theorem lintegral_prod_sphInner (v : Sph d) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g (sphInner p.1 p.2) ∂(normSurface d).prod (normSurface d) =
      ∫⁻ u, g (sphInner u v) ∂normSurface d := by
  have hm : Measurable fun p : Sph d × Sph d ↦ g (sphInner p.1 p.2) :=
    hg.comp continuous_sphInner.measurable
  rw [lintegral_prod_symm _ hm.aemeasurable]
  simp only [lintegral_sphInner_eq _ v hg, lintegral_const, measure_univ, mul_one]

/-- By rotation invariance, `∬ g(⟨x, y⟩) dμ dμ = ∫ g(⟨u, v⟩) dμ(u)` for each `v`. -/
theorem integral_prod_sphInner (v : Sph d) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ p, g (sphInner p.1 p.2) ∂(normSurface d).prod (normSurface d) =
      ∫ u, g (sphInner u v) ∂normSurface d := by
  have hp : Measurable fun p : Sph d × Sph d ↦ g (sphInner p.1 p.2) :=
    hg.comp continuous_sphInner.measurable
  have hm : Measurable fun u : Sph d ↦ g (sphInner u v) :=
    hg.comp (measurable_sphInner_left v)
  have h := lintegral_prod_sphInner (d := d) v (g := fun t ↦ ‖g t‖ₑ) hg.eNorm
  have hiff : Integrable (fun p : Sph d × Sph d ↦ g (sphInner p.1 p.2))
      ((normSurface d).prod (normSurface d)) ↔
      Integrable (fun u ↦ g (sphInner u v)) (normSurface d) := by
    simp only [Integrable, hp.aestronglyMeasurable, hm.aestronglyMeasurable, true_and,
      hasFiniteIntegral_iff_eNorm, h]
  by_cases hi : Integrable (fun u ↦ g (sphInner u v)) (normSurface d)
  swap
  · rw [integral_undef hi, integral_undef (mt hiff.1 hi)]
  rw [integral_prod_symm _ (hiff.2 hi)]
  have hinner : ∀ y : Sph d, ∫ x, g (sphInner x y) ∂normSurface d =
      ∫ u, g (sphInner u v) ∂normSurface d := fun y ↦ by
    obtain ⟨T, hT⟩ := exists_sphMap_eq y v
    have hmp := measurePreserving_sphMap_normSurface (d := d) T
    conv_rhs => rw [← hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change g (sphInner x y) = g (sphInner (sphMap T x) v)
    rw [← hT]
    exact congrArg g (T.inner_map_map _ _).symm
  simp only [hinner, integral_const, probReal_univ, one_smul]

/-- By rotation invariance, `g(⟨x, y⟩)` is integrable on the product if and only if `g(⟨u, v⟩)` is
integrable for one `v`. -/
theorem integrable_prod_sphInner_iff (v : Sph d) {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable (fun p : Sph d × Sph d ↦ g (sphInner p.1 p.2))
        ((normSurface d).prod (normSurface d)) ↔
      Integrable (fun u ↦ g (sphInner u v)) (normSurface d) := by
  have hp : Measurable fun p : Sph d × Sph d ↦ g (sphInner p.1 p.2) :=
    hg.comp continuous_sphInner.measurable
  have hm : Measurable fun u : Sph d ↦ g (sphInner u v) :=
    hg.comp (measurable_sphInner_left v)
  have h := lintegral_prod_sphInner (d := d) v (g := fun t ↦ ‖g t‖ₑ) hg.eNorm
  simp only [Integrable, hp.aestronglyMeasurable, hm.aestronglyMeasurable, true_and,
    hasFiniteIntegral_iff_eNorm, h]

/-- The change of variables `t = cos θ`: its image, derivative and injectivity. -/
private theorem image_cos_Ioo : Real.cos '' Ioo 0 Real.pi = Ioo (-1) 1 :=
  Real.cosPartialHomeomorph.image_source_eq_target

/-- The weight `(1 - t²)^{d/2-1} dt` in the variable `θ`. -/
private theorem sin_mul_weight_cos (hd : 1 ≤ d) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    |-Real.sin θ| * (1 - Real.cos θ ^ 2) ^ ((d : ℝ) / 2 - 1) = Real.sin θ ^ (d - 1) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [abs_neg, abs_of_pos hs, ← Real.sin_sq, ← Real.rpow_natCast_mul hs.le,
    ← Real.rpow_natCast (Real.sin θ) (d - 1), Nat.cast_sub hd]
  nth_rewrite 1 [← Real.rpow_one (Real.sin θ)]
  rw [← Real.rpow_add hs]
  congr 1
  push_cast
  ring

/-- **Lemma 1** in the variable `θ`, with `cos θ = ⟨z, x⟩`. -/
theorem lintegral_geoDist (hd : 1 ≤ d) (z : Sph d) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (geoDist z x) ∂normSurface d =
      ENNReal.ofReal (sphereArea (d - 1) / sphereArea d) *
        ∫⁻ θ in Ioo 0 Real.pi, f θ * ENNReal.ofReal (Real.sin θ ^ (d - 1)) := by
  have h : ∀ x, geoDist z x = Real.arccos (sphInner x z) := fun x ↦
    congrArg Real.arccos (sphInner_comm z x)
  simp only [h]
  rw [lintegral_sphInner hd z (g := fun t ↦ f (Real.arccos t))
    (hf.comp Real.continuous_arccos.measurable), ← image_cos_Ioo,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt)
      (Real.injOn_cos.mono Ioo_subset_Icc_self)]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  rw [Real.arccos_cos hθ.1.le hθ.2.le, mul_left_comm, ← ENNReal.ofReal_mul (abs_nonneg _),
    sin_mul_weight_cos hd hθ]

/-- **Lemma 1** in the variable `θ`, for real functions. -/
theorem integral_geoDist (hd : 1 ≤ d) (z : Sph d) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x, f (geoDist z x) ∂normSurface d = sphereArea (d - 1) / sphereArea d *
      ∫ θ in Ioo 0 Real.pi, f θ * Real.sin θ ^ (d - 1) := by
  have h : ∀ x, geoDist z x = Real.arccos (sphInner x z) := fun x ↦
    congrArg Real.arccos (sphInner_comm z x)
  simp only [h]
  rw [integral_sphInner hd z (g := fun t ↦ f (Real.arccos t))
    (hf.comp Real.continuous_arccos.measurable), ← image_cos_Ioo,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt)
      (Real.injOn_cos.mono Ioo_subset_Icc_self)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  rw [Real.arccos_cos hθ.1.le hθ.2.le, smul_eq_mul, mul_left_comm, sin_mul_weight_cos hd hθ]

end HarmonicEnsemble
