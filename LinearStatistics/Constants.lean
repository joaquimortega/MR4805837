/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Defs
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The constant of the norm representations

`K_{d,p}` is the mean of `|⟨e, ξ⟩|^p` over the unit sphere of `ℝ^d`: the constant of the norm
representations of M. Levi, J. Marzo and J. Ortega-Cerdà, *Linear statistics of determinantal
point processes and norm representations*.

## Main results

* `bbmConst_pos`, `bbmConst_one`, `bbmConst_two`, `bbmConst_two_one`: positivity and special
  values.
* `lintegral_mul_comp_direction`: polar coordinates for a product of a radial function and a
  function of the direction.
* `lintegral_enorm_inner_rpow`: `∫ |⟨v, ξ⟩|^p dσ(ξ) = K_{d,p} |v|^p`.

The last formula is proved by computing the Gaussian integral `∫ |⟨v, h⟩|^p e^{-|h|²} dh` in two
ways, in coordinates and in polar coordinates.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace LinearStatistics

open TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The area of the unit sphere is positive. -/
theorem sphereArea_pos (d : ℕ) : 0 < sphereArea d := by
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((d : ℝ) + 1) / 2 by positivity)
  unfold sphereArea
  positivity

/-- `K_{d,p} > 0` for `d ≥ 1`, `p > 0`. -/
theorem bbmConst_pos {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) : 0 < bbmConst d p := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  have := Real.Gamma_pos_of_pos (s := (d : ℝ) / 2) (by positivity)
  have := Real.Gamma_pos_of_pos (s := (p + 1) / 2) (by positivity)
  have := Real.Gamma_pos_of_pos (s := ((d : ℝ) + p) / 2) (by positivity)
  unfold bbmConst
  positivity

/-- `K_{d,2} = 1/d`. -/
theorem bbmConst_two {d : ℕ} (hd : 1 ≤ d) : bbmConst d 2 = 1 / d := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  have := Real.Gamma_pos_of_pos (s := (d : ℝ) / 2) (by positivity)
  have h3 : Real.Gamma ((2 + 1) / 2) = √Real.pi / 2 := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have h4 : Real.Gamma (((d : ℝ) + 2) / 2) = d / 2 * Real.Gamma ((d : ℝ) / 2) := by
    rw [show ((d : ℝ) + 2) / 2 = d / 2 + 1 by ring, Real.Gamma_add_one (by positivity)]
  have h5 : √Real.pi ≠ 0 := by positivity
  rw [bbmConst, h3, h4]
  field_simp

/-- `K_d = K_{d,1} = ω_d / (π ω_{d-1})`. The first expression for `K_d` on page 6 of the paper is
different, see item 1.1 of `NOTEBOOK.md`. -/
theorem bbmConst_one {d : ℕ} (hd : 1 ≤ d) :
    bbmConst d 1 = sphereArea d / (Real.pi * sphereArea (d - 1)) := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  have := Real.Gamma_pos_of_pos (s := (d : ℝ) / 2) (by positivity)
  have := Real.Gamma_pos_of_pos (s := ((d : ℝ) + 1) / 2) (by positivity)
  have h5 : √Real.pi ≠ 0 := by positivity
  have h6 : Real.pi ^ (((d : ℝ) + 1) / 2) = Real.pi ^ ((d : ℝ) / 2) * √Real.pi := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
    ring_nf
  have h7 : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  unfold bbmConst sphereArea
  rw [Nat.cast_sub hd, Nat.cast_one, sub_add_cancel, h6,
    show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.Gamma_one]
  field_simp
  rw [Real.sq_sqrt Real.pi_pos.le]

/-- `K_{2,1} = 2/π`. -/
theorem bbmConst_two_one : bbmConst 2 1 = 2 / Real.pi := by
  rw [bbmConst_one one_le_two]
  have h : Real.Gamma ((2 + 1) / 2) = √Real.pi / 2 := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have h' : Real.pi ^ (((2 : ℝ) + 1) / 2) = Real.pi * √Real.pi := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  have h5 : √Real.pi ≠ 0 := by positivity
  have h1 : (((1 : ℕ) : ℝ) + 1) / 2 = 1 := by norm_num
  unfold sphereArea
  rw [show (2 - 1 : ℕ) = 1 from rfl, h1, Nat.cast_ofNat, h, h', Real.Gamma_one, Real.rpow_one]
  field_simp

/-- Polar coordinates with a radius and a direction:
`∫ g(|h|) F(h/|h|) dh = (∫ g(|h|) dh) (∫ F dσ)`. -/
theorem lintegral_mul_comp_direction [Nontrivial E] {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {F : E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h : E, g ‖h‖ * F (‖h‖⁻¹ • h) =
      (∫⁻ h : E, g ‖h‖) * ∫⁻ ξ : Metric.sphere (0 : E) 1, F ξ ∂uniformSphereMeasure E := by
  set S := (volume : Measure E).toSphere
  have key (F : E → ℝ≥0∞) (hF : Measurable F) :
      ∫⁻ h : E, g ‖h‖ * F (‖h‖⁻¹ • h) =
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * g r) *
          ∫⁻ ξ : Metric.sphere (0 : E) 1, F ξ ∂S := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (by fun_prop),
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun ξ ↦ ?_
    rw [← lintegral_mul_const _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    simp [norm_smul, abs_of_pos hr, smul_smul, inv_mul_cancel₀ hr.ne', mul_assoc]
  have h1 := key 1 measurable_const
  simp only [Pi.one_apply, mul_one, lintegral_const, one_mul] at h1
  have hS0 : S univ ≠ 0 := Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  rw [key F hF, h1, uniformSphereMeasure_def, lintegral_smul_measure, smul_eq_mul, mul_assoc,
    ← mul_assoc (S univ), ENNReal.mul_inv_cancel hS0 (measure_ne_top _ _), one_mul]

/-- The Gaussian moment `∫ |h₀|^p e^{-|h|²} dh` in coordinates. -/
private lemma integral_abs_rpow_mul_exp_neg_sq_norm (m : ℕ) {p : ℝ} (hp : 0 < p) :
    ∫ h : EuclideanSpace ℝ (Fin (m + 1)), |h 0| ^ p * Real.exp (-‖h‖ ^ 2) =
      Real.Gamma ((p + 1) / 2) * √Real.pi ^ m := by
  set φ : Fin (m + 1) → ℝ → ℝ :=
    Fin.cons (fun t ↦ |t| ^ p * Real.exp (-t ^ 2)) fun _ t ↦ Real.exp (-t ^ 2)
  have h0 : ∫ t : ℝ, |t| ^ p * Real.exp (-t ^ 2) = Real.Gamma ((p + 1) / 2) := by
    have h := integral_comp_abs (f := fun t : ℝ ↦ t ^ p * Real.exp (-t ^ (2 : ℝ)))
    simp only [Real.rpow_two, sq_abs] at h
    rw [h]
    have h' := integral_rpow_mul_exp_neg_rpow two_pos (q := p) (by linarith)
    simp only [Real.rpow_two] at h'
    rw [h']
    ring
  have h1 : ∫ t : ℝ, Real.exp (-t ^ 2) = √Real.pi := by
    simpa using integral_gaussian 1
  have hprod (x : Fin (m + 1) → ℝ) :
      |(WithLp.toLp 2 x) 0| ^ p * Real.exp (-‖WithLp.toLp 2 x‖ ^ 2) = ∏ i, φ i (x i) := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib, Real.exp_sum,
      Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp [φ, mul_assoc]
  rw [← (PiLp.volume_preserving_toLp (Fin (m + 1))).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  simp_rw [hprod]
  rw [integral_fintype_prod_volume_eq_prod, Fin.prod_univ_succ]
  simp [φ, h0, h1]

/-- The Gaussian moment `∫ |h|^p e^{-|h|²} dh`. -/
private lemma integral_norm_rpow_mul_exp_neg_sq_norm [Nontrivial E] {p : ℝ} (hp : 0 < p) :
    ∫ h : E, ‖h‖ ^ p * Real.exp (-‖h‖ ^ 2) =
      √Real.pi ^ Module.finrank ℝ E *
        Real.Gamma (((Module.finrank ℝ E : ℝ) + p) / 2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) := by
  have hn : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hn' : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hn
  have hrad : ∫ y in Ioi (0 : ℝ),
      y ^ (Module.finrank ℝ E - 1) • (y ^ p * Real.exp (-y ^ 2)) =
        1 / 2 * Real.Gamma (((Module.finrank ℝ E : ℝ) + p) / 2) := by
    have h := integral_rpow_mul_exp_neg_rpow two_pos
      (q := (Module.finrank ℝ E : ℝ) - 1 + p) (by
        have : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
        linarith)
    rw [show (Module.finrank ℝ E : ℝ) - 1 + p + 1 = Module.finrank ℝ E + p by ring] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    simp only [smul_eq_mul, Real.rpow_two]
    rw [Real.rpow_add hy, ← Nat.cast_pred hn, Real.rpow_natCast, mul_assoc]
  rw [integral_fun_norm_addHaar volume (fun r : ℝ ↦ r ^ p * Real.exp (-r ^ 2)), hrad,
    Measure.real, InnerProductSpace.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by
      have := Real.Gamma_pos_of_pos (s := (Module.finrank ℝ E : ℝ) / 2 + 1) (by positivity)
      positivity), Real.Gamma_add_one (by positivity), nsmul_eq_mul, smul_eq_mul]
  have := Real.Gamma_pos_of_pos (s := (Module.finrank ℝ E : ℝ) / 2) (by positivity)
  field_simp

/-- The mean of `|⟨u, ξ⟩|^p` for a unit vector `u`, computed with a Gaussian. -/
private lemma lintegral_enorm_inner_rpow_unit [Nontrivial E] {p : ℝ} (hp : 0 < p) {u : E}
    (hu : ‖u‖ = 1) :
    ∫⁻ ξ : Metric.sphere (0 : E) 1, ‖⟪u, (ξ : E)⟫_ℝ‖ₑ ^ p ∂uniformSphereMeasure E =
      ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) := by
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank ℝ E = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero Module.finrank_pos.ne'
  have hon : Orthonormal ℝ (({0} : Set (Fin (m + 1))).domRestrict fun _ ↦ u) :=
    ⟨fun _ ↦ hu, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp [hm])
  have hb0 : b 0 = u := hb 0 rfl
  -- the integral over `E`, in the coordinates of `b`
  have hcoord : ∫ h : E, |⟪u, h⟫_ℝ| ^ p * Real.exp (-‖h‖ ^ 2) =
      Real.Gamma ((p + 1) / 2) * √Real.pi ^ m := by
    rw [← integral_abs_rpow_mul_exp_neg_sq_norm m hp,
      ← b.measurePreserving_repr_symm.integral_comp
        b.repr.symm.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [LinearIsometryEquiv.norm_map, ← hb0, ← b.repr_apply_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hint1 : Integrable fun h : E ↦ |⟪u, h⟫_ℝ| ^ p * Real.exp (-‖h‖ ^ 2) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hcoord]
    have := Real.Gamma_pos_of_pos (s := (p + 1) / 2) (by positivity)
    positivity
  have hn' : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have := Real.Gamma_pos_of_pos (s := (Module.finrank ℝ E : ℝ) / 2) (by positivity)
  have := Real.Gamma_pos_of_pos (s := ((Module.finrank ℝ E : ℝ) + p) / 2) (by positivity)
  have hint2 : Integrable fun h : E ↦ ‖h‖ ^ p * Real.exp (-‖h‖ ^ 2) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_norm_rpow_mul_exp_neg_sq_norm hp]
    positivity
  set g : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (r ^ p * Real.exp (-r ^ 2)) with hg
  have hpol := lintegral_mul_comp_direction (E := E) (g := g) (by fun_prop)
    (F := fun x ↦ ‖⟪u, x⟫_ℝ‖ₑ ^ p) (by fun_prop)
  have hl : ∫⁻ h : E, g ‖h‖ * ‖⟪u, ‖h‖⁻¹ • h⟫_ℝ‖ₑ ^ p =
      ENNReal.ofReal (∫ h : E, |⟪u, h⟫_ℝ| ^ p * Real.exp (-‖h‖ ^ 2)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint1 (ae_of_all _ fun h ↦ by positivity)]
    refine lintegral_congr fun h ↦ ?_
    rcases eq_or_ne h 0 with rfl | hh
    · simp [hg, Real.zero_rpow hp.ne', ENNReal.zero_rpow_of_pos hp]
    have hh' : 0 < ‖h‖ := norm_pos_iff.2 hh
    rw [hg, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
      ← ENNReal.ofReal_mul (by positivity), inner_smul_right, abs_mul, abs_inv, abs_norm,
      Real.mul_rpow (by positivity) (abs_nonneg _), Real.inv_rpow hh'.le]
    congr 1
    have := (Real.rpow_pos_of_pos hh' p).ne'
    field_simp
  have hr : ∫⁻ h : E, g ‖h‖ = ENNReal.ofReal (∫ h : E, ‖h‖ ^ p * Real.exp (-‖h‖ ^ 2)) :=
    (ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun h ↦ by positivity)).symm
  rw [hl, hr, hcoord, integral_norm_rpow_mul_exp_neg_sq_norm hp] at hpol
  have hconst : Real.Gamma ((p + 1) / 2) * √Real.pi ^ m =
      (√Real.pi ^ Module.finrank ℝ E *
        Real.Gamma (((Module.finrank ℝ E : ℝ) + p) / 2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) * bbmConst (Module.finrank ℝ E) p := by
    have : √Real.pi ≠ 0 := by positivity
    rw [bbmConst, show √Real.pi ^ Module.finrank ℝ E = √Real.pi ^ m * √Real.pi by
      rw [hm, pow_succ]]
    field_simp
  rw [hconst, ENNReal.ofReal_mul (by positivity)] at hpol
  exact ((ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 (by positivity)).ne'
    ENNReal.ofReal_ne_top).1 hpol).symm

/-- `∫ |⟨v, ξ⟩|^p dσ(ξ) = K_{d,p} |v|^p` over the unit sphere of a space of dimension `d ≥ 1`, with
the normalized surface measure. -/
theorem lintegral_enorm_inner_rpow [Nontrivial E] {p : ℝ} (hp : 0 < p) (v : E) :
    ∫⁻ ξ : Metric.sphere (0 : E) 1, ‖⟪v, (ξ : E)⟫_ℝ‖ₑ ^ p ∂uniformSphereMeasure E =
      ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * ‖v‖ₑ ^ p := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [ENNReal.zero_rpow_of_pos hp]
  set u := ‖v‖⁻¹ • v with huv
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hv
  have hvu : v = ‖v‖ • u := by
    rw [huv, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]
  have h (ξ : Metric.sphere (0 : E) 1) :
      ‖⟪v, (ξ : E)⟫_ℝ‖ₑ ^ p = ‖v‖ₑ ^ p * ‖⟪u, (ξ : E)⟫_ℝ‖ₑ ^ p := by
    conv_lhs => rw [hvu, real_inner_smul_left]
    rw [eNorm_mul, eNorm_norm, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  simp_rw [h]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_enorm_inner_rpow_unit hp hu, mul_comm]

/-- The truncated means `∫ (|⟨v, ξ⟩| - η)₊^p dσ(ξ)` tend to `K_{d,p} |v|^p` as `η → 0`. -/
theorem tendsto_lintegral_ofReal_inner_sub_rpow [Nontrivial E] {p : ℝ} (hp : 0 < p) (v : E) :
    Tendsto (fun η : ℝ ↦ ∫⁻ ξ : Metric.sphere (0 : E) 1,
        ENNReal.ofReal (|⟪v, (ξ : E)⟫_ℝ| - η) ^ p ∂uniformSphereMeasure E) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * ‖v‖ₑ ^ p)) := by
  rw [← lintegral_enorm_inner_rpow hp v]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ ‖v‖ₑ ^ p)
    (.of_forall fun η ↦ by fun_prop) ?_ ?_ (ae_of_all _ fun ξ ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    refine ae_of_all _ fun ξ ↦ ENNReal.rpow_le_rpow ?_ hp.le
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have := abs_real_inner_le_norm v (ξ : E)
    rw [norm_eq_of_mem_sphere ξ, mul_one] at this
    linarith
  · rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top
  · refine (ENNReal.continuous_rpow_const.tendsto _).comp ?_
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    simpa using (tendsto_const_nhds (x := |⟪v, (ξ : E)⟫_ℝ|)).sub (tendsto_id (x := 𝓝 (0 : ℝ)))

end LinearStatistics
