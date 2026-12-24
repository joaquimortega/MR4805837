/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Defs
public import TauCeti.Analysis.Calculus.ContDiff.Matrix

/-!
# Gaussian functions with frozen coefficients

Computations in a finite-dimensional space `E` with a basis `e`. The function
`(4πs)^{-n/2} exp (-⟨G(y)(x - y), x - y⟩ / 4s)` is an approximate solution of the heat equation of
an operator `∑ (G⁻¹)_{ij} ∂_i ∂_j + ∑ b_j ∂_j`.

## Implementation notes

`exists_heat_error_le` does not assume that the cut-off function is `1` near the origin: the terms
with derivatives of `χ` are bounded by the Gaussian alone, since `1 ≤ s^{-1/2}` for `s ≤ 1`.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology Matrix

namespace BL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (e : Basis (Fin n) ℝ E)

/-- The quadratic form with matrix `A` in the basis `e`. -/
noncomputable def quadForm (A : Matrix (Fin n) (Fin n) ℝ) (v : E) : ℝ := ∑ i, ∑ j,
    A i j * e.repr v i * e.repr v j

/-- The Gaussian function `(4πs)^{-n/2} exp (-⟨A v, v⟩ / 4s)`. -/
noncomputable def gaussian (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (v : E) : ℝ :=
  (4 * Real.pi * s) ^ (-(n : ℝ) / 2) * Real.exp (-quadForm e A v / (4 * s))

variable {e}

/-- `quadForm` as a dot product of coordinate vectors. -/
private lemma quadForm_eq_dotProduct (A : Matrix (Fin n) (Fin n) ℝ) (v : E) :
    quadForm e A v = e.equivFun v ⬝ᵥ (A *ᵥ e.equivFun v) := by
  simp only [quadForm, dotProduct, Matrix.mulVec, Basis.equivFun_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The coordinates in a basis are smooth. -/
private lemma contDiff_repr [FiniteDimensional ℝ E] (i : Fin n) :
    ContDiff ℝ ∞ (fun v : E ↦ e.repr v i) :=
  (LinearMap.toContinuousLinearMap (e.coord i)).contDiff

/-- A quadratic form is smooth. -/
private lemma contDiff_quadForm [FiniteDimensional ℝ E] (A : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ ∞ (quadForm e A) :=
  ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (contDiff_const.mul (contDiff_repr i)).mul (contDiff_repr j)

/-- A Gaussian function is nonnegative. -/
lemma gaussian_nonneg (A : Matrix (Fin n) (Fin n) ℝ) {s : ℝ} (hs : 0 < s) (v : E) :
    0 ≤ gaussian e A s v := by
  unfold gaussian
  positivity

/-- The Gaussian function of a positive definite matrix `A` is integrable, with integral
`(det A)^{-1/2}`. -/
theorem integral_gaussian [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {s : ℝ} (hs : 0 < s) :
    Integrable (gaussian e A s) e.addHaar ∧ ∫ v, gaussian e A s v ∂e.addHaar = (√A.det)⁻¹ := by
  open scoped MatrixOrder in
  obtain ⟨B, hBB, hBt, hBdet⟩ : ∃ B : Matrix (Fin n) (Fin n) ℝ,
      B * B = A ∧ B.transpose = B ∧ B.det = √A.det := by
    have h0 : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ A := hA.posSemidef.nonneg
    refine ⟨CFC.sqrt A, CFC.sqrt_mul_sqrt_self A h0, ?_, by
      rw [hA.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hA.det_pos.le]; simp⟩
    have h := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hdet : 0 < √A.det := Real.sqrt_pos.2 hA.det_pos
  have hB0 : B.det ≠ 0 := by rw [hBdet]; exact hdet.ne'
  set F : (Fin n → ℝ) → ℝ := fun y ↦ Real.exp (-(y ⬝ᵥ y) / (4 * s)) with hF
  have hfun : ∀ v, gaussian e A s v =
      (4 * Real.pi * s) ^ (-(n : ℝ) / 2) * F (B.mulVecLin (e.equivFun v)) := by
    intro v
    have hq : quadForm e A v = (B *ᵥ e.equivFun v) ⬝ᵥ (B *ᵥ e.equivFun v) := by
      rw [quadForm_eq_dotProduct, ← hBB, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hBt]
    simp only [gaussian, hF, Matrix.mulVecLin_apply, hq]
  have hmap : Measure.map e.equivFun e.addHaar = volume := by
    have h1 : e.map e.equivFun = Pi.basisFun ℝ (Fin n) := by
      refine Basis.eq_of_apply_eq fun i ↦ ?_
      ext j
      simp [Pi.single_apply, eq_comm]
    have h2 := e.map_addHaar e.equivFun.toContinuousLinearEquiv
    have h3 : (Pi.basisFun ℝ (Fin n)).addHaar = volume := by
      rw [Basis.addHaar_def, Basis.parallelepiped_basisFun, addHaarMeasure_eq_volume_pi]
    rw [← h3, ← h1]
    exact h2
  have hF2 : ∫ y, F y = (4 * Real.pi * s) ^ ((n : ℝ) / 2) := by
    have h := (PiLp.volume_preserving_toLp (Fin n)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
      (fun w : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-(4 * s)⁻¹ * ‖w‖ ^ 2))
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
      finrank_euclideanSpace_fin] at h
    have h4 : Real.pi / (4 * s)⁻¹ = 4 * Real.pi * s := by
      rw [div_inv_eq_mul]; ring
    rw [h4] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hn : ‖WithLp.toLp 2 y‖ ^ 2 = y ⬝ᵥ y := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [dotProduct, sq]
    simp only [hF, hn]
    congr 1
    ring
  have hF3 : ∫ y, F (B.mulVecLin y) = (√A.det)⁻¹ * (4 * Real.pi * s) ^ ((n : ℝ) / 2) := by
    have hm : Measure.map B.mulVecLin volume = ENNReal.ofReal |B.det⁻¹| • volume :=
      Real.map_matrix_volume_pi_eq_smul_volume_pi hB0
    have hc : Continuous B.mulVecLin := LinearMap.continuous_of_finiteDimensional _
    have hFc : Continuous F := by simp only [hF, dotProduct]; fun_prop
    rw [← integral_map hc.aemeasurable hFc.aestronglyMeasurable, hm, integral_smul_measure, hF2,
      ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, hBdet, abs_of_pos (inv_pos.2 hdet)]
  have hint : ∫ v, gaussian e A s v ∂e.addHaar = (√A.det)⁻¹ := by
    have hemb : MeasurableEmbedding e.equivFun :=
      e.equivFun.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    simp_rw [hfun]
    rw [integral_const_mul, ← hemb.integral_map (fun y ↦ F (B.mulVecLin y)), hmap, hF3,
      mul_left_comm, ← Real.rpow_add (by positivity), neg_div, neg_add_cancel, Real.rpow_zero,
      mul_one]
  exact ⟨Integrable.of_integral_ne_zero (by rw [hint]; exact (inv_pos.2 hdet).ne'), hint⟩

/-- The square of a Gaussian function is a Gaussian function at the time `s / 2`. -/
theorem gaussian_sq (A : Matrix (Fin n) (Fin n) ℝ) {s : ℝ} (hs : 0 < s) (v : E) :
    gaussian e A s v ^ 2 = (8 * Real.pi * s) ^ (-(n : ℝ) / 2) * gaussian e A (s / 2) v := by
  have h1 : (4 * Real.pi * s) ^ (-(n : ℝ) / 2) * (4 * Real.pi * s) ^ (-(n : ℝ) / 2) =
      (8 * Real.pi * s) ^ (-(n : ℝ) / 2) * (4 * Real.pi * (s / 2)) ^ (-(n : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    ring
  have h2 : Real.exp (-quadForm e A v / (4 * s)) * Real.exp (-quadForm e A v / (4 * s)) =
      Real.exp (-quadForm e A v / (4 * (s / 2))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold gaussian
  rw [sq, mul_mul_mul_comm, h1, h2, mul_assoc]

/-- The time derivative of the Gaussian function. -/
noncomputable def gaussianDeriv (e : Basis (Fin n) ℝ E) (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ)
    (v : E) : ℝ :=
  (quadForm e A v / (4 * s ^ 2) - n / (2 * s)) * gaussian e A s v

/-- The derivative of the Gaussian function in the time variable. -/
theorem hasDerivAt_gaussian (A : Matrix (Fin n) (Fin n) ℝ) {s : ℝ} (hs : 0 < s) (v : E) :
    HasDerivAt (fun s ↦ gaussian e A s v) (gaussianDeriv e A s v) s := by
  have h4 : (4 * Real.pi * s) ≠ 0 := by positivity
  have h1 := ((hasDerivAt_id s).const_mul (4 * Real.pi)).rpow_const (p := -(n : ℝ) / 2)
    (Or.inl h4)
  have h2 := ((hasDerivAt_const s (-quadForm e A v)).div ((hasDerivAt_id s).const_mul 4)
    (mul_ne_zero four_ne_zero hs.ne')).exp
  refine (h1.mul h2).congr_deriv ?_
  simp only [gaussianDeriv, gaussian, id, Pi.div_apply]
  rw [Real.rpow_sub_one h4]
  field_simp [Real.pi_ne_zero, hs.ne']
  ring

/-- A Gaussian function is smooth in the space variable. -/
theorem contDiff_gaussian [FiniteDimensional ℝ E] (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    ContDiff ℝ ∞ (gaussian e A s) :=
  contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_quadForm A).neg.div_const _))

/-- A Gaussian function and its time derivative are continuous in `(s, v)`. -/
lemma continuousOn_gaussian_family [FiniteDimensional ℝ E] (A : Matrix (Fin n) (Fin n) ℝ) :
    ContinuousOn (fun q : ℝ × E ↦ gaussian e A q.1 q.2)
      (Set.Ioo 0 1 ×ˢ Set.univ) ∧
    ContinuousOn (fun q : ℝ × E ↦ gaussianDeriv e A q.1 q.2)
      (Set.Ioo 0 1 ×ˢ Set.univ) := by
  have hQc : Continuous (quadForm e A) := by
    have h : ∀ i, Continuous (fun v : E ↦ e.repr v i) := fun i ↦
      (LinearMap.toContinuousLinearMap (e.coord i)).continuous
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (continuous_const.mul (h i)).mul (h j)
  have h1 : ContinuousOn (fun q : ℝ × E ↦ gaussian e A q.1 q.2)
      (Set.Ioo 0 1 ×ˢ Set.univ) := by
    refine ContinuousOn.mul (ContinuousOn.rpow_const (by fun_prop) fun q hq ↦ Or.inl ?_) ?_
    · have := hq.1.1
      positivity
    · refine Real.continuous_exp.comp_continuousOn (ContinuousOn.div
        (hQc.comp continuous_snd).neg.continuousOn (by fun_prop) fun q hq ↦ ?_)
      exact mul_ne_zero four_ne_zero hq.1.1.ne'
  refine ⟨h1, ContinuousOn.mul (ContinuousOn.sub ?_ ?_) h1⟩
  · refine ContinuousOn.div (hQc.comp continuous_snd).continuousOn (by fun_prop) fun q hq ↦ ?_
    exact mul_ne_zero four_ne_zero (pow_ne_zero 2 hq.1.1.ne')
  · refine ContinuousOn.div continuousOn_const (by fun_prop) fun q hq ↦ ?_
    exact mul_ne_zero two_ne_zero hq.1.1.ne'

/-- Uniform Gaussian bounds for `y` in a compact set. -/
theorem exists_gaussian_le [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K)
    {G : E → Matrix (Fin n) (Fin n) ℝ}
    (hG : ContinuousOn G K) (hpos : ∀ y ∈ K, (G y).PosDef) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ y ∈ K, ∀ s : ℝ, 0 < s → ∀ v : E,
      gaussian e (G y) s v ≤ C * s ^ (-(n : ℝ) / 2) * Real.exp (-c * ‖v‖ ^ 2 / s) := by
  obtain ⟨c, hc, hQ⟩ : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K, ∀ v : E, c * ‖v‖ ^ 2 ≤ quadForm e (G y) v := by
    have hcont : ContinuousOn (fun p : E × E ↦ quadForm e (G p.1) p.2)
        (K ×ˢ Metric.sphere (0 : E) 1) := by
      refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
      have h1 : ContinuousOn (fun p : E × E ↦ G p.1 i j) (K ×ˢ Metric.sphere (0 : E) 1) :=
        (continuous_id.matrix_elem i j).comp_continuousOn
          (hG.comp continuousOn_fst fun p hp ↦ hp.1)
      exact (h1.mul ((contDiff_repr i).continuous.comp continuous_snd).continuousOn).mul
        ((contDiff_repr j).continuous.comp continuous_snd).continuousOn
    have hpos' : ∀ p ∈ K ×ˢ Metric.sphere (0 : E) 1, 0 < quadForm e (G p.1) p.2 := by
      rintro ⟨y, u⟩ ⟨hy, hu⟩
      have hu0 : e.equivFun u ≠ 0 := by
        rw [Ne, LinearEquiv.map_eq_zero_iff]
        rintro rfl
        simp at hu
      have h := (hpos y hy).dotProduct_mulVec_pos hu0
      rw [star_trivial] at h
      rwa [quadForm_eq_dotProduct]
    obtain ⟨c, hc, hmin⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_forall_le' hcont hpos'
    refine ⟨c, hc, fun y hy v ↦ ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp [quadForm]
    have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
      simp [norm_smul, hv']
    have h := hmin (y, ‖v‖⁻¹ • v) ⟨hy, hu⟩
    have hs : quadForm e (G y) (‖v‖⁻¹ • v) = ‖v‖⁻¹ ^ 2 * quadForm e (G y) v := by
      simp only [quadForm, map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [hs] at h
    rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h
    exact h
  refine ⟨c / 4, (4 * Real.pi) ^ (-(n : ℝ) / 2), by positivity, by positivity,
    fun y hy s hs v ↦ ?_⟩
  unfold gaussian
  rw [Real.mul_rpow (by positivity) hs.le]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h := hQ y hy v
  rw [show -(c / 4) * ‖v‖ ^ 2 / s = -(c * ‖v‖ ^ 2) / (4 * s) by ring]
  gcongr

/-- The derivative of a quadratic form. -/
private lemma hasFDerivAt_quadForm [FiniteDimensional ℝ E] (A : Matrix (Fin n) (Fin n) ℝ)
    (w : E) : HasFDerivAt (quadForm e A)
      (∑ i, ∑ j, ((A i j * e.repr w i) • LinearMap.toContinuousLinearMap (e.coord j) +
        e.repr w j • A i j • LinearMap.toContinuousLinearMap (e.coord i))) w := by
  have h : ∀ i, HasFDerivAt (fun v : E ↦ e.repr v i)
      (LinearMap.toContinuousLinearMap (e.coord i)) w :=
    fun i ↦ (LinearMap.toContinuousLinearMap (e.coord i)).hasFDerivAt
  exact HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
    ((h i).const_mul (A i j)).mul (h j)

/-- The first derivatives of a Gaussian function, for a symmetric matrix. -/
private lemma fderiv_gaussian [FiniteDimensional ℝ E] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j = A j i) (s : ℝ) (w : E) (m : Fin n) :
    fderiv ℝ (gaussian e A s) w (e m) =
      -((A *ᵥ e.equivFun w) m / (2 * s)) * gaussian e A s w := by
  have h : HasFDerivAt (gaussian e A s) _ w :=
    ((hasFDerivAt_quadForm (e := e) A w).neg.mul_const (4 * s)⁻¹).exp.const_mul
      ((4 * Real.pi * s) ^ (-(n : ℝ) / 2))
  have hQ : (∑ i, ∑ j, ((A i j * e.repr w i) • LinearMap.toContinuousLinearMap (e.coord j) +
      e.repr w j • A i j • LinearMap.toContinuousLinearMap (e.coord i))) (e m) =
      2 * (A *ᵥ e.equivFun w) m := by
    simp only [_root_.sum_apply, _root_.add_apply,
      _root_.smul_apply, LinearMap.coe_toContinuousLinearMap', Basis.coord_apply,
      Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j ↦ if m = i then e.repr w j * A i j else 0)]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.mulVec, dotProduct,
      Basis.equivFun_apply, two_mul]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [hA i m]
    · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [h.fderiv]
  simp only [_root_.smul_apply, _root_.neg_apply, hQ, smul_eq_mul,
    gaussian, Pi.neg_apply, neg_mul, ← div_eq_mul_inv]
  ring

/-- The second derivatives of a Gaussian function, for a symmetric matrix. -/
private lemma fderiv_fderiv_gaussian [FiniteDimensional ℝ E] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j = A j i) (s : ℝ) (v : E) (i j : Fin n) :
    fderiv ℝ (fun w ↦ fderiv ℝ (gaussian e A s) w (e j)) v (e i) =
      ((A *ᵥ e.equivFun v) i / (2 * s) * ((A *ᵥ e.equivFun v) j / (2 * s)) - A i j / (2 * s)) *
        gaussian e A s v := by
  set l : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (LinearMap.proj j ∘ₗ A.mulVecLin ∘ₗ e.equivFun.toLinearMap)
  have h1 : (fun w ↦ fderiv ℝ (gaussian e A s) w (e j)) =
      fun w ↦ -(l w * (2 * s)⁻¹) * gaussian e A s w := by
    funext w
    rw [fderiv_gaussian hA, div_eq_mul_inv]
    rfl
  have h2 : HasFDerivAt (fun w ↦ -(l w * (2 * s)⁻¹) * gaussian e A s w) _ v :=
    (l.hasFDerivAt.mul_const (2 * s)⁻¹).neg.mul
      (((contDiff_gaussian (e := e) A s).differentiable (by simp)) v).hasFDerivAt
  have h3 : l (e i) = A i j := by
    have : e.equivFun (e i) = Pi.single i 1 := by
      ext k
      simp [Pi.single_apply, eq_comm]
    change (A *ᵥ e.equivFun (e i)) j = A i j
    rw [this, Matrix.mulVec_single_one]
    exact hA j i
  have h4 : l v = (A *ᵥ e.equivFun v) j := rfl
  rw [h1, h2.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply,
    _root_.neg_apply, smul_eq_mul, Pi.neg_apply, fderiv_gaussian hA, h3, h4]
  ring

/-- The second derivatives of a product of smooth functions. -/
private lemma fderiv_fderiv_mul {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (v a c : E) :
    fderiv ℝ (fun w ↦ fderiv ℝ (fun u ↦ f u * g u) w a) v c =
      f v * fderiv ℝ (fun w ↦ fderiv ℝ g w a) v c + fderiv ℝ g v a * fderiv ℝ f v c +
        (g v * fderiv ℝ (fun w ↦ fderiv ℝ f w a) v c + fderiv ℝ f v a * fderiv ℝ g v c) := by
  have hd : ∀ {f : E → ℝ}, ContDiff ℝ ∞ f → Differentiable ℝ f :=
    fun h ↦ h.differentiable (by simp)
  have hd' : ∀ {f : E → ℝ}, ContDiff ℝ ∞ f → Differentiable ℝ (fun w ↦ fderiv ℝ f w a) :=
    fun h ↦ hd ((h.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const)
  have h1 : (fun w ↦ fderiv ℝ (fun u ↦ f u * g u) w a) =
      fun w ↦ f w * fderiv ℝ g w a + g w * fderiv ℝ f w a := by
    funext w
    rw [fderiv_fun_mul (hd hf w) (hd hg w)]
    rfl
  have h2 : HasFDerivAt (fun w ↦ f w * fderiv ℝ g w a + g w * fderiv ℝ f w a) _ v :=
    ((hd hf v).hasFDerivAt.mul (hd' hg v).hasFDerivAt).add
      ((hd hg v).hasFDerivAt.mul (hd' hf v).hasFDerivAt)
  rw [h1, h2.fderiv]
  rfl

/-- Contraction of the second derivatives of the Gaussian function with `A⁻¹`; this cancels the time
derivative. -/
private lemma sum_inv_mul_eq {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, A i j = A j i)
    (hdet : IsUnit A.det) (s : ℝ) (v : E) :
    ∑ i, ∑ j, A⁻¹ i j * ((A *ᵥ e.equivFun v) i / (2 * s) * ((A *ᵥ e.equivFun v) j / (2 * s)) -
        A i j / (2 * s)) = quadForm e A v / (4 * s ^ 2) - n / (2 * s) := by
  set x := e.equivFun v with hx
  set z := A *ᵥ x with hz
  have h1 : ∑ i, ∑ j, A⁻¹ i j * (z i * z j) = quadForm e A v := by
    have h : z ⬝ᵥ (A⁻¹ *ᵥ z) = x ⬝ᵥ z := by
      rw [hz, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec,
        dotProduct_comm]
    rw [quadForm_eq_dotProduct, ← hx, ← hz, ← h]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ i, ∑ j, A⁻¹ i j * A i j = n := by
    have h : ∀ i, ∑ j, A⁻¹ i j * A i j = 1 := by
      intro i
      have := congrFun (congrFun (Matrix.nonsing_inv_mul A hdet) i) i
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
      rw [← this]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hA i j]
    simp [h]
  have h3 : ∀ i j, A⁻¹ i j * (z i / (2 * s) * (z j / (2 * s)) - A i j / (2 * s)) =
      A⁻¹ i j * (z i * z j) * (4 * s ^ 2)⁻¹ - A⁻¹ i j * A i j * (2 * s)⁻¹ := fun i j ↦ by ring
  simp only [h3, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [h1, h2, ← div_eq_mul_inv, ← div_eq_mul_inv]

/-- A finite family of continuous functions is uniformly bounded on a compact set. -/
private lemma exists_abs_le_of_isCompact {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {S : Set X} (hS : IsCompact S) {f : ι → X → ℝ} (hf : ∀ i, ContinuousOn (f i) S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i, ∀ x ∈ S, |f i x| ≤ M := by
  cases nonempty_fintype ι
  choose C hC using fun i ↦ hS.exists_bound_of_continuousOn (hf i)
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun i x hx ↦ ?_⟩
  exact ((hC i x hx).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i ↦ |C i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))

/-- The entries of the inverse matrix are Lipschitz on a compact convex set. -/
private lemma exists_lipschitz_inv {U : Set E} (hU : IsCompact U)
    (hconv : Convex ℝ U) {G : E → Matrix (Fin n) (Fin n) ℝ} (hpos : ∀ y ∈ U, (G y).PosDef)
    (hG : ∀ i j, ∃ V, IsOpen V ∧ U ⊆ V ∧ ContDiffOn ℝ 1 (fun y ↦ G y i j) V) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i j, ∀ x ∈ U, ∀ y ∈ U, |(G x)⁻¹ i j - (G y)⁻¹ i j| ≤ L * ‖x - y‖ := by
  choose V hVo hUV hVc using hG
  set W : Set E := ⋂ p : Fin n × Fin n, V p.1 p.2
  have hWo : IsOpen W := isOpen_iInter_of_finite fun p ↦ hVo p.1 p.2
  have hUW : U ⊆ W := Set.subset_iInter fun p ↦ hUV p.1 p.2
  have hGW : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ G z i j) W :=
    fun i j ↦ (hVc i j).mono (Set.iInter_subset (fun p : Fin n × Fin n ↦ V p.1 p.2) (i, j))
  set W' : Set E := W ∩ (fun z ↦ (G z).det) ⁻¹' {0}ᶜ
  have hW'o : IsOpen W' :=
    (ContDiffOn.matrix_det hGW).continuousOn.isOpen_inter_preimage hWo isOpen_compl_singleton
  have hUW' : U ⊆ W' := fun z hz ↦ ⟨hUW hz, (hpos z hz).det_pos.ne'⟩
  have hinv : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ (G z)⁻¹ i j) W' := by
    intro i j
    have h : (fun z ↦ (G z)⁻¹ i j) =
        fun z ↦ ((G z).det)⁻¹ * ((G z).updateRow j (Pi.single i 1)).det := by
      funext z
      rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
        smul_eq_mul]
    rw [h]
    refine (((ContDiffOn.matrix_det hGW).mono Set.inter_subset_left).inv fun z hz ↦ hz.2).mul
      (ContDiffOn.matrix_det fun k l ↦ ?_)
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact contDiffOn_const
    · exact (hGW k l).mono Set.inter_subset_left
  obtain ⟨L, hL0, hL⟩ := exists_abs_le_of_isCompact (ι := Fin n × Fin n) hU
    (f := fun p z ↦ ‖fderiv ℝ (fun z ↦ (G z)⁻¹ p.1 p.2) z‖) fun p ↦
      (((hinv p.1 p.2).continuousOn_fderiv_of_isOpen hW'o le_rfl).mono hUW').norm
  refine ⟨L, hL0, fun i j x hx y hy ↦ ?_⟩
  exact hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun z ↦ (G z)⁻¹ i j)
    (fun z hz ↦ ((hinv i j).contDiffAt (hW'o.mem_nhds (hUW' hz))).differentiableAt one_ne_zero)
    (fun z hz ↦ (le_abs_self _).trans (hL (i, j) z hz)) hy hx

/-- A cubic factor is absorbed by half of a Gaussian decay. -/
private lemma pow_three_mul_exp_le {c τ : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ) :
    (1 + τ) ^ 3 * Real.exp (-c * τ ^ 2) ≤
      4 / min 1 (c / 4) ^ 2 * Real.exp (-(c / 2) * τ ^ 2) := by
  set m := min 1 (c / 4)
  have : 0 < m := lt_min one_pos (by positivity)
  have h1 : m * (1 + τ ^ 2) ≤ Real.exp (c / 4 * τ ^ 2) := by
    have h := Real.add_one_le_exp (c / 4 * τ ^ 2)
    have h2 : m ≤ 1 := min_le_left _ _
    have h3 : m * τ ^ 2 ≤ c / 4 * τ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    linarith
  have h4 : (1 + τ) ^ 3 ≤ 4 * (1 + τ ^ 2) ^ 2 := by
    have h5 : (1 + τ) ^ 2 ≤ 2 * (1 + τ ^ 2) := by nlinarith [sq_nonneg (τ - 1)]
    calc (1 + τ) ^ 3 ≤ (1 + τ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = ((1 + τ) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (1 + τ ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h5 2
      _ = 4 * (1 + τ ^ 2) ^ 2 := by ring
  have h6 : (m * (1 + τ ^ 2)) ^ 2 ≤ Real.exp (c / 2 * τ ^ 2) := by
    refine (pow_le_pow_left₀ (by positivity) h1 2).trans_eq ?_
    rw [sq, ← Real.exp_add]
    ring_nf
  have h7 : (1 + τ) ^ 3 ≤ 4 / m ^ 2 * Real.exp (c / 2 * τ ^ 2) := by
    refine h4.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [h6]
  refine (mul_le_mul_of_nonneg_right h7 (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

/-- A bound for the entries of `A v` in coordinates. -/
private lemma abs_mulVec_repr_le [FiniteDimensional ℝ E] {A : Matrix (Fin n) (Fin n) ℝ}
    {j : Fin n} {M : ℝ} (hM : 0 ≤ M) (hA : ∀ k, |A j k| ≤ M) (v : E) :
    |(A *ᵥ e.equivFun v) j| ≤
      M * ((∑ k, ‖LinearMap.toContinuousLinearMap (e.coord k)‖) * ‖v‖) := by
  have h : (A *ᵥ e.equivFun v) j = ∑ k, A j k * e.repr v k := rfl
  rw [h, Finset.sum_mul, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul (hA k) ((LinearMap.toContinuousLinearMap (e.coord k)).le_opNorm v)
    (abs_nonneg _) hM

/-- The bookkeeping of the error terms in `exists_heat_error_le`. -/
private lemma abs_error_le {M w q Γ χ : ℝ} {N D1 b : Fin n → ℝ} {δ a H D2 : Fin n → Fin n → ℝ}
    (hM : 1 ≤ M) (hw : 1 ≤ w) (hq : 1 ≤ q) (hΓ : 0 ≤ Γ) (hχ : |χ| ≤ M)
    (hδ : ∀ i j, |δ i j| ≤ M * (w / q)) (ha : ∀ i j, |a i j| ≤ M) (hb : ∀ j, |b j| ≤ M)
    (hN : ∀ j, |N j| ≤ M ^ 2 * (w * q) * Γ) (hH : ∀ i j, |H i j| ≤ 2 * M ^ 4 * (w * q) ^ 2 * Γ)
    (hD1 : ∀ j, |D1 j| ≤ M) (hD2 : ∀ i j, |D2 i j| ≤ M * (w * q)) :
    |-(∑ i, ∑ j, (δ i j * (χ * H i j) + a i j * (N j * D1 i + (Γ * D2 i j + D1 j * N i)))) -
        ∑ j, b j * (χ * N j + Γ * D1 j)| ≤
      (5 * (n : ℝ) ^ 2 + 2 * n + 1) * M ^ 6 * (w ^ 3 * q * Γ) := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have : 0 ≤ w := zero_le_one.trans hw
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have : 0 ≤ w ^ 3 * q * Γ := by positivity
  have hwqT : w * q * Γ ≤ w ^ 3 * q * Γ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hw three_ne_zero) hq0) hΓ
  have hsmall : ∀ k : ℕ, k ≤ 6 → M ^ k * (w * q * Γ) ≤ M ^ 6 * (w ^ 3 * q * Γ) := fun k hk ↦
    mul_le_mul (pow_le_pow_right₀ hM hk) hwqT (by positivity) (by positivity)
  have hND : ∀ k l, |N k * D1 l| ≤ M ^ 3 * (w * q * Γ) := by
    intro k l
    rw [abs_mul]
    refine (mul_le_mul (hN k) (hD1 l) (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hterm : ∀ i j, |δ i j * (χ * H i j) +
      a i j * (N j * D1 i + (Γ * D2 i j + D1 j * N i))| ≤ 5 * M ^ 6 * (w ^ 3 * q * Γ) := by
    intro i j
    have h1 : |δ i j * (χ * H i j)| ≤ 2 * M ^ 6 * (w ^ 3 * q * Γ) := by
      rw [abs_mul, abs_mul]
      refine (mul_le_mul (hδ i j) (mul_le_mul hχ (hH i j) (abs_nonneg _) hM0)
        (by positivity) (by positivity)).trans_eq ?_
      have hq' : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
      field_simp
    have h2 : |Γ * D2 i j| ≤ M ^ 3 * (w * q * Γ) := by
      rw [abs_mul, abs_of_nonneg hΓ]
      refine (mul_le_mul_of_nonneg_left (hD2 i j) hΓ).trans ?_
      rw [mul_comm, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hM three_ne_zero) (by positivity)
    have h3 : |N j * D1 i + (Γ * D2 i j + D1 j * N i)| ≤ 3 * (M ^ 3 * (w * q * Γ)) := by
      have h4 := hND i j
      rw [mul_comm (N i)] at h4
      refine (abs_add_le _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
      linarith only [hND j i, h2, h4]
    have h5 : |a i j * (N j * D1 i + (Γ * D2 i j + D1 j * N i))| ≤
        3 * M ^ 6 * (w ^ 3 * q * Γ) := by
      rw [abs_mul]
      refine (mul_le_mul (ha i j) h3 (abs_nonneg _) hM0).trans ?_
      have h6 := hsmall 4 (by norm_num)
      linear_combination 3 * h6
    refine (abs_add_le _ _).trans ?_
    linarith only [h1, h5]
  have hterm' : ∀ j, |b j * (χ * N j + Γ * D1 j)| ≤ 2 * M ^ 6 * (w ^ 3 * q * Γ) := by
    intro j
    have h1 : |χ * N j| ≤ M ^ 3 * (w * q * Γ) := by
      rw [abs_mul]
      refine (mul_le_mul hχ (hN j) (abs_nonneg _) hM0).trans_eq ?_
      ring
    have h2 : |Γ * D1 j| ≤ M ^ 3 * (w * q * Γ) := by
      rw [abs_mul, abs_of_nonneg hΓ, mul_comm]
      refine mul_le_mul ((hD1 j).trans (le_self_pow₀ hM three_ne_zero)) ?_ hΓ (by positivity)
      exact le_mul_of_one_le_left hΓ (one_le_mul_of_one_le_of_one_le hw hq)
    rw [abs_mul]
    refine (mul_le_mul (hb j) ((abs_add_le _ _).trans (add_le_add h1 h2)) (abs_nonneg _) hM0).trans
      ?_
    have h3 := hsmall 4 (by norm_num)
    linear_combination 2 * h3
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  have h1 := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
        (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm i j))
  have h2 := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm' j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2
  refine (add_le_add h1 h2).trans ?_
  have h3 : 0 ≤ M ^ 6 * (w ^ 3 * q * Γ) := by positivity
  linear_combination h3

/-- Division of a bound `M² t` by `2 s`. -/
private lemma abs_div_two_mul_le {a M s t : ℝ} (hs : 0 < s) (h : |a| ≤ M * (M * t)) :
    |a / (2 * s)| ≤ M ^ 2 * (t / s) := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * s), div_le_iff₀ (by positivity)]
  have h1 : M ^ 2 * (t / s) * (2 * s) = 2 * (M * (M * t)) := by
    field_simp
  linarith [abs_nonneg a]

omit [NormedSpace ℝ E] in
/-- The entries of the inverse of a continuous family of positive definite matrices are bounded on a
compact set. -/
private lemma exists_abs_inv_le {U : Set E} (hU : IsCompact U)
    {G : E → Matrix (Fin n) (Fin n) ℝ} (hpos : ∀ y ∈ U, (G y).PosDef)
    (hG : ∀ i j, ContinuousOn (fun y ↦ G y i j) U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i j, ∀ x ∈ U, |(G x)⁻¹ i j| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_of_isCompact (ι := Fin n × Fin n) hU
    (f := fun p x ↦ (G x)⁻¹ p.1 p.2) fun p ↦ by
      intro x hx
      have h : ContinuousAt Inv.inv (G x) := by
        refine continuousAt_matrix_inv _ ?_
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ (hpos x hx).det_pos.ne'
      have hGx : ContinuousWithinAt G U x :=
        (continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ hG i j) x hx
      exact ((continuous_id.matrix_elem p.1 p.2).continuousAt).comp_continuousWithinAt
        (h.comp_continuousWithinAt hGx)
  exact ⟨M, hM0, fun i j x hx ↦ hM (i, j) x hx⟩

/-- A smooth compactly supported function and its first two derivatives are bounded. -/
private lemma exists_cutoff_bounds {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∃ X : ℝ, 0 ≤ X ∧ (∀ v, |χ v| ≤ X) ∧ (∀ v j, |fderiv ℝ χ v (e j)| ≤ X) ∧
      ∀ v i j, |fderiv ℝ (fun w ↦ fderiv ℝ χ w (e j)) v (e i)| ≤ X := by
  have hd : ∀ {f : E → ℝ}, ContDiff ℝ ∞ f → ∀ a : E, ContDiff ℝ ∞ (fun w ↦ fderiv ℝ f w a) :=
    fun h a ↦ (h.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hbound : ∀ f : E → ℝ, Continuous f → HasCompactSupport f → ∃ M, 0 ≤ M ∧ ∀ v, |f v| ≤ M := by
    intro f hf hfc
    obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hfc
    exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩
  obtain ⟨X0, hX00, hX0⟩ := hbound χ hχ.continuous hχc
  choose X1 hX10 hX1 using fun j ↦ hbound _ (hd hχ (e j)).continuous (hχc.fderiv_apply ℝ (e j))
  choose X2 hX20 hX2 using fun p : Fin n × Fin n ↦ hbound _ (hd (hd hχ (e p.2)) (e p.1)).continuous
    ((hχc.fderiv_apply ℝ (e p.2)).fderiv_apply ℝ (e p.1))
  have h1 : 0 ≤ ∑ j, X1 j := Finset.sum_nonneg fun j _ ↦ hX10 j
  have h2 : 0 ≤ ∑ p, X2 p := Finset.sum_nonneg fun p _ ↦ hX20 p
  refine ⟨X0 + ∑ j, X1 j + ∑ p, X2 p, by positivity, fun v ↦ ?_, fun v j ↦ ?_, fun v i j ↦ ?_⟩
  · linarith [hX0 v]
  · have := Finset.single_le_sum (f := X1) (fun k _ ↦ hX10 k) (Finset.mem_univ j)
    linarith [hX1 j v]
  · have := Finset.single_le_sum (f := X2) (fun k _ ↦ hX20 k) (Finset.mem_univ (i, j))
    linarith [hX2 (i, j) v]

/-- The first derivatives of the product of the cut-off function and the Gaussian function. -/
private lemma fderiv_cutoff_mul_gaussian [FiniteDimensional ℝ E]
    {A : Matrix (Fin n) (Fin n) ℝ} (hAs : ∀ i j, A i j = A j i) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (s : ℝ) (x y : E) (j : Fin n) :
    fderiv ℝ (fun u ↦ χ (u - y) * gaussian e A s (u - y)) x (e j) =
      χ (x - y) * (-((A *ᵥ e.equivFun (x - y)) j / (2 * s)) * gaussian e A s (x - y)) +
        gaussian e A s (x - y) * fderiv ℝ χ (x - y) (e j) := by
  rw [fderiv_comp_sub (f := fun u ↦ χ u * gaussian e A s u),
    fderiv_fun_mul ((hχ.differentiable (by simp)) _)
      (((contDiff_gaussian A s).differentiable (by simp)) _)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, fderiv_gaussian hAs]

/-- The second derivatives of the product of the cut-off function and the Gaussian function. -/
private lemma fderiv_fderiv_cutoff_mul_gaussian [FiniteDimensional ℝ E]
    {A : Matrix (Fin n) (Fin n) ℝ} (hAs : ∀ i j, A i j = A j i) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (s : ℝ) (x y : E) (i j : Fin n) {Γ : ℝ} {P D1 : Fin n → ℝ}
    (hΓ : gaussian e A s (x - y) = Γ) (hP : ∀ k, (A *ᵥ e.equivFun (x - y)) k / (2 * s) = P k)
    (hD1 : ∀ k, fderiv ℝ χ (x - y) (e k) = D1 k) :
    fderiv ℝ (fun z ↦ fderiv ℝ (fun u ↦ χ (u - y) * gaussian e A s (u - y)) z (e j)) x (e i) =
      χ (x - y) * ((P i * P j - A i j / (2 * s)) * Γ) + (-P j * Γ) * D1 i +
        (Γ * fderiv ℝ (fun w ↦ fderiv ℝ χ w (e j)) (x - y) (e i) + D1 j * (-P i * Γ)) := by
  have h : (fun z ↦ fderiv ℝ (fun u ↦ χ (u - y) * gaussian e A s (u - y)) z (e j)) =
      fun z ↦ (fun w ↦ fderiv ℝ (fun u ↦ χ u * gaussian e A s u) w (e j)) (z - y) := by
    funext z
    rw [fderiv_comp_sub (f := fun u ↦ χ u * gaussian e A s u)]
  rw [h, fderiv_comp_sub (f := fun w ↦ fderiv ℝ (fun u ↦ χ u * gaussian e A s u) w (e j)),
    fderiv_fderiv_mul hχ (contDiff_gaussian A s), fderiv_fderiv_gaussian hAs,
    fderiv_gaussian hAs, fderiv_gaussian hAs]
  simp only [hΓ, hP, hD1]

/-- The error of the cut-off Gaussian function, with the principal terms cancelled. -/
private lemma heat_diff_eq [FiniteDimensional ℝ E] {A : Matrix (Fin n) (Fin n) ℝ}
    (hAs : ∀ i j, A i j = A j i) (hdet : IsUnit A.det) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (s : ℝ) (x y : E) (a : Fin n → Fin n → ℝ) (b : Fin n → ℝ) {Γ : ℝ} {P D1 : Fin n → ℝ}
    (hΓ : gaussian e A s (x - y) = Γ) (hP : ∀ k, (A *ᵥ e.equivFun (x - y)) k / (2 * s) = P k)
    (hD1 : ∀ k, fderiv ℝ χ (x - y) (e k) = D1 k) :
    χ (x - y) * gaussianDeriv e A s (x - y) -
      (∑ i, ∑ j, a i j * fderiv ℝ (fun z ↦ fderiv ℝ
          (fun u ↦ χ (u - y) * gaussian e A s (u - y)) z (e j)) x (e i) +
        ∑ j, b j * fderiv ℝ (fun u ↦ χ (u - y) * gaussian e A s (u - y)) x (e j)) =
      -(∑ i, ∑ j, ((a i j - A⁻¹ i j) * (χ (x - y) * ((P i * P j - A i j / (2 * s)) * Γ)) +
          a i j * ((-P j * Γ) * D1 i +
            (Γ * fderiv ℝ (fun w ↦ fderiv ℝ χ w (e j)) (x - y) (e i) + D1 j * (-P i * Γ))))) -
        ∑ j, b j * (χ (x - y) * (-P j * Γ) + Γ * D1 j) := by
  have hfirst : ∀ j, fderiv ℝ (fun u ↦ χ (u - y) * gaussian e A s (u - y)) x (e j) =
      χ (x - y) * (-P j * Γ) + Γ * D1 j := fun j ↦ by
    rw [fderiv_cutoff_mul_gaussian hAs hχ, hP, hΓ, hD1]
  have hid : χ (x - y) * gaussianDeriv e A s (x - y) =
      ∑ i, ∑ j, A⁻¹ i j * (χ (x - y) * ((P i * P j - A i j / (2 * s)) * Γ)) := by
    have h := sum_inv_mul_eq (e := e) hAs hdet s (x - y)
    unfold gaussianDeriv
    rw [← h, hΓ]
    simp only [hP, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h : ∑ i, ∑ j, a i j * fderiv ℝ (fun z ↦ fderiv ℝ
        (fun u ↦ χ (u - y) * gaussian e A s (u - y)) z (e j)) x (e i) =
      ∑ i, ∑ j, A⁻¹ i j * (χ (x - y) * ((P i * P j - A i j / (2 * s)) * Γ)) +
      ∑ i, ∑ j, ((a i j - A⁻¹ i j) * (χ (x - y) * ((P i * P j - A i j / (2 * s)) * Γ)) +
        a i j * ((-P j * Γ) * D1 i +
          (Γ * fderiv ℝ (fun w ↦ fderiv ℝ χ w (e j)) (x - y) (e i) + D1 j * (-P i * Γ)))) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_fderiv_cutoff_mul_gaussian hAs hχ s x y i j hΓ hP hD1]
    ring
  simp only [hfirst]
  rw [hid, h]
  ring

/-- The bounds for the derivatives of the Gaussian function, with `q = s^{-1/2}` and
`w = 1 + |v| / √s`. -/
private lemma abs_gaussian_coeff_le [FiniteDimensional ℝ E] {A : Matrix (Fin n) (Fin n) ℝ}
    {M s w q : ℝ} (hM1 : 1 ≤ M) (hN : ∑ k, ‖LinearMap.toContinuousLinearMap (e.coord k)‖ ≤ M)
    (hA : ∀ i j, |A i j| ≤ M) (hs : 0 < s) {v : E} (hw : 1 ≤ w) (hq : 0 ≤ q) (hq2 : q ^ 2 = s⁻¹)
    (hvs : ‖v‖ / s ≤ w * q) :
    (∀ j, |(A *ᵥ e.equivFun v) j / (2 * s)| ≤ M ^ 2 * (w * q)) ∧
      ∀ i j, |(A *ᵥ e.equivFun v) i / (2 * s) * ((A *ᵥ e.equivFun v) j / (2 * s)) -
        A i j / (2 * s)| ≤ 2 * M ^ 4 * (w * q) ^ 2 := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have : 0 ≤ w := zero_le_one.trans hw
  have hP : ∀ j, |(A *ᵥ e.equivFun v) j / (2 * s)| ≤ M ^ 2 * (w * q) := by
    intro j
    have h1 : |(A *ᵥ e.equivFun v) j| ≤ M * (M * ‖v‖) :=
      (abs_mulVec_repr_le (e := e) hM0 (hA j) v).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN (norm_nonneg _)) hM0)
    exact (abs_div_two_mul_le hs h1).trans (mul_le_mul_of_nonneg_left hvs (sq_nonneg _))
  refine ⟨hP, fun i j ↦ ?_⟩
  have h1 : |(A *ᵥ e.equivFun v) i / (2 * s) * ((A *ᵥ e.equivFun v) j / (2 * s))| ≤
      M ^ 4 * (w * q) ^ 2 := by
    rw [abs_mul]
    refine (mul_le_mul (hP i) (hP j) (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  have h2 : |A i j / (2 * s)| ≤ M ^ 4 * (w * q) ^ 2 := by
    have h3 : |A i j| ≤ M ^ 4 := (hA i j).trans (le_self_pow₀ hM1 four_ne_zero)
    have h4 : (2 * s)⁻¹ ≤ (w * q) ^ 2 := by
      rw [mul_pow, hq2, mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hs.le)
      have h5 : (1 : ℝ) ≤ w ^ 2 := one_le_pow₀ hw
      linarith
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * s), div_eq_mul_inv]
    exact mul_le_mul h3 h4 (by positivity) (by positivity)
  refine (abs_sub _ _).trans ?_
  linarith

/-- The error of the cut-off Gaussian function at one point, in terms of bounds for all the
coefficients. -/
private lemma abs_heat_diff_le [FiniteDimensional ℝ E] {A : Matrix (Fin n) (Fin n) ℝ}
    (hAs : ∀ i j, A i j = A j i) (hdet : IsUnit A.det) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {M s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (x y : E) {a : Fin n → Fin n → ℝ} {b : Fin n → ℝ}
    (hM1 : 1 ≤ M) (hN : ∑ k, ‖LinearMap.toContinuousLinearMap (e.coord k)‖ ≤ M)
    (hA : ∀ i j, |A i j| ≤ M) (ha : ∀ i j, |a i j| ≤ M)
    (haa : ∀ i j, |a i j - A⁻¹ i j| ≤ M * ‖x - y‖) (hb : ∀ j, |b j| ≤ M)
    (hχ0 : |χ (x - y)| ≤ M) (hχ1 : ∀ j, |fderiv ℝ χ (x - y) (e j)| ≤ M)
    (hχ2 : ∀ i j, |fderiv ℝ (fun w ↦ fderiv ℝ χ w (e j)) (x - y) (e i)| ≤ M) :
    |χ (x - y) * gaussianDeriv e A s (x - y) -
      (∑ i, ∑ j, a i j * fderiv ℝ (fun z ↦ fderiv ℝ
          (fun u ↦ χ (u - y) * gaussian e A s (u - y)) z (e j)) x (e i) +
        ∑ j, b j * fderiv ℝ (fun u ↦ χ (u - y) * gaussian e A s (u - y)) x (e j))| ≤
      (5 * (n : ℝ) ^ 2 + 2 * n + 1) * M ^ 6 *
        ((1 + ‖x - y‖ / √s) ^ 3 * (√s)⁻¹ * gaussian e A s (x - y)) := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  set τ : ℝ := ‖x - y‖ / √s with hτ
  set q : ℝ := (√s)⁻¹ with hq
  set w : ℝ := 1 + τ with hw
  have hsq : 0 < √s := Real.sqrt_pos.2 hs
  have hτ0 : 0 ≤ τ := by positivity
  have hw1 : 1 ≤ w := hw ▸ le_add_of_nonneg_right hτ0
  have : 0 ≤ w := zero_le_one.trans hw1
  have hq1 : 1 ≤ q := (one_le_inv₀ hsq).2 (Real.sqrt_le_one.2 hs1)
  have hq0 : 0 ≤ q := zero_le_one.trans hq1
  have hss : √s ^ 2 = s := Real.sq_sqrt hs.le
  have hq2 : q ^ 2 = s⁻¹ := by rw [hq, inv_pow, hss]
  have hvτ : ‖x - y‖ = τ * √s := by rw [hτ, div_mul_cancel₀ _ hsq.ne']
  have hvs : ‖x - y‖ / s ≤ w * q := by
    have h : ‖x - y‖ / s = τ * q := by
      rw [hq, hτ, div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, ← sq, hss]
    rw [h]
    exact mul_le_mul_of_nonneg_right (by linarith) hq0
  have hΓ0 : 0 ≤ gaussian e A s (x - y) := gaussian_nonneg A hs _
  obtain ⟨hP, hH⟩ := abs_gaussian_coeff_le (e := e) hM1 hN hA hs hw1 hq0 hq2 hvs
  rw [heat_diff_eq hAs hdet hχ s x y a b rfl (fun _ ↦ rfl) (fun _ ↦ rfl)]
  have hdG : ∀ j, |-((A *ᵥ e.equivFun (x - y)) j / (2 * s)) * gaussian e A s (x - y)| ≤
      M ^ 2 * (w * q) * gaussian e A s (x - y) := fun j ↦ by
    rw [abs_mul, abs_neg, abs_of_nonneg hΓ0]
    exact mul_le_mul_of_nonneg_right (hP j) hΓ0
  have hddG : ∀ i j, |((A *ᵥ e.equivFun (x - y)) i / (2 * s) *
      ((A *ᵥ e.equivFun (x - y)) j / (2 * s)) - A i j / (2 * s)) * gaussian e A s (x - y)| ≤
      2 * M ^ 4 * (w * q) ^ 2 * gaussian e A s (x - y) := fun i j ↦ by
    rw [abs_mul, abs_of_nonneg hΓ0]
    exact mul_le_mul_of_nonneg_right (hH i j) hΓ0
  have hδ : ∀ i j, |a i j - A⁻¹ i j| ≤ M * (w / q) := by
    intro i j
    refine (haa i j).trans (mul_le_mul_of_nonneg_left ?_ hM0)
    rw [hvτ, hq, div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hsq.le
  have hD2 : ∀ i j, |fderiv ℝ (fun w ↦ fderiv ℝ χ w (e j)) (x - y) (e i)| ≤ M * (w * q) :=
    fun i j ↦ (hχ2 i j).trans
      (le_mul_of_one_le_right hM0 (one_le_mul_of_one_le_of_one_le hw1 hq1))
  exact abs_error_le hM1 hw1 hq1 hΓ0 hχ0 hδ ha hb hdG hddG hχ1 hD2

/-- The polynomial factor in the error is absorbed by half of the Gaussian decay. -/
private lemma weighted_gaussian_le {c0 C0 K0 s r Γ : ℝ} (n : ℕ) (hc0 : 0 < c0) (hC0 : 0 ≤ C0)
    (hK0 : 0 ≤ K0) (hs : 0 < s) (hr : 0 ≤ r)
    (hΓ : Γ ≤ C0 * s ^ (-(n : ℝ) / 2) * Real.exp (-c0 * r ^ 2 / s)) :
    K0 * ((1 + r / √s) ^ 3 * (√s)⁻¹ * Γ) ≤
      K0 * C0 * (4 / min 1 (c0 / 4) ^ 2) * s ^ (-(1 : ℝ) / 2) * s ^ (-(n : ℝ) / 2) *
        Real.exp (-(c0 / 2) * r ^ 2 / s) := by
  set τ : ℝ := r / √s with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hss : √s ^ 2 = s := Real.sq_sqrt hs.le
  have hrpow : s ^ (-(1 : ℝ) / 2) = (√s)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs.le, neg_div]
  have hτ2 : ∀ a : ℝ, -a * r ^ 2 / s = -a * τ ^ 2 := fun a ↦ by
    rw [hτ, div_pow, hss, mul_div_assoc]
  rw [hτ2] at hΓ
  rw [hrpow, hτ2]
  have hexp := pow_three_mul_exp_le hc0 hτ0
  have hm0 : 0 < min 1 (c0 / 4) := lt_min one_pos (by positivity)
  set m : ℝ := min 1 (c0 / 4)
  set q : ℝ := (√s)⁻¹
  have : 0 ≤ q := by positivity
  calc K0 * ((1 + τ) ^ 3 * q * Γ)
      ≤ K0 * ((1 + τ) ^ 3 * q * (C0 * s ^ (-(n : ℝ) / 2) * Real.exp (-c0 * τ ^ 2))) :=
         mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΓ (by positivity)) hK0
    _ = K0 * C0 * q * s ^ (-(n : ℝ) / 2) * ((1 + τ) ^ 3 * Real.exp (-c0 * τ ^ 2)) := by ring
    _ ≤ K0 * C0 * q * s ^ (-(n : ℝ) / 2) *
          (4 / m ^ 2 * Real.exp (-(c0 / 2) * τ ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = K0 * C0 * (4 / m ^ 2) * q * s ^ (-(n : ℝ) / 2) * Real.exp (-(c0 / 2) * τ ^ 2) := by ring

/-- The main estimate: `(∂_s - 𝓛) (χ(x - y) Γ_s(x - y))` is at most `C s^{-1/2} s^{-n/2} exp (-c |x
- y|² / s)`. -/
theorem exists_heat_error_le [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K)
    (hKU : K ⊆ U) (hU : IsCompact U)
    (hconv : Convex ℝ U) {G : E → Matrix (Fin n) (Fin n) ℝ} (hpos : ∀ y ∈ U, (G y).PosDef)
    (hG : ∀ i j, ∃ V, IsOpen V ∧ U ⊆ V ∧ ContDiffOn ℝ 1 (fun y ↦ G y i j) V)
    {b : E → Fin n → ℝ} (hb : ContinuousOn b U)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ y ∈ K, ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ x ∈ U,
      |χ (x - y) * gaussianDeriv e (G y) s (x - y) -
        (∑ i, ∑ j, (G x)⁻¹ i j *
            fderiv ℝ (fun z ↦ fderiv ℝ (fun u ↦ χ (u - y) * gaussian e (G y) s (u - y)) z
              (e j)) x (e i) +
          ∑ j, b x j * fderiv ℝ (fun u ↦ χ (u - y) * gaussian e (G y) s (u - y)) x (e j))| ≤
        C * s ^ (-(1 : ℝ) / 2) * s ^ (-(n : ℝ) / 2) * Real.exp (-c * ‖x - y‖ ^ 2 / s) := by
  have hGcont : ∀ i j, ContinuousOn (fun y ↦ G y i j) U := fun i j ↦ by
    obtain ⟨V, -, hUV, hV⟩ := hG i j
    exact hV.continuousOn.mono hUV
  have hGKcont : ContinuousOn G K :=
    continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ (hGcont i j).mono hKU
  have hsym : ∀ y ∈ U, ∀ i j, G y i j = G y j i := fun y hy i j ↦ by
    have h := (hpos y hy).isHermitian.apply j i
    rwa [star_trivial] at h
  -- the constants
  obtain ⟨La, hLa0, hLa⟩ := exists_lipschitz_inv hU hconv hpos hG
  obtain ⟨Ma, hMa0, hMa⟩ := exists_abs_inv_le hU hpos hGcont
  obtain ⟨Mb, hMb0, hMb⟩ := exists_abs_le_of_isCompact (ι := Fin n) hU
    (f := fun j x ↦ b x j) fun j ↦ (continuous_apply j).comp_continuousOn hb
  obtain ⟨MA, hMA0, hMA⟩ := exists_abs_le_of_isCompact (ι := Fin n × Fin n) hK
    (f := fun p y ↦ G y p.1 p.2) fun p ↦ (hGcont p.1 p.2).mono hKU
  obtain ⟨X, hX0', hX0, hX1, hX2⟩ := exists_cutoff_bounds (e := e) hχ hχc
  obtain ⟨c0, C0, hc0, hC0, hΓ⟩ := exists_gaussian_le (e := e) hK hGKcont fun y hy ↦ hpos y (hKU hy)
  set N : ℝ := ∑ k, ‖LinearMap.toContinuousLinearMap (e.coord k)‖ with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set M : ℝ := 1 + La + Ma + Mb + MA + N + X
  have hM1 : 1 ≤ M := by linarith
  set K0 : ℝ := (5 * (n : ℝ) ^ 2 + 2 * n + 1) * M ^ 6 with hK0
  have hK00 : 0 < K0 := by positivity
  have : 0 < min 1 (c0 / 4) := lt_min one_pos (by positivity)
  refine ⟨c0 / 2, K0 * C0 * (4 / min 1 (c0 / 4) ^ 2), by positivity, by positivity,
    fun y hy s hs hs1 x hx ↦ ?_⟩
  have hyU := hKU hy
  refine (abs_heat_diff_le (M := M) (hsym y hyU)
    (isUnit_iff_ne_zero.2 (hpos y hyU).det_pos.ne') hχ hs hs1 x y hM1
    (by rw [← hN]; linarith)
    (fun i j ↦ (hMA (i, j) y hy).trans (by linarith))
    (fun i j ↦ (hMa i j x hx).trans (by linarith))
    (fun i j ↦ (hLa i j x hx y hyU).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
    (fun j ↦ (hMb j x hx).trans (by linarith))
    ((hX0 _).trans (by linarith))
    (fun j ↦ (hX1 _ j).trans (by linarith))
    (fun i j ↦ (hX2 _ i j).trans (by linarith))).trans ?_
  rw [← hK0]
  exact weighted_gaussian_le n hc0 hC0.le hK00.le hs (norm_nonneg _) (hΓ y hy s hs _)

end BL
