/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Sphere.Geodesic

/-!
# Polynomials on the sphere and rotations (M04)

This file gives the basic properties of the spaces `Π_L`, among them that a polynomial of degree at
most `L` in `⟨u, z⟩` belongs to `Π_L` (`HarmonicEnsemble.exists_zonal_mem_polySpace`), and the
rotations `HarmonicEnsemble.rot` of the plane of an orthonormal pair `(a, b)`. The derivative of a
polynomial of degree `≤ L` along these rotations is again a polynomial of degree `≤ L` on the
sphere, `HarmonicEnsemble.rotDeriv`. This replaces covariant derivatives.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped Polynomial
open scoped ENNReal NNReal

namespace HarmonicEnsemble

variable {d : ℕ}

/-- Points of `ℝ^{d+1}`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin (d + 1))

/-! ### The spaces `Π_L` -/

/-- The value of `evalSph d q` at `u` is the value of `q` at the coordinates of `u`. -/
theorem evalSph_apply (q : MvPolynomial (Fin (d + 1)) ℂ) (u : Sph d) :
    evalSph d q u = MvPolynomial.eval (fun i ↦ (((u : 𝔼 d) i : ℝ) : ℂ)) q := by
  have h : (ContinuousMap.evalAlgHom ℂ ℂ u).comp (evalSph d) =
      MvPolynomial.aeval fun i ↦ (((u : 𝔼 d) i : ℝ) : ℂ) :=
    MvPolynomial.algHom_ext fun i ↦ by simp [evalSph, coord]
  exact congr($h q)

/-- `Q ∈ Π_L` if and only if `Q` is the restriction of a polynomial of total degree at most `L`. -/
theorem mem_polySpace {L : ℕ} {Q : C(Sph d, ℂ)} :
    Q ∈ polySpace d L ↔
      ∃ q : MvPolynomial (Fin (d + 1)) ℂ, q.totalDegree ≤ L ∧ evalSph d q = Q := by
  simp [polySpace, Submodule.mem_map, MvPolynomial.mem_restrictTotalDegree]

/-- The spaces `Π_L` increase with `L`. -/
theorem polySpace_mono {L M : ℕ} (h : L ≤ M) : polySpace d L ≤ polySpace d M := by
  intro Q hQ
  obtain ⟨q, hq, rfl⟩ := mem_polySpace.1 hQ
  exact mem_polySpace.2 ⟨q, hq.trans h, rfl⟩

/-- The constant function `1` belongs to every `Π_L`. -/
theorem one_mem_polySpace (L : ℕ) : (1 : C(Sph d, ℂ)) ∈ polySpace d L :=
  mem_polySpace.2 ⟨1, by simp, map_one _⟩

/-- The elements of `Π_0` are the constants. -/
theorem exists_eq_const_of_mem_polySpace_zero {Q : C(Sph d, ℂ)} (hQ : Q ∈ polySpace d 0) :
    ∃ c : ℂ, ∀ u, Q u = c := by
  obtain ⟨q, hq, rfl⟩ := mem_polySpace.1 hQ
  have h := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hq)
  refine ⟨q.coeff 0, fun u ↦ ?_⟩
  rw [evalSph_apply]
  conv_lhs => rw [h]
  rw [MvPolynomial.eval_C]

/-- A polynomial in `⟨u, z⟩` is an element of `Π_L`. -/
theorem exists_zonal_mem_polySpace (z : Sph d) {L : ℕ} {g : ℝ[X]} (hg : g.natDegree ≤ L) :
    ∃ Q ∈ polySpace d L, ∀ u : Sph d,
      Q u = ((g.eval (inner ℝ (u : 𝔼 d) (z : 𝔼 d)) : ℝ) : ℂ) := by
  set l : MvPolynomial (Fin (d + 1)) ℂ :=
    ∑ i, MvPolynomial.C (((z : 𝔼 d) i : ℝ) : ℂ) * MvPolynomial.X i with hl
  have hldeg : l.totalDegree ≤ 1 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  refine ⟨evalSph d (Polynomial.aeval l (g.map Complex.ofRealHom)),
    mem_polySpace.2 ⟨_, ?_, rfl⟩, fun u ↦ ?_⟩
  · rw [Polynomial.aeval_eq_sum_range]
    refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    rw [Finset.mem_range, Polynomial.natDegree_map] at hk
    exact (Nat.mul_le_mul_left k hldeg).trans (by omega)
  · have hlu : MvPolynomial.eval (fun i ↦ (((u : 𝔼 d) i : ℝ) : ℂ)) l =
        ((inner ℝ (u : 𝔼 d) (z : 𝔼 d) : ℝ) : ℂ) := by
      simp [hl, PiLp.inner_apply]
    rw [evalSph_apply, ← MvPolynomial.coe_aeval_eq_eval]
    change (MvPolynomial.aeval fun i ↦ (((u : 𝔼 d) i : ℝ) : ℂ))
      (Polynomial.aeval l (g.map Complex.ofRealHom)) = _
    rw [← Polynomial.aeval_algHom_apply]
    change Polynomial.aeval (MvPolynomial.eval (fun i ↦ (((u : 𝔼 d) i : ℝ) : ℂ)) l)
      (g.map Complex.ofRealHom) = _
    rw [hlu, Polynomial.coe_aeval_eq_eval]
    exact Polynomial.eval_map_apply (f := Complex.ofRealHom) _

/-! ### Rotations in a plane -/

/-- The vector `x` after a rotation by the angle `t` in the plane of `a` and `b`, from `a` towards
`b`. -/
def rotVec (a b : 𝔼 d) (t : ℝ) (x : 𝔼 d) : 𝔼 d :=
  x + Real.sin t • (inner ℝ x a • b - inner ℝ x b • a) +
    (Real.cos t - 1) • (inner ℝ x a • a + inner ℝ x b • b)

/-- A rotation only changes the components along `a` and `b`. -/
private theorem rotVec_eq (a b : 𝔼 d) (t : ℝ) (x : 𝔼 d) :
    rotVec a b t x =
      x + ((Real.cos t - 1) * inner ℝ x a - Real.sin t * inner ℝ x b) • a +
        (Real.sin t * inner ℝ x a + (Real.cos t - 1) * inner ℝ x b) • b := by
  rw [rotVec]
  module

/-- The component along `a` of the rotated vector. -/
private theorem inner_rotVec_left {a b : 𝔼 d} (h : IsONPair a b) (t : ℝ) (x : 𝔼 d) :
    inner ℝ (rotVec a b t x) a = Real.cos t * inner ℝ x a - Real.sin t * inner ℝ x b := by
  have hba : inner ℝ b a = 0 := by rw [real_inner_comm]; exact h.inner_eq_zero
  rw [rotVec_eq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hba,
    real_inner_self_eq_norm_sq, h.norm_left]
  ring

/-- The component along `b` of the rotated vector. -/
private theorem inner_rotVec_right {a b : 𝔼 d} (h : IsONPair a b) (t : ℝ) (x : 𝔼 d) :
    inner ℝ (rotVec a b t x) b = Real.sin t * inner ℝ x a + Real.cos t * inner ℝ x b := by
  rw [rotVec_eq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    h.inner_eq_zero, real_inner_self_eq_norm_sq, h.norm_right]
  ring

/-- The square of the norm of a vector of the plane of `a` and `b`. -/
private theorem norm_sq_smul_add_smul {a b : 𝔼 d} (h : IsONPair a b) (p q : ℝ) :
    ‖p • a + q • b‖ ^ 2 = p ^ 2 + q ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    h.inner_eq_zero, h.norm_left, h.norm_right]
  simp

/-- A rotation in the plane of an orthonormal pair preserves the norm. -/
theorem norm_rotVec {a b : 𝔼 d} (h : IsONPair a b) (t : ℝ) (x : 𝔼 d) :
    ‖rotVec a b t x‖ = ‖x‖ := by
  have hsq : ‖rotVec a b t x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [rotVec_eq, add_assoc, norm_add_sq_real, norm_sq_smul_add_smul h, inner_add_right,
      real_inner_smul_right, real_inner_smul_right]
    linear_combination (inner ℝ x a ^ 2 + inner ℝ x b ^ 2) * Real.sin_sq_add_cos_sq t
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- The rotation by the angle `t` in the plane of `a` and `b`, on the sphere. -/
def rot {a b : 𝔼 d} (h : IsONPair a b) (t : ℝ) (x : Sph d) : Sph d :=
  ⟨rotVec a b t x, by simp [norm_rotVec h]⟩

/-- The rotation by the angle `0` is the identity. -/
theorem rot_zero {a b : 𝔼 d} (h : IsONPair a b) (x : Sph d) : rot h 0 x = x :=
  Subtype.ext (by simp [rot, rotVec])

/-! ### Derivatives along rotations -/

/-- The angular derivative `X_i ∂_j - X_j ∂_i`. -/
def angDeriv (i j : Fin (d + 1)) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    MvPolynomial (Fin (d + 1)) ℂ :=
  .X i * MvPolynomial.pderiv j q - .X j * MvPolynomial.pderiv i q

/-- The derivative along the rotations in the plane of `a` and `b`:
`∑_{i,j} a_i b_j (X_i ∂_j - X_j ∂_i)`. -/
def rotDeriv (a b : 𝔼 d) (q : MvPolynomial (Fin (d + 1)) ℂ) : MvPolynomial (Fin (d + 1)) ℂ :=
  ∑ i, ∑ j, .C ((a i * b j : ℝ) : ℂ) * angDeriv i j q

/-- For `i ≠ j` the angular derivative belongs to a pair of vectors of the canonical basis. -/
theorem isONPair_single {i j : Fin (d + 1)} (hij : i ≠ j) :
    IsONPair (EuclideanSpace.single i (1 : ℝ) : 𝔼 d) (EuclideanSpace.single j 1) :=
  ⟨by simp, by simp, by simp [EuclideanSpace.inner_single_left, hij]⟩

/-- For two vectors of the canonical basis the derivative along the rotations is the angular
derivative. -/
theorem rotDeriv_single (i j : Fin (d + 1)) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    rotDeriv (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) q = angDeriv i j q := by
  rw [rotDeriv, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- The chain rule for a polynomial along a curve. -/
private theorem hasDerivAt_eval_curve {γ : Fin (d + 1) → ℝ → ℂ} {γ' : Fin (d + 1) → ℂ} {t : ℝ}
    (hγ : ∀ k, HasDerivAt (γ k) (γ' k) t) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    HasDerivAt (fun s ↦ MvPolynomial.eval (fun k ↦ γ k s) q)
      (∑ k, γ' k * MvPolynomial.eval (fun k ↦ γ k t) (MvPolynomial.pderiv k q)) t := by
  induction q using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const t c
  | add p q hp hq =>
    simpa only [map_add, mul_add, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine (hp.fun_mul (hγ i)).congr_deriv ?_
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
      MvPolynomial.eval_X, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro k _ hk
      simp [Ne.symm hk]
    · simp

/-- The derivative of a rotation. -/
private theorem hasDerivAt_rotVec {a b : 𝔼 d} (h : IsONPair a b) (x : 𝔼 d) (t : ℝ) :
    HasDerivAt (fun s ↦ rotVec a b s x)
      (inner ℝ (rotVec a b t x) a • b - inner ℝ (rotVec a b t x) b • a) t := by
  have h1 := ((Real.hasDerivAt_sin t).smul_const
    (inner ℝ x a • b - inner ℝ x b • a)).const_add x
  have h2 := ((Real.hasDerivAt_cos t).sub_const 1).smul_const (inner ℝ x a • a + inner ℝ x b • b)
  refine (h1.fun_add h2).congr_deriv ?_
  rw [inner_rotVec_left h, inner_rotVec_right h]
  module

/-- `rotDeriv`, evaluated at a point, is the directional derivative along the rotation. -/
private theorem eval_rotDeriv (a b y : 𝔼 d) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    MvPolynomial.eval (fun i ↦ ((y i : ℝ) : ℂ)) (rotDeriv a b q) =
      ∑ k, (((inner ℝ y a • b - inner ℝ y b • a) k : ℝ) : ℂ) *
        MvPolynomial.eval (fun i ↦ ((y i : ℝ) : ℂ)) (MvPolynomial.pderiv k q) := by
  set D := fun k ↦ MvPolynomial.eval (fun i ↦ ((y i : ℝ) : ℂ)) (MvPolynomial.pderiv k q) with hD
  have hinner : ∀ c : 𝔼 d, ((inner ℝ y c : ℝ) : ℂ) = ∑ i, (c i : ℂ) * (y i : ℂ) := by
    intro c
    simp [PiLp.inner_apply]
  have hL : MvPolynomial.eval (fun i ↦ ((y i : ℝ) : ℂ)) (rotDeriv a b q) =
      ∑ i, ∑ j, ((a i : ℂ) * (y i : ℂ) * ((b j : ℂ) * D j) -
        (b j : ℂ) * (y j : ℂ) * ((a i : ℂ) * D i)) := by
    simp only [rotDeriv, angDeriv, map_sum, map_mul, map_sub, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Complex.ofReal_mul, hD]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hR : ∑ k, (((inner ℝ y a • b - inner ℝ y b • a) k : ℝ) : ℂ) * D k =
      (inner ℝ y a : ℂ) * ∑ j, (b j : ℂ) * D j - (inner ℝ y b : ℂ) * ∑ i, (a i : ℂ) * D i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_mul]
    ring
  rw [hL, hR, hinner, hinner, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_comm

/-- The derivative of a polynomial along the rotations of the plane of `a` and `b` is `rotDeriv`. -/
theorem hasDerivAt_evalSph_rot {a b : 𝔼 d} (h : IsONPair a b)
    (q : MvPolynomial (Fin (d + 1)) ℂ) (x : Sph d) (t : ℝ) :
    HasDerivAt (fun s ↦ evalSph d q (rot h s x)) (evalSph d (rotDeriv a b q) (rot h t x)) t := by
  have hγ : ∀ k, HasDerivAt (fun s ↦ ((rotVec a b s x k : ℝ) : ℂ))
      (((inner ℝ (rotVec a b t x) a • b - inner ℝ (rotVec a b t x) b • a) k : ℝ) : ℂ) t :=
    fun k ↦ ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_rotVec h (x : 𝔼 d) t)).ofReal_comp
  simp only [evalSph_apply]
  rw [eval_rotDeriv]
  exact hasDerivAt_eval_curve hγ q

end HarmonicEnsemble
