/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Variance
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# A central limit theorem for projection processes

If `f` is bounded and `K` is a projection kernel, the characteristic function of `∑ f(x_i)` is a
determinant, and it is close to the one of a normal variable with the same mean and variance. This
replaces the theorem of Soshnikov that the paper quotes.

## Implementation notes

`‖det (⟨φ_i, e^{itA} φ_j⟩) e^{-itm + t²V/2} - 1‖` is estimated for an orthonormal family
`φ₁, …, φ_n` and a bounded self-adjoint operator `A`. The matrix `B(s) = (⟨φ_i, e^{isA} φ_j⟩)`
satisfies `‖B(s) - 1‖ ≤ s M ≤ 1/2`, so it is inverted directly, and in Jacobi's formula the trace
of `B⁻¹ Â B` is the trace of `Â = (⟨φ_i, A φ_j⟩)`. The exponential of the matrix `Â` appears only in
Duhamel's formula for `Q e^{isA} P` (`norm_offSpan_exp_le`), where `P` is the projection on the span
of the `φ_i` and `Q = 1 - P`. The last step compares `‖ψ - 1‖` with `e^{M V s³} - 1`
(`norm_sub_one_le_of_deriv`), without complex logarithms. Then `A` is the multiplication by `f` on
`L²(μ)`.

## References

M. Levi, J. Marzo, J. Ortega-Cerdà, *Linear statistics of determinantal point processes and norm
representations*; see item 2.9 of `NOTEBOOK.md`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal InnerProductSpace
open ProbabilityTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace LinearStatistics

/-- Jacobi's formula for a matrix whose entries are differentiable functions of a real
variable. -/
theorem hasDerivAt_det {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (A' : Matrix (Fin n) (Fin n) ℂ) (a : ℝ)
    (h : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) a) (hd : IsUnit (A a).det) :
    HasDerivAt (fun t ↦ (A t).det) ((A a).det * ((A a)⁻¹ * A').trace) a := by
  open scoped Matrix.Norms.Operator in
  have h1 : HasDerivAt A A' a := hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ h i j
  have h2 := ((Matrix.hasFDerivAt_det hd).restrictScalars ℝ).comp_hasDerivAt a h1
  exact h2

section Operator

/-! ### Auxiliary estimates -/

/-- The exponential of a real multiple of a skew-adjoint element of a C⋆-algebra is a
contraction. -/
private theorem norm_exp_smul_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [StarRing 𝔸]
    [CStarRing 𝔸] [StarModule ℂ 𝔸] [CompleteSpace 𝔸] {a : 𝔸} (ha : a ∈ skewAdjoint 𝔸) (r : ℝ) :
    ‖NormedSpace.exp (r • a)‖ ≤ 1 := by
  have h : r • a ∈ skewAdjoint 𝔸 := by
    rw [skewAdjoint.mem_iff] at ha ⊢
    rw [← Complex.coe_smul, star_smul, ha, smul_neg, Complex.star_def, Complex.conj_ofReal]
  let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  have hu := NormedSpace.exp_mem_unitary_of_mem_skewAdjoint h
  rcases subsingleton_or_nontrivial 𝔸 with h' | h'
  · rw [Subsingleton.elim (NormedSpace.exp (r • a)) 0, norm_zero]
    exact zero_le_one
  · exact (CStarRing.norm_of_mem_unitary hu).le

/-- The distance to `1` of the exponential of a skew-adjoint element. -/
private theorem norm_exp_smul_sub_one_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [StarRing 𝔸] [CStarRing 𝔸] [StarModule ℂ 𝔸] [CompleteSpace 𝔸] {a : 𝔸}
    (ha : a ∈ skewAdjoint 𝔸) {r : ℝ} (hr : 0 ≤ r) :
    ‖NormedSpace.exp (r • a) - 1‖ ≤ r * ‖a‖ := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (C := ‖a‖) (a := 0) (b := r)
    (f := fun u : ℝ ↦ NormedSpace.exp (u • a))
    (f' := fun u ↦ a * NormedSpace.exp (u • a))
    (fun u _ ↦ (hasDerivAt_exp_smul_const' (𝕂 := ℝ) a u).hasDerivWithinAt)
    (fun u _ ↦ (norm_mul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_exp_smul_le ha u))) r (right_mem_Icc.2 hr)
  simpa [mul_comm] using h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}

/-- Pythagoras' theorem for the orthogonal projection on the span of an orthonormal family. -/
private theorem norm_sub_sum_inner_smul_sq {φ : Fin n → H} (hφ : Orthonormal ℂ φ) (v : H) :
    ‖v - ∑ k, ⟪φ k, v⟫_ℂ • φ k‖ ^ 2 = ‖v‖ ^ 2 - ∑ k, ‖⟪φ k, v⟫_ℂ‖ ^ 2 := by
  set p := ∑ k, ⟪φ k, v⟫_ℂ • φ k with hp
  have h1 : ⟪p, p⟫_ℂ = ((∑ k, ‖⟪φ k, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hp, hφ.inner_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.conj_mul]; norm_cast
  have h2 : ⟪v, p⟫_ℂ = ((∑ k, ‖⟪φ k, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hp, inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, ← inner_conj_symm v (φ i), RCLike.mul_conj]
    norm_cast
  rw [@norm_sub_sq ℂ, h2, @norm_sq_eq_re_inner ℂ _ _ _ _ p, h1]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  ring

omit [InnerProductSpace ℂ H] in
/-- A componentwise bound for the norm of a tuple of vectors. -/
private theorem norm_toLp_le_of_le {f g : Fin n → H} (h : ∀ j, ‖f j‖ ≤ ‖g j‖) :
    ‖WithLp.toLp 2 f‖ ≤ ‖WithLp.toLp 2 g‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h j) 2

/-- A matrix acts on tuples of vectors with its operator norm. -/
private theorem sum_norm_sq_sum_smul_le (Z : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → H) :
    ∑ j, ‖∑ l, Z l j • y l‖ ^ 2 ≤ ‖Z‖ ^ 2 * ∑ l, ‖y l‖ ^ 2 := by
  let S := Submodule.span ℂ (range y)
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (finite_range y)
  let b := stdOrthonormalBasis ℂ S
  let y' : Fin n → S := fun l ↦ ⟨y l, Submodule.subset_span (mem_range_self l)⟩
  have hn (v : S) : ‖(v : H)‖ ^ 2 = ∑ a, ‖⟪b a, v⟫_ℂ‖ ^ 2 := by
    rw [b.sum_sq_norm_inner_right v, Submodule.norm_coe]
  have h1 (j : Fin n) : ‖∑ l, Z l j • y l‖ ^ 2 =
      ∑ a, ‖∑ l, Z l j * ⟪b a, y' l⟫_ℂ‖ ^ 2 := by
    have := hn (∑ l, Z l j • y' l)
    simp only [inner_sum, inner_smul_right] at this
    rw [← this]
    simp [y']
  have h2 (l : Fin n) : ‖y l‖ ^ 2 = ∑ a, ‖⟪b a, y' l⟫_ℂ‖ ^ 2 := hn (y' l)
  simp_rw [h1, h2]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun l a ↦ ‖⟪b a, y' l⟫_ℂ‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  set c : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun l ↦ conj ⟪b a, y' l⟫_ℂ with hc
  have h := Matrix.l2_opNorm_mulVec Z.conjTranspose c
  rw [Matrix.l2_opNorm_conjTranspose] at h
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h'
  have e1 (j : Fin n) : (Z.conjTranspose.mulVec c.ofLp) j =
      conj (∑ l, Z l j * ⟪b a, y' l⟫_ℂ) := by
    simp [Matrix.mulVec, dotProduct, hc, map_sum]
  simp_rw [e1] at h'
  simpa only [hc, PiLp.toLp_apply, RCLike.norm_conj] using h'

/-- `sum_norm_sq_sum_smul_le` in terms of the norm of `PiLp 2`. -/
private theorem norm_toLp_sum_smul_le (Z : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → H) :
    ‖WithLp.toLp 2 fun j ↦ ∑ l, Z l j • y l‖ ≤ ‖Z‖ * ‖WithLp.toLp 2 y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact sum_norm_sq_sum_smul_le Z y

/-- The matrix `(⟨φ_i, T φ_j⟩)` of the compression of `T` to the span of the family `φ`. -/
private def compression (φ : Fin n → H) (T : H →L[ℂ] H) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ ⟪φ i, T (φ j)⟫_ℂ

/-- Compression does not increase the norm. -/
private theorem norm_compression_le {φ : Fin n → H} (hφ : Orthonormal ℂ φ) (T : H →L[ℂ] H) :
    ‖compression φ T‖ ≤ ‖T‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  set v : H := ∑ j, x j • φ j with hv
  have hvx : ‖v‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, hv, @norm_sq_eq_re_inner ℂ, hφ.inner_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.conj_mul]; norm_cast
  refine le_trans ?_ (hvx ▸ T.le_opNorm v)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ ↦ ?_)
    (hφ.sum_inner_products_le (T v) (s := Finset.univ))
  congr 2
  simp [compression, hv, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, inner_sum,
    inner_smul_right, mul_comm]

/-- `|tr (Z C)| ≤ ‖Z‖ ‖y‖ ‖w‖` for `C = (⟨y_i, w_j⟩)`. -/
private theorem norm_trace_mul_inner_le (Z : Matrix (Fin n) (Fin n) ℂ) (y w : Fin n → H) :
    ‖(Z * Matrix.of fun i j ↦ ⟪y i, w j⟫_ℂ).trace‖ ≤
      ‖Z‖ * √(∑ i, ‖y i‖ ^ 2) * √(∑ i, ‖w i‖ ^ 2) := by
  have h : (Z * Matrix.of fun i j ↦ ⟪y i, w j⟫_ℂ).trace = ∑ j, ⟪y j, ∑ i, Z i j • w i⟫_ℂ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, inner_sum,
      inner_smul_right]
    exact Finset.sum_comm
  have h2 : √(∑ j, ‖∑ i, Z i j • w i‖ ^ 2) ≤ ‖Z‖ * √(∑ i, ‖w i‖ ^ 2) := by
    refine (Real.sqrt_le_sqrt (sum_norm_sq_sum_smul_le Z w)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rw [h]
  calc _ ≤ ∑ j, ‖y j‖ * ‖∑ i, Z i j • w i‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_inner_le_norm _ _)
    _ ≤ √(∑ i, ‖y i‖ ^ 2) * √(∑ j, ‖∑ i, Z i j • w i‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √(∑ i, ‖y i‖ ^ 2) * (‖Z‖ * √(∑ i, ‖w i‖ ^ 2)) := by gcongr
    _ = _ := by ring

/-- If `‖ψ'‖ ≤ 3 c s² ‖ψ‖` and `ψ 0 = 1`, then `‖ψ t - 1‖ ≤ e^{c t³} - 1`. -/
private theorem norm_sub_one_le_of_deriv {ψ η : ℝ → ℂ} {c t : ℝ} (ht : 0 ≤ t)
    (h0 : ψ 0 = 1) (hd : ∀ s ∈ Icc 0 t, HasDerivAt ψ (ψ s * η s) s)
    (hη : ∀ s ∈ Icc 0 t, ‖η s‖ ≤ 3 * c * s ^ 2) :
    ‖ψ t - 1‖ ≤ Real.exp (c * t ^ 3) - 1 := by
  have key : ∀ ε > (0 : ℝ), ‖ψ t - 1‖ ≤ (1 + ε) * Real.exp (c * t ^ 3 + ε * t) - 1 := by
    intro ε hε
    have hB (s : ℝ) : HasDerivAt (fun s ↦ (1 + ε) * Real.exp (c * s ^ 3 + ε * s) - 1)
        ((1 + ε) * (Real.exp (c * s ^ 3 + ε * s) * (c * (3 * s ^ 2) + ε))) s := by
      have h1 : HasDerivAt (fun s ↦ c * s ^ 3 + ε * s) (c * (3 * s ^ 2) + ε) s := by
        simpa using ((hasDerivAt_pow 3 s).const_mul c).fun_add ((hasDerivAt_id s).const_mul ε)
      exact (h1.exp.const_mul (1 + ε)).sub_const 1
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary (f := fun s ↦ ψ s - 1)
      (f' := fun s ↦ ψ s * η s) (a := 0) (b := t)
      (fun s hs ↦ ((hd s hs).continuousAt.sub continuousAt_const).continuousWithinAt)
      (fun s hs ↦ ((hd s (Ico_subset_Icc_self hs)).sub_const 1).hasDerivWithinAt)
      (by simp [h0, hε.le]) hB (fun s hs heq ↦ ?_) (right_mem_Icc.2 ht)
    have hψ : ‖ψ s‖ ≤ (1 + ε) * Real.exp (c * s ^ 3 + ε * s) := by
      have := norm_le_norm_sub_add (ψ s) 1
      rw [heq, norm_one] at this
      linarith
    have hpos : 0 < (1 + ε) * Real.exp (c * s ^ 3 + ε * s) := by positivity
    calc ‖ψ s * η s‖ ≤ (1 + ε) * Real.exp (c * s ^ 3 + ε * s) * (3 * c * s ^ 2) := by
          rw [norm_mul]
          exact mul_le_mul hψ (hη s (Ico_subset_Icc_self hs)) (norm_nonneg _) hpos.le
      _ < (1 + ε) * Real.exp (c * s ^ 3 + ε * s) * (c * (3 * s ^ 2) + ε) :=
          mul_lt_mul_of_pos_left (by linarith) hpos
      _ = _ := by ring
  have hlim : Tendsto (fun ε : ℝ ↦ (1 + ε) * Real.exp (c * t ^ 3 + ε * t) - 1) (𝓝[>] 0)
      (𝓝 (Real.exp (c * t ^ 3) - 1)) := by
    have hcont : Continuous fun ε : ℝ ↦ (1 + ε) * Real.exp (c * t ^ 3 + ε * t) - 1 := by
      fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

/-- The component of `v` orthogonal to the span of the orthonormal family `φ`. -/
private def offSpan (φ : Fin n → H) (v : H) : H := v - ∑ k, ⟪φ k, v⟫_ℂ • φ k

private theorem inner_offSpan {φ : Fin n → H} (hφ : Orthonormal ℂ φ) (v : H) (k : Fin n) :
    ⟪φ k, offSpan φ v⟫_ℂ = 0 := by
  simp only [offSpan, inner_sub_right, hφ.inner_right_fintype, sub_self]

private theorem norm_offSpan_le {φ : Fin n → H} (hφ : Orthonormal ℂ φ) (v : H) :
    ‖offSpan φ v‖ ≤ ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [offSpan, norm_sub_sum_inner_smul_sq hφ]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private theorem offSpan_add (φ : Fin n → H) (u v : H) :
    offSpan φ (u + v) = offSpan φ u + offSpan φ v := by
  simp only [offSpan, inner_add_right, add_smul, Finset.sum_add_distrib]
  abel

private theorem offSpan_sub (φ : Fin n → H) (u v : H) :
    offSpan φ (u - v) = offSpan φ u - offSpan φ v := by
  simp only [offSpan, inner_sub_right, sub_smul, Finset.sum_sub_distrib]
  abel

private theorem offSpan_smul (φ : Fin n → H) (c : ℂ) (v : H) :
    offSpan φ (c • v) = c • offSpan φ v := by
  simp only [offSpan, inner_smul_right, smul_sub, Finset.smul_sum, smul_smul]

private theorem offSpan_sum_smul {φ : Fin n → H} (hφ : Orthonormal ℂ φ) (c : Fin n → ℂ) :
    offSpan φ (∑ l, c l • φ l) = 0 := by
  simp only [offSpan, hφ.inner_right_fintype, sub_self]

private theorem offSpan_offSpan {φ : Fin n → H} (hφ : Orthonormal ℂ φ) (v : H) :
    offSpan φ (offSpan φ v) = offSpan φ v := by
  have h0 : ∑ k, ⟪φ k, offSpan φ v⟫_ℂ • φ k = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [inner_offSpan hφ, zero_smul]
  conv_lhs => rw [offSpan, h0, sub_zero]

/-- The compression of a self-adjoint operator is a Hermitian matrix. -/
private theorem isSelfAdjoint_compression [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (φ : Fin n → H) : IsSelfAdjoint (compression φ A) := by
  have h (x y : H) : ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := hA.isSymmetric x y
  ext i j
  simp only [compression, Matrix.star_apply, Matrix.of_apply, RCLike.star_def, inner_conj_symm, h]

/-- The derivative in `r` of `e^{(s-r)a} e^{r P a P} φ_j`, for `a = iA`. -/
private theorem hasDerivAt_duhamel [CompleteSpace H] (A : H →L[ℂ] H) (φ : Fin n → H) (s r : ℝ)
    (j : Fin n) :
    HasDerivAt
      (fun r : ℝ ↦ NormedSpace.exp ((s - r) • (Complex.I • A))
        (∑ l, NormedSpace.exp (r • (Complex.I • compression φ A)) l j • φ l))
      (-(Complex.I • NormedSpace.exp ((s - r) • (Complex.I • A))
        (∑ l, NormedSpace.exp (r • (Complex.I • compression φ A)) l j • offSpan φ (A (φ l)))))
      r := by
  set a : H →L[ℂ] H := Complex.I • A with ha_def
  set b : Matrix (Fin n) (Fin n) ℂ := Complex.I • compression φ A with hb_def
  set E : ℝ → H →L[ℂ] H := fun s ↦ NormedSpace.exp (s • a)
  set G : ℝ → Matrix (Fin n) (Fin n) ℂ := fun r ↦ NormedSpace.exp (r • b)
  change HasDerivAt (fun r ↦ E (s - r) (∑ l, G r l j • φ l))
    (-(Complex.I • E (s - r) (∑ l, G r l j • offSpan φ (A (φ l))))) r
  have hGd (l : Fin n) : HasDerivAt (fun r ↦ G r l j) ((b * G r) l j) r :=
    ((Matrix.entryLinearMap ℝ ℂ l j).toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt r
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) b r)
  have hEd : HasDerivAt (fun r ↦ (E (s - r)).restrictScalars ℝ)
      ((-(E (s - r) * a)).restrictScalars ℝ) r := by
    have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) a (s - r)).scomp r
      ((hasDerivAt_id r).const_sub s)
    rw [neg_one_smul] at h
    exact (ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ).hasFDerivAt.comp_hasDerivAt r h
  have hv : HasDerivAt (fun r ↦ ∑ l, G r l j • φ l) (∑ l, (b * G r) l j • φ l) r :=
    HasDerivAt.fun_sum fun l _ ↦ (hGd l).smul_const (φ l)
  refine (hEd.clm_apply hv).congr_deriv ?_
  have h1 : ∑ l, (b * G r) l j • φ l =
      Complex.I • ∑ k, G r k j • ∑ l, ⟪φ l, A (φ k)⟫_ℂ • φ l := by
    simp only [hb_def, compression, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply,
      smul_eq_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      congr 1; ring
  have h2 : ∑ l, G r l j • offSpan φ (A (φ l)) = (∑ k, G r k j • A (φ k)) -
      ∑ k, G r k j • ∑ l, ⟪φ l, A (φ k)⟫_ℂ • φ l := by
    simp only [offSpan, smul_sub, Finset.sum_sub_distrib]
  have h3 : a (∑ l, G r l j • φ l) = Complex.I • ∑ k, G r k j • A (φ k) := by
    simp only [ha_def, _root_.smul_apply, map_sum, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
  change -(E (s - r) (a (∑ l, G r l j • φ l))) + E (s - r) (∑ l, (b * G r) l j • φ l) = _
  rw [h1, h2, h3, map_smul, map_smul, map_sub, smul_sub]
  abel

/-- If the contraction `e` is within `α` of `1` and the matrix `Z` within `β` of `1`, then
`-i e (Z y) + i y` has norm at most `(β + α) ‖y‖`. -/
private theorem norm_neg_I_smul_add_le {e : H →L[ℂ] H} (he : ∀ v, ‖e v‖ ≤ ‖v‖)
    {Z : Matrix (Fin n) (Fin n) ℂ} {α β : ℝ} (hα : ‖e - 1‖ ≤ α) (hβ : ‖Z - 1‖ ≤ β)
    (y : Fin n → H) :
    ‖(WithLp.toLp 2 fun j ↦ -(Complex.I • e (∑ l, Z l j • y l))) + Complex.I • WithLp.toLp 2 y‖ ≤
      (β + α) * ‖WithLp.toLp 2 y‖ := by
  have hα0 : 0 ≤ α := (norm_nonneg _).trans hα
  set z : Fin n → H := fun j ↦ ∑ l, Z l j • y l with hz
  change ‖(WithLp.toLp 2 fun j ↦ -(Complex.I • e (z j))) + Complex.I • WithLp.toLp 2 y‖ ≤ _
  have h1 : (WithLp.toLp 2 fun j ↦ -(Complex.I • e (z j))) + Complex.I • WithLp.toLp 2 y =
      -(Complex.I • (WithLp.toLp 2 (fun j ↦ e (z j - y j)) +
        WithLp.toLp 2 (fun j ↦ (e - 1) (y j)))) := by
    refine PiLp.ext fun j ↦ ?_
    have h5 : (e - 1) (y j) = e (y j) - y j := rfl
    change -(Complex.I • e (z j)) + Complex.I • y j =
      -(Complex.I • (e (z j - y j) + (e - 1) (y j)))
    rw [h5, map_sub, sub_add_sub_cancel, smul_sub]
    module
  have h2 : ‖WithLp.toLp 2 (fun j ↦ e (z j - y j))‖ ≤ β * ‖WithLp.toLp 2 y‖ := by
    have h3 : (fun j ↦ z j - y j) = fun j ↦ ∑ l, (Z - 1) l j • y l := by
      funext j
      simp [hz, Matrix.sub_apply, Matrix.one_apply, sub_smul, ite_smul]
    calc _ ≤ ‖WithLp.toLp 2 (fun j ↦ z j - y j)‖ := norm_toLp_le_of_le fun j ↦ he _
      _ ≤ ‖Z - 1‖ * ‖WithLp.toLp 2 y‖ := h3 ▸ norm_toLp_sum_smul_le _ _
      _ ≤ β * ‖WithLp.toLp 2 y‖ := by gcongr
  have h4 : ‖WithLp.toLp 2 (fun j ↦ (e - 1) (y j))‖ ≤ α * ‖WithLp.toLp 2 y‖ := by
    calc _ ≤ ‖α • WithLp.toLp 2 y‖ := by
          rw [← WithLp.toLp_smul]
          refine norm_toLp_le_of_le fun j ↦ ?_
          refine ((e - 1).le_of_opNorm_le hα _).trans_eq ?_
          rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hα0]
      _ = _ := by rw [norm_smul, Real.norm_of_nonneg hα0]
  rw [h1, norm_neg, norm_smul, Complex.norm_I, one_mul]
  exact (norm_add_le _ _).trans ((add_le_add h2 h4).trans_eq (by ring))

/-- Duhamel's formula for `w_j = Q e^{isA} φ_j`: the Hilbert-Schmidt norm of `w` is at most
`s √V`, and `w` is within `s² M √V` of `i s Q A P`. -/
private theorem norm_offSpan_exp_le [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {M : ℝ} (hM : ‖A‖ ≤ M) {φ : Fin n → H} (hφ : Orthonormal ℂ φ) {s : ℝ} (hs : 0 ≤ s) :
    ‖WithLp.toLp 2 fun j ↦ offSpan φ (NormedSpace.exp (s • (Complex.I • A)) (φ j))‖ ≤
        s * ‖WithLp.toLp 2 fun i ↦ offSpan φ (A (φ i))‖ ∧
      ‖(WithLp.toLp 2 fun j ↦ offSpan φ (NormedSpace.exp (s • (Complex.I • A)) (φ j))) -
          ((s : ℂ) * Complex.I) • WithLp.toLp 2 fun i ↦ offSpan φ (A (φ i))‖ ≤
        s ^ 2 * M * ‖WithLp.toLp 2 fun i ↦ offSpan φ (A (φ i))‖ := by
  set a : H →L[ℂ] H := Complex.I • A with ha_def
  have ha : a ∈ skewAdjoint (H →L[ℂ] H) := hA.I_smul_mem_skewAdjoint
  have haM : ‖a‖ ≤ M := by rwa [ha_def, norm_smul, Complex.norm_I, one_mul]
  set E : ℝ → H →L[ℂ] H := fun s ↦ NormedSpace.exp (s • a) with hE
  set b : Matrix (Fin n) (Fin n) ℂ := Complex.I • compression φ A with hb_def
  have hb : b ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℂ) :=
    (isSelfAdjoint_compression hA φ).I_smul_mem_skewAdjoint
  have hbM : ‖b‖ ≤ M := by
    rw [hb_def, norm_smul, Complex.norm_I, one_mul]
    exact (norm_compression_le hφ A).trans hM
  set G : ℝ → Matrix (Fin n) (Fin n) ℂ := fun r ↦ NormedSpace.exp (r • b) with hG
  set Y : Fin n → H := fun i ↦ offSpan φ (A (φ i))
  set Yv : PiLp 2 (fun _ : Fin n ↦ H) := WithLp.toLp 2 Y
  set σ := ‖Yv‖
  set w : Fin n → H := fun j ↦ offSpan φ (E s (φ j))
  change ‖WithLp.toLp 2 w‖ ≤ s * σ ∧
    ‖WithLp.toLp 2 w - ((s : ℂ) * Complex.I) • Yv‖ ≤ s ^ 2 * M * σ
  set u : ℝ → PiLp 2 (fun _ : Fin n ↦ H) := fun r ↦
    WithLp.toLp 2 fun j ↦ E (s - r) (∑ l, G r l j • φ l) with hu
  set u' : ℝ → PiLp 2 (fun _ : Fin n ↦ H) := fun r ↦
    WithLp.toLp 2 fun j ↦ -(Complex.I • E (s - r) (∑ l, G r l j • Y l))
  have hud (r : ℝ) : HasDerivAt u (u' r) r :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n ↦ H).symm.hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_pi.2 (hasDerivAt_duhamel A φ s r))
  have hG0 : G 0 = 1 := by simp only [hG, zero_smul, NormedSpace.exp_zero]
  have hE0 : E 0 = 1 := by simp only [hE, zero_smul, NormedSpace.exp_zero]
  have hu0 (j : Fin n) : u 0 j = E s (φ j) := by
    simp [hu, hG0, Matrix.one_apply, ite_smul]
  have hus (j : Fin n) : offSpan φ (u s j) = 0 := by
    simp only [hu, sub_self, hE0]
    exact offSpan_sum_smul hφ _
  have hEle (r : ℝ) (v : H) : ‖E r v‖ ≤ ‖v‖ :=
    ((E r).le_of_opNorm_le (norm_exp_smul_le ha r) v).trans_eq (one_mul _)
  constructor
  · have h := norm_image_sub_le_of_norm_deriv_le_segment' (C := σ) (a := 0) (b := s)
      (f := u) (f' := u') (fun r _ ↦ (hud r).hasDerivWithinAt) (fun r _ ↦ ?_) s
      (right_mem_Icc.2 hs)
    · rw [sub_zero, mul_comm] at h
      refine le_trans ?_ h
      rw [← WithLp.toLp_ofLp 2 (u s - u 0)]
      refine norm_toLp_le_of_le fun j ↦ ?_
      have : w j = -offSpan φ (u s j - u 0 j) := by
          rw [offSpan_sub, hus, zero_sub, neg_neg, hu0]
      rw [this, norm_neg]
      exact norm_offSpan_le hφ _
    · calc ‖u' r‖ ≤ ‖WithLp.toLp 2 fun j ↦ ∑ l, G r l j • Y l‖ := norm_toLp_le_of_le fun j ↦ by
            rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
            exact hEle _ _
        _ ≤ ‖G r‖ * σ := norm_toLp_sum_smul_le _ _
        _ ≤ σ := mul_le_of_le_one_left (norm_nonneg _) (norm_exp_smul_le hb r)
  · have h := norm_image_sub_le_of_norm_deriv_le_segment' (C := s * M * σ) (a := 0) (b := s)
      (f := fun r ↦ u r + r • (Complex.I • Yv)) (f' := fun r ↦ u' r + Complex.I • Yv)
      (fun r _ ↦ ?_) (fun r hr ↦ ?_) s (right_mem_Icc.2 hs)
    · rw [sub_zero, zero_smul, add_zero] at h
      rw [show s ^ 2 * M * σ = s * M * σ * s by ring]
      refine le_trans ?_ h
      rw [← WithLp.toLp_ofLp 2 (_ - u 0), ← WithLp.toLp_ofLp 2 Yv, ← WithLp.toLp_smul,
        ← WithLp.toLp_sub]
      refine norm_toLp_le_of_le fun j ↦ ?_
      have : w j - ((s : ℂ) * Complex.I) • Y j =
          -offSpan φ (u s j + s • (Complex.I • Y j) - u 0 j) := by
        have h' : s • (Complex.I • Y j) = ((s : ℂ) * Complex.I) • Y j := by
          rw [← Complex.coe_smul, smul_smul]
        have hQY : offSpan φ (Y j) = Y j := offSpan_offSpan hφ _
        rw [h', add_sub_right_comm, offSpan_add, offSpan_sub, hus, zero_sub, offSpan_smul,
          hQY, hu0, neg_add, neg_neg, ← sub_eq_add_neg]
      change ‖w j - ((s : ℂ) * Complex.I) • Y j‖ ≤ _
      rw [this, norm_neg]
      exact norm_offSpan_le hφ _
    · have h := (hud r).add ((hasDerivAt_id r).smul_const (Complex.I • Yv))
      rw [one_smul] at h
      exact h.hasDerivWithinAt
    · have hsr : 0 ≤ s - r := sub_nonneg.2 hr.2.le
      refine (norm_neg_I_smul_add_le (hEle _) (α := (s - r) * M) (β := r * M)
        ((norm_exp_smul_sub_one_le ha hsr).trans (by gcongr))
        ((norm_exp_smul_sub_one_le hb hr.1).trans (mul_le_mul_of_nonneg_left hbM hr.1)) Y).trans_eq
        ?_
      ring

/-- The derivative of `B(s) = (⟨φ_i, e^{isA} φ_j⟩)` is `i (Â B(s) + C(s))`, where
`C(s) = (⟨Q A φ_i, Q e^{isA} φ_j⟩)`. -/
private theorem hasDerivAt_compression_exp [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {φ : Fin n → H} (hφ : Orthonormal ℂ φ) (s : ℝ) (i j : Fin n) :
    HasDerivAt (fun s : ℝ ↦ compression φ (NormedSpace.exp (s • (Complex.I • A))) i j)
      ((Complex.I • (compression φ A *
          compression φ (NormedSpace.exp (s • (Complex.I • A))) +
        Matrix.of fun i j ↦ ⟪offSpan φ (A (φ i)),
          offSpan φ (NormedSpace.exp (s • (Complex.I • A)) (φ j))⟫_ℂ)) i j) s := by
  set a : H →L[ℂ] H := Complex.I • A with ha_def
  set E : ℝ → H →L[ℂ] H := fun s ↦ NormedSpace.exp (s • a)
  have hAsym (x y : H) : ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := hA.isSymmetric x y
  set w : ℝ → Fin n → H := fun s j ↦ offSpan φ (E s (φ j)) with hw
  change HasDerivAt (fun s ↦ compression φ (E s) i j)
    ((Complex.I • (compression φ A * compression φ (E s) +
      Matrix.of fun i j ↦ ⟪offSpan φ (A (φ i)), w s j⟫_ℂ)) i j) s
  have h1 : HasDerivAt (fun s ↦ (E s).restrictScalars ℝ) ((a * E s).restrictScalars ℝ) s :=
    (ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) a s)
  have h2 := (((innerSL ℂ (φ i)).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt s
    (h1.clm_apply (hasDerivAt_const s (φ j)))
  refine h2.congr_deriv ?_
  have hdec : E s (φ j) = (∑ k, compression φ (E s) k j • φ k) + w s j := by
    simp only [hw, offSpan, compression, Matrix.of_apply, add_sub_cancel]
  have hQA : ⟪A (φ i), w s j⟫_ℂ = ⟪offSpan φ (A (φ i)), w s j⟫_ℂ := by
    have : ⟪∑ k, ⟪φ k, A (φ i)⟫_ℂ • φ k, w s j⟫_ℂ = 0 := by
      rw [sum_inner]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [inner_smul_left, hw, inner_offSpan hφ, mul_zero]
    conv_rhs => rw [offSpan, inner_sub_left, this, sub_zero]
  change ⟪φ i, a (E s (φ j)) + E s 0⟫_ℂ = _
  rw [map_zero, add_zero, ha_def, _root_.smul_apply, inner_smul_right, ← hAsym,
    hdec, inner_add_right, inner_sum, hQA]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, smul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_right, hAsym, mul_comm]
  rfl

/-- A square matrix within `x ≤ 1/2` of `1` is invertible, and its inverse is within `2x` of `1`. -/
private theorem norm_inv_sub_one_le {B : Matrix (Fin n) (Fin n) ℂ} {x : ℝ} (hB : ‖B - 1‖ ≤ x)
    (hx : x ≤ 1 / 2) : IsUnit B.det ∧ ‖B⁻¹ - 1‖ ≤ 2 * x := by
  have hx0 : 0 ≤ x := (norm_nonneg _).trans hB
  have hu : IsUnit B.det := by
    have := isUnit_one_sub_of_norm_lt_one (x := 1 - B) (by rw [norm_sub_rev]; linarith)
    rw [sub_sub_cancel] at this
    exact (Matrix.isUnit_iff_isUnit_det _).1 this
  refine ⟨hu, ?_⟩
  have h3 : B⁻¹ - 1 = B⁻¹ * (1 - B) := by
    rw [mul_sub, mul_one, Matrix.nonsing_inv_mul _ hu]
  have h4 : ‖B⁻¹ - 1‖ ≤ (‖B⁻¹ - 1‖ + ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) * x := by
    conv_lhs => rw [h3]
    refine (norm_mul_le _ _).trans ?_
    rw [norm_sub_rev (1 : Matrix (Fin n) (Fin n) ℂ) B]
    gcongr
    simpa using norm_add_le (B⁻¹ - 1) 1
  have h5 : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by
    simpa using norm_exp_smul_le (zero_mem (skewAdjoint (Matrix (Fin n) (Fin n) ℂ))) 0
  have h6 := mul_le_mul_of_nonneg_left hx (norm_nonneg (B⁻¹ - 1))
  have h7 := mul_le_mul_of_nonneg_right h5 hx0
  linarith

/-- If `w` is close to `i s y` and `Z` is close to `1`, then `i tr (Z (⟨y_i, w_j⟩))` is close to
`-s ‖y‖²`. -/
private theorem norm_I_mul_trace_add_le {Z : Matrix (Fin n) (Fin n) ℂ} {y w : Fin n → H}
    {s M : ℝ} (hs : 0 ≤ s) (hM : 0 ≤ M) (hZ : ‖Z - 1‖ ≤ 2 * (s * M))
    (hw1 : ‖WithLp.toLp 2 w‖ ≤ s * ‖WithLp.toLp 2 y‖)
    (hw2 : ‖WithLp.toLp 2 w - ((s : ℂ) * Complex.I) • WithLp.toLp 2 y‖ ≤
      s ^ 2 * M * ‖WithLp.toLp 2 y‖) :
    ‖Complex.I * (Z * Matrix.of fun i j ↦ ⟪y i, w j⟫_ℂ).trace +
        (s * ‖WithLp.toLp 2 y‖ ^ 2 : ℝ)‖ ≤ 3 * (M * ‖WithLp.toLp 2 y‖ ^ 2) * s ^ 2 := by
  set C : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ ⟪y i, w j⟫_ℂ
  set Yv : PiLp 2 (fun _ : Fin n ↦ H) := WithLp.toLp 2 y
  set σ := ‖Yv‖ with hσ
  set Δ := WithLp.toLp 2 w - ((s : ℂ) * Complex.I) • Yv with hΔ
  have htr : C.trace = ⟪Yv, Δ⟫_ℂ + (s : ℂ) * Complex.I * (σ ^ 2 : ℝ) := by
    have h1 : C.trace = ⟪Yv, WithLp.toLp 2 w⟫_ℂ := by rw [PiLp.inner_apply]; rfl
    rw [h1, hΔ, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hσ,
      Complex.ofReal_pow]
    exact (sub_add_cancel _ _).symm
  have hη : Complex.I * (Z * C).trace + (s * σ ^ 2 : ℝ) =
      Complex.I * ⟪Yv, Δ⟫_ℂ + Complex.I * ((Z - 1) * C).trace := by
    rw [sub_mul, one_mul, Matrix.trace_sub, htr]
    push_cast
    linear_combination (s : ℂ) * (σ : ℂ) ^ 2 * Complex.I_mul_I
  have h1 : ‖⟪Yv, Δ⟫_ℂ‖ ≤ σ * (s ^ 2 * M * σ) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hw2 (norm_nonneg _))
  have h2 : ‖((Z - 1) * C).trace‖ ≤ 2 * (s * M) * σ * (s * σ) := by
    refine (norm_trace_mul_inner_le _ y w).trans ?_
    rw [← PiLp.norm_eq_of_L2 (WithLp.toLp 2 y), ← PiLp.norm_eq_of_L2 (WithLp.toLp 2 w)]
    have := mul_nonneg hs hM
    gcongr
  rw [hη]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
  exact (add_le_add h1 h2).trans_eq (by ring)

/-- The case `0 ≤ t` of `norm_det_inner_exp_mul_sub_one_le`. -/
private theorem norm_det_inner_exp_sub_one_le_of_nonneg [CompleteSpace H] {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) {M : ℝ} (hM : ‖A‖ ≤ M) {φ : Fin n → H} (hφ : Orthonormal ℂ φ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t * M ≤ 1 / 2) :
    ‖(Matrix.of fun i j ↦ ⟪φ i, NormedSpace.exp (t • (Complex.I • A)) (φ j)⟫_ℂ).det *
        Complex.exp (-(t * Complex.I * ∑ i, ⟪φ i, A (φ i)⟫_ℂ) + (t ^ 2 / 2 *
          ∑ i, ‖A (φ i) - ∑ k, ⟪φ k, A (φ i)⟫_ℂ • φ k‖ ^ 2 : ℝ)) - 1‖ ≤
      Real.exp (4 * M * t ^ 3 * ∑ i, ‖A (φ i) - ∑ k, ⟪φ k, A (φ i)⟫_ℂ • φ k‖ ^ 2) - 1 := by
  have hM0 : 0 ≤ M := (norm_nonneg A).trans hM
  set a : H →L[ℂ] H := Complex.I • A with ha_def
  have ha : a ∈ skewAdjoint (H →L[ℂ] H) := hA.I_smul_mem_skewAdjoint
  have haM : ‖a‖ ≤ M := by rwa [ha_def, norm_smul, Complex.norm_I, one_mul]
  set E : ℝ → H →L[ℂ] H := fun s ↦ NormedSpace.exp (s • a) with hE
  set Ah : Matrix (Fin n) (Fin n) ℂ := compression φ A
  set Y : Fin n → H := fun i ↦ offSpan φ (A (φ i))
  change ‖_ * Complex.exp (_ + (t ^ 2 / 2 * ∑ i, ‖Y i‖ ^ 2 : ℝ)) - 1‖ ≤
    Real.exp (4 * M * t ^ 3 * ∑ i, ‖Y i‖ ^ 2) - 1
  set Yv : PiLp 2 (fun _ : Fin n ↦ H) := WithLp.toLp 2 Y
  have hV : ∑ i, ‖Y i‖ ^ 2 = ‖Yv‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
  rw [hV]
  set σ := ‖Yv‖
  set w : ℝ → Fin n → H := fun s j ↦ offSpan φ (E s (φ j))
  -- the matrix `B(s) = (⟨φ_i, e^{isA} φ_j⟩)`
  set B : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s ↦ compression φ (E s) with hB
  set C : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s ↦ Matrix.of fun i j ↦ ⟪Y i, w s j⟫_ℂ
  have hBd (s : ℝ) (i j : Fin n) :
      HasDerivAt (fun s ↦ B s i j) ((Complex.I • (Ah * B s + C s)) i j) s :=
    hasDerivAt_compression_exp hA hφ s i j
  set m : ℂ := ∑ i, ⟪φ i, A (φ i)⟫_ℂ
  set ψ : ℝ → ℂ := fun s ↦ (B s).det *
    Complex.exp (-(s * Complex.I * m) + (s ^ 2 / 2 * σ ^ 2 : ℝ)) with hψ
  set η : ℝ → ℂ := fun s ↦ Complex.I * ((B s)⁻¹ * C s).trace + (s * σ ^ 2 : ℝ) with hη
  change ‖ψ t - 1‖ ≤ _
  have hBinv (s : ℝ) (hs : s ∈ Icc 0 t) :
      IsUnit (B s).det ∧ ‖(B s)⁻¹ - 1‖ ≤ 2 * (s * M) := by
    refine norm_inv_sub_one_le ?_ ((mul_le_mul_of_nonneg_right hs.2 hM0).trans ht)
    have : B s - 1 = compression φ (E s - 1) := by
      ext i j
      simp [hB, compression, Matrix.one_apply, orthonormal_iff_ite.1 hφ, inner_sub_right]
    rw [this]
    refine (norm_compression_le hφ _).trans ((norm_exp_smul_sub_one_le ha hs.1).trans ?_)
    exact mul_le_mul_of_nonneg_left haM hs.1
  have hψd (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt ψ (ψ s * η s) s := by
    have hBu := (hBinv s hs).1
    have h1 := hasDerivAt_det B _ s (hBd s) hBu
    have h2 : HasDerivAt (fun s : ℝ ↦ -((s : ℂ) * Complex.I * m) + (s ^ 2 / 2 * σ ^ 2 : ℝ))
        (-(Complex.I * m) + (s * σ ^ 2 : ℝ)) s := by
      have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 * σ ^ 2) (s * σ ^ 2) s := by
        refine (((hasDerivAt_pow 2 s).div_const 2).mul_const (σ ^ 2)).congr_deriv ?_
        ring
      have h4 := (((hasDerivAt_id s).ofReal_comp.mul_const Complex.I).mul_const m).fun_neg
      simp only [id, Complex.ofReal_one, one_mul] at h4
      exact h4.fun_add h3.ofReal_comp
    refine (h1.mul h2.cexp).congr_deriv ?_
    have htr : ((B s)⁻¹ * (Complex.I • (Ah * B s + C s))).trace =
        Complex.I * m + Complex.I * ((B s)⁻¹ * C s).trace := by
      have : ((B s)⁻¹ * (Ah * B s)).trace = m := by
        rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hBu,
          Matrix.mul_one]
        rfl
      rw [Matrix.mul_smul, Matrix.trace_smul, mul_add, Matrix.trace_add, this, smul_eq_mul,
        mul_add]
    rw [htr, hψ, hη]
    ring
  have hηb (s : ℝ) (hs : s ∈ Icc 0 t) : ‖η s‖ ≤ 3 * (M * σ ^ 2) * s ^ 2 := by
    obtain ⟨hw1, hw2⟩ := norm_offSpan_exp_le hA hM hφ hs.1
    exact norm_I_mul_trace_add_le hs.1 hM0 (hBinv s hs).2 hw1 hw2
  have hψ0 : ψ 0 = 1 := by
    have : B 0 = 1 := by
      ext i j
      simp [hB, hE, compression, Matrix.one_apply, orthonormal_iff_ite.1 hφ]
    simp [hψ, this]
  refine (norm_sub_one_le_of_deriv ht0 hψ0 hψd hηb).trans ?_
  refine sub_le_sub_right (Real.exp_le_exp.2 ?_) 1
  have : 0 ≤ M * σ ^ 2 * t ^ 3 := by positivity
  linarith

end Operator

/-- Let `A` be a bounded self-adjoint operator with `‖A‖ ≤ M` and `φ₁, …, φ_n` an orthonormal family
with projection `P`. Let `V = ∑ ‖A φ_i - P A φ_i‖²` and `m = ∑ ⟨φ_i, A φ_i⟩`. For `|t| M ≤ 1/2`,
`|det (⟨φ_i, e^{itA} φ_j⟩) e^{-itm + t²V/2} - 1| ≤ exp (4 M |t|³ V) - 1`. -/
theorem norm_det_inner_exp_mul_sub_one_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {M : ℝ}
    (hM : ‖A‖ ≤ M) {n : ℕ} {φ : Fin n → H} (hφ : Orthonormal ℂ φ) {t : ℝ} (ht : |t| * M ≤ 1 / 2) :
    ‖(Matrix.of fun i j ↦ ⟪φ i, NormedSpace.exp ((t * Complex.I : ℂ) • A) (φ j)⟫_ℂ).det *
        Complex.exp (-(t * Complex.I * ∑ i, ⟪φ i, A (φ i)⟫_ℂ) + (t ^ 2 / 2 *
          ∑ i, ‖A (φ i) - ∑ k, ⟪φ k, A (φ i)⟫_ℂ • φ k‖ ^ 2 : ℝ)) - 1‖ ≤
      Real.exp (4 * M * |t| ^ 3 * ∑ i, ‖A (φ i) - ∑ k, ⟪φ k, A (φ i)⟫_ℂ • φ k‖ ^ 2) - 1 := by
  have key := norm_det_inner_exp_sub_one_le_of_nonneg (A := if 0 ≤ t then A else -A)
    (by split_ifs; exacts [hA, hA.neg]) (M := M) (by split_ifs <;> simpa using hM) hφ
    (abs_nonneg t) ht
  have hE : |t| • (Complex.I • if 0 ≤ t then A else -A) = (t * Complex.I : ℂ) • A := by
    rw [← Complex.coe_smul, smul_smul]
    split_ifs with h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h), smul_neg, ← neg_smul, Complex.ofReal_neg, neg_mul, neg_neg]
  have hm : ((|t| : ℝ) : ℂ) * Complex.I * ∑ i, ⟪φ i, (if 0 ≤ t then A else -A) (φ i)⟫_ℂ =
      t * Complex.I * ∑ i, ⟪φ i, A (φ i)⟫_ℂ := by
    split_ifs with h
    · rw [abs_of_nonneg h]
    · simp [abs_of_neg (not_le.1 h), inner_neg_right]
  have hV (i : Fin n) : ‖(if 0 ≤ t then A else -A) (φ i) -
      ∑ k, ⟪φ k, (if 0 ≤ t then A else -A) (φ i)⟫_ℂ • φ k‖ =
      ‖A (φ i) - ∑ k, ⟪φ k, A (φ i)⟫_ℂ • φ k‖ := by
    split_ifs
    · rfl
    · rw [_root_.neg_apply, ← norm_neg (A (φ i) - _)]
      simp only [inner_neg_right, neg_smul, Finset.sum_neg_distrib, neg_sub,
        sub_neg_eq_add, neg_add_eq_sub]
  simp only [hE, hm, hV, sq_abs] at key
  exact key

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

/-! ### Multiplication operators and the process -/

omit [SigmaFinite μ] in
/-- The multiplication by a bounded real function, as an operator of `L²(μ; ℂ)`. -/
private theorem exists_mul_operator {f : X → ℝ} (hf : Measurable f) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x, |f x| ≤ M) :
    ∃ A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, IsSelfAdjoint A ∧ ‖A‖ ≤ M ∧
      ∀ g : Lp ℂ 2 μ, ⇑(A g) =ᵐ[μ] fun x ↦ (f x : ℂ) * g x := by
  have hbound (g : Lp ℂ 2 μ) : ∀ᵐ x ∂μ, ‖(f x : ℂ) * g x‖ ≤ M * ‖g x‖ :=
    .of_forall fun x ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  have hmem (g : Lp ℂ 2 μ) : MemLp (fun x ↦ (f x : ℂ) * g x) 2 μ :=
    MemLp.of_le_mul (Lp.memLp g)
      ((Complex.measurable_ofReal.comp hf).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable g)) (hbound g)
  let L : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun g ↦ (hmem g).toLp _
      map_add' := fun g h ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add g h] with x hx
        exact (congrArg _ hx).trans (mul_add _ _ _)
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c g] with x hx
        simp [hx, mul_left_comm] }
  have hL (g : Lp ℂ 2 μ) : ⇑(L g) =ᵐ[μ] fun x ↦ (f x : ℂ) * g x := (hmem g).coeFn_toLp
  have hLn (g : Lp ℂ 2 μ) : ‖L g‖ ≤ M * ‖g‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hL g, hbound g] with x hx hx'
    rwa [hx]
  refine ⟨L.mkContinuous M hLn, ?_, L.mkContinuous_norm_le hM0 hLn, hL⟩
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro g h
  change ⟪L g, h⟫_ℂ = ⟪g, L h⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hL g, hL h] with x hg hh
  simp only [hg, hh, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

omit [SigmaFinite μ] in
/-- The exponential of a multiplication operator is the multiplication by the exponential. -/
private theorem inner_exp_mul_operator {f : X → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) {A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hA : ∀ g : Lp ℂ 2 μ, ⇑(A g) =ᵐ[μ] fun x ↦ (f x : ℂ) * g x) (c : ℂ) (u v : Lp ℂ 2 μ) :
    ⟪u, NormedSpace.exp (c • A) v⟫_ℂ = ∫ x, Complex.exp (c * f x) * (v x * conj (u x)) ∂μ := by
  have hpow (k : ℕ) : ⇑((A ^ k) v) =ᵐ[μ] fun x ↦ (f x : ℂ) ^ k * v x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      filter_upwards [hA ((A ^ k) v), ih] with x h1 h2
      change A ((A ^ k) v) x = _
      rw [h1, h2, pow_succ', mul_assoc]
  have h1 : HasSum (fun k : ℕ ↦ ⟪u, ((k.factorial : ℂ)⁻¹ • (c • A) ^ k) v⟫_ℂ)
      ⟪u, NormedSpace.exp (c • A) v⟫_ℂ :=
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • A)).mapL
      (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ) v)).mapL (innerSL ℂ u)
  set F : ℕ → X → ℂ := fun k x ↦ (c * f x) ^ k / k.factorial * (v x * conj (u x)) with hF
  have h2 (k : ℕ) : ⟪u, ((k.factorial : ℂ)⁻¹ • (c • A) ^ k) v⟫_ℂ = ∫ x, F k x ∂μ := by
    rw [smul_pow, smul_smul, _root_.smul_apply, inner_smul_right, L2.inner_def,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hpow k] with x hx
    simp only [hx, hF, RCLike.inner_apply, mul_pow]
    ring
  have hint : Integrable (fun x ↦ v x * conj (u x)) μ := by
    simpa only [RCLike.inner_apply] using L2.integrable_inner (𝕜 := ℂ) u v
  have h3 : HasSum (fun k ↦ ∫ x, F k x ∂μ)
      (∫ x, Complex.exp (c * f x) * (v x * conj (u x)) ∂μ) := by
    have hfm : Measurable fun x ↦ (f x : ℂ) := Complex.measurable_ofReal.comp hf
    refine hasSum_integral_of_dominated_convergence
      (fun k x ↦ (‖c‖ * M) ^ k / k.factorial * ‖v x * conj (u x)‖)
      (fun k ↦ ?_) (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_) ?_
      (.of_forall fun x ↦ ?_)
    · exact (((hfm.const_mul c).pow_const k).div_const _).aestronglyMeasurable.mul
        hint.aestronglyMeasurable
    · simp only [hF]
      rw [norm_mul, norm_div, norm_pow, norm_mul c, Complex.norm_natCast, Complex.norm_real,
        Real.norm_eq_abs]
      gcongr
      exact hM x
    · exact (Real.summable_pow_div_factorial _).mul_right _
    · simp only [tsum_mul_right]
      exact hint.norm.const_mul _
    · rw [Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.expSeries_div_hasSum_exp (c * f x)).mul_right _
  simp only [h2] at h1
  exact h1.unique h3

/-! The next lemmas are about a kernel `K = ∑ φ_i ⊗ conj φ_i` and the multiplication by a bounded
real function `f`, given as an operator `A` of `L²(μ)`; `e_i` is the class of `φ_i`. -/

omit [SigmaFinite μ] in
/-- The matrix coefficients of the multiplication operator. -/
private theorem inner_mul_operator {f : X → ℝ} {A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hA : ∀ g : Lp ℂ 2 μ, ⇑(A g) =ᵐ[μ] fun x ↦ (f x : ℂ) * g x) {n : ℕ} {φ : Fin n → X → ℂ}
    {e : Fin n → Lp ℂ 2 μ} (he : ∀ i, ⇑(e i) =ᵐ[μ] φ i) (i k : Fin n) :
    ⟪e k, A (e i)⟫_ℂ = ∫ x, (f x : ℂ) * (φ i x * conj (φ k x)) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [he i, he k, hA (e i)] with x hi hk ha
  rw [ha, hi, hk, RCLike.inner_apply, mul_assoc]

omit [SigmaFinite μ] in
private theorem integrable_ofReal_mul_mul_conj {f : X → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) {n : ℕ} {φ : Fin n → X → ℂ} (hφ : ∀ i, MemLp (φ i) 2 μ) (i k : Fin n) :
    Integrable (fun x ↦ (f x : ℂ) * (φ i x * conj (φ k x))) μ := by
  have h : Integrable (fun x ↦ φ i x * conj (φ k x)) μ := (hφ i).integrable_mul (hφ k).star
  refine h.bdd_mul (c := M) (Complex.measurable_ofReal.comp hf).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  simpa using hM x

omit [SigmaFinite μ] in
/-- `∑ ‖f φ_i‖² = ∫ f(x)² K(x, x) dμ`. -/
private theorem sum_norm_mul_operator_sq {K : X → X → ℂ} {f : X → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) {A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hA : ∀ g : Lp ℂ 2 μ, ⇑(A g) =ᵐ[μ] fun x ↦ (f x : ℂ) * g x) {n : ℕ} {φ : Fin n → X → ℂ}
    (hφ : ∀ i, MemLp (φ i) 2 μ) (hKφ : ∀ x y, K x y = ∑ i, φ i x * conj (φ i y))
    {e : Fin n → Lp ℂ 2 μ} (he : ∀ i, ⇑(e i) =ᵐ[μ] φ i) :
    ∑ i, ‖A (e i)‖ ^ 2 = ∫ x, (K x x).re * (f x * f x) ∂μ := by
  have hAn2 (i : Fin n) : ‖A (e i)‖ ^ 2 = ∫ x, ‖φ i x‖ ^ 2 * f x ^ 2 ∂μ := by
    rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [he i, hA (e i)] with x hi ha
    rw [← norm_sq_eq_re_inner, ha, hi, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs, mul_comm]
  have hi (i : Fin n) : Integrable (fun x ↦ ‖φ i x‖ ^ 2 * f x ^ 2) μ := by
    refine (hφ i).norm.integrable_sq.mul_bdd (c := M ^ 2)
      (hf.pow_const 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM x) 2
  simp only [hAn2]
  rw [← integral_finsetSum _ fun i _ ↦ hi i]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [hKφ, Complex.re_sum, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, Finset.sum_mul, sq]

omit [SigmaFinite μ] in
/-- `∑ |⟨φ_k, f φ_i⟩|² = ∬ f(x) f(y) |K(x, y)|² dμ dμ`. -/
private theorem sum_norm_inner_mul_operator_sq {K : X → X → ℂ} {f : X → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) {A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hAsa : IsSelfAdjoint A)
    (hA : ∀ g : Lp ℂ 2 μ, ⇑(A g) =ᵐ[μ] fun x ↦ (f x : ℂ) * g x) {n : ℕ} {φ : Fin n → X → ℂ}
    (hφ : ∀ i, MemLp (φ i) 2 μ) (hKφ : ∀ x y, K x y = ∑ i, φ i x * conj (φ i y))
    {e : Fin n → Lp ℂ 2 μ} (he : ∀ i, ⇑(e i) =ᵐ[μ] φ i) :
    ∑ i, ∑ k, ‖⟪e k, A (e i)⟫_ℂ‖ ^ 2 = ∫ x, ∫ y, f x * f y * ‖K x y‖ ^ 2 ∂μ ∂μ := by
  have hfφ := integrable_ofReal_mul_mul_conj hf hM hφ
  have hAe := inner_mul_operator hA he
  have h1 (x y : X) : ((f x * f y * ‖K x y‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ k,
      ((f x : ℂ) * (φ i x * conj (φ k x))) * ((f y : ℂ) * (φ k y * conj (φ i y))) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', hKφ, map_sum,
      Finset.sum_mul_sum, Complex.ofReal_mul]
    simp only [Finset.mul_sum, map_mul, Complex.conj_conj]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 (x : X) : ((∫ y, f x * f y * ‖K x y‖ ^ 2 ∂μ : ℝ) : ℂ) = ∑ i, ∑ k,
      ((f x : ℂ) * (φ i x * conj (φ k x))) * ⟪e i, A (e k)⟫_ℂ := by
    rw [← integral_complex_ofReal]
    simp only [h1, hAe]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦
      (hfφ k i).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ (hfφ k i).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [h2]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦
    (hfφ i k).mul_const _, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ (hfφ i k).mul_const _, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsym : ⟪e i, A (e k)⟫_ℂ = conj ⟪e k, A (e i)⟫_ℂ := by
    rw [inner_conj_symm]
    exact (hAsa.isSymmetric (e i) (e k)).symm
  rw [integral_mul_const, ← hAe, hsym, Complex.mul_conj', Complex.ofReal_pow]
/-- The expectation of `∏ e^{c f(x_j)}` is the determinant of the compression of `e^{cA}`. -/
private theorem integral_prod_exp_dppMeasure_eq_det {n : ℕ} {f : X → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) {A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hA : ∀ g : Lp ℂ 2 μ, ⇑(A g) =ᵐ[μ] fun x ↦ (f x : ℂ) * g x) {φ : Fin n → X → ℂ}
    (hφm : ∀ i, Measurable (φ i)) (hφ : ∀ i, MemLp (φ i) 2 μ)
    {e : Fin n → Lp ℂ 2 μ} (he : ∀ i, ⇑(e i) =ᵐ[μ] φ i) (c : ℂ) :
    ∫ x, ∏ j, Complex.exp (c * f (x j)) ∂dppMeasure μ (TauCeti.finiteRankKernel φ) n =
      (compression e (NormedSpace.exp (c • A))).det := by
  set u : X → ℂ := fun x ↦ Complex.exp (c * f x)
  have hum : Measurable u := ((Complex.measurable_ofReal.comp hf).const_mul _).cexp
  have hui (i j : Fin n) : Integrable (fun x ↦ φ i x * (u x * star (φ j x))) μ := by
    have h : Integrable (fun x ↦ φ i x * conj (φ j x)) μ := (hφ i).integrable_mul (hφ j).star
    refine (h.bdd_mul (c := Real.exp (‖c‖ * M)) hum.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)).congr (.of_forall fun x ↦ ?_)
    · refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)
    · simp only [starRingEnd_apply]
      ring
  change ∫ x : Fin n → X, ∏ j, u (x j) ∂_ = _
  rw [dppMeasure_finiteRankKernel, TauCeti.integral_prod_determinantalEnsemble
    (fun i ↦ (hφm i).aemeasurable) hui, ← Matrix.det_transpose]
  congr 1
  ext i j
  rw [Matrix.transpose_apply, Matrix.of_apply, compression, Matrix.of_apply,
    inner_exp_mul_operator hf hM hA]
  refine integral_congr_ae ?_
  filter_upwards [he i, he j] with x hi hj
  rw [hi, hj, starRingEnd_apply]
  ring

/-- The characteristic function of the centred linear statistic of a bounded function:
`|𝔼 e^{it (S - 𝔼 S)} e^{t² Var S / 2} - 1| ≤ exp (4 M |t|³ Var S) - 1` for `|t| M ≤ 1/2`. -/
theorem norm_integral_exp_linStat_mul_sub_one_le {K : X → X → ℂ} {n : ℕ}
    (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n) {f : X → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) {t : ℝ} (ht : |t| * M ≤ 1 / 2) :
    ‖(∫ x, Complex.exp (t * Complex.I * (linStat f x - ∫ y, linStat f y ∂dppMeasure μ K n : ℝ))
        ∂dppMeasure μ K n) * Complex.exp ((t ^ 2 / 2 * variance (linStat f) (dppMeasure μ K n) : ℝ))
        - 1‖ ≤
      Real.exp (4 * M * |t| ^ 3 * variance (linStat f) (dppMeasure μ K n)) - 1 := by
  have := isProbabilityMeasure_dppMeasure hK hn
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have hc (x y : Fin n → X) : linStat f x = linStat f y := by rw [Subsingleton.elim x y]
    obtain ⟨x₁⟩ := nonempty_of_isProbabilityMeasure (dppMeasure μ K n)
    obtain ⟨c, h1⟩ : ∃ c : ℝ, linStat (ι := Fin n) f = fun _ ↦ c := ⟨_, funext fun x ↦ hc x x₁⟩
    have h2 : variance (fun _ : Fin n → X ↦ c) (dppMeasure μ K n) = 0 := by
      rw [variance_eq_integral aemeasurable_const]
      simp
    simp [h1, h2]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀)
  have hfb : ∀ᵐ x ∂μ, ‖f x‖ ≤ M := .of_forall hM
  have hKi : Integrable (fun x ↦ (K x x).re) μ := hn.1.re
  have hf2 : Integrable (fun x ↦ (K x x).re * f x ^ 2) μ := by
    refine hKi.mul_bdd (c := M ^ 2) (hf.pow_const 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM x) 2
  have hf1 : Integrable (fun x ↦ (K x x).re • f x) μ :=
    hKi.mul_bdd hf.aestronglyMeasurable hfb
  have hVar : variance (linStat f) (dppMeasure μ K n) =
      ∫ x, (K x x).re * (f x * f x) ∂μ - ∫ x, ∫ y, f x * f y * ‖K x y‖ ^ 2 ∂μ ∂μ := by
    rw [← covariance_self (measurable_linStat hf).aemeasurable,
      covariance_linStat_dppMeasure hK hn hf.aestronglyMeasurable hf.aestronglyMeasurable hf2 hf2,
      hK.half_integral_sub_mul_sub hf.aestronglyMeasurable hf.aestronglyMeasurable hf2 hf2]
  have hmean := (integral_linStat_dppMeasure hK hn hf1).2
  obtain ⟨φ, hφm, hφ, ho, hKφ⟩ := hK.exists_finiteRankKernel hn
  have hKxy (x y : X) : K x y = ∑ i, φ i x * conj (φ i y) := by
    rw [hKφ]
    exact TauCeti.finiteRankKernel_def φ x y
  set e : Fin n → Lp ℂ 2 μ := fun i ↦ (hφ i).toLp (φ i)
  have hec (i : Fin n) : ⇑(e i) =ᵐ[μ] φ i := (hφ i).coeFn_toLp
  have heo : Orthonormal ℂ e := by
    refine orthonormal_iff_ite.2 fun i j ↦ ?_
    have : ⟪e i, e j⟫_ℂ = ∫ x, φ j x * star (φ i x) ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hec i, hec j] with x hi hj
      rw [hi, hj, RCLike.inner_apply, starRingEnd_apply]
    rw [this, ho]
    simp only [eq_comm]
  obtain ⟨A, hA, hAn, hAc⟩ := exists_mul_operator (μ := μ) hf hM0 hM
  have hfφ := integrable_ofReal_mul_mul_conj hf hM hφ
  have hAe := inner_mul_operator hAc hec
  -- the mean
  have hm : ∑ i, ⟪e i, A (e i)⟫_ℂ = ((∫ y, linStat f y ∂dppMeasure μ K n : ℝ) : ℂ) := by
    simp only [hmean, hAe]
    rw [← integral_finsetSum _ fun i _ ↦ hfφ i i, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have h : ((K x x).re : ℂ) = K x x :=
      Complex.conj_eq_iff_re.1 (hK.conj_apply x x)
    simp only [smul_eq_mul, Complex.ofReal_mul, h]
    rw [hKxy, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  -- the variance
  have hV : ∑ i, ‖A (e i) - ∑ k, ⟪e k, A (e i)⟫_ℂ • e k‖ ^ 2 =
      variance (linStat f) (dppMeasure μ K n) := by
    simp only [norm_sub_sum_inner_smul_sq heo, Finset.sum_sub_distrib]
    rw [hVar, sum_norm_mul_operator_sq hf hM hAc hφ hKxy hec,
      sum_norm_inner_mul_operator_sq hf hM hA hAc hφ hKxy hec]
  -- the characteristic function
  have hdet : ∫ x, ∏ j, Complex.exp (t * Complex.I * f (x j)) ∂dppMeasure μ K n =
      (Matrix.of fun i j ↦
        ⟪e i, NormedSpace.exp ((t * Complex.I : ℂ) • A) (e j)⟫_ℂ).det := by
    rw [hKφ]
    exact integral_prod_exp_dppMeasure_eq_det hf hM hAc hφm hφ hec _
  have key := norm_det_inner_exp_mul_sub_one_le hA hAn heo ht
  rw [← hdet, hm, hV] at key
  refine le_of_eq_of_le ?_ key
  rw [Complex.exp_add, ← mul_assoc, ← integral_mul_const (Complex.exp (-_))]
  congr 3
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [← Complex.exp_sum, ← Complex.exp_add, linStat, Complex.ofReal_sub,
    Complex.ofReal_sum, ← Finset.mul_sum]
  ring_nf

/-- **Central limit theorem** for bounded linear statistics of projection processes: if `a_k → ∞`
and `Var (S_k) / a_k² → v`, the characteristic functions of `(S_k - 𝔼 S_k) / a_k` tend to
`e^{-v t²/2}`. -/
theorem tendsto_integral_exp_linStat {K : ℕ → X → X → ℂ} {n : ℕ → ℕ}
    (hK : ∀ k, IsProjectionKernel μ (K k)) (hn : ∀ k, HasTrace μ (K k) (n k)) {f : X → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    {v : ℝ}
    (hv : Tendsto (fun k ↦ variance (linStat f) (dppMeasure μ (K k) (n k)) / a k ^ 2) atTop (𝓝 v))
    (t : ℝ) :
    Tendsto (fun k ↦ ∫ x, Complex.exp (t * Complex.I *
        ((linStat f x - ∫ y, linStat f y ∂dppMeasure μ (K k) (n k)) / a k : ℝ))
        ∂dppMeasure μ (K k) (n k)) atTop (𝓝 (Complex.exp (-(v * t ^ 2 / 2)))) := by
  set V : ℕ → ℝ := fun k ↦ variance (linStat f) (dppMeasure μ (K k) (n k)) with hVdef
  have h0 : Tendsto (fun k ↦ t / a k) atTop (𝓝 0) := ha.const_div_atTop t
  have hs : ∀ᶠ k in atTop, |t / a k| * M ≤ 1 / 2 := by
    have h : Tendsto (fun k ↦ |t / a k| * M) atTop (𝓝 0) := by simpa using h0.abs.mul_const M
    exact h.eventually_le_const (by norm_num)
  have hq : Tendsto (fun k ↦ (t / a k) ^ 2 / 2 * V k) atTop (𝓝 (t ^ 2 / 2 * v)) :=
    (hv.const_mul (t ^ 2 / 2)).congr fun k ↦ by ring
  have he : Tendsto (fun k ↦ 4 * M * |t / a k| ^ 3 * V k) atTop (𝓝 0) := by
    have h := (hv.const_mul (4 * M * |t| ^ 2)).mul h0.abs
    rw [abs_zero, mul_zero] at h
    refine h.congr fun k ↦ ?_
    rw [pow_succ |t / a k|, abs_div t, div_pow, sq_abs (a k), hVdef]
    ring
  set I : ℕ → ℂ := fun k ↦ ∫ x, Complex.exp ((t / a k : ℝ) * Complex.I *
    (linStat f x - ∫ y, linStat f y ∂dppMeasure μ (K k) (n k) : ℝ))
    ∂dppMeasure μ (K k) (n k)
  have h1 : Tendsto (fun k ↦ I k * Complex.exp (((t / a k) ^ 2 / 2 * V k : ℝ))) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      (g := fun k ↦ Real.exp (4 * M * |t / a k| ^ 3 * V k) - 1) ?_ ?_
    · filter_upwards [hs] with k hk
      exact norm_integral_exp_linStat_mul_sub_one_le (hK k) (hn k) hf hM hk
    · simpa using he.rexp.sub_const 1
  have h2 := h1.mul (hq.neg.ofReal.cexp)
  rw [one_mul] at h2
  have h3 : Complex.exp ((-(t ^ 2 / 2 * v) : ℝ)) = Complex.exp (-(v * t ^ 2 / 2)) := by
    push_cast
    ring_nf
  rw [← h3]
  refine h2.congr fun k ↦ ?_
  rw [mul_assoc, ← Complex.exp_add, Complex.ofReal_neg, add_neg_cancel, Complex.exp_zero, mul_one]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  push_cast
  ring_nf

end LinearStatistics
