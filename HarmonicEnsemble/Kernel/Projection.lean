/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Sphere.CapMeasure

/-!
# Projection kernels with finite trace

A projection kernel `K` with trace `n` is `K(x, y) = ∑_{i < n} φ_i(x) conj φ_i(y)` for an
orthonormal system `φ_1, …, φ_n`; in particular the trace is an integer.

The proof works with the vectors `k_x = K(·, x)` of `L²(μ)`, whose Gram matrix is `K`: Bessel's
inequality bounds the dimension of their span by the trace, and the expansion of `⟨k_x, k_y⟩` in an
orthonormal basis of the span gives the identity at every point.
-/

public section

open MeasureTheory Set Filter Topology Module

namespace HarmonicEnsemble

variable {d n : ℕ} {K : Sph d → Sph d → ℂ}

/-- The function `z ↦ K(z, x)` as an element of `L²(μ)`. -/
private noncomputable def kvec (hK : IsProjectionKernel K) (x : Sph d) : Lp ℂ 2 (normSurface d) :=
  MemLp.toLp (fun z ↦ star (K x z)) (hK.memLp x).star

/-- The vector `k_x` is the function `z ↦ K(z, x)` almost everywhere. -/
private theorem kvec_ae (hK : IsProjectionKernel K) (x : Sph d) :
    kvec hK x =ᵐ[normSurface d] fun z ↦ K z x :=
  (MemLp.coeFn_toLp _).trans (Eventually.of_forall fun z ↦ hK.conj_apply x z)

/-- The kernel is the Gram matrix of the vectors `k_x`. -/
private theorem inner_kvec (hK : IsProjectionKernel K) (x y : Sph d) :
    inner ℂ (kvec hK y) (kvec hK x) = K y x := by
  rw [L2.inner_def, ← hK.integral_mul y x]
  refine integral_congr_ae ?_
  filter_upwards [kvec_ae hK x, kvec_ae hK y] with z hx hy
  rw [RCLike.inner_apply, hx, hy, hK.conj_apply, mul_comm]

/-- `‖k_x‖² = K(x, x)`. -/
private theorem norm_sq_kvec (hK : IsProjectionKernel K) (x : Sph d) :
    ‖kvec hK x‖ ^ 2 = (K x x).re := by
  rw [← inner_kvec hK x x, ← RCLike.re_to_complex, ← inner_self_eq_norm_sq (𝕜 := ℂ)]

/-- On the span of the `k_x`, the function `x ↦ ⟪k_x, e⟫` represents `e`. -/
private theorem inner_kvec_ae (hK : IsProjectionKernel K) {e : Lp ℂ 2 (normSurface d)}
    (he : e ∈ Submodule.span ℂ (range (kvec hK))) :
    (fun x ↦ inner ℂ (kvec hK x) e) =ᵐ[normSurface d] e := by
  induction he using Submodule.span_induction with
  | mem e he =>
    obtain ⟨y, rfl⟩ := he
    filter_upwards [kvec_ae hK y] with x hx
    rw [hx, inner_kvec]
  | zero =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (normSurface d)] with x hx
    rw [inner_zero_right, hx, Pi.zero_apply]
  | add e f _ _ he hf =>
    filter_upwards [he, hf, Lp.coeFn_add e f] with x h1 h2 h3
    rw [inner_add_right, h1, h2, h3, Pi.add_apply]
  | smul c e _ he =>
    filter_upwards [he, Lp.coeFn_smul c e] with x h1 h2
    rw [inner_smul_right, h1, h2, Pi.smul_apply, smul_eq_mul]

/-- `x ↦ ⟪k_x, e⟫` is measurable. -/
private theorem measurable_inner_kvec (hK : IsProjectionKernel K)
    (e : Lp ℂ 2 (normSurface d)) : Measurable fun x ↦ inner ℂ (kvec hK x) e := by
  have h : (fun x ↦ inner ℂ (kvec hK x) e) = fun x ↦ ∫ z, K x z * e z ∂normSurface d := by
    funext x
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [kvec_ae hK x] with z hz
    rw [RCLike.inner_apply, hz, hK.conj_apply, mul_comm]
  rw [h]
  have hm : StronglyMeasurable fun p : Sph d × Sph d ↦ K p.1 p.2 * e p.2 :=
    (hK.measurable.stronglyMeasurable).mul
      ((Lp.stronglyMeasurable e).comp_measurable measurable_snd)
  exact hm.integral_prod_right'.measurable

/-- An orthonormal basis of a finite-dimensional subspace of the span of the `k_x` gives an
orthonormal system of functions, and Bessel's inequality bounds its size by the trace. -/
private theorem system_of_le_span (hK : IsProjectionKernel K) (hn : HasTrace K n)
    {W : Submodule ℂ (Lp ℂ 2 (normSurface d))}
    (hW : W ≤ Submodule.span ℂ (range (kvec hK))) {m : ℕ} (b : OrthonormalBasis (Fin m) ℂ W) :
    let φ : Fin m → Sph d → ℂ := fun i x ↦ inner ℂ (kvec hK x) (b i : Lp ℂ 2 (normSurface d))
    (∀ i, MemLp (φ i) 2 (normSurface d)) ∧
      (∀ i j, ∫ x, φ i x * star (φ j x) ∂normSurface d = if i = j then 1 else 0) ∧ m ≤ n := by
  intro φ
  have hae : ∀ i, φ i =ᵐ[normSurface d] ((b i : Lp ℂ 2 (normSurface d)) : Sph d → ℂ) :=
    fun i ↦ inner_kvec_ae hK (hW (b i).property)
  have hmem : ∀ i, MemLp (φ i) 2 (normSurface d) := fun i ↦
    (Lp.memLp (b i : Lp ℂ 2 (normSurface d))).ae_eq (hae i).symm
  have hon : ∀ i j, ∫ x, φ i x * star (φ j x) ∂normSurface d = if i = j then 1 else 0 := by
    intro i j
    have h : inner ℂ (b j : Lp ℂ 2 (normSurface d)) (b i : Lp ℂ 2 (normSurface d)) =
        if i = j then 1 else 0 := by
      rw [← Submodule.coe_inner, b.inner_eq_ite]
      simp only [eq_comm]
    rw [← h, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hae i, hae j] with x hi hj
    rw [RCLike.inner_apply, hi, hj]
    rfl
  refine ⟨hmem, hon, ?_⟩
  have hbessel : ∀ x, ∑ i, ‖φ i x‖ ^ 2 ≤ (K x x).re := fun x ↦ by
    have ho : Orthonormal ℂ fun i ↦ (b i : Lp ℂ 2 (normSurface d)) :=
      b.orthonormal.comp_linearIsometry W.subtypeₗᵢ
    rw [← norm_sq_kvec hK]
    have := ho.sum_inner_products_le (kvec hK x) (s := Finset.univ)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) this
    rw [norm_inner_symm]
  have hint : ∀ i, Integrable (fun x ↦ ‖φ i x‖ ^ 2) (normSurface d) := fun i ↦
    (hmem i).norm.integrable_sq
  have hone : ∀ i, ∫ x, ‖φ i x‖ ^ 2 ∂normSurface d = 1 := fun i ↦ by
    have h := hon i i
    rw [ite_eq_left rfl] at h
    have h' : ∀ x, φ i x * star (φ i x) = ((‖φ i x‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
      push_cast
      exact Complex.mul_conj' _
    simp only [h', integral_complex_ofReal] at h
    exact_mod_cast h
  have htr : ∫ x, (K x x).re ∂normSurface d = n := by
    have h := integral_re (𝕜 := ℂ) hn.1
    rw [hn.2] at h
    simpa using h
  have h : (m : ℝ) ≤ n := by
    calc (m : ℝ) = ∑ i, ∫ x, ‖φ i x‖ ^ 2 ∂normSurface d := by simp [hone]
      _ = ∫ x, ∑ i, ‖φ i x‖ ^ 2 ∂normSurface d := (integral_finsetSum _ fun i _ ↦ hint i).symm
      _ ≤ ∫ x, (K x x).re ∂normSurface d :=
          integral_mono (integrable_finsetSum _ fun i _ ↦ hint i) hn.1.re hbessel
      _ = n := htr
  exact_mod_cast h

/-- The span of the vectors `k_x` has dimension at most `n`. -/
private theorem exists_finiteDimensional_kvec (hK : IsProjectionKernel K) (hn : HasTrace K n) :
    ∃ W : Submodule ℂ (Lp ℂ 2 (normSurface d)), FiniteDimensional ℂ W ∧
      W ≤ Submodule.span ℂ (range (kvec hK)) ∧ ∀ x, kvec hK x ∈ W := by
  classical
  let W : Finset (Sph d) → Submodule ℂ (Lp ℂ 2 (normSurface d)) :=
    fun s ↦ Submodule.span ℂ (s.image (kvec hK) : Set (Lp ℂ 2 (normSurface d)))
  have hle : ∀ s, W s ≤ Submodule.span ℂ (range (kvec hK)) := fun s ↦
    Submodule.span_mono (by simp)
  have hfin : ∀ s, FiniteDimensional ℂ (W s) := fun s ↦
    FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet _)
  have hbound : ∀ s, finrank ℂ (W s) ≤ n := fun s ↦
    (system_of_le_span hK hn (hle s) (stdOrthonormalBasis ℂ (W s))).2.2
  obtain ⟨s, hs⟩ : ∃ s, finrank ℂ (W s) = Nat.findGreatest (fun k ↦ ∃ s, finrank ℂ (W s) = k) n :=
    Nat.findGreatest_spec (P := fun k ↦ ∃ s, finrank ℂ (W s) = k) (hbound ∅) ⟨∅, rfl⟩
  refine ⟨W s, hfin s, hle s, fun x ↦ ?_⟩
  have hsub : W s ≤ W (insert x s) := Submodule.span_mono (by
    simp only [Finset.coe_image, Finset.coe_insert]
    exact image_mono (subset_insert _ _))
  have hrank : finrank ℂ (W (insert x s)) ≤ finrank ℂ (W s) := by
    rw [hs]
    exact Nat.le_findGreatest (hbound _) ⟨_, rfl⟩
  rw [Submodule.eq_of_le_of_finrank_le hsub hrank]
  exact Submodule.subset_span (by simp)

/-- A projection kernel with trace `n` is the kernel of an orthonormal system of `n` functions. The
identity holds at every point. -/
theorem IsProjectionKernel.exists_orthonormal (hK : IsProjectionKernel K) (hn : HasTrace K n) :
    ∃ φ : Fin n → Sph d → ℂ, (∀ i, Measurable (φ i)) ∧ (∀ i, MemLp (φ i) 2 (normSurface d)) ∧
      (∀ i j, ∫ x, φ i x * star (φ j x) ∂normSurface d = if i = j then 1 else 0) ∧
      ∀ x y, K x y = ∑ i, φ i x * star (φ i y) := by
  obtain ⟨W, hfin, hW, hmem⟩ := exists_finiteDimensional_kvec hK hn
  set b := stdOrthonormalBasis ℂ W
  obtain ⟨hL, hon, -⟩ := system_of_le_span hK hn hW b
  set φ : Fin (finrank ℂ W) → Sph d → ℂ := fun i x ↦
    inner ℂ (kvec hK x) (b i : Lp ℂ 2 (normSurface d))
  have hsum : ∀ x y, K x y = ∑ i, φ i x * star (φ i y) := fun x y ↦ by
    have h := b.sum_inner_mul_inner ⟨_, hmem x⟩ ⟨_, hmem y⟩
    simp only [Submodule.coe_inner] at h
    rw [← inner_kvec hK y x, ← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change _ = _ * (starRingEnd ℂ) (inner ℂ (kvec hK y) _)
    rw [inner_conj_symm]
  have hm : finrank ℂ W = n := by
    have hint : ∀ i, Integrable (fun x ↦ φ i x * star (φ i x)) (normSurface d) := fun i ↦
      (hL i).integrable_mul (hL i).star
    have h : ∫ x, K x x ∂normSurface d = finrank ℂ W := by
      simp only [hsum _ _]
      rw [integral_finsetSum _ fun i _ ↦ hint i]
      simp only [hon, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    rw [hn.2] at h
    exact_mod_cast h.symm
  have key : ∀ m : ℕ, m = n → ∀ φ : Fin m → Sph d → ℂ, (∀ i, Measurable (φ i)) →
      (∀ i, MemLp (φ i) 2 (normSurface d)) →
      (∀ i j, ∫ x, φ i x * star (φ j x) ∂normSurface d = if i = j then 1 else 0) →
      (∀ x y, K x y = ∑ i, φ i x * star (φ i y)) →
      ∃ φ : Fin n → Sph d → ℂ, (∀ i, Measurable (φ i)) ∧ (∀ i, MemLp (φ i) 2 (normSurface d)) ∧
        (∀ i j, ∫ x, φ i x * star (φ j x) ∂normSurface d = if i = j then 1 else 0) ∧
        ∀ x y, K x y = ∑ i, φ i x * star (φ i y) := by
    rintro m rfl φ h1 h2 h3 h4
    exact ⟨φ, h1, h2, h3, h4⟩
  exact key _ hm φ (fun i ↦ measurable_inner_kvec hK _) hL hon hsum

/-- The diagonal of a projection kernel is real and nonnegative. -/
theorem IsProjectionKernel.apply_self_nonneg (hK : IsProjectionKernel K) (x : Sph d) :
    0 ≤ (K x x).re ∧ (K x x).im = 0 := by
  have h : K x x = ((‖kvec hK x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_kvec hK x x, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨sq_nonneg _, rfl⟩

/-- `|K(x, y)|² ≤ K(x, x) K(y, y)`. -/
theorem IsProjectionKernel.norm_sq_le (hK : IsProjectionKernel K) (x y : Sph d) :
    ‖K x y‖ ^ 2 ≤ (K x x).re * (K y y).re := by
  rw [← norm_sq_kvec hK, ← norm_sq_kvec hK, ← mul_pow, ← inner_kvec hK y x]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- The diagonal value `K(x, x)` of a projection kernel is its real part. -/
theorem IsProjectionKernel.ofReal_re_apply_self (hK : IsProjectionKernel K) (x : Sph d) :
    ((K x x).re : ℂ) = K x x :=
  Complex.ext rfl (by simp [(hK.apply_self_nonneg x).2])

/-- `|K(y, x)| = |K(x, y)|`. -/
theorem IsProjectionKernel.norm_apply_comm (hK : IsProjectionKernel K) (x y : Sph d) :
    ‖K y x‖ = ‖K x y‖ := by
  rw [← hK.conj_apply x y, RCLike.norm_conj]

/-- `∫ |K(x, y)|² dμ(y) = K(x, x)`. -/
theorem IsProjectionKernel.integral_norm_sq (hK : IsProjectionKernel K) (x : Sph d) :
    ∫ y, ‖K x y‖ ^ 2 ∂normSurface d = (K x x).re := by
  have h : ∫ y, ((‖K x y‖ ^ 2 : ℝ) : ℂ) ∂normSurface d = K x x := by
    rw [← hK.integral_mul x x]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only
    rw [← hK.conj_apply x y, Complex.mul_conj']
    norm_cast
  rw [← h, integral_complex_ofReal, Complex.ofReal_re]

end HarmonicEnsemble
