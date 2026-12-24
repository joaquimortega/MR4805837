/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Zonal

/-!
# Zonal elements of `Π_L`

A real element of `Π_L` that depends only on `⟨x, e⟩` is a polynomial of degree at most `L` in
`⟨x, e⟩`. The proof restricts a polynomial of `d + 1` variables to a great circle through `e`, where
it has the form `A(t) + s B(t)` with `t = ⟨x, e⟩` and `s² = 1 - t²`, and symmetrizes in `s`.
-/

public section

open MeasureTheory Set Filter Topology Module Polynomial

namespace HarmonicEnsemble

variable {d : ℕ}

/-- `(t, s) ↦ φ t s` is, on the circle `s² = 1 - t²`, of the form `A(t) + s B(t)` with degree
at most `n`. -/
private def CircleRep (n : ℕ) (φ : ℝ → ℝ → ℂ) : Prop :=
  ∃ A B : ℂ[X], A.natDegree ≤ n ∧ (Polynomial.X * B).natDegree ≤ n ∧
    ∀ t s : ℝ, s ^ 2 = 1 - t ^ 2 → φ t s = A.eval (t : ℂ) + s * B.eval (t : ℂ)

/-- A constant has this form, in every degree. -/
private theorem circleRep_const (n : ℕ) (c : ℂ) : CircleRep n fun _ _ ↦ c :=
  ⟨Polynomial.C c, 0, by simp, by simp, by simp⟩

/-- A representation of degree at most `n` is one of any larger degree. -/
private theorem CircleRep.mono {n m : ℕ} {φ : ℝ → ℝ → ℂ} (h : CircleRep n φ) (hnm : n ≤ m) :
    CircleRep m φ := by
  obtain ⟨A, B, hA, hB, h⟩ := h
  exact ⟨A, B, hA.trans hnm, hB.trans hnm, h⟩

/-- Sums keep the form and the degree bound. -/
private theorem CircleRep.add {n : ℕ} {φ ψ : ℝ → ℝ → ℂ} (h : CircleRep n φ) (h' : CircleRep n ψ) :
    CircleRep n fun t s ↦ φ t s + ψ t s := by
  obtain ⟨A, B, hA, hB, h⟩ := h
  obtain ⟨A', B', hA', hB', h'⟩ := h'
  refine ⟨A + A', B + B', Polynomial.natDegree_add_le_of_degree_le hA hA', ?_, fun t s hs ↦ ?_⟩
  · rw [mul_add]
    exact Polynomial.natDegree_add_le_of_degree_le hB hB'
  · simp only [h t s hs, h' t s hs, Polynomial.eval_add]
    ring

/-- Products keep the form, and the degrees add: `s²` is replaced by `1 - t²`. -/
private theorem CircleRep.mul {n m : ℕ} {φ ψ : ℝ → ℝ → ℂ} (h : CircleRep n φ)
    (h' : CircleRep m ψ) : CircleRep (n + m) fun t s ↦ φ t s * ψ t s := by
  obtain ⟨A, B, hA, hB, h⟩ := h
  obtain ⟨A', B', hA', hB', h'⟩ := h'
  have hBB : ((1 - Polynomial.X ^ 2) * (B * B')).natDegree ≤ n + m := by
    by_cases h0 : B = 0
    · simp [h0]
    by_cases h0' : B' = 0
    · simp [h0']
    rw [Polynomial.natDegree_X_mul h0] at hB
    rw [Polynomial.natDegree_X_mul h0'] at hB'
    have h2 : (1 - Polynomial.X ^ 2 : ℂ[X]).natDegree ≤ 2 := by compute_degree
    have h3 := Polynomial.natDegree_mul_le_of_le h2 (Polynomial.natDegree_mul_le (p := B) (q := B'))
    omega
  refine ⟨A * A' + (1 - Polynomial.X ^ 2) * (B * B'), A * B' + B * A',
    Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_mul_le_of_le hA hA') hBB,
    ?_, fun t s hs ↦ ?_⟩
  · rw [mul_add, mul_left_comm, ← mul_assoc Polynomial.X B]
    exact Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_mul_le_of_le hA hB')
      (Polynomial.natDegree_mul_le_of_le hB hA')
  · have hs' : (s : ℂ) ^ 2 = 1 - (t : ℂ) ^ 2 := by exact_mod_cast hs
    simp only [h t s hs, h' t s hs, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X]
    linear_combination (B.eval (t : ℂ) * B'.eval (t : ℂ)) * hs'

/-- The `k`-th power has degree at most `k n`. -/
private theorem CircleRep.pow {n : ℕ} {φ : ℝ → ℝ → ℂ} (h : CircleRep n φ) (k : ℕ) :
    CircleRep (k * n) fun t s ↦ φ t s ^ k := by
  induction k with
  | zero => simpa using circleRep_const 0 1
  | succ k ih =>
    rw [add_one_mul]
    simpa only [pow_succ] using ih.mul h

/-- A finite product has degree at most the sum of the degrees. -/
private theorem circleRep_prod {ι : Type*} (s : Finset ι) {n : ι → ℕ} {F : ι → ℝ → ℝ → ℂ}
    (h : ∀ i ∈ s, CircleRep (n i) (F i)) :
    CircleRep (∑ i ∈ s, n i) fun t u ↦ ∏ i ∈ s, F i t u := by
  induction s using Finset.cons_induction with
  | empty => simpa using circleRep_const 0 1
  | cons a s ha ih =>
    simp only [Finset.sum_cons, Finset.prod_cons]
    exact (h a (Finset.mem_cons_self a s)).mul (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))

/-- A finite sum of functions of degree at most `n` has degree at most `n`. -/
private theorem circleRep_sum {ι : Type*} (s : Finset ι) {n : ℕ} {F : ι → ℝ → ℝ → ℂ}
    (h : ∀ i ∈ s, CircleRep n (F i)) : CircleRep n fun t u ↦ ∑ i ∈ s, F i t u := by
  induction s using Finset.cons_induction with
  | empty => simpa using circleRep_const n 0
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))

/-- A polynomial of degree at most `L` along the circle `t a + s b` has the form `A(t) + s B(t)`. -/
private theorem circleRep_eval {L : ℕ} {q : MvPolynomial (Fin (d + 1)) ℂ} (hq : q.totalDegree ≤ L)
    (a b : Fin (d + 1) → ℝ) :
    CircleRep L fun t s ↦ MvPolynomial.eval (fun i ↦ ((t * a i + s * b i : ℝ) : ℂ)) q := by
  have hlin : ∀ i, CircleRep 1 fun t s ↦ ((t * a i + s * b i : ℝ) : ℂ) := fun i ↦ by
    refine ⟨Polynomial.C (a i : ℂ) * Polynomial.X, Polynomial.C (b i : ℂ), ?_, ?_,
      fun t s _ ↦ ?_⟩
    · exact Polynomial.natDegree_C_mul_X_pow_le (a i : ℂ) 1 |>.trans_eq' (by rw [pow_one])
    · rw [mul_comm]
      exact Polynomial.natDegree_C_mul_X_pow_le (b i : ℂ) 1 |>.trans_eq' (by rw [pow_one])
    · push_cast
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
  simp only [MvPolynomial.eval_eq']
  refine circleRep_sum _ fun m hm ↦ ?_
  have hmon := circleRep_prod Finset.univ (n := fun i ↦ m i * 1)
    (F := fun i t s ↦ ((t * a i + s * b i : ℝ) : ℂ) ^ m i) fun i _ ↦ (hlin i).pow (m i)
  have hdeg : ∑ i, m i * 1 ≤ L := by
    refine le_trans (le_of_eq ?_) ((MvPolynomial.le_totalDegree hm).trans hq)
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    simp
  have := (circleRep_const 0 (q.coeff m)).mul (hmon.mono hdeg)
  rwa [zero_add] at this

/-- The points `t e ± √(1-t²) f` of the great circle through `e` and `f ⟂ e`. -/
private theorem exists_greatCircle (hd : 1 ≤ d) (e : Sph d) :
    ∃ f : EuclideanSpace ℝ (Fin (d + 1)), ∀ t s : ℝ, s ^ 2 = 1 - t ^ 2 →
      ∃ x : Sph d, (x : EuclideanSpace ℝ (Fin (d + 1))) =
        t • (e : EuclideanSpace ℝ (Fin (d + 1))) + s • f ∧ sphInner x e = t := by
  obtain ⟨f, hf, -⟩ := exists_isONPair hd e e
  obtain ⟨he, hf1, hef⟩ := hf
  refine ⟨f, fun t s hs ↦ ?_⟩
  have hn : ‖t • (e : EuclideanSpace ℝ (Fin (d + 1))) + s • f‖ = 1 := by
    have h : ‖t • (e : EuclideanSpace ℝ (Fin (d + 1))) + s • f‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hef, norm_smul,
        norm_smul, he, hf1, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      linear_combination hs
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  refine ⟨⟨_, mem_sphere_zero_iff_norm.2 hn⟩, rfl, ?_⟩
  change inner ℝ (t • (e : EuclideanSpace ℝ (Fin (d + 1))) + s • f)
    (e : EuclideanSpace ℝ (Fin (d + 1))) = t
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he,
    real_inner_comm, hef]
  ring

/-- A real element of `Π_L` that depends only on `⟨x, e⟩` is a polynomial of degree at most `L`
in `⟨x, e⟩`. -/
theorem exists_polynomial_of_zonal (hd : 1 ≤ d) (e : Sph d) {L : ℕ} {Q : C(Sph d, ℂ)}
    (hQ : Q ∈ polySpace d L) (hz : ∀ x x', sphInner x e = sphInner x' e → Q x = Q x')
    (hr : ∀ x, (starRingEnd ℂ) (Q x) = Q x) :
    ∃ g : ℝ[X], g.natDegree ≤ L ∧ ∀ x, Q x = ((g.eval (sphInner x e) : ℝ) : ℂ) := by
  obtain ⟨q, hq, rfl⟩ := mem_polySpace.1 hQ
  obtain ⟨f, hf⟩ := exists_greatCircle hd e
  obtain ⟨A, B, hA, -, h⟩ := circleRep_eval hq
    (fun i ↦ (e : EuclideanSpace ℝ (Fin (d + 1))) i) (fun i ↦ f i)
  refine ⟨∑ k ∈ Finset.range (L + 1), Polynomial.C (A.coeff k).re * Polynomial.X ^ k,
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), fun x ↦ ?_⟩
  set t := sphInner x e with ht
  have htI := sphInner_mem_Icc x e
  set s := √(1 - t ^ 2)
  have hs : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith [htI.1, htI.2])
  have key : ∀ s' : ℝ, s' ^ 2 = 1 - t ^ 2 →
      evalSph d q x = A.eval (t : ℂ) + s' * B.eval (t : ℂ) := by
    intro s' hs'
    obtain ⟨y, hy, hye⟩ := hf t s' hs'
    rw [hz x y (ht.symm.trans hye.symm), evalSph_apply, ← h t s' hs']
    have hfun : (fun i ↦ (((y : EuclideanSpace ℝ (Fin (d + 1))) i : ℝ) : ℂ)) =
        fun i ↦ ((t * (e : EuclideanSpace ℝ (Fin (d + 1))) i + s' * f i : ℝ) : ℂ) := by
      funext i
      rw [hy]
      simp
    rw [hfun]
  have hQA : evalSph d q x = A.eval (t : ℂ) := by
    have h1 := key s hs
    have h2 := key (-s) (by rw [neg_sq]; exact hs)
    push_cast at h2
    linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2
  have hre : (evalSph d q x).re = evalSph d q x := Complex.conj_eq_iff_re.1 (hr x)
  rw [← hre, hQA, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hA), Polynomial.eval_finsetSum]
  congr 1
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_C_mul, Polynomial.eval_pow, Polynomial.eval_X, ← Complex.ofReal_pow,
    Complex.re_mul_ofReal]

end HarmonicEnsemble
