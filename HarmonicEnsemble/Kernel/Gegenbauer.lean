/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Defs
public import TauCeti.Analysis.OrthogonalPolynomials.Jacobi
import TauCeti.RingTheory.Polynomial.Jacobi.Derivative

/-!
# The Gegenbauer and Jacobi polynomials of the kernels

The facts on the polynomials `C_k^{(d-1)/2}` and `P_L^{(1+λ, λ)}`, `λ = (d - 2) / 2`, of the
paper that the reproducing kernels need: the values at `1`, the relation
`C_k^{(d-1)/2} = (d-1)_k / (d/2)_k P_k^{(d/2-1, d/2-1)}`, the three-term recurrence of `C_k`, and
the characterization of the Jacobi polynomials by orthogonality.

The relation is proved by induction on `k`: both sides have the same derivative and the same value
at `1`.
-/

public section

open MeasureTheory Set Filter Topology Module Polynomial

namespace HarmonicEnsemble

variable {d : ℕ}

/-- `P_L^{(1+λ, λ)}(1) = Γ(L + d/2 + 1) / (Γ(L + 1) Γ(d/2 + 1))`. -/
theorem eval_one_jacobiPoly_eq (d L : ℕ) : (jacobiPoly d L).eval 1 =
    Real.Gamma (L + (d : ℝ) / 2 + 1) / (Real.Gamma (L + 1) * Real.Gamma ((d : ℝ) / 2 + 1)) := by
  have hG : ∀ n : ℕ, Real.Gamma (n + (d : ℝ) / 2 + 1) =
      (ascPochhammer ℝ n).eval ((d : ℝ) / 2 + 1) * Real.Gamma ((d : ℝ) / 2 + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℝ) + (d : ℝ) / 2 + 1 = (n + (d : ℝ) / 2 + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity), ih, ascPochhammer_succ_eval]
      ring
  have : Real.Gamma ((d : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [hG, Real.Gamma_nat_eq_factorial, jacobiPoly, Polynomial.eval_one_jacobi,
    ← Polynomial.eval_eq_smeval, Rat.smul_def]
  push_cast
  field_simp

/-- `C_k^{(d-1)/2}(1) = binom(d+k-2, k)`. -/
theorem eval_one_gegenbauerPoly (hd : 2 ≤ d) (k : ℕ) :
    (gegenbauerPoly d k).eval 1 = ((d + k - 2).choose k : ℝ) := by
  have h2 : 2 * (((d : ℝ) - 1) / 2) = ((d - 2 + 1 : ℕ) : ℝ) := by
    rw [show d - 2 + 1 = d - 1 by omega, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [gegenbauerPoly, Polynomial.eval_one_gegenbauer, ← Polynomial.eval_eq_smeval, h2,
    ← ascPochhammer_eval_cast, ascPochhammer_nat_eq_ascFactorial,
    Nat.ascFactorial_eq_factorial_mul_choose, show d - 2 + k = d + k - 2 by omega, Rat.smul_def]
  push_cast
  field_simp

/-- `P_k^{(α,β)}(1) = (α + 1)_k / k!`, as real numbers. -/
theorem eval_one_jacobi_eq_div (α β : ℝ) (k : ℕ) :
    (Polynomial.jacobi α β k).eval 1 = (ascPochhammer ℝ k).eval (α + 1) / k.factorial := by
  rw [Polynomial.eval_one_jacobi, ← Polynomial.eval_eq_smeval, Rat.smul_def]
  push_cast
  ring

/-- The value at `1` of the Gegenbauer polynomial, with the rising factorial evaluated. -/
private theorem eval_one_gegenbauer_real (lam : ℝ) (k : ℕ) :
    (Polynomial.gegenbauer lam k).eval 1 = (ascPochhammer ℝ k).eval (2 * lam) / k.factorial := by
  rw [Polynomial.eval_one_gegenbauer, ← Polynomial.eval_eq_smeval, Rat.smul_def]
  push_cast
  ring

/-- `C_k^λ = (2λ)_k / (λ+1/2)_k · P_k^{(λ-1/2, λ-1/2)}` for `λ > -1/2`. -/
private theorem gegenbauer_eq_jacobi (k : ℕ) : ∀ lam : ℝ, -(1 / 2) < lam →
    Polynomial.gegenbauer lam k =
      Polynomial.C ((ascPochhammer ℝ k).eval (2 * lam) /
          (ascPochhammer ℝ k).eval (lam + 1 / 2)) *
        Polynomial.jacobi (lam - 1 / 2) (lam - 1 / 2) k := by
  induction k with
  | zero =>
    intro lam _
    simp
  | succ k ih =>
    intro lam hlam
    have hpos : ∀ n, 0 < (ascPochhammer ℝ n).eval (lam + 1 / 2) := fun n ↦
      ascPochhammer_pos n _ (by linarith)
    set c := (ascPochhammer ℝ (k + 1)).eval (2 * lam) /
      (ascPochhammer ℝ (k + 1)).eval (lam + 1 / 2) with hc
    have hsucc : ∀ x : ℝ, (ascPochhammer ℝ (k + 1)).eval x =
        x * (ascPochhammer ℝ k).eval (x + 1) := fun x ↦ by
      simp [ascPochhammer_succ_left, Polynomial.eval_comp]
    have hkey : (ascPochhammer ℝ (k + 1)).eval (2 * lam) * (2 * lam + k + 1) =
        2 * lam * (2 * lam + 1) * (ascPochhammer ℝ k).eval (2 * lam + 2) := by
      have h1 := ascPochhammer_succ_eval k (2 * lam + 1)
      rw [hsucc (2 * lam + 1), show 2 * lam + 1 + 1 = 2 * lam + 2 by ring] at h1
      rw [hsucc (2 * lam)]
      linear_combination (-2 * lam) * h1
    have hcoef : 2 * lam * ((ascPochhammer ℝ k).eval (2 * (lam + 1)) /
        (ascPochhammer ℝ k).eval (lam + 1 + 1 / 2)) = c * (((k : ℝ) + 2 * lam + 1) / 2) := by
      have h1 : (ascPochhammer ℝ (k + 1)).eval (lam + 1 / 2) =
          (lam + 1 / 2) * (ascPochhammer ℝ k).eval (lam + 1 + 1 / 2) := by
        rw [hsucc, show lam + 1 / 2 + 1 = lam + 1 + 1 / 2 by ring]
      have h2 : (ascPochhammer ℝ k).eval (lam + 1 + 1 / 2) ≠ 0 :=
        (ascPochhammer_pos k _ (by linarith)).ne'
      have h3 : lam + 1 / 2 ≠ 0 := by linarith
      have : lam * 2 + 1 ≠ 0 := by linarith
      rw [hc, h1, show 2 * (lam + 1) = 2 * lam + 2 by ring]
      generalize (ascPochhammer ℝ (k + 1)).eval (2 * lam) = A at hkey ⊢
      generalize (ascPochhammer ℝ k).eval (2 * lam + 2) = P at hkey ⊢
      generalize (ascPochhammer ℝ k).eval (lam + 1 + 1 / 2) = R at h2 ⊢
      rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h3 h2)] at *
      field_simp
      linear_combination (-1 : ℝ) * hkey
    have hder : Polynomial.derivative (Polynomial.gegenbauer lam (k + 1) -
        Polynomial.C c * Polynomial.jacobi (lam - 1 / 2) (lam - 1 / 2) (k + 1)) = 0 := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.derivative_gegenbauer,
        Polynomial.derivative_jacobi, ih (lam + 1) (by linarith),
        show lam - 1 / 2 + 1 = lam + 1 - 1 / 2 by ring, Algebra.smul_def, sub_eq_zero]
      have h2 : algebraMap ℚ ℝ[X] (1 / 2) = Polynomial.C (1 / 2 : ℝ) := by
        rw [Polynomial.algebraMap_apply]
        norm_num
      rw [h2, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul,
        ← Polynomial.C_mul, hcoef]
      congr 2
      ring
    have hC := Polynomial.eq_C_of_derivative_eq_zero hder
    have h1 : (Polynomial.gegenbauer lam (k + 1) -
        Polynomial.C c * Polynomial.jacobi (lam - 1 / 2) (lam - 1 / 2) (k + 1)).eval 1 = 0 := by
      rw [Polynomial.eval_sub, Polynomial.eval_C_mul, eval_one_gegenbauer_real,
        eval_one_jacobi_eq_div, show lam - 1 / 2 + 1 = lam + 1 / 2 by ring, hc]
      rw [div_mul_div_cancel₀ (hpos (k + 1)).ne', sub_self]
    rw [hC, Polynomial.eval_C] at h1
    rw [h1, map_zero, sub_eq_zero] at hC
    exact hC

/-- `C_k^{(d-1)/2} = (d-1)_k / (d/2)_k · P_k^{(d/2-1, d/2-1)}`. -/
theorem gegenbauerPoly_eq_jacobi (hd : 1 ≤ d) (k : ℕ) : gegenbauerPoly d k =
    Polynomial.C ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (ascPochhammer ℝ k).eval ((d : ℝ) / 2)) *
      Polynomial.jacobi ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) k := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [gegenbauerPoly, gegenbauer_eq_jacobi k _ (by linarith),
    show 2 * (((d : ℝ) - 1) / 2) = d - 1 by ring,
    show ((d : ℝ) - 1) / 2 + 1 / 2 = d / 2 by ring,
    show ((d : ℝ) - 1) / 2 - 1 / 2 = d / 2 - 1 by ring]

/-- The coefficient of `X^m` in `C_{m+2j}^λ`. -/
private theorem coeff_gegenbauer_add (lam : ℝ) {n m j : ℕ} (h : n = m + 2 * j) :
    (Polynomial.gegenbauer lam n).coeff m =
      (-1) ^ j * 2 ^ m * (ascPochhammer ℝ (m + j)).eval lam / (j.factorial * m.factorial) := by
  have hm : n - 2 * j = m := by omega
  have hmj : n - j = m + j := by omega
  have := Polynomial.coeff_gegenbauer lam (n := n) (k := j) (by omega)
  rw [hm, hmj, ← Polynomial.eval_eq_smeval, Rat.smul_def] at this
  rw [this]
  push_cast
  ring

/-- The three-term recurrence of `C_n^λ`, coefficient by coefficient. -/
private theorem coeff_gegenbauer_succ_succ (lam : ℝ) (k m : ℕ) :
    ((k : ℝ) + 2) * (Polynomial.gegenbauer lam (k + 2)).coeff m =
      2 * (k + 1 + lam) * (Polynomial.X * Polynomial.gegenbauer lam (k + 1)).coeff m -
        (k + 2 * lam) * (Polynomial.gegenbauer lam k).coeff m := by
  by_cases h : ∃ j, k + 2 = m + 2 * j
  · obtain ⟨j, hj⟩ := h
    cases m with
    | zero =>
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [Polynomial.coeff_X_mul_zero, coeff_gegenbauer_add lam hj,
        coeff_gegenbauer_add lam (show k = 0 + 2 * i by omega),
        show 0 + (i + 1) = 0 + i + 1 by omega, ascPochhammer_succ_eval, Nat.factorial_succ,
        show (k : ℝ) = 2 * i by exact_mod_cast (show k = 2 * i by omega)]
      push_cast
      field_simp
      ring
    | succ m =>
      rw [Polynomial.coeff_X_mul]
      cases j with
      | zero =>
        have hk : m = k + 1 := by omega
        subst hk
        rw [coeff_gegenbauer_add lam (show k + 2 = k + 1 + 1 + 2 * 0 by omega),
          coeff_gegenbauer_add lam (show k + 1 = k + 1 + 2 * 0 by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt
            ((Polynomial.natDegree_gegenbauer_le lam k).trans_lt (by omega : k < k + 1 + 1)),
          show k + 1 + 1 + 0 = k + 1 + 0 + 1 by omega, ascPochhammer_succ_eval,
          Nat.factorial_succ (k + 1), pow_succ 2 (k + 1)]
        push_cast
        field_simp
        ring
      | succ i =>
        have hk : (k : ℝ) = m + 2 * i + 1 := by
          exact_mod_cast (show k = m + 2 * i + 1 by omega)
        rw [coeff_gegenbauer_add lam hj,
          coeff_gegenbauer_add lam (show k + 1 = m + 2 * (i + 1) by omega),
          coeff_gegenbauer_add lam (show k = m + 1 + 2 * i by omega),
          show m + 1 + (i + 1) = m + i + 1 + 1 by omega,
          show m + (i + 1) = m + i + 1 by omega, show m + 1 + i = m + i + 1 by omega,
          ascPochhammer_succ_eval (m + i + 1), Nat.factorial_succ i, Nat.factorial_succ m,
          pow_succ 2 m, hk]
        push_cast
        field_simp
        ring
  · have h0 : ∀ n, (n = k + 2 ∨ n = k) → (Polynomial.gegenbauer lam n).coeff m = 0 := by
      intro n hn
      by_cases hm : n < m
      · exact Polynomial.coeff_gegenbauer_of_lt lam hm
      refine Polynomial.coeff_gegenbauer_eq_zero_of_mod_two_ne lam fun hmod ↦ h ?_
      rcases hn with rfl | rfl
      · exact ⟨(k + 2 - m) / 2, by omega⟩
      · exact ⟨(n - m) / 2 + 1, by omega⟩
    have h1 : (Polynomial.X * Polynomial.gegenbauer lam (k + 1)).coeff m = 0 := by
      cases m with
      | zero => exact Polynomial.coeff_X_mul_zero _
      | succ m =>
        rw [Polynomial.coeff_X_mul]
        by_cases hm : k + 1 < m
        · exact Polynomial.coeff_gegenbauer_of_lt lam hm
        refine Polynomial.coeff_gegenbauer_eq_zero_of_mod_two_ne lam fun hmod ↦ h ?_
        exact ⟨(k + 1 - m) / 2, by omega⟩
    rw [h0 _ (Or.inl rfl), h0 _ (Or.inr rfl), h1]
    ring

/-- The three-term recurrence of the Gegenbauer polynomials. -/
theorem gegenbauerPoly_succ_succ (d k : ℕ) :
    Polynomial.C ((k : ℝ) + 2) * gegenbauerPoly d (k + 2) =
      Polynomial.C (2 * (k : ℝ) + d + 1) * Polynomial.X * gegenbauerPoly d (k + 1) -
        Polynomial.C ((k : ℝ) + d - 1) * gegenbauerPoly d k := by
  ext m
  have h := coeff_gegenbauer_succ_succ (((d : ℝ) - 1) / 2) k m
  rw [show 2 * ((k : ℝ) + 1 + ((d : ℝ) - 1) / 2) = 2 * k + d + 1 by ring,
    show (k : ℝ) + 2 * (((d : ℝ) - 1) / 2) = k + d - 1 by ring] at h
  simpa only [gegenbauerPoly, Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc] using h

/-- A polynomial of degree at most `n` orthogonal to all polynomials of degree less than `n` is a
multiple of the Jacobi polynomial. -/
theorem eq_C_mul_jacobi {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ} {g : ℝ[X]}
    (hg : g.natDegree ≤ n)
    (ho : ∀ r : ℝ[X], r.degree < n → ∫ t, g.eval t * r.eval t ∂Polynomial.jacobiMeasure α β = 0) :
    ∃ c : ℝ, g = Polynomial.C c * Polynomial.jacobi α β n := by
  have hμ := TauCeti.OrthogonalPolynomials.isOrthogonalityMeasure_jacobiMeasure hα hβ
  have hn := hμ.natCast_le_encard_support n
  have hne : (Polynomial.jacobi α β n).coeff n ≠ 0 := Polynomial.coeff_jacobi_self_ne_zero
    (Polynomial.ascPochhammer_smeval_ne_zero_of_neg_two_lt_add (by linarith) n)
  -- Subtracting a multiple of `P_n^{(α, β)}` leaves a polynomial `h` of degree less than `n`.
  set c := g.coeff n / (Polynomial.jacobi α β n).coeff n with hc
  refine ⟨c, ?_⟩
  set h := g - Polynomial.C c * Polynomial.jacobi α β n with hh
  have hdeg : h.degree < n := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rcases hm.eq_or_lt with rfl | hm
    · rw [hh, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hc, div_mul_cancel₀ _ hne, sub_self]
    · rw [hh, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (hg.trans_lt hm),
        Polynomial.coeff_eq_zero_of_natDegree_lt
          ((Polynomial.natDegree_jacobi_le α β n).trans_lt hm), mul_zero, sub_self]
  -- Then the monic orthogonal polynomial plus `h` is again monic and orthogonal.
  set p := TauCeti.OrthogonalPolynomials.monic (Polynomial.jacobiMeasure α β) n with hp
  have hint := Polynomial.integrable_eval_jacobiMeasure (α := α) (β := β) hα hβ
  have hdegp : h.degree < p.degree := by rwa [TauCeti.OrthogonalPolynomials.degree_monic]
  have key : p + h = p := by
    refine TauCeti.OrthogonalPolynomials.eq_monic hμ.integrable_pow hn
      ((TauCeti.OrthogonalPolynomials.monic_monic _ _).add_of_left hdegp)
      (by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdegp,
        TauCeti.OrthogonalPolynomials.natDegree_monic])
      fun q hq ↦ ?_
    have hqd : q.degree < n := Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hq)
    have hgq : ∫ t, g.eval t * q.eval t ∂Polynomial.jacobiMeasure α β = 0 := ho q hqd
    have hJq : ∫ t, q.eval t * (Polynomial.jacobi α β n).eval t
        ∂Polynomial.jacobiMeasure α β = 0 :=
      Polynomial.integral_eval_mul_jacobi_jacobiMeasure_of_degree_lt hα hβ hqd
    have hpq : ∫ t, p.eval t * q.eval t ∂Polynomial.jacobiMeasure α β = 0 := by
      rw [hp, TauCeti.OrthogonalPolynomials.monic_jacobiMeasure hα hβ]
      simp only [Polynomial.eval_C_mul, mul_assoc, mul_comm ((Polynomial.jacobi α β n).eval _)]
      rw [integral_const_mul, hJq, mul_zero]
    have i1 : Integrable (fun t ↦ p.eval t * q.eval t) (Polynomial.jacobiMeasure α β) := by
      simpa only [Polynomial.eval_mul] using hint (p * q)
    have i2 : Integrable (fun t ↦ g.eval t * q.eval t) (Polynomial.jacobiMeasure α β) := by
      simpa only [Polynomial.eval_mul] using hint (g * q)
    have i3 : Integrable (fun t ↦ c * (q.eval t * (Polynomial.jacobi α β n).eval t))
        (Polynomial.jacobiMeasure α β) :=
      (by simpa only [Polynomial.eval_mul] using hint (q * Polynomial.jacobi α β n) :
        Integrable _ _).const_mul c
    have e : ∀ t, (p + h).eval t * q.eval t = p.eval t * q.eval t +
        (g.eval t * q.eval t - c * (q.eval t * (Polynomial.jacobi α β n).eval t)) := fun t ↦ by
      rw [hh, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C_mul]
      ring
    rw [TauCeti.OrthogonalPolynomials.pairing_def]
    simp only [e]
    have i4 : Integrable (fun t ↦ g.eval t * q.eval t -
        c * (q.eval t * (Polynomial.jacobi α β n).eval t)) (Polynomial.jacobiMeasure α β) :=
      i2.sub i3
    rw [integral_add i1 i4, integral_sub i2 i3, integral_const_mul, hpq, hgq, hJq]
    ring
  rw [← sub_eq_zero, ← hh]
  exact add_eq_left.1 key

/-- `P_0^{(1+λ, λ)} = 1`. -/
theorem jacobiPoly_zero (d : ℕ) : jacobiPoly d 0 = 1 := by
  have hdeg : (jacobiPoly d 0).natDegree ≤ 0 := Polynomial.natDegree_jacobi_le _ _ 0
  rw [Polynomial.eq_C_of_natDegree_le_zero hdeg, jacobiPoly, Polynomial.coeff_jacobi_self]
  simp

end HarmonicEnsemble
