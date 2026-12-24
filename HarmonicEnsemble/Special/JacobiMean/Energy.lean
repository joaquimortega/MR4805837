/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Special.JacobiMean.ODE

/-!
# The energy `E = u² + u'²/N²` and its value `E₀` at `π/2`

`E` is almost constant on `[1/L, π - 1/L]`, and the norm of `u` gives
`E₀ ≤ (1 + C log L / L) / (π L)`.

## Implementation notes

NOTEBOOK: the paper bounds `cos²` by `1` in the asymptotic formula (2), which gives twice the
constant printed. The constant printed needs the mean value `1/2` of `cos²`. Here it comes from
the differential equation: `u² = E/2 - ((u u')' + q u²) / (2 N²)`.
-/

public section

open Set MeasureTheory intervalIntegral

namespace HarmonicEnsemble.JacobiMean

/-- `m(t) = min t (π - t)`, the distance to the ends. -/
@[expose] noncomputable def meanDist (t : ℝ) : ℝ := min t (Real.pi - t)

/-- `Q = π² d² / 8`. -/
@[expose] noncomputable def meanBigQ (d : ℕ) : ℝ := Real.pi ^ 2 * (d : ℝ) ^ 2 / 8

/-- `M = e^Q`. -/
@[expose] noncomputable def meanBigM (d : ℕ) : ℝ := Real.exp (meanBigQ d)

variable {d L : ℕ} {t : ℝ}

/-- `Q` is nonnegative. -/
lemma meanBigQ_nonneg (d : ℕ) : 0 ≤ meanBigQ d := by
  rw [meanBigQ]
  positivity

/-- `M` is nonnegative. -/
lemma meanBigM_nonneg (d : ℕ) : 0 ≤ meanBigM d := (Real.exp_pos _).le

/-- `m` is positive on `(0, π)`. -/
lemma meanDist_pos (h0 : 0 < t) (hπ : t < Real.pi) : 0 < meanDist t :=
  lt_min h0 (by linarith)

/-- `|q| ≤ Q / m²`. -/
lemma abs_meanQ_le (hd : 1 ≤ d) (h0 : 0 < t) (hπ : t < Real.pi) :
    |meanQ d t| ≤ meanBigQ d / meanDist t ^ 2 := by
  have hpi := Real.pi_pos
  have hm := meanDist_pos h0 hπ
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hs, hc⟩ := div_pi_le_sin_half_and_cos_half h0.le hπ.le
  have h1 : meanDist t / Real.pi ≤ Real.sin (t / 2) :=
    (div_le_div_of_nonneg_right (min_le_left _ _) hpi.le).trans hs
  have h2 : meanDist t / Real.pi ≤ Real.cos (t / 2) :=
    (div_le_div_of_nonneg_right (min_le_right _ _) hpi.le).trans hc
  have key : ∀ a x : ℝ, meanDist t / Real.pi ≤ x →
      |a / (4 * x ^ 2)| ≤ |a| * (Real.pi ^ 2 / (4 * meanDist t ^ 2)) := by
    intro a x hx
    have hx0 : 0 < x := (div_pos hm hpi).trans_le hx
    have h3 := pow_le_pow_left₀ (div_pos hm hpi).le hx 2
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * x ^ 2), div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left h3 zero_le_four)).trans_eq ?_
    field_simp
  have hab : |1 / 4 - ((d : ℝ) / 2) ^ 2| + |1 / 4 - ((d : ℝ) / 2 - 1) ^ 2| ≤ (d : ℝ) ^ 2 / 2 := by
    have e1 : |1 / 4 - ((d : ℝ) / 2) ^ 2| = ((d : ℝ) / 2) ^ 2 - 1 / 4 := by
      rw [abs_sub_comm, abs_of_nonneg]
      nlinarith
    have e2 : |1 / 4 - ((d : ℝ) / 2 - 1) ^ 2| ≤ ((d : ℝ) / 2) ^ 2 - d + 5 / 4 ∧
        |1 / 4 - ((d : ℝ) / 2 - 1) ^ 2| ≤ (d : ℝ) ^ 2 / 2 - (((d : ℝ) / 2) ^ 2 - 1 / 4) := by
      constructor <;> rw [abs_le] <;> constructor <;> nlinarith
    rw [e1]
    linarith [e2.2]
  refine (abs_add_le _ _).trans ((add_le_add (key _ _ h1) (key _ _ h2)).trans ?_)
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right hab (by positivity)).trans_eq ?_
  rw [meanBigQ]
  field_simp
  ring

/-- `G ≥ 0` on `[0, π]`. -/
lemma meanG_nonneg (d : ℕ) (h0 : 0 ≤ t) (hπ : t ≤ Real.pi) : 0 ≤ meanG d t := by
  obtain ⟨hs, hc⟩ := sin_cos_half_nonneg h0 hπ
  exact mul_nonneg (pow_nonneg hs _) (pow_nonneg hc _)

/-- `u² ≤ E`. -/
lemma meanG_mul_sq_le_meanE (h0 : 0 ≤ t) (hπ : t ≤ Real.pi) :
    meanG d t * meanV d L t ^ 2 ≤ meanE d L t :=
  mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _)))
    (meanG_nonneg d h0 hπ)

/-- `E ≥ 0` on `[0, π]`. -/
private lemma meanE_nonneg (h0 : 0 ≤ t) (hπ : t ≤ Real.pi) : 0 ≤ meanE d L t :=
  (mul_nonneg (meanG_nonneg d h0 hπ) (sq_nonneg _)).trans (meanG_mul_sq_le_meanE h0 hπ)

/-- `E(π/2) ≥ 0`. -/
lemma meanE_pi_div_two_nonneg (d L : ℕ) : 0 ≤ meanE d L (Real.pi / 2) :=
  meanE_nonneg (by positivity) (half_le_self Real.pi_pos.le)

/-- `|u u'| ≤ N E / 2`. -/
lemma abs_meanGVZ_le (hd : 1 ≤ d) (h0 : 0 ≤ t) (hπ : t ≤ Real.pi) :
    |meanG d t * meanV d L t * meanZ d L t| ≤ meanN d L * meanE d L t / 2 := by
  have hN := meanN_pos (L := L) hd
  have hG := meanG_nonneg d h0 hπ
  have h : |meanV d L t * meanZ d L t| ≤
      meanN d L * (meanV d L t ^ 2 + meanZ d L t ^ 2 / meanN d L ^ 2) / 2 := by
    have e : meanN d L * (meanV d L t ^ 2 + meanZ d L t ^ 2 / meanN d L ^ 2) / 2 =
        ((meanN d L * meanV d L t) ^ 2 + meanZ d L t ^ 2) / (2 * meanN d L) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have h1 := two_mul_le_add_sq (meanN d L * |meanV d L t|) |meanZ d L t|
    rw [mul_pow, sq_abs, sq_abs, ← mul_pow] at h1
    rw [abs_mul]
    linarith
  rw [mul_assoc, abs_mul, abs_of_nonneg hG, meanE]
  exact (mul_le_mul_of_nonneg_left h hG).trans_eq (by ring)

/-- `|E'| ≤ Q E / (L m²)`. -/
private lemma abs_deriv_meanE_le (hd : 1 ≤ d) (hL : 1 ≤ L) (h0 : 0 < t) (hπ : t < Real.pi) :
    |(-2 * meanQ d t * (meanG d t * meanV d L t * meanZ d L t) / meanN d L ^ 2)| ≤
      meanBigQ d / L / meanDist t ^ 2 * meanE d L t := by
  have hN := meanN_pos (L := L) hd
  have hNL := natCast_le_meanN d L
  have hm := meanDist_pos h0 hπ
  have hQ := meanBigQ_nonneg d
  have hE := meanE_nonneg (d := d) (L := L) h0.le hπ.le
  rw [abs_div, abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos (pow_pos hN 2)]
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (abs_meanQ_le hd h0 hπ) zero_le_two)
    (abs_meanGVZ_le (L := L) hd h0.le hπ.le) (abs_nonneg _) (by positivity)
  refine (div_le_div_of_nonneg_right h1 (by positivity)).trans ?_
  have e : 2 * (meanBigQ d / meanDist t ^ 2) * (meanN d L * meanE d L t / 2) / meanN d L ^ 2 =
      meanBigQ d / meanN d L / meanDist t ^ 2 * meanE d L t := by
    field_simp
  rw [e]
  gcongr

/-- Gronwall in both directions: if `|f'| ≤ F' f` and `f ≥ 0`, then
`f x ≤ f y e^{|F x - F y|}`. -/
private lemma le_mul_exp_abs_sub {f f' F F' : ℝ → ℝ} {a b x y : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hF : ∀ t ∈ Icc a b, HasDerivAt F (F' t) t)
    (h : ∀ t ∈ Icc a b, |f' t| ≤ F' t * f t) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hy0 : 0 ≤ f y) : f x ≤ f y * Real.exp |F x - F y| := by
  have key : ∀ s : ℝ, ∀ t ∈ Icc a b, HasDerivAt (fun t => f t * Real.exp (s * F t))
      ((f' t + s * F' t * f t) * Real.exp (s * F t)) t := fun s t ht =>
    ((hf t ht).mul ((hF t ht).const_mul s).exp).congr_deriv (by ring)
  have cont : ∀ s : ℝ, ContinuousOn (fun t => f t * Real.exp (s * F t)) (Icc a b) :=
    fun s t ht => (key s t ht).continuousAt.continuousWithinAt
  rcases le_total y x with hyx | hxy
  · have hanti : AntitoneOn (fun t => f t * Real.exp (-1 * F t)) (Icc a b) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (cont _)
        (fun t ht => (key _ t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
      have ht' := interior_subset ht
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
      linarith [(abs_le.1 (h t ht')).2]
    have h1 := mul_le_mul_of_nonneg_right (hanti hy hx hyx) (Real.exp_pos (F x)).le
    simp only [neg_one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      mul_one] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hy0)
    linarith [le_abs_self (F x - F y)]
  · have hmono : MonotoneOn (fun t => f t * Real.exp (1 * F t)) (Icc a b) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (cont _)
        (fun t ht => (key _ t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
      have ht' := interior_subset ht
      refine mul_nonneg ?_ (Real.exp_pos _).le
      linarith [(abs_le.1 (h t ht')).1]
    have h1 := mul_le_mul_of_nonneg_right (hmono hx hy hxy) (Real.exp_pos (-F x)).le
    simp only [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      mul_one] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hy0)
    linarith [neg_le_abs (F x - F y)]

/-- Basic facts for `L ≥ 2`: `0 < 1/L ≤ 1/2`. -/
lemma one_div_natCast_mem (hL : 2 ≤ L) : 0 < 1 / (L : ℝ) ∧ 1 / (L : ℝ) ≤ 1 / 2 := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  exact ⟨by positivity, one_div_le_one_div_of_le two_pos hL'⟩

/-- On `[1/L, π - 1/L]`: `0 < t < π` and `L m(t) ≥ 1`. -/
lemma mem_Icc_facts (hL : 2 ≤ L) (ht : t ∈ Icc (1 / (L : ℝ)) (Real.pi - 1 / L)) :
    0 < t ∧ t < Real.pi ∧ 1 ≤ L * meanDist t := by
  obtain ⟨h1, _⟩ := one_div_natCast_mem hL
  have hL' : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine ⟨h1.trans_le ht.1, by linarith [ht.2], ?_⟩
  have h : 1 / (L : ℝ) ≤ meanDist t := le_min ht.1 (by linarith [ht.2])
  rwa [div_le_iff₀' hL'] at h

/-- `E x ≤ E(π/2) e^{Q/(L m x)}` and `E(π/2) ≤ E x e^{Q/(L m x)}`. -/
private lemma meanE_le_mul_exp (hd : 1 ≤ d) (hL : 2 ≤ L)
    (ht : t ∈ Icc (1 / (L : ℝ)) (Real.pi - 1 / L)) :
    meanE d L t ≤ meanE d L (Real.pi / 2) * Real.exp (meanBigQ d / L / meanDist t) ∧
      meanE d L (Real.pi / 2) ≤ meanE d L t * Real.exp (meanBigQ d / L / meanDist t) := by
  have hpi := Real.pi_gt_three
  obtain ⟨h1, h2⟩ := one_div_natCast_mem hL
  obtain ⟨ht0, htπ, _⟩ := mem_Icc_facts hL ht
  set K : ℝ := meanBigQ d / L
  have hK0 : 0 ≤ K := div_nonneg (meanBigQ_nonneg d) L.cast_nonneg
  have main : ∀ (a b : ℝ) (F : ℝ → ℝ), t ∈ Icc a b → Real.pi / 2 ∈ Icc a b →
      (∀ s ∈ Icc a b, 0 < s ∧ s < Real.pi) →
      (∀ s ∈ Icc a b, HasDerivAt F (K / meanDist s ^ 2) s) →
      |F t - F (Real.pi / 2)| ≤ K / meanDist t →
      meanE d L t ≤ meanE d L (Real.pi / 2) * Real.exp (K / meanDist t) ∧
        meanE d L (Real.pi / 2) ≤ meanE d L t * Real.exp (K / meanDist t) := by
    intro a b F hta hpa hI hF hbd
    have hf : ∀ s ∈ Icc a b, HasDerivAt (meanE d L)
        (-2 * meanQ d s * (meanG d s * meanV d L s * meanZ d L s) / meanN d L ^ 2) s := by
      intro s hs
      obtain ⟨hsin, hcos⟩ := sin_cos_half_pos (hI s hs).1 (hI s hs).2
      exact hasDerivAt_meanE hd hsin.ne' hcos.ne'
    have hb : ∀ s ∈ Icc a b,
        |(-2 * meanQ d s * (meanG d s * meanV d L s * meanZ d L s) / meanN d L ^ 2)| ≤
          K / meanDist s ^ 2 * meanE d L s := fun s hs =>
      abs_deriv_meanE_le hd (by omega) (hI s hs).1 (hI s hs).2
    have hpos : ∀ s ∈ Icc a b, 0 ≤ meanE d L s := fun s hs =>
      meanE_nonneg (hI s hs).1.le (hI s hs).2.le
    refine ⟨(le_mul_exp_abs_sub hf hF hb hta hpa (hpos _ hpa)).trans ?_,
      (le_mul_exp_abs_sub hf hF hb hpa hta (hpos _ hta)).trans ?_⟩
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hbd) (hpos _ hpa)
    · rw [abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hbd) (hpos _ hta)
  rcases le_total t (Real.pi / 2) with h | h
  · have hm : meanDist t = t := min_eq_left (by linarith)
    refine main (1 / L) (Real.pi / 2) (fun s => -(K / s)) ⟨ht.1, h⟩
      ⟨by linarith, le_rfl⟩ (fun s hs => ⟨h1.trans_le hs.1, by linarith [hs.2]⟩) ?_ ?_
    · intro s hs
      have hs0 : 0 < s := h1.trans_le hs.1
      have e : meanDist s = s := min_eq_left (by linarith [hs.2])
      refine (((hasDerivAt_const s K).div (hasDerivAt_id s) hs0.ne').neg).congr_deriv ?_
      rw [e, id_eq]
      ring
    · have hle : K / (Real.pi / 2) ≤ K / t := div_le_div_of_nonneg_left hK0 ht0 h
      have h0 : 0 ≤ K / (Real.pi / 2) := by positivity
      rw [hm, abs_le]
      constructor <;> linarith
  · have hm : meanDist t = Real.pi - t := min_eq_right (by linarith)
    refine main (Real.pi / 2) (Real.pi - 1 / L) (fun s => K / (Real.pi - s)) ⟨h, ht.2⟩
      ⟨le_rfl, by linarith⟩ (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) ?_ ?_
    · intro s hs
      have hs0 : 0 < Real.pi - s := by linarith [hs.2]
      have e : meanDist s = Real.pi - s := min_eq_right (by linarith [hs.1])
      refine ((hasDerivAt_const s K).div ((hasDerivAt_id s).const_sub Real.pi)
        hs0.ne').congr_deriv ?_
      rw [e, id_eq]
      ring
    · have hle : K / (Real.pi - Real.pi / 2) ≤ K / (Real.pi - t) :=
        div_le_div_of_nonneg_left hK0 (by linarith [ht.2]) (by linarith)
      have h0 : 0 ≤ K / (Real.pi - Real.pi / 2) := by
        rw [sub_half]
        positivity
      rw [hm, abs_le]
      constructor <;> linarith

/-- On `[1/L, π - 1/L]` the energy is almost constant:
`E₀ (1 - Q/(L m)) ≤ E ≤ E₀ (1 + Q M/(L m))`, and `E ≤ M E₀`. -/
lemma meanE_bounds (hd : 1 ≤ d) (hL : 2 ≤ L) (ht : t ∈ Icc (1 / (L : ℝ)) (Real.pi - 1 / L)) :
    meanE d L (Real.pi / 2) * (1 - meanBigQ d / L / meanDist t) ≤ meanE d L t ∧
      meanE d L t ≤ meanE d L (Real.pi / 2) *
        (1 + meanBigQ d * meanBigM d / L / meanDist t) ∧
      meanE d L t ≤ meanBigM d * meanE d L (Real.pi / 2) := by
  obtain ⟨ht0, htπ, hLm⟩ := mem_Icc_facts hL ht
  obtain ⟨h1, h2⟩ := meanE_le_mul_exp hd hL ht
  have hm := meanDist_pos ht0 htπ
  have hQ := meanBigQ_nonneg d
  have hE0 := meanE_pi_div_two_nonneg d L
  set y : ℝ := meanBigQ d / L / meanDist t with hy
  have hy0 : 0 ≤ y := div_nonneg (div_nonneg hQ L.cast_nonneg) hm.le
  have hyQ : y ≤ meanBigQ d := by
    rw [hy, div_div]
    exact div_le_self hQ hLm
  have hyM : Real.exp y ≤ meanBigM d := Real.exp_le_exp.2 hyQ
  have hexp : Real.exp y ≤ 1 + y * Real.exp y := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith
  have hlow : (1 - y) * Real.exp y ≤ 1 := by linarith
  refine ⟨?_, h1.trans (mul_le_mul_of_nonneg_left ?_ hE0), ?_⟩
  · refine le_of_mul_le_mul_right ?_ (Real.exp_pos y)
    refine le_trans ?_ h2
    rw [mul_assoc]
    exact mul_le_of_le_one_right hE0 hlow
  · have e : meanBigQ d * meanBigM d / L / meanDist t = y * meanBigM d := by
      rw [hy]
      ring
    rw [e]
    exact hexp.trans (add_le_add_right (mul_le_mul_of_nonneg_left hyM hy0) 1)
  · rw [mul_comm]
    exact h1.trans (mul_le_mul_of_nonneg_left hyM hE0)

end HarmonicEnsemble.JacobiMean
