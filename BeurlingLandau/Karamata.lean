/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Defs

/-!
# The Tauberian theorem of Karamata, uniformly in a parameter

If `t^γ ∑ a_i(y) e^{-t x_i} → κ` as `t → 0`, uniformly in `y`, then
`X^{-γ} ∑_{x_i ≤ X} a_i(y) → κ / Γ(γ + 1)` as `X → ∞`, uniformly in `y`.

## Implementation notes

The two continuous approximations of `u⁻¹ 1_{u ≥ 1/e}` are `(max u e⁻²)⁻¹` times a piecewise linear
function of `u` (not of `log u`).
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

/-- The integrand of `kSigma` is integrable for a bounded measurable `q`. -/
private theorem integrableOn_gamma_mul {γ : ℝ} (hγ : 0 < γ) {q : ℝ → ℝ} (hq : Measurable q)
    {B : ℝ} (hB : ∀ u ∈ Set.Icc (0 : ℝ) 1, |q u| ≤ B) :
    IntegrableOn (fun u ↦ Real.exp (-u) * u ^ (γ - 1) * q (Real.exp (-u))) (Set.Ioi 0) := by
  have h1 := (Real.GammaIntegral_convergent hγ).mul_bdd (c := B)
    (f := fun u ↦ Real.exp (-u) * u ^ (γ - 1)) (g := fun u ↦ q (Real.exp (-u)))
    (hq.comp (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u (hu : 0 < u) ↦ by
      rw [Real.norm_eq_abs]
      exact hB _ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩))
  exact h1

/-- The series of `kNu` converges for `q` bounded on `[0, 1]`. -/
private theorem summable_mul_comp {ι : Type*} {a x : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hx : ∀ i, 0 ≤ x i) {t : ℝ} (ht : 0 < t)
    (hsum : Summable fun i ↦ a i * Real.exp (-t * x i)) {q : ℝ → ℝ} {B : ℝ}
    (hB : ∀ u ∈ Set.Icc (0 : ℝ) 1, |q u| ≤ B) :
    Summable fun i ↦ a i * Real.exp (-t * x i) * q (Real.exp (-t * x i)) := by
  refine Summable.of_norm_bounded (hsum.mul_right B) fun i ↦ ?_
  have h0 : 0 ≤ a i * Real.exp (-t * x i) := mul_nonneg (ha i) (Real.exp_pos _).le
  rw [norm_mul, Real.norm_of_nonneg h0, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left (hB _ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 ?_⟩) h0
  have := mul_nonneg ht.le (hx i)
  linarith

/-- The weighted Laplace sum `t^γ ∑ a_i e^{-t x_i} q(e^{-t x_i})`. -/
private noncomputable def kNu {ι : Type*} (a x : ι → ℝ) (γ t : ℝ) (q : ℝ → ℝ) : ℝ :=
  t ^ γ * ∑' i, a i * Real.exp (-t * x i) * q (Real.exp (-t * x i))

/-- The limit of `kNu` as `t → 0`. -/
private noncomputable def kSigma (κ γ : ℝ) (q : ℝ → ℝ) : ℝ :=
  κ / Real.Gamma γ * ∫ u in Set.Ioi 0, Real.exp (-u) * u ^ (γ - 1) * q (Real.exp (-u))

/-- `kNu` tends to `kSigma` uniformly in the parameter. -/
private def KGood {Y ι : Type*} (a : Y → ι → ℝ) (x : ι → ℝ) (κ γ : ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ t₀ : ℝ, 0 < t₀ ∧
    ∀ t : ℝ, 0 < t → t < t₀ → ∀ y, |kNu (a y) x γ t q - kSigma κ γ q| ≤ η

/-- A continuous function is bounded on `[0, 1]`. -/
private theorem exists_bound_Icc {q : ℝ → ℝ} (hq : Continuous q) :
    ∃ B : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 1, |q u| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hq.continuousOn
  exact ⟨B, fun u hu ↦ by rw [← Real.norm_eq_abs]; exact hB u hu⟩

/-- The series of `kNu` converges for continuous `q`. -/
private theorem summable_mul_continuous {ι : Type*} {a x : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hx : ∀ i, 0 ≤ x i) {t : ℝ} (ht : 0 < t)
    (hsum : Summable fun i ↦ a i * Real.exp (-t * x i)) {q : ℝ → ℝ} (hq : Continuous q) :
    Summable fun i ↦ a i * Real.exp (-t * x i) * q (Real.exp (-t * x i)) := by
  obtain ⟨B, hB⟩ := exists_bound_Icc hq
  exact summable_mul_comp ha hx ht hsum hB

/-- The integrand of `kSigma` is integrable for continuous `q`. -/
private theorem integrableOn_gamma_continuous {γ : ℝ} (hγ : 0 < γ) {q : ℝ → ℝ}
    (hq : Continuous q) :
    IntegrableOn (fun u ↦ Real.exp (-u) * u ^ (γ - 1) * q (Real.exp (-u))) (Set.Ioi 0) := by
  obtain ⟨B, hB⟩ := exists_bound_Icc hq
  exact integrableOn_gamma_mul hγ hq.measurable hB

/-- `kNu` is monotone in `q`. -/
private theorem kNu_mono {ι : Type*} {a x : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {γ t : ℝ} (ht : 0 < t)
    {p q : ℝ → ℝ} (hp : Summable fun i ↦ a i * Real.exp (-t * x i) * p (Real.exp (-t * x i)))
    (hq : Summable fun i ↦ a i * Real.exp (-t * x i) * q (Real.exp (-t * x i)))
    (hpq : ∀ u, p u ≤ q u) : kNu a x γ t p ≤ kNu a x γ t q := by
  refine mul_le_mul_of_nonneg_left (hp.tsum_le_tsum (fun i ↦ ?_) hq)
    (Real.rpow_nonneg ht.le _)
  exact mul_le_mul_of_nonneg_left (hpq _) (mul_nonneg (ha _) (Real.exp_pos _).le)

/-- The limit of `kNu` for a monomial, from the hypothesis at the time `(k + 1) t`. -/
private theorem kGood_monomial {Y ι : Type*} {a : Y → ι → ℝ} {x : ι → ℝ} {κ γ : ℝ} (hγ : 0 < γ)
    (h : ∀ η : ℝ, 0 < η → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ∀ y,
      |t ^ γ * ∑' i, a y i * Real.exp (-t * x i) - κ| ≤ η)
    (k : ℕ) (c : ℝ) : KGood a x κ γ (fun u ↦ c * u ^ k) := by
  intro ε hε
  set r : ℝ := (k : ℝ) + 1 with hr
  have hr0 : 0 < r := by positivity
  set w : ℝ := (1 / r) ^ γ with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos (by positivity) _
  have hM : 0 < |c| * w + 1 := by positivity
  obtain ⟨t₀, ht₀, H⟩ := h (ε / (|c| * w + 1)) (div_pos hε hM)
  refine ⟨t₀ / r, div_pos ht₀ hr0, fun t ht htt y ↦ ?_⟩
  have hrt : r * t < t₀ := by
    rw [lt_div_iff₀ hr0] at htt
    linarith
  have H' := H (r * t) (mul_pos hr0 ht) hrt y
  have hexp : ∀ u : ℝ, Real.exp (-u) * Real.exp (-u) ^ k = Real.exp (-(r * u)) := by
    intro u
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    rw [hr]; ring
  have hwt : w * (r * t) ^ γ = t ^ γ := by
    rw [hw, ← Real.mul_rpow (by positivity) (mul_pos hr0 ht).le]
    congr 1
    field_simp
  have h1 : kNu (a y) x γ t (fun u ↦ c * u ^ k)
      = c * w * ((r * t) ^ γ * ∑' i, a y i * Real.exp (-(r * t) * x i)) := by
    have : ∀ i, a y i * Real.exp (-t * x i) * (c * Real.exp (-t * x i) ^ k)
        = c * (a y i * Real.exp (-(r * t) * x i)) := by
      intro i
      have := hexp (t * x i)
      rw [show -t * x i = -(t * x i) by ring,
        show -(r * t) * x i = -(r * (t * x i)) by ring, ← this]
      ring
    simp only [kNu, this, tsum_mul_left]
    rw [← hwt]
    ring
  have h2 : kSigma κ γ (fun u ↦ c * u ^ k) = c * w * κ := by
    have : ∀ u : ℝ, Real.exp (-u) * u ^ (γ - 1) * (c * Real.exp (-u) ^ k)
        = c * (u ^ (γ - 1) * Real.exp (-(r * u))) := by
      intro u
      rw [← hexp u]
      ring
    simp only [kSigma, this]
    rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hγ hr0, ← hw]
    field_simp
  rw [h1, h2, ← mul_sub, abs_mul, abs_mul, abs_of_pos hw0]
  refine (mul_le_mul_of_nonneg_left H' (by positivity)).trans ?_
  rw [mul_div_assoc', div_le_iff₀ hM]
  nlinarith

/-- `KGood` is stable under sums of continuous functions. -/
private theorem kGood_add {Y ι : Type*} {a : Y → ι → ℝ} {x : ι → ℝ} {κ γ : ℝ}
    (ha : ∀ y i, 0 ≤ a y i) (hx : ∀ i, 0 ≤ x i)
    (hγ : 0 < γ)
    (hsum : ∀ y, ∀ t : ℝ, 0 < t → Summable fun i ↦ a y i * Real.exp (-t * x i))
    {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) (gp : KGood a x κ γ p)
    (gq : KGood a x κ γ q) : KGood a x κ γ (fun u ↦ p u + q u) := by
  intro ε hε
  obtain ⟨t₁, ht₁, H₁⟩ := gp (ε / 2) (half_pos hε)
  obtain ⟨t₂, ht₂, H₂⟩ := gq (ε / 2) (half_pos hε)
  refine ⟨min t₁ t₂, lt_min ht₁ ht₂, fun t ht htt y ↦ ?_⟩
  have e1 : kNu (a y) x γ t (fun u ↦ p u + q u)
        = kNu (a y) x γ t p + kNu (a y) x γ t q := by
    simp only [kNu, mul_add]
    rw [(summable_mul_continuous (ha y) hx ht (hsum y t ht) hp).tsum_add
      (summable_mul_continuous (ha y) hx ht (hsum y t ht) hq), mul_add]
  have e2 : kSigma κ γ (fun u ↦ p u + q u) = kSigma κ γ p + kSigma κ γ q := by
    simp only [kSigma, mul_add]
    rw [integral_add (integrableOn_gamma_continuous hγ hp)
      (integrableOn_gamma_continuous hγ hq), mul_add]
  have h1 := H₁ t ht (htt.trans_le (min_le_left _ _)) y
  have h2 := H₂ t ht (htt.trans_le (min_le_right _ _)) y
  rw [e1, e2, add_sub_add_comm]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- `KGood` holds for polynomials. -/
private theorem kGood_polynomial {Y ι : Type*} {a : Y → ι → ℝ} {x : ι → ℝ} {κ γ : ℝ}
    (ha : ∀ y i, 0 ≤ a y i) (hx : ∀ i, 0 ≤ x i)
    (hγ : 0 < γ)
    (hsum : ∀ y, ∀ t : ℝ, 0 < t → Summable fun i ↦ a y i * Real.exp (-t * x i))
    (h : ∀ η : ℝ, 0 < η → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ∀ y,
      |t ^ γ * ∑' i, a y i * Real.exp (-t * x i) - κ| ≤ η)
    (P : Polynomial ℝ) : KGood a x κ γ (fun u ↦ P.eval u) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact kGood_add ha hx hγ hsum p.continuous q.continuous hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact kGood_monomial hγ h n c

/-- `KGood` holds for continuous functions, by the Weierstrass theorem. -/
private theorem kGood_continuous {Y ι : Type*} {a : Y → ι → ℝ} {x : ι → ℝ} {κ γ : ℝ}
    (ha : ∀ y i, 0 ≤ a y i) (hx : ∀ i, 0 ≤ x i)
    (hγ : 0 < γ) (hκ : 0 ≤ κ)
    (hsum : ∀ y, ∀ t : ℝ, 0 < t → Summable fun i ↦ a y i * Real.exp (-t * x i))
    (h : ∀ η : ℝ, 0 < η → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ∀ y,
      |t ^ γ * ∑' i, a y i * Real.exp (-t * x i) - κ| ≤ η)
    {q : ℝ → ℝ} (hq : Continuous q) : KGood a x κ γ q := by
  have hΓ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  intro ε hε
  set δ : ℝ := ε / 3 / (κ + 1) with hδ
  have hκ1 : 0 < κ + 1 := by linarith
  have hδ0 : 0 < δ := div_pos (by linarith) hκ1
  have hδκ : δ * (κ + 1) = ε / 3 := by rw [hδ]; field_simp
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 q hq.continuousOn δ hδ0
  obtain ⟨t₁, ht₁, H₁⟩ := kGood_polynomial ha hx hγ hsum h P (ε / 3) (by linarith)
  obtain ⟨t₃, ht₃, H₃⟩ := h 1 one_pos
  refine ⟨min t₁ t₃, lt_min ht₁ ht₃, fun t ht htt y ↦ ?_⟩
  have htt₁ := htt.trans_le (min_le_left _ _)
  have htt₃ := htt.trans_le (min_le_right _ _)
  have hPc : Continuous fun u ↦ P.eval u := P.continuous
  have hν1 : |kNu (a y) x γ t q - kNu (a y) x γ t (fun u ↦ P.eval u)| ≤ δ * (κ + 1) := by
    have hT := (abs_le.1 (H₃ t ht htt₃ y)).2
    have hs0 := hsum y t ht
    have e : kNu (a y) x γ t q - kNu (a y) x γ t (fun u ↦ P.eval u)
        = t ^ γ * ∑' i, (a y i * Real.exp (-t * x i) * q (Real.exp (-t * x i))
            - a y i * Real.exp (-t * x i) * P.eval (Real.exp (-t * x i))) := by
      simp only [kNu]
      rw [(summable_mul_continuous (ha y) hx ht hs0 hq).tsum_sub
          (summable_mul_continuous (ha y) hx ht hs0 hPc), mul_sub]
    have hb : ‖∑' i, (a y i * Real.exp (-t * x i) * q (Real.exp (-t * x i))
            - a y i * Real.exp (-t * x i) * P.eval (Real.exp (-t * x i)))‖
        ≤ (∑' i, a y i * Real.exp (-t * x i)) * δ := by
      refine tsum_of_norm_bounded (hs0.hasSum.mul_right δ) fun i ↦ ?_
      have h0 : 0 ≤ a y i * Real.exp (-t * x i) := mul_nonneg (ha _ _) (Real.exp_pos _).le
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg h0, Real.norm_eq_abs, abs_sub_comm]
      refine mul_le_mul_of_nonneg_left (hP _ ⟨(Real.exp_pos _).le,
        Real.exp_le_one_iff.2 ?_⟩).le h0
      have := mul_nonneg ht.le (hx i)
      linarith
    rw [e, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.le _), ← Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ht.le _)).trans ?_
    rw [← mul_assoc, mul_comm δ]
    exact mul_le_mul_of_nonneg_right (by linarith) hδ0.le
  have hσ1 : |kSigma κ γ q - kSigma κ γ (fun u ↦ P.eval u)| ≤ δ * κ := by
    have e : kSigma κ γ q - kSigma κ γ (fun u ↦ P.eval u)
        = κ / Real.Gamma γ * ∫ u in Set.Ioi 0,
            (Real.exp (-u) * u ^ (γ - 1) * q (Real.exp (-u))
              - Real.exp (-u) * u ^ (γ - 1) * P.eval (Real.exp (-u))) := by
      simp only [kSigma]
      rw [integral_sub (integrableOn_gamma_continuous hγ hq)
        (integrableOn_gamma_continuous hγ hPc), mul_sub]
    have hb : ‖∫ u in Set.Ioi 0, (Real.exp (-u) * u ^ (γ - 1) * q (Real.exp (-u))
              - Real.exp (-u) * u ^ (γ - 1) * P.eval (Real.exp (-u)))‖
        ≤ ∫ u in Set.Ioi 0, Real.exp (-u) * u ^ (γ - 1) * δ := by
      refine norm_integral_le_of_norm_le ((Real.GammaIntegral_convergent hγ).mul_const δ)
        ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u (hu : 0 < u) ↦ ?_))
      have h0 : 0 ≤ Real.exp (-u) * u ^ (γ - 1) :=
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _)
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg h0, Real.norm_eq_abs, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (hP _ ⟨(Real.exp_pos _).le,
        Real.exp_le_one_iff.2 (by linarith)⟩).le h0
    rw [integral_mul_const, ← Real.Gamma_eq_integral hγ] at hb
    have hc0 : 0 ≤ κ / Real.Gamma γ := div_nonneg hκ hΓ.le
    rw [e, abs_mul, abs_of_nonneg hc0, ← Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left hb hc0).trans_eq ?_
    field_simp
  have h1 := H₁ t ht htt₁ y
  have : δ * κ ≤ ε / 3 := by nlinarith
  have a1 := abs_le.1 hν1
  have a2 := abs_le.1 hσ1
  have a3 := abs_le.1 h1
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- The function `u⁻¹ 1_{u ≥ 1/e}`, which turns `kNu` into a counting function. -/
private noncomputable def kStep (u : ℝ) : ℝ := if Real.exp (-1) ≤ u then u⁻¹ else 0

/-- `kStep` is bounded on `[0, 1]`. -/
private theorem abs_kStep_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, |kStep u| ≤ Real.exp 1 := by
  intro u _
  by_cases hu : Real.exp (-1) ≤ u
  · have h0 : 0 < u := (Real.exp_pos _).trans_le hu
    simp only [kStep, ite_eq_left hu, abs_of_pos (inv_pos.2 h0)]
    rw [inv_le_comm₀ h0 (Real.exp_pos _), ← Real.exp_neg]
    exact hu
  · simp only [kStep, ite_eq_right hu, abs_zero, (Real.exp_pos _).le]

/-- The function of `kStep` in the integral of `kSigma` is integrable. -/
private theorem integrableOn_gamma_kStep {γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (fun u ↦ Real.exp (-u) * u ^ (γ - 1) * kStep (Real.exp (-u))) (Set.Ioi 0) :=
  integrableOn_gamma_mul hγ
    (Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_inv
      measurable_const) abs_kStep_le

/-- If `p` and `q` agree at `e^{-u}` for `u` outside `[1 - δ, 1 + δ]`, and differ by at most `e^u`
inside, their limits `kSigma` differ by at most a constant times `δ`. -/
private theorem kSigma_sub_le {κ γ δ : ℝ} (hγ : 0 < γ) (hκ : 0 ≤ κ) (hδ0 : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hin : ∀ u ∈ Set.Icc (1 - δ) (1 + δ),
      Real.exp (-u) * (q (Real.exp (-u)) - p (Real.exp (-u))) ≤ 1)
    (hout : ∀ u ∉ Set.Icc (1 - δ) (1 + δ), q (Real.exp (-u)) = p (Real.exp (-u))) :
    kSigma κ γ q - kSigma κ γ p ≤
      κ / Real.Gamma γ * (2 * δ * max ((1 / 2 : ℝ) ^ (γ - 1)) ((3 / 2 : ℝ) ^ (γ - 1))) := by
  have hΓ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  set M : ℝ := max ((1 / 2 : ℝ) ^ (γ - 1)) ((3 / 2 : ℝ) ^ (γ - 1))
  set c₀ : ℝ := κ / Real.Gamma γ
  have hc₀0 : 0 ≤ c₀ := div_nonneg hκ hΓ.le
  have e : kSigma κ γ q - kSigma κ γ p = c₀ * ∫ u in Set.Ioi 0,
      (Real.exp (-u) * u ^ (γ - 1) * q (Real.exp (-u))
        - Real.exp (-u) * u ^ (γ - 1) * p (Real.exp (-u))) := by
    simp only [kSigma, c₀]
    rw [integral_sub (integrableOn_gamma_continuous hγ hq)
      (integrableOn_gamma_continuous hγ hp), mul_sub]
  have hb : ∫ u in Set.Ioi 0, (Real.exp (-u) * u ^ (γ - 1) * q (Real.exp (-u))
        - Real.exp (-u) * u ^ (γ - 1) * p (Real.exp (-u)))
      ≤ ∫ u in Set.Ioi (0 : ℝ), (Set.Icc (1 - δ) (1 + δ)).indicator (fun _ ↦ M) u := by
    refine setIntegral_mono_on ((integrableOn_gamma_continuous hγ hq).sub
      (integrableOn_gamma_continuous hγ hp))
      ((integrable_indicator_iff measurableSet_Icc).2
        (integrableOn_const measure_Icc_lt_top.ne)).integrableOn measurableSet_Ioi ?_
    intro u (hu : 0 < u)
    by_cases hmem : u ∈ Set.Icc (1 - δ) (1 + δ)
    · rw [Set.indicator_of_mem hmem]
      have hpow : u ^ (γ - 1) ≤ M := by
        have h1 : (1 / 2 : ℝ) ≤ u := by linarith [hmem.1]
        have h2 : u ≤ 3 / 2 := by linarith [hmem.2]
        rcases le_total 0 (γ - 1) with hs | hs
        · exact (Real.rpow_le_rpow hu.le h2 hs).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) h1 hs).trans (le_max_left _ _)
      have key : ∀ a b : ℝ, Real.exp (-u) * u ^ (γ - 1) * a - Real.exp (-u) * u ^ (γ - 1) * b
          = u ^ (γ - 1) * (Real.exp (-u) * (a - b)) := fun a b ↦ by ring
      rw [key]
      exact (mul_le_of_le_one_right (Real.rpow_nonneg hu.le _) (hin u hmem)).trans hpow
    · rw [Set.indicator_of_notMem hmem, hout u hmem, sub_self]
  have hI : ∫ u in Set.Ioi (0 : ℝ), (Set.Icc (1 - δ) (1 + δ)).indicator (fun _ ↦ M) u
      = 2 * δ * M := by
    have hsub : Set.Icc (1 - δ) (1 + δ) ⊆ Set.Ioi 0 := fun u hu ↦
      Set.mem_Ioi.2 (by linarith [hu.1])
    rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.2 hsub, setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (hb.trans_eq hI) hc₀0

/-- Continuous functions below and above `kStep` whose limits `kSigma` differ by at most `ε`. -/
private theorem exists_kStep_approx {κ γ : ℝ} (hγ : 0 < γ) (hκ : 0 ≤ κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ hm hp : ℝ → ℝ, Continuous hm ∧ Continuous hp ∧ (∀ u, hm u ≤ kStep u) ∧
      (∀ u, kStep u ≤ hp u) ∧ kSigma κ γ hm ≤ kSigma κ γ kStep ∧
      kSigma κ γ kStep ≤ kSigma κ γ hp ∧ kSigma κ γ hp - kSigma κ γ hm ≤ ε := by
  have hΓ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  set h₀ : ℝ → ℝ := kStep with hh₀
  unfold kStep at hh₀
  have h₀i : IntegrableOn (fun u ↦ Real.exp (-u) * u ^ (γ - 1) * h₀ (Real.exp (-u))) (Set.Ioi 0) :=
    integrableOn_gamma_kStep hγ
  set M : ℝ := max ((1 / 2 : ℝ) ^ (γ - 1)) ((3 / 2 : ℝ) ^ (γ - 1))
  have : 0 < M := lt_max_of_lt_left (Real.rpow_pos_of_pos (by norm_num) _)
  set c₀ : ℝ := κ / Real.Gamma γ
  have hc₀0 : 0 ≤ c₀ := div_nonneg hκ hΓ.le
  set δ : ℝ := min (1 / 2) (ε / (2 * c₀ * M + 1))
  have hD : 0 < 2 * c₀ * M + 1 := by positivity
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε hD)
  have hδ2 : δ ≤ 1 / 2 := min_le_left _ _
  have hδε : c₀ * (2 * δ * M) ≤ ε := by
    have h1 : δ * (2 * c₀ * M + 1) ≤ ε := by
      rw [← le_div_iff₀ hD]; exact min_le_right _ _
    nlinarith
  set g : ℝ → ℝ := fun u ↦ (max u (Real.exp (-2)))⁻¹ with hg
  have hgc : Continuous g :=
    Continuous.inv₀ (continuous_id.max continuous_const)
      fun u ↦ (lt_max_of_lt_right (Real.exp_pos _)).ne'
  have hg0 : ∀ u, 0 ≤ g u := fun u ↦
    inv_nonneg.2 (le_max_of_le_right (Real.exp_pos _).le)
  set ℓ : ℝ → ℝ → ℝ → ℝ := fun α β u ↦ min 1 (max 0 ((u - α) / (β - α))) with hℓ
  have hℓc : ∀ α β, Continuous (ℓ α β) := fun α β ↦
    continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const _))
  have hℓ0 : ∀ α β u, 0 ≤ ℓ α β u := fun α β u ↦ le_min zero_le_one (le_max_left _ _)
  have hℓ1 : ∀ α β u, ℓ α β u ≤ 1 := fun α β u ↦ min_le_left _ _
  have hℓz : ∀ α β u, α < β → u ≤ α → ℓ α β u = 0 := by
    intro α β u hαβ hu
    have : (u - α) / (β - α) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    simp only [hℓ, max_eq_left this, min_eq_right zero_le_one]
  have hℓo : ∀ α β u, α < β → β ≤ u → ℓ α β u = 1 := by
    intro α β u hαβ hu
    have : 1 ≤ (u - α) / (β - α) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    simp only [hℓ]
    rw [max_eq_right (zero_le_one.trans this), min_eq_left this]
  have e1 : Real.exp (-1 - δ) < Real.exp (-1) := Real.exp_lt_exp.2 (by linarith)
  have e2 : Real.exp (-1) < Real.exp (-1 + δ) := Real.exp_lt_exp.2 (by linarith)
  have e3 : Real.exp (-2) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by norm_num)
  set hm : ℝ → ℝ := fun u ↦ g u * ℓ (Real.exp (-1)) (Real.exp (-1 + δ)) u with hhm
  set hp : ℝ → ℝ := fun u ↦ g u * ℓ (Real.exp (-1 - δ)) (Real.exp (-1)) u with hhp
  have hmc : Continuous hm := hgc.mul (hℓc _ _)
  have hpc : Continuous hp := hgc.mul (hℓc _ _)
  have hgh : ∀ u, Real.exp (-1) ≤ u → g u = u⁻¹ := fun u hu ↦ by
    simp only [hg, max_eq_left (e3.trans hu)]
  have hle1 : ∀ u, hm u ≤ h₀ u := by
    intro u
    by_cases hu : Real.exp (-1) ≤ u
    · simp only [hh₀, hhm, ite_eq_left hu, ← hgh u hu]
      exact mul_le_of_le_one_right (hg0 _) (hℓ1 _ _ _)
    · simp only [hh₀, hhm, ite_eq_right hu, hℓz _ _ u e2 (le_of_not_ge hu), mul_zero, le_refl]
  have hle2 : ∀ u, h₀ u ≤ hp u := by
    intro u
    by_cases hu : Real.exp (-1) ≤ u
    · simp only [hh₀, hhp, ite_eq_left hu, hℓo _ _ u e1 hu, mul_one, hgh u hu, le_refl]
    · simp only [hh₀, ite_eq_right hu]
      exact mul_nonneg (hg0 _) (hℓ0 _ _ _)
  have hσmono : ∀ p q : ℝ → ℝ,
      IntegrableOn (fun u ↦ Real.exp (-u) * u ^ (γ - 1) * p (Real.exp (-u))) (Set.Ioi 0) →
      IntegrableOn (fun u ↦ Real.exp (-u) * u ^ (γ - 1) * q (Real.exp (-u))) (Set.Ioi 0) →
      (∀ u, p u ≤ q u) → kSigma κ γ p ≤ kSigma κ γ q := by
    intro p q ip iq hpq
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ip iq measurableSet_Ioi ?_) hc₀0
    intro u (hu : 0 < u)
    exact mul_le_mul_of_nonneg_left (hpq _)
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _))
  have hσm := hσmono hm h₀ (integrableOn_gamma_continuous hγ hmc) h₀i hle1
  have hσp := hσmono h₀ hp h₀i (integrableOn_gamma_continuous hγ hpc) hle2
  have hdiff : kSigma κ γ hp - kSigma κ γ hm ≤ ε := by
    refine (kSigma_sub_le hγ hκ hδ0 hδ2 hmc hpc (fun u hmem ↦ ?_) fun u hmem ↦ ?_).trans hδε
    · have hu2 : Real.exp (-2) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith [hmem.2])
      have hgu : Real.exp (-u) * g (Real.exp (-u)) = 1 := by
        simp only [hg, max_eq_left hu2]
        exact mul_inv_cancel₀ (Real.exp_pos _).ne'
      simp only [hhp, hhm, ← mul_sub]
      rw [← mul_assoc, hgu, one_mul]
      exact (sub_le_self _ (hℓ0 _ _ _)).trans (hℓ1 _ _ _)
    · rcases not_and_or.1 hmem with h1 | h1
      · have h2 : Real.exp (-1 + δ) ≤ Real.exp (-u) :=
          Real.exp_le_exp.2 (by linarith [not_le.1 h1])
        simp only [hhp, hhm, hℓo _ _ _ e2 h2, hℓo _ _ _ e1 (e2.le.trans h2)]
      · have h2 : Real.exp (-u) ≤ Real.exp (-1 - δ) :=
          Real.exp_le_exp.2 (by linarith [not_le.1 h1])
        simp only [hhp, hhm, hℓz _ _ _ e1 h2, hℓz _ _ _ e2 (h2.trans e1.le)]
  exact ⟨hm, hp, hmc, hpc, hle1, hle2, hσm, hσp, hdiff⟩

/-- `KGood` holds for the discontinuous function `kStep`, by squeezing it between two continuous
functions. -/
private theorem kGood_step {Y ι : Type*} {a : Y → ι → ℝ} {x : ι → ℝ} {κ γ : ℝ}
    (ha : ∀ y i, 0 ≤ a y i) (hx : ∀ i, 0 ≤ x i)
    (hγ : 0 < γ) (hκ : 0 ≤ κ)
    (hsum : ∀ y, ∀ t : ℝ, 0 < t → Summable fun i ↦ a y i * Real.exp (-t * x i))
    (h : ∀ η : ℝ, 0 < η → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ∀ y,
      |t ^ γ * ∑' i, a y i * Real.exp (-t * x i) - κ| ≤ η) : KGood a x κ γ kStep := by
  intro ε hε
  obtain ⟨hm, hp, hmc, hpc, hle1, hle2, hσm, hσp, hdiff⟩ :=
    exists_kStep_approx (κ := κ) hγ hκ (half_pos hε)
  obtain ⟨t₁, ht₁, H₁⟩ := kGood_continuous ha hx hγ hκ hsum h hmc (ε / 2) (half_pos hε)
  obtain ⟨t₂, ht₂, H₂⟩ := kGood_continuous ha hx hγ hκ hsum h hpc (ε / 2) (half_pos hε)
  refine ⟨min t₁ t₂, lt_min ht₁ ht₂, fun t ht htt y ↦ ?_⟩
  have a1 := abs_le.1 (H₁ t ht (htt.trans_le (min_le_left _ _)) y)
  have a2 := abs_le.1 (H₂ t ht (htt.trans_le (min_le_right _ _)) y)
  have s0 := summable_mul_comp (ha y) hx ht (hsum y t ht) abs_kStep_le
  have b1 := kNu_mono (γ := γ) (ha y) ht
    (summable_mul_continuous (ha y) hx ht (hsum y t ht) hmc) s0 hle1
  have b2 := kNu_mono (γ := γ) (ha y) ht s0
    (summable_mul_continuous (ha y) hx ht (hsum y t ht) hpc) hle2
  rw [abs_le]
  constructor <;> linarith [a1.1, a2.2]

/-- **Karamata's Tauberian theorem**, uniformly in a parameter `y`: if `t^γ ∑ a_i(y) e^{-t x_i} → κ`
as `t → 0`, then `∑_{x_i ≤ X} a_i(y) = (κ / Γ(γ+1) + o(1)) X^γ`. -/
theorem karamata_uniform {Y ι : Type*} {a : Y → ι → ℝ} (ha : ∀ y i, 0 ≤ a y i) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hfin : ∀ X : ℝ, {i | x i ≤ X}.Finite) {κ γ : ℝ} (hγ : 0 < γ)
    (hsum : ∀ y, ∀ t : ℝ, 0 < t → Summable fun i ↦ a y i * Real.exp (-t * x i))
    (h : ∀ η : ℝ, 0 < η → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ∀ y,
        |t ^ γ * ∑' i, a y i * Real.exp (-t * x i) - κ| ≤ η) :
    ∀ η : ℝ, 0 < η → ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ y,
      |∑ i ∈ (hfin X).toFinset, a y i - κ / Real.Gamma (γ + 1) * X ^ γ| ≤ η * X ^ γ := by
  intro η hη
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · exact ⟨1, one_pos, fun X _ y ↦ (hY.false y).elim⟩
  have hκ : 0 ≤ κ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨t₀, ht₀, H⟩ := h ε hε
    have H' := abs_le.1 (H (t₀ / 2) (by linarith) (by linarith) y₀)
    have : 0 ≤ (t₀ / 2) ^ γ * ∑' i, a y₀ i * Real.exp (-(t₀ / 2) * x i) :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (tsum_nonneg fun i ↦ mul_nonneg (ha _ _) (Real.exp_pos _).le)
    linarith [H'.2]
  -- conclusion
  obtain ⟨t₀, ht₀, H⟩ := kGood_step ha hx hγ hκ hsum h η hη
  refine ⟨2 / t₀, div_pos two_pos ht₀, fun X hX y ↦ ?_⟩
  have hX0 : 0 < X := (div_pos two_pos ht₀).trans_le hX
  have hXt : X⁻¹ < t₀ := by
    rw [inv_lt_comm₀ hX0 ht₀]
    refine lt_of_lt_of_le ?_ hX
    rw [div_eq_mul_inv]
    linarith [inv_pos.2 ht₀]
  have H' := H X⁻¹ (inv_pos.2 hX0) hXt y
  have hiff : ∀ i, Real.exp (-1) ≤ Real.exp (-X⁻¹ * x i) ↔ x i ≤ X := by
    intro i
    rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff, inv_mul_le_iff₀ hX0, mul_one]
  have hνX : kNu (a y) x γ X⁻¹ kStep = (X ^ γ)⁻¹ * ∑ i ∈ (hfin X).toFinset, a y i := by
    simp only [kNu]
    rw [Real.inv_rpow hX0.le]
    congr 1
    rw [tsum_eq_sum (s := (hfin X).toFinset)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Set.Finite.mem_toFinset] at hi
      simp only [kStep, ite_eq_left ((hiff i).2 hi)]
      rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
    · intro i hi
      rw [Set.Finite.mem_toFinset] at hi
      simp only [kStep, ite_eq_right (mt (hiff i).1 hi), mul_zero]
  have hσX : kSigma κ γ kStep = κ / Real.Gamma (γ + 1) := by
    have e : ∫ u in Set.Ioi 0, Real.exp (-u) * u ^ (γ - 1) * kStep (Real.exp (-u))
        = ∫ u in Set.Ioi 0, (Set.Iic (1 : ℝ)).indicator (fun u ↦ u ^ (γ - 1)) u := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      have : Real.exp (-1) ≤ Real.exp (-u) ↔ u ∈ Set.Iic (1 : ℝ) := by
        rw [Real.exp_le_exp, neg_le_neg_iff, Set.mem_Iic]
      by_cases hu : u ∈ Set.Iic (1 : ℝ)
      · simp only [kStep, ite_eq_left (this.2 hu), Set.indicator_of_mem hu]
        rw [mul_right_comm, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
      · simp only [kStep, ite_eq_right (mt this.1 hu), Set.indicator_of_notMem hu, mul_zero]
    have e' : ∫ u in (0 : ℝ)..1, u ^ (γ - 1) = 1 / γ := by
      rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.one_rpow,
        Real.zero_rpow hγ.ne', sub_zero]
    simp only [kSigma]
    rw [e, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le zero_le_one, e', Real.Gamma_add_one hγ.ne']
    field_simp
  rw [hνX, hσX] at H'
  have hXγ : 0 < X ^ γ := Real.rpow_pos_of_pos hX0 _
  have e : ∑ i ∈ (hfin X).toFinset, a y i - κ / Real.Gamma (γ + 1) * X ^ γ
      = X ^ γ * ((X ^ γ)⁻¹ * ∑ i ∈ (hfin X).toFinset, a y i - κ / Real.Gamma (γ + 1)) := by
    field_simp
  rw [e, abs_mul, abs_of_pos hXγ, mul_comm η]
  exact mul_le_mul_of_nonneg_left H' hXγ.le

end BL
