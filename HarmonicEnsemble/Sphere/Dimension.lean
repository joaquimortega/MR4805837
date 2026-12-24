/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Sphere.Harmonics
import TauCeti.Analysis.MvPolynomial.Sphere

/-!
# The dimension of `Π_L` (M01)

`Π_L` is finite dimensional, and `π_L = dim Π_L` is `(d + 2L)/d · C(d + L - 1, L) ≃ L^d`
(p. 513 of J. Marzo and J. Ortega-Cerdà, *Equidistribution of Fekete points on the sphere*).

The proof writes `Π_L` as the orthogonal sum of the spaces of spherical harmonics of degree at most
`L`, whose dimensions are known in Tau Ceti. From the formula we obtain two-sided bounds by
`(L + 1)^d`, the limit `π_L / L^d → 2 / d!`, and `π_{m(L)} / π_L → t^d` when `m(L)/L → t`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Module
open scoped Topology

namespace HarmonicEnsemble

variable {d : ℕ}

/-- `Π_L` is finite dimensional. -/
instance finiteDimensional_polySpace (d L : ℕ) : FiniteDimensional ℂ (polySpace d L) := by
  unfold polySpace
  infer_instance

/-- `π_L > 0`: the constants belong to `Π_L`. -/
theorem dimPoly_pos (d L : ℕ) : 0 < dimPoly d L := by
  refine Submodule.one_le_finrank_iff.2 fun h ↦ ?_
  have h1 := h ▸ one_mem_polySpace (d := d) L
  obtain ⟨u⟩ := nonempty_sph d
  exact one_ne_zero (congrArg (fun Q : C(Sph d, ℂ) ↦ Q u) ((Submodule.mem_bot ℂ).1 h1))

/-- `π_L` is nondecreasing in `L`. -/
theorem dimPoly_mono (d : ℕ) : Monotone (dimPoly d) :=
  fun _ _ h ↦ Submodule.finrank_mono (polySpace_mono h)

/-- `π_0 = 1`. -/
theorem dimPoly_zero (d : ℕ) : dimPoly d 0 = 1 := by
  have h : polySpace d 0 = Submodule.span ℂ {(1 : C(Sph d, ℂ))} := by
    ext Q
    rw [Submodule.mem_span_singleton]
    constructor
    · intro hQ
      obtain ⟨c, hc⟩ := exists_eq_const_of_mem_polySpace_zero hQ
      exact ⟨c, by ext u; simp [hc u]⟩
    · rintro ⟨c, rfl⟩
      exact Submodule.smul_mem _ c (one_mem_polySpace 0)
  have h1 : (1 : C(Sph d, ℂ)) ≠ 0 := by
    intro h0
    obtain ⟨u⟩ := nonempty_sph d
    simpa using congrArg (fun Q : C(Sph d, ℂ) ↦ Q u) h0
  rw [dimPoly, h, finrank_span_singleton h1]

/-- The restrictions to the sphere of the harmonic polynomials of degree `ℓ` form a space of the
same dimension. -/
private theorem finrank_harmonicSpace (d l : ℕ) : finrank ℂ (harmonicSpace d l) =
    finrank ℂ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℂ l) := by
  have h1 : evalSph d = MvPolynomial.sphereEval (σ := Fin (d + 1)) (R := ℂ) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    ext u
    simp [evalSph_apply, MvPolynomial.sphereEval_apply]
  have h2 : harmonicSpace d l =
      LinearMap.range (MvPolynomial.harmonicSphereRestriction (R := ℂ) (Fin (d + 1)) l) := by
    rw [harmonicSpace_eq_map, h1]
    ext f
    simp [MvPolynomial.harmonicSphereRestriction_coe]
  rw [h2, MvPolynomial.finrank_range_harmonicSphereRestriction]

/-- `ℋ_l ⊆ Π_l`. -/
theorem harmonicSpace_le_polySpace (d l : ℕ) : harmonicSpace d l ≤ polySpace d l := by
  rw [polySpace_eq_iSup]
  exact le_iSup₂_of_le (f := fun j (_ : j ≤ l) ↦ harmonicSpace d j) l le_rfl le_rfl

/-- `ℋ_l` is finite-dimensional. -/
theorem finiteDimensional_harmonicSpace (d l : ℕ) :
    FiniteDimensional ℂ (harmonicSpace d l) :=
  Submodule.finiteDimensional_of_le (harmonicSpace_le_polySpace d l)

/-- `ℋ_l` is stable under complex conjugation. -/
theorem star_mem_harmonicSpace {l : ℕ} {Q : C(Sph d, ℂ)} (hQ : Q ∈ harmonicSpace d l) :
    star Q ∈ harmonicSpace d l := by
  rw [harmonicSpace_eq_map] at hQ ⊢
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.1 hQ
  refine Submodule.mem_map.2
    ⟨MvPolynomial.map (starRingEnd ℂ) q, ?_, evalSph_map_conj q⟩
  obtain ⟨hom, hlap⟩ := MvPolynomial.mem_harmonicSubmodule_iff.1 hq
  refine MvPolynomial.mem_harmonicSubmodule_iff.2 ⟨hom.map _, ?_⟩
  rw [MvPolynomial.laplacian_apply] at hlap ⊢
  simp only [MvPolynomial.pderiv_map, ← map_sum, hlap, map_zero]

/-- The spherical harmonics of degree `L + 1` are orthogonal to `Π_L`. -/
private theorem polySpace_inf_harmonicSpace (hd : 1 ≤ d) (L : ℕ) :
    polySpace d L ⊓ harmonicSpace d (L + 1) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun Q hQ ↦ ?_
  obtain ⟨hQ1, hQ2⟩ := Submodule.mem_inf.1 hQ
  let φ : C(Sph d, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun P ↦ ∫ u, (P * star Q) u ∂(surface d)
      map_add' := fun P R ↦ by
        rw [add_mul]
        exact integral_add (Continuous.integrable_of_compactSpace (map_continuous _))
          (Continuous.integrable_of_compactSpace (map_continuous _))
      map_smul' := fun c P ↦ by
        rw [smul_mul_assoc]
        exact integral_smul c _ }
  have hle : polySpace d L ≤ LinearMap.ker φ := by
    rw [polySpace_eq_iSup]
    refine iSup₂_le fun l hl P hP ↦ ?_
    have hR := star_mem_harmonicSpace hQ2
    rw [harmonicSpace_eq_map] at hP hR
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hP
    obtain ⟨r, hr, hrQ⟩ := Submodule.mem_map.1 hR
    have h := integral_mul_eq_zero hd (show l ≠ L + 1 by omega) hp hr
    rw [map_mul] at h
    change ∫ u, (evalSph d p * star Q) u ∂(surface d) = 0
    rw [show star Q = evalSph d r from hrQ.symm]
    exact h
  have h0 : ∫ u, (Q * star Q) u ∂(surface d) = 0 := hle hQ1
  have h1 : ∫ u, ‖Q u‖ ^ 2 ∂(surface d) = 0 := by
    have : ∀ u, (Q * star Q) u = ((‖Q u‖ ^ 2 : ℝ) : ℂ) := fun u ↦ by
      push_cast
      exact Complex.mul_conj' (Q u)
    simp only [this] at h0
    exact Complex.ofReal_eq_zero.1 (integral_ofReal.symm.trans h0)
  have h2 : (fun u ↦ ‖Q u‖ ^ 2) =ᵐ[surface d] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun u ↦ sq_nonneg _)
      (Continuous.integrable_of_compactSpace ((map_continuous Q).norm.pow 2))).1 h1
  have h3 : (fun u ↦ ‖Q u‖ ^ 2) = 0 :=
    (((map_continuous Q).norm.pow 2).ae_eq_iff_eq (surface d) continuous_const).1 h2
  exact ContinuousMap.ext fun u ↦ by simpa using congrFun h3 u

/-- `π_L` is the sum of the dimensions of the spaces of spherical harmonics of degree at most
`L`. -/
theorem dimPoly_eq_sum (hd : 1 ≤ d) (L : ℕ) :
    dimPoly d L = ∑ l ∈ Finset.range (L + 1), finrank ℂ (harmonicSpace d l) := by
  induction L with
  | zero =>
    have h : polySpace d 0 = harmonicSpace d 0 := by
      rw [polySpace_eq_iSup]
      simp
    rw [Finset.sum_range_one, dimPoly, h]
  | succ L ih =>
    have h : polySpace d (L + 1) = polySpace d L ⊔ harmonicSpace d (L + 1) := by
      rw [polySpace_eq_iSup, polySpace_eq_iSup, Nat.iSup_le_succ]
    have := finiteDimensional_harmonicSpace d (L + 1)
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (polySpace d L) (harmonicSpace d (L + 1))
    rw [polySpace_inf_harmonicSpace hd, finrank_bot, add_zero, ← h] at h2
    rw [Finset.sum_range_succ, ← ih, dimPoly, h2, dimPoly]

/-- `π_L = (d + 2L)/d · C(d + L - 1, L)`. -/
theorem dimPoly_eq (hd : 1 ≤ d) (L : ℕ) :
    (dimPoly d L : ℝ) = (d + 2 * L) / d * ((d + L - 1).choose L : ℝ) := by
  have h := MvPolynomial.finrank_harmonicSubmodule_succ (K := ℂ) (m := d + 1) (by omega) L
  have h2 := MvPolynomial.finrank_harmonicSubmodule_mul (σ := Fin (d + 1 + 1)) (K := ℂ)
    (by rw [Fintype.card_fin]; omega) L
  rw [h] at h2
  have h3 : dimPoly d L = ∑ k ∈ Finset.range (L + 1),
      finrank ℂ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℂ k) := by
    rw [dimPoly_eq_sum hd]
    exact Finset.sum_congr rfl fun k _ ↦ finrank_harmonicSpace d k
  rw [← h3, Fintype.card_fin] at h2
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have e1 : e + 1 + 1 + 1 - 2 = e + 1 := by omega
  have e2 : L + (e + 1 + 1 + 1) - 3 = e + L := by omega
  have e3 : 2 * L + (e + 1 + 1 + 1) - 2 = 2 * L + (e + 1) := by omega
  have e4 : e + 1 + L - 1 = e + L := by omega
  rw [e1, e2, e3] at h2
  rw [e4]
  have h4 := Nat.add_choose_mul_factorial_mul_factorial e L
  have h5 : (e + L).choose L = (e + L).choose e := by
    rw [Nat.choose_symm_add]
  have h2' : (dimPoly (e + 1) L : ℝ) * ((e + 1).factorial * L.factorial) =
      (2 * L + (e + 1)) * (e + L).factorial := by exact_mod_cast h2
  have h4' : ((e + L).choose e : ℝ) * e.factorial * L.factorial = (e + L).factorial := by
    rw [← h5]; exact_mod_cast h4
  rw [← h5] at h4'
  rw [← h4', Nat.factorial_succ] at h2'
  push_cast at h2' ⊢
  field_simp
  have : (e.factorial * L.factorial : ℝ) ≠ 0 := by positivity
  apply mul_right_cancel₀ this
  linear_combination h2'

/-- `π_L` as a product, for `d = e + 1`. -/
private theorem dimPoly_succ_eq (e L : ℕ) : (dimPoly (e + 1) L : ℝ) =
    (e + 1 + 2 * L) / (e + 1) * ((∏ i ∈ Finset.range e, ((L : ℝ) + 1 + i)) / e.factorial) := by
  rw [dimPoly_eq (Nat.le_add_left 1 e)]
  have h : (L + 1).ascFactorial e = e.factorial * (e + L).choose L := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose, add_comm L e, Nat.choose_symm_add]
  rw [Nat.ascFactorial_eq_prod_range] at h
  have h' : ∏ i ∈ Finset.range e, ((L : ℝ) + 1 + i) = e.factorial * (e + L).choose L := by
    exact_mod_cast h
  rw [h', show e + 1 + L - 1 = e + L by omega, mul_div_cancel_left₀ _ (by positivity)]
  push_cast
  ring

/-- `π_L ≃ (L + 1)^d`. -/
theorem exists_dimPoly_bounds (hd : 1 ≤ d) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ L : ℕ,
    c * ((L : ℝ) + 1) ^ d ≤ dimPoly d L ∧ (dimPoly d L : ℝ) ≤ C * ((L : ℝ) + 1) ^ d := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  refine ⟨1 / ((e + 1) * e.factorial), 3 * (e + 1) ^ e / e.factorial, by positivity,
    by positivity, fun L ↦ ?_⟩
  rw [dimPoly_succ_eq]
  have hlo : ((L : ℝ) + 1) ^ e ≤ ∏ i ∈ Finset.range e, ((L : ℝ) + 1 + i) := by
    have : ∏ _i ∈ Finset.range e, ((L : ℝ) + 1) ≤ ∏ i ∈ Finset.range e, ((L : ℝ) + 1 + i) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
        fun i _ ↦ le_add_of_nonneg_right (Nat.cast_nonneg i)
    simpa using this
  have hhi : ∏ i ∈ Finset.range e, ((L : ℝ) + 1 + i) ≤ (e + 1) ^ e * ((L : ℝ) + 1) ^ e := by
    have : ∏ i ∈ Finset.range e, ((L : ℝ) + 1 + i) ≤
        ∏ _i ∈ Finset.range e, ((e : ℝ) + 1) * ((L : ℝ) + 1) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ by
        have : (i : ℝ) ≤ e := by exact_mod_cast (Finset.mem_range.1 hi).le
        have : (0 : ℝ) ≤ e * L := by positivity
        linarith
    simpa [mul_pow] using this
  have h1 : ((L : ℝ) + 1) / (e + 1) ≤ (e + 1 + 2 * L) / (e + 1) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : (0 : ℝ) ≤ e := by positivity
    have : (0 : ℝ) ≤ L := by positivity
    linarith
  have h2 : ((e : ℝ) + 1 + 2 * L) / (e + 1) ≤ 3 * ((L : ℝ) + 1) := by
    rw [div_le_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ e * L := by positivity
    have : (0 : ℝ) ≤ e := by positivity
    have : (0 : ℝ) ≤ L := by positivity
    linarith
  constructor
  · calc 1 / ((e + 1) * (e.factorial : ℝ)) * ((L : ℝ) + 1) ^ (e + 1)
        = ((L : ℝ) + 1) / (e + 1) * (((L : ℝ) + 1) ^ e / e.factorial) := by
          rw [pow_succ]; field_simp
      _ ≤ _ := by gcongr
  · calc (e + 1 + 2 * (L : ℝ)) / (e + 1) *
          ((∏ i ∈ Finset.range e, ((L : ℝ) + 1 + i)) / e.factorial)
        ≤ 3 * ((L : ℝ) + 1) * ((e + 1) ^ e * ((L : ℝ) + 1) ^ e / e.factorial) := by gcongr
      _ = _ := by rw [pow_succ]; ring

/-- `π_L / L^d → 2 / d!`. -/
theorem tendsto_dimPoly_div_pow (hd : 1 ≤ d) :
    Tendsto (fun L : ℕ ↦ (dimPoly d L : ℝ) / (L : ℝ) ^ d) atTop (𝓝 (2 / d.factorial)) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have h0 : ∀ a : ℝ, Tendsto (fun L : ℕ ↦ a / (L : ℝ)) atTop (𝓝 0) :=
    fun a ↦ tendsto_const_div_atTop_nhds_zero_nat a
  have h1 : Tendsto (fun L : ℕ ↦ (((e : ℝ) + 1) / L + 2) / (e + 1)) atTop
      (𝓝 ((0 + 2) / (e + 1))) := ((h0 _).add_const 2).div_const _
  have h2 : Tendsto (fun L : ℕ ↦ ∏ i ∈ Finset.range e, (1 + (1 + (i : ℝ)) / L)) atTop
      (𝓝 (∏ _i ∈ Finset.range e, (1 + 0))) :=
    tendsto_finsetProd _ fun i _ ↦ (h0 _).const_add 1
  have h3 := h1.mul (h2.div_const (e.factorial : ℝ))
  have h4 : (0 + 2) / ((e : ℝ) + 1) * ((∏ _i ∈ Finset.range e, (1 + (0 : ℝ))) / e.factorial) =
      2 / (e + 1).factorial := by
    rw [Nat.factorial_succ]
    push_cast
    simp only [zero_add, add_zero, Finset.prod_const_one]
    field_simp
  rw [h4] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with L hL
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL
  have hp : ∏ i ∈ Finset.range e, (1 + (1 + (i : ℝ)) / L) =
      (∏ i ∈ Finset.range e, ((L : ℝ) + 1 + i)) / (L : ℝ) ^ e := by
    have : (L : ℝ) ^ e = ∏ _i ∈ Finset.range e, (L : ℝ) := by simp
    rw [this, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    field_simp
    ring
  rw [dimPoly_succ_eq, hp, pow_succ]
  field_simp

/-- If `m(L) / L → t`, then `π_{m(L)} / π_L → t^d`. -/
theorem tendsto_dimPoly_div (hd : 1 ≤ d) {m : ℕ → ℕ} {t : ℝ} (ht : 0 < t)
    (hm : Tendsto (fun L : ℕ ↦ (m L : ℝ) / L) atTop (𝓝 t)) :
    Tendsto (fun L : ℕ ↦ (dimPoly d (m L) : ℝ) / dimPoly d L) atTop (𝓝 (t ^ d)) := by
  have hmR : Tendsto (fun L : ℕ ↦ (m L : ℝ)) atTop atTop := by
    refine (hm.pos_mul_atTop ht tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with L hL
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hL)
  have hmN : Tendsto m atTop atTop := tendsto_natCast_atTop_iff.1 hmR
  have hc : (2 : ℝ) / d.factorial ≠ 0 := by positivity
  have hlim := tendsto_dimPoly_div_pow hd
  have h := ((hlim.comp hmN).mul (hm.pow d)).div hlim hc
  rw [mul_div_cancel_left₀ _ hc] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0, hmN.eventually_ne_atTop 0] with L hL hmL
  have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL
  have : (m L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hmL
  have hp : (dimPoly d L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (dimPoly_pos d L).ne'
  simp only [Function.comp_apply, Pi.div_apply, div_pow]
  field_simp

end HarmonicEnsemble
