/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Kernel.FiniteDimensional
public import HarmonicEnsemble.Kernel.Gegenbauer
public import HarmonicEnsemble.Kernel.HarmonicDimension
public import HarmonicEnsemble.Kernel.ZonalFunctions
public import HarmonicEnsemble.Sphere.Jacobi.Basic

/-!
# The reproducing kernels of `ℋ_ℓ` and of `Π_L`

Section 1.3 of the paper: the zonal harmonic
`Z_ℓ(x, y) = (2ℓ+d-1)/(d-1) C_ℓ^{(d-1)/2}(⟨x, y⟩)` is the reproducing kernel of `ℋ_ℓ`, and the
reproducing kernel `K_L` of `Π_L` is a multiple of the Jacobi polynomial
`P_L^{(1+λ, λ)}(⟨x, y⟩)`.

The reproducing kernel of `Π_L` is invariant under isometries, so `K(·, e)` is a polynomial `g` of
degree at most `L` in `⟨·, e⟩`. Testing against the functions `(1 - ⟨·, e⟩) r(⟨·, e⟩)` shows that
`g` is orthogonal to the lower degrees for the weight of `P^{(1+λ, λ)}`, and `g(1) = π_L` fixes the
constant. The kernel of `ℋ_ℓ` is `K_ℓ - K_{ℓ-1}`, by the orthogonality of the spherical harmonics,
and the same orthogonality argument identifies it with `Z_ℓ`. The other files of this folder contain
the dimension `h_ℓ` and the facts on polynomials and on finite-dimensional kernels.

The paper states these facts without proof.
-/

public section

open MeasureTheory Set Filter Topology Module Polynomial

namespace HarmonicEnsemble

variable {d : ℕ}

/-- Lemma 1 for a polynomial in `⟨u, e⟩`. -/
private theorem integral_eval_sphInner (hd : 1 ≤ d) (e : Sph d) (p : ℝ[X]) :
    ∫ u, p.eval (sphInner u e) ∂normSurface d = sphereArea (d - 1) / sphereArea d *
      ∫ t, p.eval t ∂Polynomial.jacobiMeasure ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) := by
  have hm := measurable_sphInner_left e
  have hk : 0 ≤ sphereArea (d - 1) / sphereArea d :=
    (div_pos (sphereArea_pos _) (sphereArea_pos _)).le
  rw [← integral_map hm.aemeasurable p.continuous.aestronglyMeasurable,
    map_sphInner_normSurface hd e, integral_smul_measure, ENNReal.toReal_ofReal hk, smul_eq_mul]

/-- The polynomial of the kernel `K_L`. -/
private noncomputable def kernelPoly (d L : ℕ) : ℝ[X] :=
  Polynomial.C (dimPoly d L / (jacobiPoly d L).eval 1) * jacobiPoly d L

/-- `K_L(x, y)` is the value of its polynomial at `⟨x, y⟩`. -/
private theorem harmonicKernel_eq_eval (L : ℕ) (x y : Sph d) :
    harmonicKernel d L x y = (((kernelPoly d L).eval (sphInner x y) : ℝ) : ℂ) := by
  rw [kernelPoly, Polynomial.eval_C_mul, harmonicKernel]

/-- The polynomial of `K_L` has degree at most `L`. -/
private theorem natDegree_kernelPoly_le (d L : ℕ) : (kernelPoly d L).natDegree ≤ L :=
  (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_jacobi_le _ _ _)

/-- `Z_0 = K_0`, as polynomials: both are the constant `1`. -/
private theorem C_mul_gegenbauerPoly_zero (hd : 2 ≤ d) :
    Polynomial.C ((2 * ((0 : ℕ) : ℝ) + d - 1) / (d - 1)) * gegenbauerPoly d 0 = kernelPoly d 0 := by
  have h1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  simp [kernelPoly, gegenbauerPoly, h1, jacobiPoly_zero, dimPoly_zero]

/-- `K_L` is the reproducing kernel of `Π_L`. -/
private theorem isReproducingKernel_harmonicKernel (hd : 1 ≤ d) (L : ℕ) :
    IsReproducingKernel (polySpace d L) (harmonicKernel d L) := by
  obtain ⟨k, hk, htr⟩ := exists_reproducingKernel (polySpace d L)
  suffices k = harmonicKernel d L from this ▸ hk
  have hinv := hk.apply_sphMap fun T Q hQ ↦ exists_mem_polySpace_sphMap T hQ
  have hreal : ∀ x y, (starRingEnd ℂ) (k x y) = k x y := fun x y ↦ by
    obtain ⟨T, h1, h2, -⟩ := exists_isometry_swap x y
    rw [hk.1, ← hinv T, h1, h2]
  funext x e
  have hdiag : k e e = dimPoly d L := by
    have h : ∀ x, k x x = k e e := fun x ↦ by
      obtain ⟨T, hT⟩ := exists_sphMap_eq x e
      rw [← hinv T, hT]
    unfold dimPoly
    simpa only [h, integral_const, probReal_univ, one_smul] using htr
  obtain ⟨Q, hQ, hQk⟩ := hk.2.1 e
  obtain ⟨g, hg, hQg⟩ := exists_polynomial_of_zonal hd e hQ
    (fun x x' h ↦ by
      obtain ⟨T, h1, -, h3⟩ := exists_isometry_swap x x'
      rw [hQk, hQk, ← hinv T x e, h1, h3 e h])
    fun x ↦ by rw [hQk, hreal]
  have hkg : ∀ y, k y e = ((g.eval (sphInner y e) : ℝ) : ℂ) := fun y ↦ by rw [← hQk, hQg]
  have hkg' : ∀ y, k e y = ((g.eval (sphInner y e) : ℝ) : ℂ) := fun y ↦ by
    rw [← hk.1 y e, hreal, hkg]
  have hg1 : g.eval 1 = dimPoly d L := by
    have h := hkg e
    rw [hdiag, sphInner_self] at h
    exact_mod_cast h.symm
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : (-1 : ℝ) < (d : ℝ) / 2 := by linarith
  have hb : (-1 : ℝ) < (d : ℝ) / 2 - 1 := by linarith
  have horth : ∀ r : ℝ[X], r.degree < L →
      ∫ t, g.eval t * r.eval t ∂Polynomial.jacobiMeasure ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) = 0 := by
    intro r hr
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    have hrL : r.natDegree < L := (Polynomial.natDegree_lt_iff_degree_lt hr0).2 hr
    set q := (1 - Polynomial.X) * r with hq
    have hqL : q.natDegree ≤ L := by
      have h1 : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 := by compute_degree
      have := Polynomial.natDegree_mul_le_of_le h1 (le_refl r.natDegree)
      rw [← hq] at this
      omega
    obtain ⟨R, hR, hRq⟩ := exists_zonal_mem_polySpace e hqL
    have h := hk.2.2 R hR e
    have h0 : R e = 0 := by
      rw [hRq]
      change ((q.eval (sphInner e e) : ℝ) : ℂ) = 0
      simp [sphInner_self, hq]
    have h1 : ∀ y, k e y * R y = (((g * q).eval (sphInner y e) : ℝ) : ℂ) := fun y ↦ by
      rw [hkg', hRq, ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal Polynomial.eval_mul.symm
    simp only [h0, h1, integral_complex_ofReal] at h
    have h2 := integral_eval_sphInner hd e (g * q)
    rw [show ∫ u, (g * q).eval (sphInner u e) ∂normSurface d = 0 by exact_mod_cast h.symm] at h2
    have h3 := (mul_eq_zero.1 h2.symm).resolve_left
      (div_pos (sphereArea_pos _) (sphereArea_pos _)).ne'
    rw [Polynomial.integral_jacobiMeasure] at h3 ⊢
    rw [← h3]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hpow : (1 - t) ^ ((d : ℝ) / 2) = (1 - t) ^ ((d : ℝ) / 2 - 1) * (1 - t) := by
      nth_rewrite 3 [← Real.rpow_one (1 - t)]
      rw [← Real.rpow_add h1t, sub_add_cancel]
    simp only [hq, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, hpow]
    ring
  obtain ⟨c, hc⟩ := eq_C_mul_jacobi ha hb hg horth
  have hP : (jacobiPoly d L).eval 1 ≠ 0 := (eval_one_jacobiPoly_pos d L).ne'
  have hcv : c = dimPoly d L / (jacobiPoly d L).eval 1 := by
    rw [eq_div_iff hP, ← hg1, hc, Polynomial.eval_C_mul]
    rfl
  rw [hkg, harmonicKernel_eq_eval, kernelPoly, ← hcv, hc]
  rfl

/-- The reproducing kernel of `Π_L` is `K_L(x, y) = π_L / binom(L+d/2, L) P_L^{(1+λ,λ)}(⟨x, y⟩)`. -/
theorem isReproducingKernel_polySpace_iff (hd : 1 ≤ d) (L : ℕ) {K : Sph d → Sph d → ℂ} :
    IsReproducingKernel (polySpace d L) K ↔ K = harmonicKernel d L := by
  refine ⟨fun h ↦ h.unique (isReproducingKernel_harmonicKernel hd L), fun h ↦ ?_⟩
  exact h ▸ isReproducingKernel_harmonicKernel hd L

/-- `ℋ_ℓ` is orthogonal to `Π_m` for `m < ℓ`. -/
theorem integral_mul_eq_zero_of_lt (hd : 1 ≤ d) {l m : ℕ} (hml : m < l)
    {Q R : C(Sph d, ℂ)} (hQ : Q ∈ harmonicSpace d l) (hR : R ∈ polySpace d m) :
    ∫ u, Q u * R u ∂normSurface d = 0 := by
  have hint : ∀ g : C(Sph d, ℂ), Integrable g (surface d) := fun g ↦
    (map_continuous g).integrable_of_compactSpace (μ := surface d)
  let φ : C(Sph d, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun P ↦ ∫ u, (Q * P) u ∂(surface d)
      map_add' := fun P P' ↦ by
        rw [mul_add]
        exact integral_add (hint _) (hint _)
      map_smul' := fun c P ↦ by
        rw [mul_smul_comm]
        exact integral_smul c _ }
  have hle : polySpace d m ≤ LinearMap.ker φ := by
    rw [polySpace_eq_iSup]
    refine iSup₂_le fun j hj P hP ↦ ?_
    rw [harmonicSpace_eq_map] at hP hQ
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hP
    obtain ⟨q, hq, hqQ⟩ := Submodule.mem_map.1 hQ
    have h := HarmonicEnsemble.integral_mul_eq_zero hd (show l ≠ j by omega) hq hp
    rw [map_mul] at h
    change ∫ u, (Q * evalSph d p) u ∂(surface d) = 0
    rw [← hqQ]
    exact h
  have h0 : ∫ u, (Q * R) u ∂(surface d) = 0 := hle hR
  rw [normSurface, integral_smul_measure]
  simp only [mul_apply] at h0
  rw [h0, smul_zero]

/-- `Π_{m+1} = Π_m ⊔ ℋ_{m+1}`. -/
private theorem polySpace_succ (d m : ℕ) :
    polySpace d (m + 1) = polySpace d m ⊔ harmonicSpace d (m + 1) := by
  rw [polySpace_eq_iSup, polySpace_eq_iSup, Nat.iSup_le_succ]

/-- `K_{m+1} - K_m` is the reproducing kernel of `ℋ_{m+1}`. -/
private theorem isReproducingKernel_sub (hd : 1 ≤ d) (m : ℕ) :
    IsReproducingKernel (harmonicSpace d (m + 1))
      (fun x y ↦ harmonicKernel d (m + 1) x y - harmonicKernel d m x y) := by
  have := finiteDimensional_harmonicSpace d (m + 1)
  obtain ⟨k, hk, -⟩ := exists_reproducingKernel (harmonicSpace d (m + 1))
  have hKm := isReproducingKernel_harmonicKernel hd m
  have hsum : IsReproducingKernel (polySpace d (m + 1))
      (fun x y ↦ k x y + harmonicKernel d m x y) := by
    refine ⟨fun x y ↦ by rw [map_add, hk.1, hKm.1], fun y ↦ ?_, fun P hP x ↦ ?_⟩
    · obtain ⟨Q, hQ, hQk⟩ := hk.2.1 y
      obtain ⟨R, hR, hRk⟩ := hKm.2.1 y
      rw [polySpace_succ]
      exact ⟨R + Q, Submodule.add_mem_sup hR hQ, fun x ↦ by simp [hQk, hRk, add_comm]⟩
    · rw [polySpace_succ] at hP
      obtain ⟨P1, hP1, P2, hP2, rfl⟩ := Submodule.mem_sup.1 hP
      obtain ⟨Q, hQ, hQk⟩ := hk.2.1 x
      obtain ⟨R, hR, hRk⟩ := hKm.2.1 x
      have hkx : ∀ y, k x y = (star Q) y := fun y ↦ by
        rw [ContinuousMap.star_apply, hQk, ← hk.1 y x, starRingEnd_apply]
      have hKx : ∀ y, harmonicKernel d m x y = R y := fun y ↦ by
        rw [hRk, harmonicKernel_eq_eval, harmonicKernel_eq_eval, sphInner_comm]
      have hi : ∀ A B : C(Sph d, ℂ), Integrable (fun y ↦ A y * B y) (normSurface d) := fun A B ↦
        (map_continuous (A * B)).integrable_of_compactSpace (μ := normSurface d)
      have h1 := hk.2.2 P2 hP2 x
      have h2 := hKm.2.2 P1 hP1 x
      simp only [hkx] at h1
      simp only [hKx] at h2
      have h3 : ∫ y, (star Q) y * P1 y ∂normSurface d = 0 :=
        integral_mul_eq_zero_of_lt hd (Nat.lt_succ_self m) (star_mem_harmonicSpace hQ) hP1
      have h4 : ∫ y, R y * P2 y ∂normSurface d = 0 := by
        simp only [mul_comm (R _)]
        exact integral_mul_eq_zero_of_lt hd (Nat.lt_succ_self m) hP2 hR
      have e : ∀ y, (k x y + harmonicKernel d m x y) * (P1 + P2) y =
          ((star Q) y * P1 y + (star Q) y * P2 y) + (R y * P1 y + R y * P2 y) := fun y ↦ by
        rw [hkx, hKx, add_apply]
        ring
      simp only [e]
      rw [integral_add ((hi _ _).fun_add (hi _ _)) ((hi _ _).fun_add (hi _ _)),
        integral_add (hi _ _) (hi _ _), integral_add (hi _ _) (hi _ _), h3, h4, ← h1, ← h2,
        add_apply]
      ring
  have h := hsum.unique (isReproducingKernel_harmonicKernel hd (m + 1))
  have hk' : k = fun x y ↦ harmonicKernel d (m + 1) x y - harmonicKernel d m x y := by
    funext x y
    exact eq_sub_of_add_eq (congrFun (congrFun h x) y)
  exact hk' ▸ hk

/-- `Z_{m+1} = K_{m+1} - K_m`, as polynomials. -/
private theorem C_mul_gegenbauerPoly_eq_sub (hd : 2 ≤ d) (m : ℕ) :
    Polynomial.C ((2 * ((m + 1 : ℕ) : ℝ) + d - 1) / (d - 1)) * gegenbauerPoly d (m + 1) =
      kernelPoly d (m + 1) - kernelPoly d m := by
  have hd1 : 1 ≤ d := by omega
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb : (-1 : ℝ) < (d : ℝ) / 2 - 1 := by linarith
  set g := kernelPoly d (m + 1) - kernelPoly d m with hg
  obtain ⟨e⟩ := nonempty_sph d
  have hker := isReproducingKernel_sub hd1 m
  have hgk : ∀ y, harmonicKernel d (m + 1) y e - harmonicKernel d m y e =
      ((g.eval (sphInner y e) : ℝ) : ℂ) := fun y ↦ by
    rw [harmonicKernel_eq_eval, harmonicKernel_eq_eval, hg, Polynomial.eval_sub,
      Complex.ofReal_sub]
  have hdeg : g.natDegree ≤ m + 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (natDegree_kernelPoly_le _ _)
      ((natDegree_kernelPoly_le _ _).trans (Nat.le_succ m)))
  have horth : ∀ r : ℝ[X], r.degree < (m + 1 : ℕ) → ∫ t, g.eval t * r.eval t
      ∂Polynomial.jacobiMeasure ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) = 0 := by
    intro r hr
    have hrm : r.natDegree ≤ m := by
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      exact Nat.lt_succ_iff.1 ((Polynomial.natDegree_lt_iff_degree_lt hr0).2 hr)
    obtain ⟨R, hR, hRr⟩ := exists_zonal_mem_polySpace e hrm
    obtain ⟨Q, hQ, hQk⟩ := hker.2.1 e
    have h := integral_mul_eq_zero_of_lt hd1 (Nat.lt_succ_self m) hQ hR
    have h1 : ∀ y, Q y * R y = (((g * r).eval (sphInner y e) : ℝ) : ℂ) := fun y ↦ by
      dsimp only at hQk
      rw [hQk, hgk, hRr, ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal Polynomial.eval_mul.symm
    simp only [h1, integral_complex_ofReal] at h
    have h2 := integral_eval_sphInner hd1 e (g * r)
    rw [show ∫ u, (g * r).eval (sphInner u e) ∂normSurface d = 0 by exact_mod_cast h] at h2
    have h3 := (mul_eq_zero.1 h2.symm).resolve_left
      (div_pos (sphereArea_pos _) (sphereArea_pos _)).ne'
    simpa only [Polynomial.eval_mul] using h3
  obtain ⟨c, hc⟩ := eq_C_mul_jacobi hb hb hdeg horth
  set q := (ascPochhammer ℝ (m + 1)).eval ((d : ℝ) - 1) /
    (ascPochhammer ℝ (m + 1)).eval ((d : ℝ) / 2) with hq
  have hq0 : q ≠ 0 := (div_pos (ascPochhammer_pos _ _ (by linarith))
    (ascPochhammer_pos _ _ (by linarith))).ne'
  have hgC : g = Polynomial.C (c / q) * gegenbauerPoly d (m + 1) := by
    rw [gegenbauerPoly_eq_jacobi hd1, ← hq, ← mul_assoc, ← Polynomial.C_mul,
      div_mul_cancel₀ _ hq0]
    exact hc
  have hP : ∀ L, (kernelPoly d L).eval 1 = dimPoly d L := fun L ↦ by
    rw [kernelPoly, Polynomial.eval_C_mul, div_mul_cancel₀ _ (eval_one_jacobiPoly_pos d L).ne']
  have h1 : g.eval 1 = finrank ℂ (harmonicSpace d (m + 1)) := by
    have h := dimPoly_eq_sum hd1 (m + 1)
    rw [Finset.sum_range_succ, ← dimPoly_eq_sum hd1 m] at h
    rw [hg, Polynomial.eval_sub, hP, hP, h]
    push_cast
    ring
  have hch : ((m + 1 + d - 1).choose (m + 1) : ℝ) =
      (m + 1 + d - 1) / (d - 1) * ((d + (m + 1) - 2).choose (m + 1) : ℝ) := by
    have h := Nat.choose_mul_succ_eq (d + m - 1) (m + 1)
    rw [show d + m - 1 + 1 = d + m by omega, show d + m - (m + 1) = d - 1 by omega] at h
    rw [show m + 1 + d - 1 = d + m by omega, show d + (m + 1) - 2 = d + m - 1 by omega,
      div_mul_eq_mul_div, eq_div_iff (by linarith : (d : ℝ) - 1 ≠ 0)]
    have h' := congrArg (fun n : ℕ ↦ (n : ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_sub hd1, Nat.cast_add, Nat.cast_one] at h'
    linear_combination (-1 : ℝ) * h'
  have hC1 : (0 : ℝ) < ((d + (m + 1) - 2).choose (m + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hcq : c / q = (2 * ((m + 1 : ℕ) : ℝ) + d - 1) / (d - 1) := by
    rw [hgC, Polynomial.eval_C_mul, eval_one_gegenbauerPoly hd,
      finrank_harmonicSpace_eq hd1 _ (by omega), hch] at h1
    have h2 : ((m + 1 : ℕ) : ℝ) + d - 1 ≠ 0 := by
      have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + d - 1 := by
        have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      positivity
    have h3 : (d : ℝ) - 1 ≠ 0 := by linarith
    refine mul_right_cancel₀ hC1.ne' (h1.trans ?_)
    push_cast at h2 ⊢
    field_simp
  rw [← hcq, ← hgC]

/-- The reproducing kernel of `ℋ_ℓ` is `Z_ℓ(x, y) = (2ℓ+d-1)/(d-1) C_ℓ^{(d-1)/2}(⟨x, y⟩)`. -/
theorem isReproducingKernel_harmonicSpace_iff (hd : 2 ≤ d) (l : ℕ) {K : Sph d → Sph d → ℂ} :
    IsReproducingKernel (harmonicSpace d l) K ↔ K = fun x y ↦
      (((2 * l + d - 1) / (d - 1) * (gegenbauerPoly d l).eval (sphInner x y) : ℝ) : ℂ) := by
  have hd1 : 1 ≤ d := by omega
  have hZ : IsReproducingKernel (harmonicSpace d l) fun x y ↦
      (((2 * l + d - 1) / (d - 1) * (gegenbauerPoly d l).eval (sphInner x y) : ℝ) : ℂ) := by
    cases l with
    | zero =>
      have h0 : harmonicSpace d 0 = polySpace d 0 := by
        rw [polySpace_eq_iSup]
        simp
      have hK : (fun x y : Sph d ↦ (((2 * ((0 : ℕ) : ℝ) + d - 1) / (d - 1) *
          (gegenbauerPoly d 0).eval (sphInner x y) : ℝ) : ℂ)) = harmonicKernel d 0 := by
        funext x y
        rw [← Polynomial.eval_C_mul, C_mul_gegenbauerPoly_zero hd, harmonicKernel_eq_eval]
      rw [h0, hK]
      exact isReproducingKernel_harmonicKernel hd1 0
    | succ m =>
      have hK : (fun x y : Sph d ↦ (((2 * ((m + 1 : ℕ) : ℝ) + d - 1) / (d - 1) *
          (gegenbauerPoly d (m + 1)).eval (sphInner x y) : ℝ) : ℂ)) =
          fun x y ↦ harmonicKernel d (m + 1) x y - harmonicKernel d m x y := by
        funext x y
        rw [← Polynomial.eval_C_mul, C_mul_gegenbauerPoly_eq_sub hd, harmonicKernel_eq_eval,
          harmonicKernel_eq_eval, Polynomial.eval_sub, Complex.ofReal_sub]
      rw [hK]
      exact isReproducingKernel_sub hd1 m
  exact ⟨fun h ↦ h.unique hZ, fun h ↦ h ▸ hZ⟩

/-- `K_L = ∑_{ℓ ≤ L} Z_ℓ`, as polynomials in `t = ⟨x, y⟩`. -/
theorem sum_gegenbauerPoly_eq (hd : 2 ≤ d) (L : ℕ) (t : ℝ) :
    ∑ l ∈ Finset.range (L + 1), (2 * l + d - 1) / (d - 1) * (gegenbauerPoly d l).eval t =
      dimPoly d L / (jacobiPoly d L).eval 1 * (jacobiPoly d L).eval t := by
  rw [← Polynomial.eval_C_mul, ← kernelPoly]
  induction L with
  | zero => rw [Finset.sum_range_one, ← Polynomial.eval_C_mul, C_mul_gegenbauerPoly_zero hd]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, ← Polynomial.eval_C_mul, C_mul_gegenbauerPoly_eq_sub hd,
      Polynomial.eval_sub]
    ring

/-- `K_L(x, x) = π_L`. -/
theorem harmonicKernel_self (d L : ℕ) (x : Sph d) : harmonicKernel d L x x = dimPoly d L := by
  rw [harmonicKernel, sphInner_self, div_mul_cancel₀ _ (eval_one_jacobiPoly_pos d L).ne']
  norm_cast

/-- The kernel `K_L` is continuous. -/
theorem continuous_harmonicKernel (d L : ℕ) :
    Continuous (Function.uncurry (harmonicKernel d L)) := by
  have h : Function.uncurry (harmonicKernel d L) = fun p : Sph d × Sph d ↦
      (((kernelPoly d L).eval (sphInner p.1 p.2) : ℝ) : ℂ) :=
    funext fun p ↦ harmonicKernel_eq_eval L p.1 p.2
  rw [h]
  exact Complex.continuous_ofReal.comp
    ((kernelPoly d L).continuous.comp continuous_sphInner)

/-- `K_L` is a projection kernel. -/
theorem isProjectionKernel_harmonicKernel (hd : 1 ≤ d) (L : ℕ) :
    IsProjectionKernel (harmonicKernel d L) := by
  have hK := isReproducingKernel_harmonicKernel hd L
  have hc := continuous_harmonicKernel d L
  refine ⟨hc.measurable, fun x ↦ ?_, hK.1, fun x y ↦ ?_⟩
  · exact (hc.comp (Continuous.prodMk_right x)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · obtain ⟨Q, hQ, hQK⟩ := hK.2.1 y
    rw [← hQK, hK.2.2 Q hQ x]
    simp only [hQK]

/-- The trace of `K_L` is `π_L`. -/
theorem hasTrace_harmonicKernel (d L : ℕ) : HasTrace (harmonicKernel d L) (dimPoly d L) := by
  simp only [HasTrace, harmonicKernel_self, integral_const, probReal_univ, one_smul, and_true]
  exact integrable_const _

/-- The Gegenbauer polynomials are orthogonal for `(1 - t²)^{d/2-1}`, with the norm of the zonal
harmonics: `(ω_{d-1}/ω_d) ∫ Z_k Z_l (1 - t²)^{d/2-1} dt = δ_{kl} Z_k(1)`. -/
theorem integral_gegenbauerPoly_mul (hd : 2 ≤ d) (k l : ℕ) :
    sphereArea (d - 1) / sphereArea d * ∫ t in Ioo (-1 : ℝ) 1,
      (gegenbauerPoly d k).eval t * (gegenbauerPoly d l).eval t *
        (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1) =
      if k = l then (d - 1) / (2 * k + d - 1) * ((d + k - 2).choose k : ℝ) else 0 := by
  have hd1 : 1 ≤ d := by omega
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨e⟩ := nonempty_sph d
  set c : ℕ → ℝ := fun n ↦ (2 * n + d - 1) / (d - 1) with hc
  set Z : ℕ → Sph d → Sph d → ℂ := fun n x y ↦
    ((c n * (gegenbauerPoly d n).eval (sphInner x y) : ℝ) : ℂ) with hZdef
  have hZ : ∀ n, IsReproducingKernel (harmonicSpace d n) (Z n) := fun n ↦
    (isReproducingKernel_harmonicSpace_iff hd n).2 rfl
  have hc0 : ∀ n, c n ≠ 0 := fun n ↦ by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact (div_pos (by linarith) (by linarith)).ne'
  have hsub : ∀ n, harmonicSpace d n ≤ polySpace d n := fun n ↦ by
    rw [polySpace_eq_iSup]
    exact le_iSup₂_of_le n le_rfl le_rfl
  have hint : ∫ z, Z k e z * Z l z e ∂normSurface d =
      if k = l then ((c k * ((d + k - 2).choose k : ℝ) : ℝ) : ℂ) else 0 := by
    obtain ⟨Q, hQ, hQZ⟩ := (hZ l).2.1 e
    obtain ⟨R, hR, hRZ⟩ := (hZ k).2.1 e
    split_ifs with h
    · subst h
      simp only [← hQZ]
      rw [← (hZ k).2.2 Q hQ e, hQZ]
      simp only [hZdef, sphInner_self, eval_one_gegenbauerPoly hd]
    have hZR : ∀ z, Z k e z = R z := fun z ↦ by
      rw [hRZ]
      simp only [hZdef, sphInner_comm]
    simp only [hZR, ← hQZ]
    rcases lt_or_gt_of_ne h with h | h
    · simp only [mul_comm (R _)]
      exact integral_mul_eq_zero_of_lt hd1 h hQ (hsub k hR)
    · exact integral_mul_eq_zero_of_lt hd1 h hR (hsub l hQ)
  have h1 : ∀ z, Z k e z * Z l z e = ((c k * c l * ((gegenbauerPoly d k *
      gegenbauerPoly d l).eval (sphInner z e)) : ℝ) : ℂ) := fun z ↦ by
    simp only [hZdef, sphInner_comm e z, Polynomial.eval_mul]
    push_cast
    ring
  simp only [h1, integral_complex_ofReal, integral_const_mul] at hint
  rw [integral_eval_sphInner hd1, Polynomial.integral_jacobiMeasure] at hint
  have hw : ∫ t in Ioo (-1 : ℝ) 1, ((1 - t) ^ ((d : ℝ) / 2 - 1) *
        (1 + t) ^ ((d : ℝ) / 2 - 1)) • (gegenbauerPoly d k * gegenbauerPoly d l).eval t =
      ∫ t in Ioo (-1 : ℝ) 1, (gegenbauerPoly d k).eval t * (gegenbauerPoly d l).eval t *
        (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have h1 : 0 ≤ 1 - t := by linarith [ht.2]
    have h2 : 0 ≤ 1 + t := by linarith [ht.1]
    simp only [smul_eq_mul, Polynomial.eval_mul]
    rw [← Real.mul_rpow h1 h2, show (1 - t) * (1 + t) = 1 - t ^ 2 by ring, mul_comm]
  rw [hw] at hint
  split_ifs at hint ⊢ with h
  · subst h
    have h2 := Complex.ofReal_inj.1 hint
    have h3 : (d - 1) / (2 * k + d - 1) = (c k)⁻¹ := by rw [hc, inv_div]
    rw [h3, eq_inv_mul_iff_mul_eq₀ (hc0 k)]
    refine mul_left_cancel₀ (hc0 k) ?_
    rw [← h2]
    ring
  · exact (mul_eq_zero.1 (Complex.ofReal_eq_zero.1 hint)).resolve_left
      (mul_ne_zero (hc0 k) (hc0 l))

end HarmonicEnsemble
