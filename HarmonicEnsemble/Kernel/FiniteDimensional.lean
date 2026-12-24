/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Zonal
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Reproducing kernels of finite-dimensional spaces of functions on the sphere

A finite-dimensional space `V` of continuous functions on `𝕊^d` has a unique reproducing kernel
`∑_i f_i(x) conj f_i(y)`, where `f_i` is an orthonormal basis of `V`, and its trace is `dim V`. If
`V` is invariant under the linear isometries then so is the kernel.
-/

public section

open MeasureTheory Set Filter Topology Module Polynomial

namespace HarmonicEnsemble

variable {d : ℕ}

/-- Two points of the sphere can be exchanged by an isometry that fixes all the points at the same
distance from both. -/
theorem exists_isometry_swap (x y : Sph d) :
    ∃ T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      sphMap T x = y ∧ sphMap T y = x ∧
        ∀ e : Sph d, sphInner x e = sphInner y e → sphMap T e = e := by
  set T := (ℝ ∙ ((x : EuclideanSpace ℝ (Fin (d + 1))) - y))ᗮ.reflection with hT
  have h1 : T x = (y : EuclideanSpace ℝ (Fin (d + 1))) := Submodule.reflection_sub (by simp)
  refine ⟨T, Subtype.ext h1, Subtype.ext ?_, fun e he ↦ Subtype.ext ?_⟩
  · change T y = (x : EuclideanSpace ℝ (Fin (d + 1)))
    rw [← h1, hT, Submodule.reflection_reflection]
  · refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, sub_eq_zero]
    exact he

/-- The reproducing kernel of a space of functions on the sphere is unique. -/
theorem IsReproducingKernel.unique {V : Submodule ℂ C(Sph d, ℂ)} {K K' : Sph d → Sph d → ℂ}
    (h : IsReproducingKernel V K) (h' : IsReproducingKernel V K') : K = K' := by
  have key : ∀ {K K' : Sph d → Sph d → ℂ}, IsReproducingKernel V K → IsReproducingKernel V K' →
      ∀ x y, K x y = ∫ z, K' x z * K z y ∂normSurface d := by
    intro K K' h h' x y
    obtain ⟨Q, hQ, hQK⟩ := h.2.1 y
    rw [← hQK, h'.2.2 Q hQ x]
    simp only [hQK]
  funext x y
  have h1 : K y x = K' y x := by
    rw [← h.1 x y, key h h', ← integral_conj, key h' h y x]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    change (starRingEnd ℂ) (K' x z * K z y) = K y z * K' z x
    rw [map_mul, h'.1, h.1, mul_comm]
  rw [← h.1 y x, h1, h'.1]

/-- A finite-dimensional space of functions has a reproducing kernel, whose trace is the
dimension. -/
theorem exists_reproducingKernel (V : Submodule ℂ C(Sph d, ℂ)) [FiniteDimensional ℂ V] :
    ∃ k : Sph d → Sph d → ℂ, IsReproducingKernel V k ∧
      ∫ x, k x x ∂normSurface d = finrank ℂ V := by
  have := isOpenPosMeasure_normSurface d
  set ι : C(Sph d, ℂ) →ₗ[ℂ] Lp ℂ 2 (normSurface d) :=
    (ContinuousMap.toLp 2 (normSurface d) ℂ).toLinearMap
  have hinj : Function.Injective ι := ContinuousMap.toLp_injective _
  set b := stdOrthonormalBasis ℂ (V.map ι)
  have hfb : ∀ i, ∃ g ∈ V, ι g = (b i : Lp ℂ 2 (normSurface d)) := fun i ↦
    Submodule.mem_map.1 (b i).property
  choose f hfV hb using hfb
  have hinner : ∀ (i) (P : C(Sph d, ℂ)), inner ℂ (b i : Lp ℂ 2 (normSurface d)) (ι P) =
      ∫ x, P x * (starRingEnd ℂ) (f i x) ∂normSurface d := fun i P ↦ by
    rw [← hb]
    exact ContinuousMap.inner_toLp (𝕜 := ℂ) (normSurface d) (f i) P
  have hint : ∀ g : C(Sph d, ℂ), Integrable g (normSurface d) := fun g ↦
    (map_continuous g).integrable_of_compactSpace (μ := normSurface d)
  refine ⟨fun x y ↦ ∑ i, f i x * (starRingEnd ℂ) (f i y), ⟨fun x y ↦ ?_, fun y ↦ ?_,
    fun P hP x ↦ ?_⟩, ?_⟩
  · simp only [map_sum, map_mul, Complex.conj_conj]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · refine ⟨∑ i, (starRingEnd ℂ) (f i y) • f i,
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hfV i), fun x ↦ ?_⟩
    rw [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_apply, smul_eq_mul, mul_comm]
  · have h3 : ∀ i, inner ℂ (b i) (⟨ι P, Submodule.mem_map_of_mem hP⟩ : V.map ι) =
        ∫ y, P y * (starRingEnd ℂ) (f i y) ∂normSurface d := fun i ↦ by
      rw [← hinner]
      rfl
    have h1 : P = ∑ i, inner ℂ (b i) (⟨ι P, Submodule.mem_map_of_mem hP⟩ : V.map ι) • f i := by
      refine hinj ?_
      have h := congrArg (fun w : V.map ι ↦ (w : Lp ℂ 2 (normSurface d)))
        (b.sum_repr' (⟨ι P, Submodule.mem_map_of_mem hP⟩ : V.map ι))
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h
      rw [map_sum]
      simp only [map_smul, hb]
      exact h.symm
    have h2 := congrArg (fun g : C(Sph d, ℂ) ↦ g x) h1
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul] at h2
    rw [h2]
    have hi : ∀ i, Integrable (fun y ↦ f i x * (starRingEnd ℂ) (f i y) * P y)
        (normSurface d) := fun i ↦ (hint (f i x • (star (f i) * P))).congr
      (Eventually.of_forall fun y ↦ by simp [mul_assoc])
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ ↦ hi i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h3, mul_comm, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  · have hrank : finrank ℂ (V.map ι) = finrank ℂ V :=
      (Submodule.equivMapOfInjective ι hinj V).finrank_eq.symm
    have hi : ∀ i, Integrable (fun x ↦ f i x * (starRingEnd ℂ) (f i x)) (normSurface d) :=
      fun i ↦ (hint (f i * star (f i))).congr (Eventually.of_forall fun y ↦ by simp)
    have hone : ∀ i, ∫ x, f i x * (starRingEnd ℂ) (f i x) ∂normSurface d = 1 := fun i ↦ by
      rw [← hinner, hb, ← Submodule.coe_inner, b.inner_eq_ite, ite_eq_left rfl]
    rw [integral_finsetSum _ fun i _ ↦ hi i]
    simp only [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hrank, nsmul_eq_mul,
      mul_one]

/-- The reproducing kernel of an invariant space is invariant under the isometries. -/
theorem IsReproducingKernel.apply_sphMap {V : Submodule ℂ C(Sph d, ℂ)}
    {k : Sph d → Sph d → ℂ} (hk : IsReproducingKernel V k)
    (hV : ∀ T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      ∀ Q ∈ V, ∃ R ∈ V, ∀ u, R u = Q (sphMap T u))
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (x y : Sph d) :
    k (sphMap T x) (sphMap T y) = k x y := by
  have h : IsReproducingKernel V fun x y ↦ k (sphMap T x) (sphMap T y) := by
    refine ⟨fun x y ↦ hk.1 _ _, fun y ↦ ?_, fun P hP x ↦ ?_⟩
    · obtain ⟨Q, hQ, hQk⟩ := hk.2.1 (sphMap T y)
      obtain ⟨R, hR, hRQ⟩ := hV T Q hQ
      exact ⟨R, hR, fun u ↦ (hRQ u).trans (hQk _)⟩
    · obtain ⟨R, hR, hRP⟩ := hV T.symm P hP
      have hmp := measurePreserving_sphMap_normSurface (d := d) T
      have hRT : ∀ u, R (sphMap T u) = P u := fun u ↦ by rw [hRP, sphMap_symm_sphMap]
      have hcont : Continuous fun y ↦ k (sphMap T x) y := by
        obtain ⟨Q, -, hQk⟩ := hk.2.1 (sphMap T x)
        have : (fun y ↦ k (sphMap T x) y) = fun y ↦ (starRingEnd ℂ) (Q y) :=
          funext fun y ↦ by rw [hQk, hk.1]
        rw [this]
        exact Complex.continuous_conj.comp (map_continuous Q)
      rw [← hRT, hk.2.2 R hR]
      conv_lhs => rw [← hmp.map_eq]
      have hm : AEStronglyMeasurable (fun y ↦ k (sphMap T x) y * R y)
          (Measure.map (sphMap T) (normSurface d)) :=
        (hcont.mul (map_continuous R)).aestronglyMeasurable
      rw [integral_map hmp.measurable.aemeasurable hm]
      simp only [hRT]
  exact congrFun (congrFun (h.unique hk) x) y

end HarmonicEnsemble
