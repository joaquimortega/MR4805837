/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Kernel
public import BeurlingLandau.Manifold.Chart
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Eigenbasis
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Band-limited functions on a compact Riemannian manifold

`M` is a compact (connected) Riemannian manifold without boundary, with its Riemannian distance and
volume. The Laplacian is `Δ = div grad`; `bandlimited I M L` is the space `E_L` of the paper,
spanned by the eigenfunctions `Δ u = -l² u`, `0 ≤ l ≤ L`.

## Implementation notes

The index type of the spectral system of `exists_isLaplace` is a set of vectors of `L²(M)`, so it is
taken in the universe of `M`. The formulas in charts and for finite sums that do not involve the
spectral system are in `BeurlingLandau.Manifold.Chart`.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace BL

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

section Def

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The space `E_L` of the paper: the span of the (smooth) eigenfunctions of the Laplacian,
`Δ u = -l² u`, with frequency `0 ≤ l ≤ L`. -/
def bandlimited (L : ℝ) : Submodule ℝ (M → ℝ) :=
  Submodule.span ℝ {u | ContMDiff I 𝓘(ℝ) ∞ u ∧ ∃ l : ℝ, 0 ≤ l ∧ l ≤ L ∧
    ∀ x, laplaceBeltrami I u x = -l ^ 2 * u x}

end Def

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The functions of `E_L` are smooth. -/
theorem contMDiff_of_mem_bandlimited {L : ℝ} {f : M → ℝ} (hf : f ∈ bandlimited I M L) :
    ContMDiff I 𝓘(ℝ) ∞ f := by
  induction hf using Submodule.span_induction with
  | mem u hu => exact hu.1
  | zero => exact contMDiff_const
  | add u v _ _ hu hv => exact hu.add hv
  | smul c u _ hu => exact (contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := c)).smul hu

end Smooth

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

/-- A spectral system that consists of a complete family of eigenfunctions of the Laplacian. -/
structure SpectralSystem.IsLaplace (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : SpectralSystem M (riemannianVolume I M)) : Prop where
  contMDiff : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (S.φ i)
  laplaceBeltrami_eq : ∀ i x, laplaceBeltrami I (S.φ i) x = -S.lam i ^ 2 * S.φ i x
  complete : S.IsComplete

variable (I M) in
/-- The spectral theorem for the Laplacian. -/
theorem exists_isLaplace :
    ∃ S : SpectralSystem.{u, u} M (riemannianVolume I M), S.IsLaplace I := by
  obtain ⟨s, b, μ, u, hb, hu, heig, hμ, hfin⟩ :=
    SobolevH1.exists_hilbertBasis_smoothLaplaceBeltrami_eq_neg_smul (I := I) (M := M)
  have hae (i : s) : (b i : Lp ℝ 2 (riemannianVolume I M)) =ᵐ[riemannianVolume I M] u i := by
    rw [congrFun hb i, ← hu i]
    exact SobolevH1.toLp_ofSmooth_ae_eq (u i)
  have hinner (f g : Lp ℝ 2 (riemannianVolume I M)) :
      ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂riemannianVolume I M := by
    rw [L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [mul_comm])
  have hfinite (L : ℝ) : {i : s | √(μ i) ≤ L}.Finite :=
    (hfin (L ^ 2)).subset fun i hi ↦ (Real.sqrt_le_iff.1 hi).2
  have hmul (i j : s) : ∫ x, u i x * u j x ∂riemannianVolume I M =
      open Classical in if i = j then 1 else 0 := by
    classical
    rw [← orthonormal_iff_ite.1 b.orthonormal i j, hinner]
    refine integral_congr_ae ?_
    filter_upwards [hae i, hae j] with x hi hj
    rw [hi, hj]
  let S : SpectralSystem.{u, u} M (riemannianVolume I M) :=
    { ι := s
      φ := fun i x ↦ u i x
      lam := fun i ↦ √(μ i)
      continuous_φ := fun i ↦ (u i).contMDiff.continuous
      lam_nonneg := fun i ↦ Real.sqrt_nonneg _
      finite_le := hfinite
      integral_mul := fun i j ↦ by convert hmul i j }
  refine ⟨S, fun i ↦ (u i).contMDiff, fun i x ↦ ?_, fun f hf ↦ ?_⟩
  · have h := DFunLike.congr_fun (heig i) x
    simp only [smoothLaplaceBeltrami_apply] at h
    change laplaceBeltrami I (u i) x = -√(μ i) ^ 2 * u i x
    rw [Real.sq_sqrt (hμ i), h]
    simp
  · have h := b.hasSum_inner_mul_inner (hf.toLp f) (hf.toLp f)
    have hcoef (i : s) : ⟪hf.toLp f, b i⟫_ℝ = S.coef f i := by
      rw [hinner]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp, hae i] with x h1 h2
      rw [h1, h2]
    have hnorm : ⟪hf.toLp f, hf.toLp f⟫_ℝ = ∫ x, f x ^ 2 ∂riemannianVolume I M := by
      rw [hinner]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with x h1
      rw [h1, sq]
    have hterm (i : s) : ⟪hf.toLp f, b i⟫_ℝ * ⟪b i, hf.toLp f⟫_ℝ = S.coef f i ^ 2 := by
      rw [real_inner_comm (hf.toLp f) (b i), hcoef, sq]
    simp only [hterm, hnorm] at h
    exact h

namespace SpectralSystem.IsLaplace

variable {S : SpectralSystem M (riemannianVolume I M)}

/-- The space `E_L` of the spectral system is `bandlimited I M L`. -/
theorem E_eq (h : S.IsLaplace I) (L : ℝ) : S.E L = bandlimited I M L := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.subset_span
      ⟨h.contMDiff i, S.lam i, S.lam_nonneg i, hi, h.laplaceBeltrami_eq i⟩
  · refine Submodule.span_le.2 ?_
    rintro v ⟨hv, l, hl0, hlL, heig⟩
    have h2 : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.2 le_top
    have hcoef (i : S.ι) (hi : S.lam i ≠ l) : S.coef v i = 0 := by
      have hg := integral_mul_laplaceBeltrami_right_eq_left (I := I) (f := v) (g := S.φ i)
        (hv.of_le h2) (HasCompactSupport.of_compactSpace _) ((h.contMDiff i).of_le h2)
      have hL : (fun x ↦ v x * laplaceBeltrami I (S.φ i) x) =
          fun x ↦ -S.lam i ^ 2 * (v x * S.φ i x) := by
        funext x
        rw [h.laplaceBeltrami_eq]
        ring
      have hR : (fun x ↦ laplaceBeltrami I v x * S.φ i x) =
          fun x ↦ -l ^ 2 * (v x * S.φ i x) := by
        funext x
        rw [heig]
        ring
      rw [hL, hR, integral_const_mul, integral_const_mul] at hg
      have hmul : (S.lam i ^ 2 - l ^ 2) * S.coef v i = 0 := by
        unfold SpectralSystem.coef
        linear_combination -hg
      refine (mul_eq_zero.1 hmul).resolve_left fun h0 ↦ hi ?_
      exact (sq_eq_sq₀ (S.lam_nonneg i) hl0).1 (sub_eq_zero.1 h0)
    set g : M → ℝ := fun z ↦ ∑ j ∈ S.idx L, S.coef v j * S.φ j z with hg
    have hgc : Continuous g :=
      continuous_finsetSum _ fun j _ ↦ continuous_const.mul (S.continuous_φ j)
    have hdc : Continuous (v - g) := hv.continuous.sub hgc
    have hd : MemLp (v - g) 2 (riemannianVolume I M) :=
      hdc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hzero (i : S.ι) : S.coef (v - g) i = 0 := by
      have hsub : S.coef (v - g) i = S.coef v i - S.coef g i := by
        unfold SpectralSystem.coef
        simp only [Pi.sub_apply, sub_mul]
        exact integral_sub
          ((hv.continuous.mul (S.continuous_φ i)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((hgc.mul (S.continuous_φ i)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
      rw [hsub, hg, S.coef_sum]
      split_ifs with hi
      · exact sub_self _
      · rw [sub_zero]
        exact hcoef i fun he ↦ hi (he ▸ hlL)
    have hsum := h.complete (v - g) hd
    simp only [hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsum
    have hint : ∫ x, (v - g) x ^ 2 ∂riemannianVolume I M = 0 := hsum.unique hasSum_zero
    have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg ((v - g) x))
      ((hdc.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).1 hint
    have h0 : v - g = 0 := by
      refine (hdc.ae_eq_iff_eq (riemannianVolume I M) continuous_const).1 ?_
      filter_upwards [hae] with x hx
      exact pow_eq_zero_iff two_ne_zero |>.1 hx
    rw [sub_eq_zero.1 h0]
    exact S.sum_mem_E _

/-- The functions of `E_L` are smooth. -/
theorem contMDiff_of_mem (h : S.IsLaplace I) {L : ℝ} {f : M → ℝ} (hf : f ∈ S.E L) :
    ContMDiff I 𝓘(ℝ) ∞ f :=
  contMDiff_of_mem_bandlimited (h.E_eq L ▸ hf)

/-- The Laplacian of a finite combination of the eigenfunctions. -/
theorem laplaceBeltrami_sum_mul (h : S.IsLaplace I) (F : Finset S.ι) (a : S.ι → ℝ) (x : M) :
    laplaceBeltrami I (fun z ↦ ∑ i ∈ F, a i * S.φ i z) x =
      ∑ i ∈ F, a i * (-S.lam i ^ 2 * S.φ i x) := by
  rw [BL.laplaceBeltrami_sum_mul F a
    fun i ↦ (h.contMDiff i).of_le (WithTop.coe_le_coe.2 le_top)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h.laplaceBeltrami_eq]

/-- The constants are in `E_0`. -/
theorem diag_pos [Nonempty M] (h : S.IsLaplace I) : ∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, 0 ≤ L →
    ∀ z : M, c ≤ S.K L z z := by
  have h1 : (fun _ : M ↦ (1 : ℝ)) ∈ S.E 0 := by
    rw [h.E_eq]
    refine Submodule.subset_span ⟨contMDiff_const, 0, le_rfl, le_rfl, fun x ↦ ?_⟩
    rw [laplaceBeltrami_const]
    ring
  set V : ℝ := (riemannianVolume I M).real Set.univ with hV
  have hVpos : 0 < V :=
    ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _ Set.univ_nonempty) (measure_ne_top _ _)
  have hsq : ∑ i ∈ S.idx 0, S.coef (fun _ ↦ 1) i ^ 2 = V := by
    rw [← S.integral_sq_eq_sum h1]
    simp [hV]
  refine ⟨V⁻¹, inv_pos.2 hVpos, fun L hL z ↦ le_trans ?_ (S.K_mono hL z)⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (S.idx 0) (S.coef fun _ ↦ 1) (fun i ↦ S.φ i z)
  have hK : ∑ i ∈ S.idx 0, S.φ i z ^ 2 = S.K 0 z z := by
    simp only [SpectralSystem.K, sq]
  rw [← S.eq_sum_coef h1 z, hsq, hK, one_pow] at hcs
  rwa [inv_le_iff_one_le_mul₀' hVpos]

/-- `∫ |∇f|² = ∑ λ_i² ⟨f, φ_i⟩²` for `f ∈ E_L`. -/
theorem integral_norm_mgradient_sq (h : S.IsLaplace I) {L : ℝ} {f : M → ℝ} (hf : f ∈ S.E L) :
    ∫ x, ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M = ∑ i ∈ S.idx L,
      S.lam i ^ 2 * S.coef f i ^ 2 := by
  have h1 : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.2 le_top
  have h2 : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.2 le_top
  have hsm := h.contMDiff_of_mem hf
  have hΔ (x : M) : laplaceBeltrami I f x =
      -∑ i ∈ S.idx L, S.lam i ^ 2 * S.coef f i * S.φ i x := by
    have e : f = fun z ↦ ∑ i ∈ S.idx L, S.coef f i * S.φ i z := funext (S.eq_sum_coef hf)
    refine (congrArg (fun v ↦ laplaceBeltrami I v x) e).trans ?_
    rw [h.laplaceBeltrami_sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hg := integral_mul_laplaceBeltrami (I := I) (f := f) (g := f) (hsm.of_le h1)
    (HasCompactSupport.of_compactSpace _) (hsm.of_le h2)
  simp only [real_inner_self_eq_norm_sq] at hg
  have hint (i : S.ι) :
      Integrable (fun x ↦ f x * S.φ i x) (riemannianVolume I M) :=
    (hsm.continuous.mul (S.continuous_φ i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfun : (fun x ↦ f x * laplaceBeltrami I f x) =
      fun x ↦ -∑ i ∈ S.idx L, S.lam i ^ 2 * S.coef f i * (f x * S.φ i x) := by
    funext x
    rw [hΔ, mul_neg, Finset.mul_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [hfun, integral_neg, neg_inj,
    integral_finsetSum _ fun i _ ↦ (hint i).const_mul _] at hg
  rw [← hg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, sq (S.coef f i), mul_assoc]
  rfl

end SpectralSystem.IsLaplace

end BL
