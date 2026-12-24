/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.ManifoldDefs
public import LinearStatistics.Discrepancy
public import LinearStatistics.QuadraticForms
import BeurlingLandau.Manifold.Setup
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Propositions 2.1 and 2.14 in elementary terms

`LinearStatistics.Discrepancy` uses the Riemannian volume and the Laplace–Beltrami operator of Tau
Ceti, and `LinearStatistics.QuadraticForms` a measure space with midpoints. Here the results for
manifolds are stated with the definitions of `LinearStatistics.ManifoldDefs`, which use only
Mathlib: `ae_tendsto_ballDiscrepancy` is Proposition 2.1 and
`exists_lintegral_mul_kernel_le_riemannian` is Proposition 2.14.

The first two sections, which compare the definitions, are adapted from the modules `Manifold`,
`ManifoldBasic`, `Eigenbasis` and `KernelEstimate` of the formalization of MR4224354.
-/

public section

open MeasureTheory Set Bundle Filter ProbabilityTheory AnalysisToolkit
open scoped ENNReal NNReal Manifold ContDiff Topology

namespace LinearStatistics

section Laplace

variable (d : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]

/-- A smooth metric is continuous. -/
instance isContinuousRiemannianBundle_of_smooth
    [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
      (fun x : M ↦ TangentSpace (𝓡 d) x)] :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d))
      (fun x : M ↦ TangentSpace (𝓡 d) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 d) (n := ∞)

/-- The gradient is the one of Tau Ceti. -/
theorem gradient_eq_mgradient (φ : M → ℝ) :
    gradient d φ = TauCeti.Manifold.mgradient (𝓡 d) φ := by
  ext x : 1
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [TauCeti.Manifold.inner_mgradient]
  simp [gradient]

/-- The Laplacian is the Laplace–Beltrami operator of Tau Ceti. -/
theorem laplacian_eq_laplaceBeltrami
    [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
      (fun x : M ↦ TangentSpace (𝓡 d) x)] (φ : M → ℝ) (x : M) :
    laplacian d φ x = TauCeti.Manifold.laplaceBeltrami (𝓡 d) φ x := by
  rw [TauCeti.Manifold.laplaceBeltrami_def, TauCeti.Manifold.divergence_def, laplacian,
    gradient_eq_mgradient]

end Laplace

section Volume

variable {d : ℕ} {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [SecondCountableTopology M]

/-- The integral with respect to the Haar measure of a basis does not depend on the instance of the
Borel σ-algebra. -/
private lemma setLIntegral_addHaar_congr {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype ι] (b : Module.Basis ι ℝ V) (s : Set V) (f : V → ℝ≥0∞)
    (ms₁ ms₂ : MeasurableSpace V) (hb₁ : @BorelSpace V _ ms₁) (hb₂ : @BorelSpace V _ ms₂) :
    ∫⁻ v in s, f v ∂(@Module.Basis.addHaar _ _ _ _ _ ms₁ hb₁ b) =
      ∫⁻ v in s, f v ∂(@Module.Basis.addHaar _ _ _ _ _ ms₂ hb₂ b) := by
  obtain rfl : ms₁ = ms₂ := hb₁.measurable_eq.trans hb₂.measurable_eq.symm
  rfl

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun x : M ↦ TangentSpace (𝓡 d) x)] in
/-- The volume density of Tau Ceti in the coordinates of a chart is `√det(g_ij)`. -/
theorem stdChartVolumeDensity_eq_sqrt_det_metricMatrix (α : M)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ (extChartAt (𝓡 d) α).target) :
    TauCeti.stdChartVolumeDensity (I := 𝓡 d) α ((extChartAt (𝓡 d) α).symm y) =
      √(metricMatrix d α y).det := by
  have hx : (extChartAt (𝓡 d) α).symm y ∈ (chartAt (EuclideanSpace ℝ (Fin d)) α).source := by
    simpa only [extChartAt_source] using (extChartAt (𝓡 d) α).map_target hy
  have hx' : (extChartAt (𝓡 d) α).symm y ∈
      (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  rw [TauCeti.stdChartVolumeDensity_eq_sqrt_det_gram α hx', metricMatrix]
  congr 3
  ext i
  rw [TauCeti.Manifold.basisAt_apply, TangentBundle.symmL_trivializationAt hx,
    (extChartAt (𝓡 d) α).right_inv hy]
  rw [show range (𝓡 d) = univ from (𝓡 d).range_eq_univ, mfderivWithin_univ]
  congr 1
  simp

/-- The Riemannian volume of Tau Ceti satisfies `IsRiemannianVolume`. -/
theorem isRiemannianVolume_riemannianVolume :
    IsRiemannianVolume d (TauCeti.riemannianVolume (𝓡 d) M) := by
  intro α s hs hsα
  have hy : ∀ y ∈ extChartAt (𝓡 d) α '' s, y ∈ (extChartAt (𝓡 d) α).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact (extChartAt (𝓡 d) α).map_source (by simpa using hsα hx)
  have hm : MeasurableSet (extChartAt (𝓡 d) α '' s) := by
    rw [(extChartAt (𝓡 d) α).image_eq_target_inter_inv_preimage (by simpa using hsα)]
    rw [inter_comm]
    exact (continuousOn_extChartAt_symm α).measurableSet_preimage_inter
      (isOpen_extChartAt_target α).measurableSet hs
  rw [TauCeti.riemannianVolume_apply_eq_setLIntegral_of_subset hsα hs,
    setLIntegral_addHaar_congr _ _ _ _ inferInstance _ inferInstance,
    TauCeti.EuclideanSpace.finBasis_addHaar_eq_smul_volume, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul' _ _ (by simp)]
  refine setLIntegral_congr_fun hm fun y h ↦ ?_
  rw [← stdChartVolumeDensity_eq_sqrt_det_metricMatrix α (hy y h),
    TauCeti.stdChartVolumeDensity_def,
    ENNReal.ofReal_mul (TauCeti.EuclideanSpace.finBasisAddHaarFactor_pos d).le]

/-- There is only one Riemannian volume. -/
theorem IsRiemannianVolume.eq_riemannianVolume {V : Measure M} (hV : IsRiemannianVolume d V) :
    V = TauCeti.riemannianVolume (𝓡 d) M := by
  rw [TauCeti.eq_riemannianVolume_iff]
  intro α
  rw [← TauCeti.riemannianVolume_restrict_source α]
  ext s hs
  have hm : MeasurableSet (s ∩ (chartAt (EuclideanSpace ℝ (Fin d)) α).source) :=
    hs.inter (chartAt _ α).open_source.measurableSet
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, hV α _ hm inter_subset_right,
    isRiemannianVolume_riemannianVolume α _ hm inter_subset_right]

end Volume

section Eigenbasis

/-- The scalar product in `L²` of the classes of two real functions. -/
private lemma inner_toLp_eq_integral_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u g : X → ℝ} (hu : MemLp u 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hu.toLp u) (hg.toLp g) = ∫ x, g x * u x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  simp only [h1, h2, RCLike.inner_apply, conj_trivial]

variable {d : ℕ} {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [CompactSpace M]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The equation of an eigenfunction, for the Laplace–Beltrami operator of Tau Ceti. -/
theorem IsLaplaceEigenfunction.laplaceBeltrami_eq {φ : M → ℝ} {lam : ℝ}
    (h : IsLaplaceEigenfunction d φ lam) (x : M) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 d) φ x = -lam * φ x := by
  have := h.neg_laplaceBeltrami x
  rw [laplacian_eq_laplaceBeltrami] at this
  linarith

/-- Eigenfunctions are in `L²`. -/
theorem IsLaplaceEigenfunction.memLp {φ : M → ℝ} {lam : ℝ}
    (h : IsLaplaceEigenfunction d φ lam) (V : Measure M) [IsFiniteMeasure V] : MemLp φ 2 V :=
  h.contMDiff.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Only finitely many eigenvalues are below `L`, so `k_L` is finite. -/
theorem IsLaplaceEigenbasis.finite_setOf_lt {V : Measure M}
    (hV : IsRiemannianVolume d V) {φ : ℕ → M → ℝ} {lam : ℕ → ℝ} (h : IsLaplaceEigenbasis d V φ lam)
    (L : ℝ) : {i | lam i < L}.Finite := by
  obtain rfl := hV.eq_riemannianVolume
  let u : ℕ → C^∞⟮𝓡 d, M; ℝ⟯ := fun i ↦ ⟨φ i, (h.eigenfunction i).contMDiff⟩
  have hw : ∀ i, TauCeti.Manifold.SobolevH1.ofSmooth (u i) ∈
      TauCeti.Manifold.SobolevH1.weakEigenspace (𝓡 d) M (lam i) := fun i ↦ by
    refine TauCeti.Manifold.SobolevH1.ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq ?_
    ext x
    rw [TauCeti.smoothLaplaceBeltrami_apply]
    exact (h.eigenfunction i).laplaceBeltrami_eq x
  have hon : Orthonormal ℝ (TauCeti.Manifold.SobolevH1.toLp ∘
      fun i ↦ TauCeti.Manifold.SobolevH1.ofSmooth (u i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [← h.orthonormal i j, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq (u i),
      TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq (u j)] with x hi hj
    simp only [Function.comp_apply, hi, hj, RCLike.inner_apply, conj_trivial]
    exact mul_comm _ _
  exact (TauCeti.Manifold.SobolevH1.finite_setOf_le_of_orthonormal hon hw L).subset
    fun i (hi : lam i < L) ↦ hi.le

variable {φ : ℕ → M → ℝ} {lam : ℕ → ℝ}

omit [CompactSpace M] [BorelSpace M] in
/-- The eigenvalues are nonnegative. -/
private lemma IsLaplaceEigenbasis.lam_nonneg {V : Measure M} (h : IsLaplaceEigenbasis d V φ lam)
    (i : ℕ) : 0 ≤ lam i :=
  h.lam_zero.symm.trans_le (h.monotone (Nat.zero_le i))

/-- The spectral system of an eigenbasis: the frequencies are the numbers `√lam_i`. -/
private noncomputable def system
    (h : IsLaplaceEigenbasis d (TauCeti.riemannianVolume (𝓡 d) M) φ lam) :
    BL.SpectralSystem M (TauCeti.riemannianVolume (𝓡 d) M) where
  ι := ℕ
  φ := φ
  lam i := √(lam i)
  continuous_φ i := (h.eigenfunction i).contMDiff.continuous
  lam_nonneg i := Real.sqrt_nonneg _
  finite_le L := (h.finite_setOf_lt isRiemannianVolume_riemannianVolume (L ^ 2 + 1)).subset
    fun i hi ↦ lt_of_le_of_lt (Real.sqrt_le_iff.1 hi).2 (lt_add_one _)
  integral_mul i j := by
    rw [h.orthonormal i j]
    congr

/-- Parseval's identity for an eigenbasis. -/
private lemma isComplete_system
    (h : IsLaplaceEigenbasis d (TauCeti.riemannianVolume (𝓡 d) M) φ lam) :
    (system h).IsComplete := by
  intro f hf
  have hφ : ∀ i, MemLp (φ i) 2 (TauCeti.riemannianVolume (𝓡 d) M) := fun i ↦
    (h.eigenfunction i).memLp _
  set v : ℕ → Lp ℝ 2 (TauCeti.riemannianVolume (𝓡 d) M) := fun i ↦ (hφ i).toLp (φ i)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_toLp_eq_integral_mul, h.orthonormal j i]
    simp only [eq_comm]
  have hbot : (Submodule.span ℝ (range v))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun g hg ↦ ?_
    refine (Lp.eq_zero_iff_ae_eq_zero).2 (h.complete g (Lp.memLp g) fun i ↦ ?_)
    have h1 := (Submodule.mem_orthogonal _ _).1 hg (v i) (Submodule.subset_span ⟨i, rfl⟩)
    have h2 := inner_toLp_eq_integral_mul (hφ i) (Lp.memLp g)
    rw [Lp.toLp_coeFn] at h2
    exact h2.symm.trans h1
  have hsum := (HilbertBasis.mkOfOrthogonalEqBot hv hbot).hasSum_inner_mul_inner
    (hf.toLp f) (hf.toLp f)
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot] at hsum
  have key : HasSum (fun i : ℕ ↦ (∫ x, f x * φ i x ∂TauCeti.riemannianVolume (𝓡 d) M) ^ 2)
      (∫ x, f x ^ 2 ∂TauCeti.riemannianVolume (𝓡 d) M) := by
    simp only [sq]
    rw [← inner_toLp_eq_integral_mul hf hf]
    refine hsum.congr_fun fun i ↦ ?_
    rw [real_inner_comm, inner_toLp_eq_integral_mul]
  exact key

/-- The spectral system of an eigenbasis consists of eigenfunctions of the Laplacian. -/
private lemma isLaplace_system
    (h : IsLaplaceEigenbasis d (TauCeti.riemannianVolume (𝓡 d) M) φ lam) :
    (system h).IsLaplace (𝓡 d) where
  contMDiff i := (h.eigenfunction i).contMDiff
  laplaceBeltrami_eq i x := by
    change _ = -√(lam i) ^ 2 * φ i x
    rw [Real.sq_sqrt (h.lam_nonneg i)]
    exact (h.eigenfunction i).laplaceBeltrami_eq x
  complete := isComplete_system h

end Eigenbasis

section Discrepancy

variable {d : ℕ} {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [CompactSpace M] [IsRiemannianManifold (𝓡 d) M]

/-- A determinantal process does not see the way to write the number of points. -/
private lemma map_dppMeasure_cast {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K : X → X → ℂ) {m n : ℕ} (h : m = n) :
    (dppMeasure μ K n).map (fun x i ↦ x (Fin.cast h i)) = dppMeasure μ K m := by
  subst h
  exact Measure.map_id

omit [BorelSpace M] [CompactSpace M] in
private lemma ballDiscrepancy_cast (V : Measure M) {m n : ℕ} (h : m = n) (x : Fin n → M) :
    ballDiscrepancy V (fun i ↦ x (Fin.cast h i)) = ballDiscrepancy V x := by
  subst h
  rfl

omit [IsRiemannianManifold (𝓡 d) M] in
private lemma discrepancy_eq_ballDiscrepancy {n : ℕ} (x : Fin n → M) :
    discrepancy (𝓡 d) x = ballDiscrepancy (TauCeti.riemannianVolume (𝓡 d) M) x := by
  unfold discrepancy ballDiscrepancy
  refine congrArg _ (funext fun p ↦ ?_)
  congr 2
  rw [normVolume, measureReal_ennreal_smul_apply, ENNReal.toReal_inv, div_eq_inv_mul]
  rfl

omit [IsRiemannianManifold (𝓡 d) M] in
/-- The indices of the frequencies at most `L` are the first `k_L` ones. -/
private lemma setOf_lam_le_eq_range {φ : ℕ → M → ℝ} {lam : ℕ → ℝ}
    (h : IsLaplaceEigenbasis d (TauCeti.riemannianVolume (𝓡 d) M) φ lam) (L : ℝ) :
    {i | lam i ≤ L ^ 2} = Finset.range (eigenCount lam L) := by
  have hfin : {i | lam i ≤ L ^ 2}.Finite :=
    (h.finite_setOf_lt isRiemannianVolume_riemannianVolume (L ^ 2 + 1)).subset
      fun i (hi : lam i ≤ L ^ 2) ↦ show lam i < L ^ 2 + 1 by linarith
  have hlow : IsLowerSet {i | lam i ≤ L ^ 2} := fun i j hij hi ↦ (h.monotone hij).trans hi
  obtain ⟨n, hn⟩ : ∃ n, {i | lam i ≤ L ^ 2} = Iio n := by
    rcases hlow.eq_univ_or_Iio with hu | hn
    · exact absurd (hu ▸ hfin) infinite_univ
    · exact hn
  rw [eigenCount, hn, ← Finset.coe_Iio, ncard_coe_finset, Nat.card_Iio]
  ext i
  simp

/-- **Proposition 2.1**: let `M` be a compact connected Riemannian manifold of dimension `d ≥ 1`
with volume `V`, and let `φ₀, φ₁, …` be an orthonormal basis of eigenfunctions of the Laplacian. Let
`X_k` be drawn from the harmonic ensemble of frequency `L_k ≥ 0`: the determinantal process for the
normalized volume with the kernel of the functions of frequency at most `L_k`. If the numbers of
points increase, the discrepancy of `X_k` tends to `0` almost surely. The variables `X_k` are
defined on the same probability space (the condition on the laws implies that `P` is a probability),
and their joint law is arbitrary. -/
theorem ae_tendsto_ballDiscrepancy (hd : 1 ≤ d) {V : Measure M} (hV : IsRiemannianVolume d V)
    {φ : ℕ → M → ℝ} {lam : ℕ → ℝ} (h : IsLaplaceEigenbasis d V φ lam)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℕ → ℝ}
    (hL0 : ∀ k, 0 ≤ L k) (hL : StrictMono fun k ↦ eigenCount lam (L k))
    {X : ∀ k, Ω → Fin (eigenCount lam (L k)) → M}
    (hX : ∀ k, HasLaw (X k)
      (dppMeasure ((V univ)⁻¹ • V) (eigenKernel V φ lam (L k)) (eigenCount lam (L k))) P) :
    ∀ᵐ o ∂P, Tendsto (fun k ↦ ballDiscrepancy V (X k o)) atTop (𝓝 0) := by
  obtain rfl := hV.eq_riemannianVolume
  have hidx : ∀ k, (system h).idx (L k) = Finset.range (eigenCount lam (L k)) := fun k ↦ by
    refine Finset.ext fun (i : ℕ) ↦ ?_
    have h1 : i ∈ (system h).idx (L k) ↔ √(lam i) ≤ L k := Finite.mem_toFinset _
    have h2 : i ∈ Finset.range (eigenCount lam (L k)) ↔ lam i ≤ L k ^ 2 := by
      rw [← Finset.mem_coe, ← setOf_lam_le_eq_range h, mem_ofPred_eq]
    exact h1.trans ((Real.sqrt_le_left (hL0 k)).trans h2.symm)
  have hcard : ∀ k, ((system h).idx (L k)).card = eigenCount lam (L k) := fun k ↦ by
    exact (congrArg Finset.card (hidx k)).trans (Finset.card_range _)
  have hker : ∀ k, laplaceKernel (system h) (L k) =
      eigenKernel (TauCeti.riemannianVolume (𝓡 d) M) φ lam (L k) := fun k ↦ by
    ext x y
    rw [laplaceKernel, eigenKernel, BL.SpectralSystem.K, hidx]
    rfl
  have key := ae_tendsto_discrepancy (I := 𝓡 d) (by simpa using hd) (isLaplace_system h)
    (L := L) (P := P) (by simpa only [hcard] using hL)
    (X := fun k o i ↦ X k o (Fin.cast (hcard k) i)) fun k ↦ by
      have hm : Measurable fun (x : Fin (eigenCount lam (L k)) → M) i ↦
          x (Fin.cast (hcard k) i) := by
        fun_prop
      refine ⟨hm.comp_aemeasurable (hX k).aemeasurable, ?_⟩
      refine (AEMeasurable.map_map_of_aemeasurable hm.aemeasurable
        (hX k).aemeasurable).symm.trans ?_
      rw [(hX k).map_eq, map_dppMeasure_cast, laplaceEnsemble, hker, normVolume]
  filter_upwards [key] with o ho
  simpa only [discrepancy_eq_ballDiscrepancy, ballDiscrepancy_cast] using ho

end Discrepancy

section QuadraticForms

/-- **Proposition 2.14** for complete Riemannian manifolds of dimension `d`: if the balls of radius
`r ≤ r₀` have volume at least `c r^d` and the integral of `K ≥ 0` on the rings of radius `r ≤ r₀` is
at most `Λ r^{-2s}`, then the quadratic form of `K` at distances smaller than `2r₀` is bounded by
the one of `d(x, y)^{-d-2s}` at distances smaller than `3r₀/2`. The constant depends only on `d`,
`s` and `c`. No condition on the injectivity radius is needed. -/
theorem exists_lintegral_mul_kernel_le_riemannian (d : ℕ) {s : ℝ} (hs : 0 ≤ s) {c : ℝ}
    (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : Type*) [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]
      [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
        (fun x : M ↦ TangentSpace (𝓡 d) x)]
      [SecondCountableTopology M] [CompleteSpace M] [IsRiemannianManifold (𝓡 d) M]
      (V : Measure M), IsRiemannianVolume d V → ∀ r₀ : ℝ, 0 < r₀ →
      (∀ (x : M) (r : ℝ), 0 < r → r ≤ r₀ → ENNReal.ofReal (c * r ^ d) ≤ V (Metric.ball x r)) →
      ∀ (K : M → M → ℝ≥0∞) (Λ : ℝ≥0∞), Measurable (Function.uncurry K) →
      (∀ x y, K x y = K y x) →
      (∀ x r, 0 < r → r ≤ r₀ → ∫⁻ y in Metric.ball x (2 * r) \ Metric.ball x r, K x y ∂V ≤
        Λ * ENNReal.ofReal (r ^ (-(2 * s)))) →
      ∀ g : M → ℝ, Measurable g →
        ∫⁻ x, ∫⁻ y in Metric.ball x (2 * r₀), ‖g x - g y‖ₑ ^ 2 * K x y ∂V ∂V ≤
          ENNReal.ofReal C * Λ * ∫⁻ x, ∫⁻ y in Metric.ball x (3 / 2 * r₀), ‖g x - g y‖ₑ ^ 2 /
            ENNReal.ofReal (dist x y ^ (d + 2 * s)) ∂V ∂V := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_mul_kernel_le d hs hc
  refine ⟨C, hC, fun M _ _ _ _ _ _ _ _ _ _ V hV r₀ hr₀ hb K Λ hKm hKs hK g hg ↦ ?_⟩
  obtain rfl := hV.eq_riemannianVolume
  have := TauCeti.Manifold.isGeodesicSpace_of_completeSpace (M := M) (𝓡 d)
  have hball (x : M) (r : ℝ) : {y | dist x y < r} = Metric.ball x r := by
    ext y
    rw [mem_ofPred_eq, Metric.mem_ball, dist_comm]
  have hring (x : M) (r : ℝ) : {y | r ≤ dist x y ∧ dist x y < 2 * r} =
      Metric.ball x (2 * r) \ Metric.ball x r := by
    ext y
    rw [mem_ofPred_eq, Set.mem_sdiff, Metric.mem_ball, Metric.mem_ball, dist_comm y x, not_lt,
      and_comm]
  have hmid (x y : M) : ∃ z, dist x z = dist x y / 2 ∧ dist z y = dist x y / 2 := by
    obtain ⟨z, h1, h2⟩ := TauCeti.IsGeodesicSpace.exists_dist_eq_dist_sub (x := x) (y := y)
      (r := dist x y / 2) (by positivity) (by linarith [dist_nonneg (x := x) (y := y)])
    exact ⟨z, h1, by rw [h2]; ring⟩
  have key := h M (TauCeti.riemannianVolume (𝓡 d) M) dist continuous_dist.measurable
    (fun _ _ ↦ dist_nonneg) (fun _ _ ↦ dist_eq_zero.1) dist_comm dist_triangle hmid r₀ hr₀
    (fun x r hr hrr ↦ by rw [hball]; exact hb x r hr hrr) K Λ hKm hKs
    (fun x r hr hrr ↦ by rw [hring]; exact hK x r hr hrr) g hg
  simpa only [hball] using key

end QuadraticForms

end LinearStatistics
