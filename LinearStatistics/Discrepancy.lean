/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Kernels
public import AnalysisToolkit.Determinantal.Concentration
public import BeurlingLandau.Manifold.Weyl
public import BeurlingLandau.Manifold.Volume
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Equidistribution of the harmonic ensemble on a compact manifold

Proposition 2.1 of the paper.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal ContDiff Manifold
open ProbabilityTheory Module Bundle

namespace LinearStatistics

attribute [local instance]
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]

variable (I M) in
/-- The normalized volume of a compact manifold. -/
def normVolume : Measure M :=
  (TauCeti.riemannianVolume I M univ)⁻¹ • TauCeti.riemannianVolume I M

/-- The kernel `K_L(x, y) = ∑_{λ_i ≤ L} φ_i(x) φ_i(y)` of the space spanned by the eigenfunctions of
the Laplacian with frequency at most `L`, for functions `φ_i` orthonormal for the normalized
volume. -/
def laplaceKernel (S : BL.SpectralSystem M (TauCeti.riemannianVolume I M)) (L : ℝ)
    (x y : M) : ℂ :=
  (((TauCeti.riemannianVolume I M).real univ * S.K L x y : ℝ) : ℂ)

/-- The harmonic ensemble of a compact manifold: the determinantal process with
`k_L = #{i : λ_i ≤ L}` points and kernel `K_L`. -/
def laplaceEnsemble (S : BL.SpectralSystem M (TauCeti.riemannianVolume I M)) (L : ℝ) :
    Measure (Fin (S.idx L).card → M) :=
  dppMeasure (normVolume I M) (laplaceKernel S L) (S.idx L).card

variable (I) in
/-- The discrepancy `D_∞(x) = sup_D |n_D / n - V(D)|` of the points `x₁, …, x_n`, where `D` runs
over the geodesic balls. -/
def discrepancy {n : ℕ} (x : Fin n → M) : ℝ :=
  ⨆ p : M × ℝ, |countIn (Metric.ball p.1 p.2) x / n - (normVolume I M).real (Metric.ball p.1 p.2)|

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- The normalized volume is a probability measure. -/
theorem isProbabilityMeasure_normVolume [Nonempty M] :
    IsProbabilityMeasure (normVolume I M) := by
  constructor
  have h : TauCeti.riemannianVolume I M univ ≠ 0 := isOpen_univ.measure_ne_zero _ univ_nonempty
  simp [normVolume, ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

/-- Concentration of the number of points in a set, at the scale of the number of points. -/
theorem measure_le_abs_countIn_sub_le_exp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {K : X → X → ℂ} {n : ℕ}
    (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n) {A : Set X} (hA : MeasurableSet A) {η : ℝ}
    (h0 : 0 < η) (h1 : η ≤ 1) (hv : variance (countIn A) (dppMeasure μ K n) ≤ n) :
    dppMeasure μ K n {x | η * n ≤ |countIn A x - ∫ y, countIn A y ∂dppMeasure μ K n|} ≤
      ENNReal.ofReal (2 * Real.exp (-(η ^ 2 * n / 4))) := by
  refine (measure_le_abs_countIn_sub_le hK hn hA (t := η / 2) (by positivity) (by linarith)
    (η * n)).trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr
  nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg (η / 2))]

/-- A finite family of balls that approximates all the balls from inside and from outside: at most
`C N^{m+1}` balls, with an error `C/N` in the volume. The empty set is also allowed. -/
theorem exists_finset_balls (hm : 1 ≤ finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∃ 𝒜 : Finset (Set M),
      (𝒜.card : ℝ) ≤ C * (N : ℝ) ^ (finrank ℝ E + 1) ∧ (∀ D ∈ 𝒜, MeasurableSet D) ∧
      ∀ (z : M) (r : ℝ), ∃ D₁ ∈ 𝒜, ∃ D₂ ∈ 𝒜, D₁ ⊆ Metric.ball z r ∧ Metric.ball z r ⊆ D₂ ∧
        (normVolume I M).real (D₂ \ D₁) ≤ C / N := by
  sorry

/-- **Proposition 2.1**: let `X_k` be drawn from the harmonic ensemble of frequency `L_k`, and let
the numbers of points increase. Then `D_∞(X_k) → 0` almost surely. The variables `X_k` are defined
on the same probability space, and their joint law is arbitrary. -/
theorem ae_tendsto_discrepancy (hm : 1 ≤ finrank ℝ E)
    {S : BL.SpectralSystem M (TauCeti.riemannianVolume I M)} (hS : S.IsLaplace I)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ → ℝ}
    (hL : StrictMono fun k ↦ (S.idx (L k)).card) {X : ∀ k, Ω → Fin (S.idx (L k)).card → M}
    (hX : ∀ k, HasLaw (X k) (laplaceEnsemble S (L k)) P) :
    ∀ᵐ o ∂P, Tendsto (fun k ↦ discrepancy I (X k o)) atTop (𝓝 0) := by
  sorry

end LinearStatistics
