/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Elementary definitions on Riemannian manifolds

The Riemannian volume, the Laplacian and its eigenbases, the kernel `K_L` and the discrepancy of the
introduction, in terms of Mathlib only. They are used to state Propositions 2.1 and 2.14 without the
definitions of other libraries; `LinearStatistics.ManifoldElementary` proves that they agree with
the ones of the proofs.

The sections `Volume` and `Laplace` are copied from `VasersteinUncertainty.ManifoldDefs`, of the
formalization of MR4224354.
-/

@[expose] public noncomputable section

open MeasureTheory Set Bundle Filter

open scoped ENNReal Manifold ContDiff Topology

namespace LinearStatistics

section Volume

variable (d : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]

/-- The matrix `g_ij` of the metric in the coordinates of the chart at `α`, at the point of
coordinates `y`. -/
def metricMatrix (α : M) (y : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.gram ℝ fun i ↦ mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) (extChartAt (𝓡 d) α).symm y
    (EuclideanSpace.single i (1 : ℝ))

/-- `V` is the volume form of the metric, as a measure: in the coordinates of every chart
`dV = √det(g_ij) dy`. This determines `V`, see `IsRiemannianVolume.eq_riemannianVolume`. -/
def IsRiemannianVolume [MeasurableSpace M] (V : Measure M) : Prop :=
  ∀ (α : M) (s : Set M), MeasurableSet s → s ⊆ (chartAt (EuclideanSpace ℝ (Fin d)) α).source →
    V s = ∫⁻ y in extChartAt (𝓡 d) α '' s, ENNReal.ofReal √(metricMatrix d α y).det

end Volume

section Laplace

variable (d : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun x : M ↦ TangentSpace (𝓡 d) x)]

/-- A smooth metric is of class `C¹`. -/
instance isContMDiffRiemannianBundle_one :
    IsContMDiffRiemannianBundle (𝓡 d) 1 (EuclideanSpace ℝ (Fin d))
      (fun x : M ↦ TangentSpace (𝓡 d) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

/-- The gradient of `φ` at `x`: the tangent vector that represents the differential of `φ`. -/
def gradient (φ : M → ℝ) (x : M) : TangentSpace (𝓡 d) x :=
  let _ : FiniteDimensional ℝ (TangentSpace (𝓡 d) x) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) x
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace (𝓡 d) x)
  (InnerProductSpace.toDual ℝ (TangentSpace (𝓡 d) x)).symm (mvfderiv (𝓡 d) φ x)

/-- The Laplace–Beltrami operator `Δ = div grad` of the smooth manifold `M`. The divergence of a
vector field is the trace of its Levi-Civita covariant derivative. -/
def laplacian (φ : M → ℝ) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace (𝓡 d) x)
    (CovariantDerivative.leviCivitaConnection (𝓡 d) M (gradient d φ) x).toLinearMap

/-- A smooth function `φ` with `-Δφ = lam φ`. -/
structure IsLaplaceEigenfunction (φ : M → ℝ) (lam : ℝ) : Prop where
  /-- `φ` is smooth. -/
  contMDiff : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ φ
  /-- The equation `-Δφ = lam φ`. -/
  neg_laplaceBeltrami : ∀ x, -laplacian d φ x = lam * φ x

/-- `φ₀, φ₁, …` is an orthonormal basis of `L²(V)` of eigenfunctions, `-Δφ_i = lam_i φ_i`, with
`0 = lam₀ < lam₁ ≤ lam₂ ≤ ⋯`. -/
structure IsLaplaceEigenbasis [MeasurableSpace M] (V : Measure M) (φ : ℕ → M → ℝ) (lam : ℕ → ℝ) :
    Prop where
  /-- Every `φ_i` is an eigenfunction. -/
  eigenfunction : ∀ i, IsLaplaceEigenfunction d (φ i) (lam i)
  /-- The functions are orthonormal. -/
  orthonormal : ∀ i j, ∫ x, φ i x * φ j x ∂V = if i = j then 1 else 0
  /-- The system is complete in `L²(V)`. -/
  complete : ∀ g : M → ℝ, MemLp g 2 V → (∀ i, ∫ x, g x * φ i x ∂V = 0) → g =ᵐ[V] 0
  /-- `lam₀ = 0`. -/
  lam_zero : lam 0 = 0
  /-- `lam₁ > 0`. -/
  lam_one_pos : 0 < lam 1
  /-- The eigenvalues are in increasing order. -/
  monotone : Monotone lam

end Laplace

section Discrepancy

variable {M : Type*} [MeasurableSpace M]

/-- The number `k_L` of eigenvalues `lam_i ≤ L²`, that is, of frequencies at most `L`. -/
def eigenCount (lam : ℕ → ℝ) (L : ℝ) : ℕ := {i | lam i ≤ L ^ 2}.ncard

/-- The kernel `K_L(x, y) = V(M) ∑_{lam_i ≤ L²} φ_i(x) φ_i(y)` of the first `k_L` functions of an
eigenbasis (the eigenvalues are in increasing order). The factor `V(M)` appears because the volume
is normalized in the paper. -/
def eigenKernel (V : Measure M) (φ : ℕ → M → ℝ) (lam : ℕ → ℝ) (L : ℝ) (x y : M) : ℂ :=
  ((V.real univ * ∑ i ∈ Finset.range (eigenCount lam L), φ i x * φ i y : ℝ) : ℂ)

/-- The discrepancy `sup_D |n_D / n - V(D) / V(M)|` of the points `x₁, …, x_n`, where `D` runs over
the balls and `n_D` is the number of points in `D`. -/
def ballDiscrepancy [PseudoMetricSpace M] (V : Measure M) {n : ℕ} (x : Fin n → M) : ℝ :=
  ⨆ p : M × ℝ, |(∑ i, (Metric.ball p.1 p.2).indicator 1 (x i) : ℝ) / n -
    V.real (Metric.ball p.1 p.2) / V.real univ|

end Discrepancy

end LinearStatistics
