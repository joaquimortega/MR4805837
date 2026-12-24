/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Definitions of the paper

Triangular families of points, uniform separation, Marcinkiewicz–Zygmund and interpolating families,
Beurling–Landau densities, Fekete points and the product property, for a family
`E : ℝ → Submodule ℝ (M → ℝ)` of spaces of functions on a metric measure space `(M, μ)`. In the
paper `M` is a compact Riemannian manifold, `μ` its volume and `E L` the span of the eigenfunctions
of the Laplacian with eigenvalue `-λ²`, `0 ≤ λ ≤ L`: see `BL.eigenspaces` in
`BeurlingLandau.Coordinates`, which is used in the final statements, and `BL.bandlimited` in
`BeurlingLandau.Manifold.Setup`.

Numbers of definitions are those of the paper (J. Funct. Anal. 263 (2012), 2102–2140).
-/

@[expose] public section

open MeasureTheory Filter Module
open scoped ENNReal Topology

namespace BL

/-- A triangular family of points `𝒵(L) = {z_{L,j} : j < m_L}`, one finite family for each real `L`.
Only the values `1 ≤ L` matter in the definitions below. Points may be repeated. -/
structure TriangularFamily (M : Type*) where
  /-- The number `m_L` of points of the generation `L`. -/
  card : ℝ → ℕ
  /-- The points `z_{L,j}`. -/
  pt : (L : ℝ) → Fin (card L) → M

variable {M : Type*}

/-- `Z'` is a subfamily of `Z`: each generation of `Z'` consists of points of the same generation of
`Z`, with different indices. -/
def TriangularFamily.IsSubfamily (Z' Z : TriangularFamily M) : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∃ e : Fin (Z'.card L) ↪ Fin (Z.card L), ∀ j, Z'.pt L j = Z.pt L (e j)

/-- `Z` is separated with constant `s`: `d(z_{L,j}, z_{L,k}) ≥ s / L` for `j ≠ k` and `L ≥ 1`. -/
def TriangularFamily.IsSeparated [Dist M] (Z : TriangularFamily M) (s : ℝ) : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∀ j k, j ≠ k → s / L ≤ dist (Z.pt L j) (Z.pt L k)

/-- **Definition 1.** Uniformly separated families. -/
def TriangularFamily.UniformlySeparated [Dist M] (Z : TriangularFamily M) : Prop :=
  ∃ s : ℝ, 0 < s ∧ Z.IsSeparated s

/-- `Z` is a finite union of uniformly separated families: the indices can be coloured with `N`
colours such that the points of each colour are separated, with the same constants for all `L`. -/
def TriangularFamily.FiniteUnionSeparated [Dist M] (Z : TriangularFamily M) : Prop :=
  ∃ (N : ℕ) (s : ℝ), 0 < s ∧ ∀ L : ℝ, 1 ≤ L → ∃ col : Fin (Z.card L) → Fin N,
    ∀ j k, j ≠ k → col j = col k → s / L ≤ dist (Z.pt L j) (Z.pt L k)

/-- `Z` is `ε`-dense: `sup_ξ d(ξ, 𝒵(L)) < ε / L` for `L ≥ 1`. -/
def TriangularFamily.IsDense [Dist M] (Z : TriangularFamily M) (ε : ℝ) : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∃ r : ℝ, r < ε / L ∧ ∀ ξ : M, ∃ j, dist ξ (Z.pt L j) ≤ r

section Spaces

variable [MeasurableSpace M] (μ : Measure M) (E : ℝ → Submodule ℝ (M → ℝ))

/-- The upper inequality (5) of Theorem 3: `(1/k_L) ∑ |f(z_{L,j})|² ≤ C ∫ |f|²` for `f ∈ E_L`,
`L ≥ 1`. -/
def PlancherelPolya (Z : TriangularFamily M) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ E L,
    (1 / (finrank ℝ (E L) : ℝ)) * ∑ j, f (Z.pt L j) ^ 2 ≤ C * ∫ x, f x ^ 2 ∂μ

/-- **Definition 2.** `L²`-Marcinkiewicz–Zygmund families. -/
def IsMZ (Z : TriangularFamily M) : Prop :=
  (∀ L : ℝ, 1 ≤ L → finrank ℝ (E L) ≤ Z.card L) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ E L,
    C⁻¹ / (finrank ℝ (E L) : ℝ) * ∑ j, f (Z.pt L j) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ ∧
    ∫ x, f x ^ 2 ∂μ ≤ C / (finrank ℝ (E L) : ℝ) * ∑ j, f (Z.pt L j) ^ 2

/-- **Definition 3.** `L²`-interpolating families. -/
def IsInterpolating (Z : TriangularFamily M) : Prop :=
  (∀ L : ℝ, 1 ≤ L → Z.card L ≤ finrank ℝ (E L)) ∧
  ∀ c : (L : ℝ) → Fin (Z.card L) → ℝ,
    (∃ B : ℝ, ∀ L : ℝ, 1 ≤ L → (1 / (finrank ℝ (E L) : ℝ)) * ∑ j, c L j ^ 2 ≤ B) →
    ∃ f : ℝ → M → ℝ, (∀ L : ℝ, 1 ≤ L → f L ∈ E L) ∧
      (∃ B : ℝ, ∀ L : ℝ, 1 ≤ L → ∫ x, f L x ^ 2 ∂μ ≤ B) ∧
      ∀ L : ℝ, 1 ≤ L → ∀ j, f L (Z.pt L j) = c L j

/-- The quotient of Definition 4: the proportion of points (relative to `k_L = dim E_L`) in the ball
`B(ξ, R/L)` divided by the normalized measure of the ball. -/
noncomputable def densityQuotient [PseudoMetricSpace M] (Z : TriangularFamily M) (R L : ℝ)
    (ξ : M) : ℝ≥0∞ :=
  ((Nat.card {j // Z.pt L j ∈ Metric.ball ξ (R / L)} : ℝ≥0∞) / (finrank ℝ (E L) : ℝ≥0∞)) /
    (μ (Metric.ball ξ (R / L)) / μ Set.univ)

/-- **Definition 4.** The upper Beurling–Landau density `D⁺(𝒵)`. -/
noncomputable def upperDensity [PseudoMetricSpace M] (Z : TriangularFamily M) : ℝ≥0∞ :=
  limsup (fun R : ℝ ↦ limsup (fun L : ℝ ↦ ⨆ ξ, densityQuotient μ E Z R L ξ) atTop) atTop

/-- **Definition 4.** The lower Beurling–Landau density `D⁻(𝒵)`. -/
noncomputable def lowerDensity [PseudoMetricSpace M] (Z : TriangularFamily M) : ℝ≥0∞ :=
  liminf (fun R : ℝ ↦ liminf (fun L : ℝ ↦ ⨅ ξ, densityQuotient μ E Z R L ξ) atTop) atTop

end Spaces

section Fekete

variable (E : ℝ → Submodule ℝ (M → ℝ))

/-- **Definition 8.** The points `z₁, …, z_n` are Fekete points of the space `V`, with `n = dim V`:
for a basis `b` of `V` they maximize `|det (b_i(x_j))|`. (The property does not depend on the
basis.) -/
def IsFekete (V : Submodule ℝ (M → ℝ)) {n : ℕ} (z : Fin n → M) : Prop :=
  ∃ b : Basis (Fin n) ℝ V, ∀ x : Fin n → M,
    |(Matrix.of fun i j ↦ (b i : M → ℝ) (x j)).det| ≤
      |(Matrix.of fun i j ↦ (b i : M → ℝ) (z j)).det|

/-- An array of Fekete points: `𝒵(L)` is a set of Fekete points of `E_L` for each `L ≥ 1`. -/
def IsFeketeFamily (Z : TriangularFamily M) : Prop :=
  ∀ L : ℝ, 1 ≤ L → IsFekete (E L) (Z.pt L)

/-- **Definition 7.** The product property (20): `E_L · E_{εL} ⊆ E_{L(1 + Cε)}` for `0 < ε < 1`,
`L ≥ 1`. -/
def IsAdmissible : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ L : ℝ, 1 ≤ L →
    ∀ f ∈ E L, ∀ g ∈ E (ε * L), f * g ∈ E (L * (1 + C * ε))

end Fekete

end BL
