/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Defs

/-!
# Spectral systems

The part of the paper that does not use differential geometry is proved for a *spectral system*: an
orthonormal
family `φ i` of continuous functions on a compact metric space with a finite measure, with
frequencies `lam i ≥ 0`,
finitely many below each bound. `BL.SpectralSystem.IsLocalized` collects the four facts about the
Laplacian that the
paper takes from the literature: the volume of small balls, the local Weyl law, and the decay and
the Lipschitz
estimate of the kernels `∑ H(λ_i / L) φ_i(z) φ_i(w)` (Lemma 1); its fifth field `diag_pos` says
that the constants are in `E_0`. They are proved for compact
Riemannian manifolds in
`BeurlingLandau.Manifold`.
-/

@[expose] public section

open MeasureTheory Module
open scoped ContDiff

namespace BL

/-- An orthonormal family of continuous functions with frequencies. -/
structure SpectralSystem (M : Type*) [TopologicalSpace M] [MeasurableSpace M] (μ : Measure M) where
  /-- The index type of the orthonormal family. -/
  ι : Type*
  /-- The functions `φ_i`. -/
  φ : ι → M → ℝ
  /-- The frequencies `λ_i`. -/
  lam : ι → ℝ
  continuous_φ : ∀ i, Continuous (φ i)
  lam_nonneg : ∀ i, 0 ≤ lam i
  finite_le : ∀ L : ℝ, {i | lam i ≤ L}.Finite
  integral_mul : ∀ i j, ∫ x, φ i x * φ j x ∂μ = open Classical in if i = j then 1 else 0

namespace SpectralSystem

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {μ : Measure M} (S : SpectralSystem M μ)

noncomputable instance : DecidableEq S.ι := Classical.decEq _

/-- The finite set of indices with `λ_i ≤ L`. -/
noncomputable def idx (L : ℝ) : Finset S.ι := (S.finite_le L).toFinset

/-- The space `E_L`, spanned by the `φ_i` with `λ_i ≤ L`. -/
def E (L : ℝ) : Submodule ℝ (M → ℝ) := Submodule.span ℝ (S.φ '' {i | S.lam i ≤ L})

/-- The kernel `∑_{λ_i ≤ L} H(λ_i / L) φ_i(z) φ_i(w)`. -/
noncomputable def kernel (H : ℝ → ℝ) (L : ℝ) (z w : M) : ℝ :=
  ∑ i ∈ S.idx L, H (S.lam i / L) * S.φ i z * S.φ i w

/-- The reproducing kernel `K_L(z, w) = ∑_{λ_i ≤ L} φ_i(z) φ_i(w)`. -/
noncomputable def K (L : ℝ) (z w : M) : ℝ := ∑ i ∈ S.idx L, S.φ i z * S.φ i w

/-- A multiplier that is admitted in Lemma 1: smooth, even and supported in `[-1, 1]`. -/
structure _root_.BL.IsMultiplier (H : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ H
  even : ∀ x, H (-x) = H x
  eq_zero : ∀ x, 1 ≤ |x| → H x = 0

/-- The facts of spectral geometry that the paper uses, for dimension `m`. -/
structure IsLocalized (m : ℕ) : Prop where
  /-- Balls of radius `r` have measure `c₀ r^m (1 + o(1))`, uniformly in the centre. -/
  volume_ball : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ η : ℝ, 0 < η → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
    ∀ z : M,
    |μ.real (Metric.ball z r) - c₀ * r ^ m| ≤ η * r ^ m
  /-- The local Weyl law `K_L(z, z) = κ L^m + o(L^m)`, uniformly in `z`. -/
  weyl : ∃ κ : ℝ, 0 < κ ∧ ∀ η : ℝ, 0 < η → ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ z : M,
    |S.K L z z - κ * L ^ m| ≤ η * L ^ m
  /-- The kernels do not vanish on the diagonal (the constants are in `E_0`). -/
  diag_pos : ∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, 0 ≤ L → ∀ z : M, c ≤ S.K L z z
  /-- **Lemma 1**: the kernel of a multiplier decays faster than any power. -/
  kernel_decay : ∀ H : ℝ → ℝ, IsMultiplier H → ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ z w : M,
    |S.kernel H L z w| ≤ C * L ^ m / (1 + L * dist z w) ^ N
  /-- The Lipschitz version of Lemma 1, from which Bernstein's inequality follows. -/
  kernel_lipschitz : ∀ H : ℝ → ℝ, IsMultiplier H → ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
    ∀ z z' w : M,
    dist z z' ≤ 1 / L →
    |S.kernel H L z w - S.kernel H L z' w| ≤ C * L ^ m * (L * dist z z') / (1 + L * dist z w) ^ N

end SpectralSystem

end BL
