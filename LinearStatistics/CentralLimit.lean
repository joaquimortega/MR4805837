/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Variance
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# A central limit theorem for projection processes

If `f` is bounded and `K` is a projection kernel, the characteristic function of `∑ f(x_i)` is a
determinant, and it is close to the one of a normal variable with the same mean and variance. This
replaces the theorem of Soshnikov that the paper quotes.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal InnerProductSpace
open ProbabilityTheory

namespace LinearStatistics

/-- Jacobi's formula for a matrix whose entries are differentiable functions of a real
variable. -/
theorem hasDerivAt_det {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (A' : Matrix (Fin n) (Fin n) ℂ) (a : ℝ)
    (h : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) a) (hd : IsUnit (A a).det) :
    HasDerivAt (fun t ↦ (A t).det) ((A a).det * ((A a)⁻¹ * A').trace) a := by
  open scoped Matrix.Norms.Operator in
  have h1 : HasDerivAt A A' a := hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ h i j
  have h2 := ((Matrix.hasFDerivAt_det hd).restrictScalars ℝ).comp_hasDerivAt a h1
  exact h2

/-- Let `A` be a bounded self-adjoint operator with `‖A‖ ≤ M` and `φ₁, …, φ_n` an orthonormal family
with projection `P`. Let `V = ∑ ‖A φ_i - P A φ_i‖²` and `m = ∑ ⟨φ_i, A φ_i⟩`. For `|t| M ≤ 1/2`,
`|det (⟨φ_i, e^{itA} φ_j⟩) e^{-itm + t²V/2} - 1| ≤ exp (4 M |t|³ V) - 1`. -/
theorem norm_det_inner_exp_mul_sub_one_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {M : ℝ}
    (hM : ‖A‖ ≤ M) {n : ℕ} {φ : Fin n → H} (hφ : Orthonormal ℂ φ) {t : ℝ} (ht : |t| * M ≤ 1 / 2) :
    ‖(Matrix.of fun i j ↦ ⟪φ i, NormedSpace.exp ((t * Complex.I : ℂ) • A) (φ j)⟫_ℂ).det *
        Complex.exp (-(t * Complex.I * ∑ i, ⟪φ i, A (φ i)⟫_ℂ) + (t ^ 2 / 2 *
          ∑ i, ‖A (φ i) - ∑ k, ⟪φ k, A (φ i)⟫_ℂ • φ k‖ ^ 2 : ℝ)) - 1‖ ≤
      Real.exp (4 * M * |t| ^ 3 * ∑ i, ‖A (φ i) - ∑ k, ⟪φ k, A (φ i)⟫_ℂ • φ k‖ ^ 2) - 1 := by
  sorry

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

/-- The characteristic function of the centred linear statistic of a bounded function:
`|𝔼 e^{it (S - 𝔼 S)} e^{t² Var S / 2} - 1| ≤ exp (4 M |t|³ Var S) - 1` for `|t| M ≤ 1/2`. -/
theorem norm_integral_exp_linStat_mul_sub_one_le {K : X → X → ℂ} {n : ℕ}
    (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n) {f : X → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) {t : ℝ} (ht : |t| * M ≤ 1 / 2) :
    ‖(∫ x, Complex.exp (t * Complex.I * (linStat f x - ∫ y, linStat f y ∂dppMeasure μ K n : ℝ))
        ∂dppMeasure μ K n) * Complex.exp ((t ^ 2 / 2 * variance (linStat f) (dppMeasure μ K n) : ℝ))
        - 1‖ ≤
      Real.exp (4 * M * |t| ^ 3 * variance (linStat f) (dppMeasure μ K n)) - 1 := by
  sorry

/-- **Central limit theorem** for bounded linear statistics of projection processes: if `a_k → ∞`
and `Var (S_k) / a_k² → v`, the characteristic functions of `(S_k - 𝔼 S_k) / a_k` tend to
`e^{-v t²/2}`. -/
theorem tendsto_integral_exp_linStat {K : ℕ → X → X → ℂ} {n : ℕ → ℕ}
    (hK : ∀ k, IsProjectionKernel μ (K k)) (hn : ∀ k, HasTrace μ (K k) (n k)) {f : X → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    {v : ℝ}
    (hv : Tendsto (fun k ↦ variance (linStat f) (dppMeasure μ (K k) (n k)) / a k ^ 2) atTop (𝓝 v))
    (t : ℝ) :
    Tendsto (fun k ↦ ∫ x, Complex.exp (t * Complex.I *
        ((linStat f x - ∫ y, linStat f y ∂dppMeasure μ (K k) (n k)) / a k : ℝ))
        ∂dppMeasure μ (K k) (n k)) atTop (𝓝 (Complex.exp (-(v * t ^ 2 / 2)))) := by
  sorry

end LinearStatistics
