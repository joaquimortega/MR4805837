/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Constants
public import LinearStatistics.Regularization

/-!
# Norm representations in Euclidean spaces

The theorems of Bourgain, Brezis and Mironescu and of Dávila for radial mollifiers in `ℝ^d`, their
version for radial functions of infinite mass at infinity, and Theorem 2.9 of the paper, for
asymptotically radial mollifiers.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace LinearStatistics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The upper bound for a smooth function. -/
theorem interaction_le_of_contDiff {F : E → ℝ} (hF : ContDiff ℝ 1 F) {p : ℝ} (hp : 1 ≤ p)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    interaction p (fun x y ↦ g (dist x y)) F ≤
      ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * (∫⁻ x : E, g ‖x‖) *
        ∫⁻ x, ‖gradient F x‖ₑ ^ p := by
  sorry

/-- The upper bound: `∬ |f(x)-f(y)|^p / |x-y|^p g(|x-y|) ≤ K_{d,p} (∫ g(|x|) dx) ∫ |∇f|^p`. -/
theorem interaction_le {f : E → ℝ} (hf : LocallyIntegrable f) {p : ℝ} (hp : 1 ≤ p)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    interaction p (fun x y ↦ g (dist x y)) f ≤
      ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * (∫⁻ x : E, g ‖x‖) * gradEnergy p f := by
  sorry

/-- The upper bound for `p = 1`, with the total variation. -/
theorem interaction_one_le {f : E → ℝ} (hf : LocallyIntegrable f) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    interaction 1 (fun x y ↦ g (dist x y)) f ≤
      ENNReal.ofReal (bbmConst (Module.finrank ℝ E) 1) * (∫⁻ x : E, g ‖x‖) * totalVar f := by
  sorry

variable {ι : Type*} {l : Filter ι}

/-- The lower bound for a smooth function. -/
theorem lintegral_gradient_le_liminf_interaction [l.IsCountablyGenerated] {F : E → ℝ}
    (hF : ContDiff ℝ 1 F) {p : ℝ} (hp : 1 ≤ p) {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsRadialMollifier E l ϱ) :
    ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * ∫⁻ x, ‖gradient F x‖ₑ ^ p ≤
      liminf (fun i ↦ interaction p (fun x y ↦ ϱ i (dist x y)) F) l := by
  sorry

/-- **Theorem of Bourgain, Brezis and Mironescu** in `ℝ^d`, `1 < p < ∞`; the limit is `∞` if `f` is
not in the Sobolev space. -/
theorem tendsto_interaction [l.IsCountablyGenerated] {f : E → ℝ} (hf : LocallyIntegrable f) {p : ℝ}
    (hp : 1 < p) {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsRadialMollifier E l ϱ) :
    Tendsto (fun i ↦ interaction p (fun x y ↦ ϱ i (dist x y)) f) l
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * gradEnergy p f)) := by
  sorry

/-- **Theorem of Dávila** in `ℝ^d`; the limit is `∞` if `f` is not of bounded variation. -/
theorem tendsto_interaction_one [l.IsCountablyGenerated] {f : E → ℝ} (hf : LocallyIntegrable f)
    {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsRadialMollifier E l ϱ) :
    Tendsto (fun i ↦ interaction 1 (fun x y ↦ ϱ i (dist x y)) f) l
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) 1) * totalVar f)) := by
  sorry

/-- Radial functions `ϱ_i(|x|)` with (a) and (b) of Section 2.5: they need not be integrable at
infinity. -/
structure IsWeakRadialMollifier (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] {ι : Type*} (l : Filter ι) (p : ℝ)
    (ϱ : ι → ℝ → ℝ≥0∞) : Prop where
  /-- The functions are measurable. -/
  measurable (i : ι) : Measurable (ϱ i)
  /-- Condition (a). -/
  tendsto_compl_ball (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun i ↦ ∫⁻ x in (Metric.ball (0 : E) δ)ᶜ, ϱ i ‖x‖ / ‖x‖ₑ ^ p) l (𝓝 0)
  /-- Condition (b). -/
  tendsto_ball : Tendsto (fun i ↦ ∫⁻ x in Metric.ball (0 : E) 1, ϱ i ‖x‖) l (𝓝 1)

/-- The norm representation for `f ∈ L^p(ℝ^d)`, `1 < p < ∞`, and radial functions with (a), (b). -/
theorem tendsto_interaction_of_weak [l.IsCountablyGenerated] {p : ℝ} (hp : 1 < p) {f : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p)) {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsWeakRadialMollifier E l p ϱ) :
    Tendsto (fun i ↦ interaction p (fun x y ↦ ϱ i (dist x y)) f) l
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * gradEnergy p f)) := by
  sorry

/-- The norm representation for `p = 1`, `f ∈ L¹(ℝ^d)`, and radial functions with (a), (b). -/
theorem tendsto_interaction_one_of_weak [l.IsCountablyGenerated] {f : E → ℝ} (hf : Integrable f)
    {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsWeakRadialMollifier E l 1 ϱ) :
    Tendsto (fun i ↦ interaction 1 (fun x y ↦ ϱ i (dist x y)) f) l
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) 1) * totalVar f)) := by
  sorry

/-- **Theorem 2.9**, `1 < p < ∞`: asymptotically radial `p`-mollifiers in an open neighbourhood `Ω`
of the support of `f`. The limit is `∞` if `f` is not in `W^{1,p}`. -/
theorem tendsto_interaction_asympRadial [l.IsCountablyGenerated] {p : ℝ} (hp : 1 < p) {f : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p)) (hc : HasCompactSupport f) {Ω : Set E} (hΩ : IsOpen Ω)
    (hs : tsupport f ⊆ Ω) {ϱ : ι → E → E → ℝ≥0∞} (hϱ : IsAsympRadialMollifier l p Ω ϱ) :
    Tendsto (fun i ↦ interaction p (ϱ i) f) l
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * gradEnergy p f)) := by
  sorry

/-- **Theorem 2.9**, `p = 1`: the limit is `K_d [f]_{BV}`. -/
theorem tendsto_interaction_one_asympRadial [l.IsCountablyGenerated] {f : E → ℝ}
    (hf : Integrable f) (hc : HasCompactSupport f) {Ω : Set E} (hΩ : IsOpen Ω)
    (hs : tsupport f ⊆ Ω) {ϱ : ι → E → E → ℝ≥0∞} (hϱ : IsAsympRadialMollifier l 1 Ω ϱ) :
    Tendsto (fun i ↦ interaction 1 (ϱ i) f) l
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) 1) * totalVar f)) := by
  sorry

/-- **Theorem 2.9**, `p = 1` and `f ∈ W^{1,1}`: the limit is `K_d ∫ |∇f|`. -/
theorem tendsto_interaction_one_asympRadial_of_isWeakGradient [l.IsCountablyGenerated] {f : E → ℝ}
    (hf : Integrable f) (hc : HasCompactSupport f) {G : E → E} (hG : IsWeakGradient f G)
    {Ω : Set E} (hΩ : IsOpen Ω) (hs : tsupport f ⊆ Ω) {ϱ : ι → E → E → ℝ≥0∞}
    (hϱ : IsAsympRadialMollifier l 1 Ω ϱ) :
    Tendsto (fun i ↦ interaction 1 (ϱ i) f) l
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) 1) * gradEnergy 1 f)) := by
  sorry

end LinearStatistics
