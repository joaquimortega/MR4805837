/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.System

/-!
# The spaces `E_L` and their kernels

Section 1 of the paper: `E_L` is finite dimensional with orthonormal basis `φ_i`, `λ_i ≤ L`; `K_L`
is its reproducing kernel; the transforms with kernels `∑ H(λ_i / L) φ_i(z) φ_i(w)`; the cut-off
functions `β_ε`.

## Implementation notes

The cut-off is `β(x) = smoothTransition ((1 - x²) / (1 - (1 - ε)²))`. Some statements carry an
`omit` of section variables that their proofs do not use.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

/-- The properties of the function `β_ε` of Section 1. The paper does not say that `β_ε` is
decreasing, but the proof of Lemma 4 uses it. We extend `β_ε` to an even function. -/
structure IsCutoff (ε : ℝ) (β : ℝ → ℝ) : Prop extends IsMultiplier β where
  nonneg : ∀ x, 0 ≤ β x
  le_one : ∀ x, β x ≤ 1
  eq_one : ∀ x, |x| ≤ 1 - ε → β x = 1
  antitone : AntitoneOn β (Set.Ici 0)

/-- Cut-off functions exist. -/
theorem exists_isCutoff {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : ∃ β, IsCutoff ε β := by
  have hd : 0 < 1 - (1 - ε) ^ 2 := by nlinarith
  refine ⟨fun x ↦ Real.smoothTransition ((1 - x ^ 2) / (1 - (1 - ε) ^ 2)),
    { contDiff := Real.smoothTransition.contDiff.comp
        ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
      even := fun x ↦ by simp only [neg_sq]
      eq_zero := fun x hx ↦ ?_
      nonneg := fun x ↦ Real.smoothTransition.nonneg _
      le_one := fun x ↦ Real.smoothTransition.le_one _
      eq_one := fun x hx ↦ ?_
      antitone := ?_ }⟩
  · refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hd.le)
    have : 1 ≤ x ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ hx
    linarith
  · refine Real.smoothTransition.one_of_one_le ((one_le_div hd).2 ?_)
    have : x ^ 2 ≤ (1 - ε) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
    linarith
  · intro x hx y _ hxy
    have hx0 : 0 ≤ x := hx
    exact Real.smoothTransition.monotone (by gcongr)

/-- The parameter of a cut-off function is positive. -/
theorem IsCutoff.pos {ε : ℝ} {β : ℝ → ℝ} (h : IsCutoff ε β) : 0 < ε := by
  by_contra h0
  have h1 := h.eq_one 1 (by rw [abs_one]; linarith)
  rw [h.eq_zero 1 (by rw [abs_one])] at h1
  exact zero_ne_one h1

/-- The square of a cut-off function is a cut-off function. -/
theorem IsCutoff.sq {ε : ℝ} {β : ℝ → ℝ} (h : IsCutoff ε β) : IsCutoff ε (fun x ↦ β x ^ 2) := by
  exact
    { contDiff := h.contDiff.pow 2
      even := fun x ↦ by simp only [h.even]
      eq_zero := fun x hx ↦ by simp [h.eq_zero x hx]
      nonneg := fun x ↦ sq_nonneg _
      le_one := fun x ↦ pow_le_one₀ (h.nonneg x) (h.le_one x)
      eq_one := fun x hx ↦ by simp [h.eq_one x hx]
      antitone := fun _ hx y hy hxy ↦ pow_le_pow_left₀ (h.nonneg y) (h.antitone hx hy hxy) 2 }

/-- Products of multipliers are multipliers. -/
theorem IsMultiplier.mul {H G : ℝ → ℝ} (h : IsMultiplier H) (h' : IsMultiplier G) :
    IsMultiplier (fun x ↦ H x * G x) := by
  exact
    { contDiff := h.contDiff.mul h'.contDiff
      even := fun x ↦ by simp only [h.even, h'.even]
      eq_zero := fun x hx ↦ by simp [h.eq_zero x hx] }

/-- A continuous function on a compact space is integrable for a finite measure. -/
theorem integrable_of_continuous_compact {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν]
    {f : X → ℝ} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- A cut-off function is bounded by `1` in absolute value. -/
theorem IsCutoff.abs_le_one {ε : ℝ} {β : ℝ → ℝ} (h : IsCutoff ε β) (x : ℝ) : |β x| ≤ 1 := by
  rw [abs_of_nonneg (h.nonneg x)]
  exact h.le_one x

namespace SpectralSystem

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (S : SpectralSystem M μ)

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- Membership in the set of indices with `λ_i ≤ L`. -/
@[simp] theorem mem_idx {L : ℝ} {i : S.ι} : i ∈ S.idx L ↔ S.lam i ≤ L := by
  exact (S.finite_le L).mem_toFinset

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- The spaces `E_L` increase with `L`. -/
theorem E_mono {L L' : ℝ} (h : L ≤ L') : S.E L ≤ S.E L' := by
  exact Submodule.span_mono (Set.image_mono fun i (hi : S.lam i ≤ L) ↦ le_trans hi h)

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- `φ_i ∈ E_L` if `λ_i ≤ L`. -/
theorem φ_mem_E {L : ℝ} {i : S.ι} (h : S.lam i ≤ L) : S.φ i ∈ S.E L := by
  exact Submodule.subset_span ⟨i, h, rfl⟩

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- The functions of `E_L` are continuous. -/
theorem continuous_of_mem_E {L : ℝ} {f : M → ℝ} (hf : f ∈ S.E L) : Continuous f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, _, rfl⟩ := hx
    exact S.continuous_φ i
  | zero => exact continuous_zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.const_smul a

/-- `E_L` is finite dimensional. -/
instance finiteDimensional_E (L : ℝ) : FiniteDimensional ℝ (S.E L) := by
  exact FiniteDimensional.span_of_finite ℝ ((S.finite_le L).image S.φ)

omit [IsFiniteMeasure μ] in
/-- The integral of a combination of the `φ_j` against `f`. -/
private theorem integral_sum_φ_mul_fun (s : Finset S.ι) (a : S.ι → ℝ) {f : M → ℝ}
    (hf : Integrable f μ) :
    ∫ x, (∑ j ∈ s, a j * S.φ j x) * f x ∂μ = ∑ j ∈ s, a j * ∫ x, f x * S.φ j x ∂μ := by
  have hi : ∀ j, Integrable (fun x ↦ f x * S.φ j x) μ := fun j ↦ by
    obtain ⟨C, hC⟩ := (HasCompactSupport.of_compactSpace (S.φ j)).exists_bound_of_continuous
      (S.continuous_φ j)
    exact hf.mul_bdd (S.continuous_φ j).aestronglyMeasurable (ae_of_all _ hC)
  have e : ∀ x, (∑ j ∈ s, a j * S.φ j x) * f x = ∑ j ∈ s, a j * (f x * S.φ j x) := fun x ↦ by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [e]
  rw [integral_finsetSum _ fun j _ ↦ (hi j).const_mul _]
  simp only [integral_const_mul]

/-- Orthonormality for a combination of the `φ_j`. -/
private theorem integral_sum_φ_mul (s : Finset S.ι) (c : S.ι → ℝ) (i : S.ι) :
    ∫ x, (∑ j ∈ s, c j * S.φ j x) * S.φ i x ∂μ = if i ∈ s then c i else 0 := by
  rw [S.integral_sum_φ_mul_fun s c (integrable_of_continuous_compact (S.continuous_φ i))]
  simp only [S.integral_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- The functions of `E_L` are combinations of the `φ_j`, `λ_j ≤ L`. -/
private theorem exists_eq_sum {L : ℝ} {f : M → ℝ} (hf : f ∈ S.E L) :
    ∃ c : S.ι → ℝ, ∀ z, f z = ∑ j ∈ S.idx L, c j * S.φ j z := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    refine ⟨fun j ↦ if j = i then 1 else 0, fun z ↦ ?_⟩
    simp [show S.lam i ≤ L from hi]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, fun z ↦ by simp [hc z, hd z, add_mul, Finset.sum_add_distrib]⟩
  | smul a x _ hx =>
    obtain ⟨c, hc⟩ := hx
    exact ⟨a • c, fun z ↦ by simp [hc z, Finset.mul_sum, mul_assoc]⟩

/-- `k_L = dim E_L = #{λ_i ≤ L}`. -/
theorem finrank_E (L : ℝ) : finrank ℝ (S.E L) = (S.idx L).card := by
  have hs : (S.idx L : Set S.ι) = {i | S.lam i ≤ L} := by
    ext
    simp
  have hli : LinearIndepOn ℝ S.φ (S.idx L : Set S.ι) := by
    rw [linearIndepOn_finset_iff]
    intro c hc i hi
    have e : ∀ x, ∑ j ∈ S.idx L, c j * S.φ j x = 0 := fun x ↦ by
      simpa using congrFun hc x
    have := S.integral_sum_φ_mul (S.idx L) c i
    simpa [e, hi, eq_comm] using this
  rw [E, ← hs, Set.image_eq_range, finrank_span_eq_card hli.linearIndependent]
  simp

/-- The Fourier coefficient `⟨f, φ_i⟩`. -/
noncomputable def coef (f : M → ℝ) (i : S.ι) : ℝ := ∫ x, f x * S.φ i x ∂μ

/-- The expansion of `f ∈ E_L` in its Fourier coefficients. -/
theorem eq_sum_coef {L : ℝ} {f : M → ℝ} (hf : f ∈ S.E L) (z : M) :
    f z = ∑ i ∈ S.idx L, S.coef f i * S.φ i z := by
  obtain ⟨c, hc⟩ := S.exists_eq_sum hf
  have e : f = fun z ↦ ∑ j ∈ S.idx L, c j * S.φ j z := funext hc
  rw [hc z]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [coef, e, S.integral_sum_φ_mul, ite_eq_left hi]

/-- The Fourier coefficients of a combination of the `φ_j`. -/
theorem coef_sum {L : ℝ} (c : S.ι → ℝ) (i : S.ι) :
    S.coef (fun z ↦ ∑ j ∈ S.idx L, c j * S.φ j z) i = if S.lam i ≤ L then c i else 0 := by
  simp only [coef, S.integral_sum_φ_mul, mem_idx]

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- Combinations of the `φ_j`, `λ_j ≤ L`, belong to `E_L`. -/
theorem sum_mem_E {L : ℝ} (c : S.ι → ℝ) : (fun z ↦ ∑ j ∈ S.idx L, c j * S.φ j z) ∈ S.E L := by
  have e : (fun z ↦ ∑ j ∈ S.idx L, c j * S.φ j z) = ∑ j ∈ S.idx L, c j • S.φ j := by
    ext z
    simp
  rw [e]
  exact Submodule.sum_mem _ fun j hj ↦
    Submodule.smul_mem _ _ (S.φ_mem_E (S.mem_idx.1 hj))

/-- Parseval's identity in `E_L`. -/
theorem integral_sq_eq_sum {L : ℝ} {f : M → ℝ} (hf : f ∈ S.E L) :
    ∫ x, f x ^ 2 ∂μ = ∑ i ∈ S.idx L, S.coef f i ^ 2 := by
  have e : ∀ x, f x ^ 2 = ∑ i ∈ S.idx L, S.coef f i * (f x * S.φ i x) := fun x ↦ by
    rw [sq]
    refine (congrArg (f x * ·) (S.eq_sum_coef hf x)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hi : ∀ i, Integrable (fun x ↦ f x * S.φ i x) μ := fun i ↦
    integrable_of_continuous_compact ((S.continuous_of_mem_E hf).mul (S.continuous_φ i))
  simp only [e]
  rw [integral_finsetSum _ fun i _ ↦ (hi i).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, sq]
  rfl

/-- The coefficients of `f ∈ E_L` vanish for `λ_i > L`. -/
private theorem coef_eq_zero {L : ℝ} {f : M → ℝ} (hf : f ∈ S.E L) {i : S.ι} (hi : ¬ S.lam i ≤ L) :
    S.coef (μ := μ) f i = 0 := by
  obtain ⟨c, hc⟩ := S.exists_eq_sum hf
  rw [show f = fun z ↦ ∑ j ∈ S.idx L, c j * S.φ j z from funext hc, S.coef_sum, ite_eq_right hi]

/-- Parseval's identity for a combination of the `φ_j`. -/
private theorem integral_sq_sum_φ (L : ℝ) (a : S.ι → ℝ) :
    ∫ x, (∑ j ∈ S.idx L, a j * S.φ j x) ^ 2 ∂μ = ∑ i ∈ S.idx L, a i ^ 2 := by
  rw [S.integral_sq_eq_sum (S.sum_mem_E a)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [S.coef_sum, ite_eq_left (S.mem_idx.1 hi)]

/-- `K_L` is the reproducing kernel of `E_L`. -/
theorem reproducing {L : ℝ} {f : M → ℝ} (hf : f ∈ S.E L) (z : M) :
    f z = ∫ w, S.K L z w * f w ∂μ := by
  have hi : Integrable f μ := integrable_of_continuous_compact (S.continuous_of_mem_E hf)
  refine (S.eq_sum_coef hf z).trans (Eq.trans ?_ (S.integral_sum_φ_mul_fun
    (S.idx L) (fun i ↦ S.φ i z) hi).symm)
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- `∫ K_L(z, z) = dim E_L`. -/
theorem integral_K_diag (L : ℝ) : ∫ z, S.K L z z ∂μ = finrank ℝ (S.E L) := by
  have hi : ∀ i, Integrable (fun x ↦ S.φ i x * S.φ i x) μ := fun i ↦
    integrable_of_continuous_compact ((S.continuous_φ i).mul (S.continuous_φ i))
  simp only [K]
  rw [integral_finsetSum _ fun i _ ↦ hi i, S.finrank_E]
  simp [S.integral_mul]

/-- `∫ K_L(z, w)² dμ(w) = K_L(z, z)`. -/
theorem integral_K_sq (L : ℝ) (z : M) : ∫ w, S.K L z w ^ 2 ∂μ = S.K L z z := by
  refine (S.integral_sq_sum_φ L fun i ↦ S.φ i z).trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ sq _

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- The kernels are continuous. -/
theorem continuous_kernel (H : ℝ → ℝ) (L : ℝ) :
    Continuous (fun p : M × M ↦ S.kernel H L p.1 p.2) := by
  exact continuous_finsetSum _ fun i _ ↦
    (continuous_const.mul ((S.continuous_φ i).comp continuous_fst)).mul
      ((S.continuous_φ i).comp continuous_snd)

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- The kernels are symmetric. -/
theorem kernel_comm (H : ℝ → ℝ) (L : ℝ) (z w : M) : S.kernel H L z w = S.kernel H L w z := by
  exact Finset.sum_congr rfl fun i _ ↦ by ring

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- The kernels belong to `E_L` in each variable. -/
theorem kernel_mem_E (H : ℝ → ℝ) (L : ℝ) (z : M) : S.kernel H L z ∈ S.E L := by
  exact S.sum_mem_E fun i ↦ H (S.lam i / L) * S.φ i z

/-- The squared norm of a kernel is the diagonal of the kernel of `H²`. -/
theorem integral_kernel_sq (H : ℝ → ℝ) (L : ℝ) (z : M) :
    ∫ w, S.kernel H L z w ^ 2 ∂μ = S.kernel (fun x ↦ H x ^ 2) L z z := by
  refine (S.integral_sq_sum_φ L fun i ↦ H (S.lam i / L) * S.φ i z).trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ by ring

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- The kernels `K_L(z, ·)` belong to `E_L`. -/
theorem K_mem_E (L : ℝ) (z : M) : S.K L z ∈ S.E L :=
  S.sum_mem_E fun i ↦ S.φ i z

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- `K_L(z, ·)` is continuous. -/
theorem continuous_K (L : ℝ) (z : M) : Continuous (S.K L z) :=
  S.continuous_of_mem_E (S.K_mem_E L z)

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- The kernels are continuous in the second variable. -/
theorem continuous_kernel_right (H : ℝ → ℝ) (L : ℝ) (z : M) : Continuous (S.kernel H L z) :=
  S.continuous_of_mem_E (S.kernel_mem_E H L z)

omit [IsFiniteMeasure μ] in
/-- The diagonal of `K_L` is integrable for every finite measure. -/
theorem integrable_K_diag (ν : Measure M) [IsFiniteMeasure ν] (L : ℝ) :
    Integrable (fun z ↦ S.K L z z) ν :=
  integrable_of_continuous_compact
    (continuous_finsetSum _ fun i _ ↦ (S.continuous_φ i).mul (S.continuous_φ i))

/-- Products of functions of `E_L` are integrable. -/
theorem integrable_mul_of_mem_E (L : ℝ) :
    ∀ f ∈ S.E L, ∀ g ∈ S.E L, Integrable (fun x ↦ f x * g x) μ := fun _ hf _ hg ↦
  integrable_of_continuous_compact ((S.continuous_of_mem_E hf).mul (S.continuous_of_mem_E hg))

/-- A function of `E_L` with `∫ f² ≤ 0` vanishes everywhere. -/
theorem eq_zero_of_integral_sq_nonpos {L : ℝ} {f : M → ℝ} (hf : f ∈ S.E L)
    (h : ∫ x, f x ^ 2 ∂μ ≤ 0) : f = 0 := by
  have h1 : ∑ i ∈ S.idx L, S.coef (μ := μ) f i ^ 2 = 0 := by
    rw [← S.integral_sq_eq_sum hf]
    exact le_antisymm h (integral_nonneg fun y ↦ sq_nonneg _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1 h1
  funext z
  rw [S.eq_sum_coef hf z, Finset.sum_eq_zero fun i hi ↦ ?_]
  · rfl
  · rw [pow_eq_zero_iff two_ne_zero |>.1 (h2 i hi), zero_mul]

/-- The transform with kernel `S.kernel H L`: the operator `B_L^ε` of (2) if `H = β_ε`. -/
noncomputable def transform (H : ℝ → ℝ) (L : ℝ) (f : M → ℝ) (z : M) : ℝ :=
  ∫ w, S.kernel H L z w * f w ∂μ

omit [IsFiniteMeasure μ] in
/-- The transform multiplies the `i`-th coefficient by `H(λ_i / L)`. -/
theorem transform_eq_sum (H : ℝ → ℝ) (L : ℝ) {f : M → ℝ} (hf : Integrable f μ) (z : M) :
    S.transform H L f z = ∑ i ∈ S.idx L, H (S.lam i / L) * S.coef f i * S.φ i z := by
  refine (S.integral_sum_φ_mul_fun (S.idx L) (fun i ↦ H (S.lam i / L) * S.φ i z) hf).trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ by rw [coef]; ring

omit [IsFiniteMeasure μ] in
/-- The transforms take values in `E_L`. -/
theorem transform_mem_E (H : ℝ → ℝ) (L : ℝ) {f : M → ℝ} (hf : Integrable f μ) :
    S.transform H L f ∈ S.E L := by
  have e : S.transform H L f =
      fun z ↦ ∑ i ∈ S.idx L, H (S.lam i / L) * S.coef f i * S.φ i z :=
    funext fun z ↦ S.transform_eq_sum H L hf z
  rw [e]
  exact S.sum_mem_E fun i ↦ H (S.lam i / L) * S.coef f i

/-- (13): the transform with a cut-off function at the level `2L` is the identity on `E_L`. -/
theorem transform_two_mul {β : ℝ → ℝ} (hβ : IsCutoff (1 / 2) β) {L : ℝ} (hL : 0 < L) {f : M → ℝ}
    (hf : f ∈ S.E L) (z : M) : f z = ∫ w, S.kernel β (2 * L) z w * f w ∂μ := by
  have hi : Integrable f μ := integrable_of_continuous_compact (S.continuous_of_mem_E hf)
  have hsub : S.idx L ⊆ S.idx (2 * L) := fun i h ↦
    S.mem_idx.2 (le_trans (S.mem_idx.1 h) (by linarith))
  change f z = S.transform β (2 * L) f z
  rw [S.transform_eq_sum β (2 * L) hi z, S.eq_sum_coef hf z, ← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i h ↦ ?_
    have h1 : β (S.lam i / (2 * L)) = 1 := by
      refine hβ.eq_one _ ?_
      rw [abs_of_nonneg (div_nonneg (S.lam_nonneg i) (by linarith)),
        div_le_iff₀ (by linarith)]
      linarith [S.mem_idx.1 h]
    rw [h1, one_mul]
  · intro i _ h
    rw [S.coef_eq_zero hf (fun h' ↦ h (S.mem_idx.2 h')), mul_zero, zero_mul]

/-- A transform with `|H| ≤ 1` does not increase the norm on `E_L`. -/
theorem integral_transform_sq_le {H : ℝ → ℝ} (h : ∀ x, |H x| ≤ 1) (L : ℝ) {f : M → ℝ}
    (hf : f ∈ S.E L) : ∫ x, S.transform H L f x ^ 2 ∂μ ≤ ∫ x, f x ^ 2 ∂μ := by
  have hi : Integrable f μ := integrable_of_continuous_compact (S.continuous_of_mem_E hf)
  have e : S.transform H L f =
      fun z ↦ ∑ i ∈ S.idx L, H (S.lam i / L) * S.coef f i * S.φ i z :=
    funext fun z ↦ S.transform_eq_sum H L hi z
  rw [e, S.integral_sq_sum_φ L fun i ↦ H (S.lam i / L) * S.coef f i, S.integral_sq_eq_sum hf]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_pow]
  refine mul_le_of_le_one_left (sq_nonneg _) ?_
  exact (sq_le_one_iff_abs_le_one _).2 (h _)

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- `K_{L(1-ε)}(z, z)` is at most the diagonal of the kernel of the cut-off `β_ε`. -/
theorem K_le_kernel {ε L : ℝ} (hL : 0 < L) {β : ℝ → ℝ} (hβ : IsCutoff ε β) (z : M) :
    S.K (L * (1 - ε)) z z ≤ S.kernel β L z z := by
  have hε := hβ.pos
  have hsub : S.idx (L * (1 - ε)) ⊆ S.idx L := fun i h ↦
    S.mem_idx.2 (le_trans (S.mem_idx.1 h) (by nlinarith))
  have e : S.K (L * (1 - ε)) z z =
      ∑ i ∈ S.idx (L * (1 - ε)), β (S.lam i / L) * S.φ i z * S.φ i z := by
    refine Finset.sum_congr rfl fun i h ↦ ?_
    have h1 : β (S.lam i / L) = 1 := by
      refine hβ.eq_one _ ?_
      rw [abs_of_nonneg (div_nonneg (S.lam_nonneg i) hL.le), div_le_iff₀ hL, mul_comm]
      exact S.mem_idx.1 h
    rw [h1, one_mul]
  rw [e]
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ ?_
  rw [mul_assoc]
  exact mul_nonneg (hβ.nonneg _) (mul_self_nonneg _)

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- The diagonal of the kernel of a cut-off is at most `K_L(z, z)`. -/
theorem kernel_le_K {ε L : ℝ} {β : ℝ → ℝ} (hβ : IsCutoff ε β) (z : M) :
    S.kernel β L z z ≤ S.K L z z := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_left (mul_self_nonneg _) (hβ.le_one _)

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- `K_L(z, z)` increases with `L`. -/
theorem K_mono {L L' : ℝ} (h : L ≤ L') (z : M) : S.K L z z ≤ S.K L' z z := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun i _ _ ↦ mul_self_nonneg _
  exact S.mem_idx.2 (le_trans (S.mem_idx.1 hi) h)

end SpectralSystem

end BL
