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

/-!
# Equidistribution of the harmonic ensemble on a compact manifold

Proposition 2.1 of the paper (`ae_tendsto_discrepancy`): the discrepancy of the harmonic ensemble of
a compact Riemannian manifold tends to zero almost surely.

## Implementation notes

The geodesic balls are approximated from inside and from outside by the balls of a finite family,
of at most `C N^{m+1}` sets for `N` points (`exists_finset_balls`; the radii are the multiples of
`1 / N` up to `diam M + O(1)`, and the empty set belongs to the family). The numbers of points in
these sets concentrate around their means, uniformly by the union bound and the lemma of
Borel and Cantelli, and the means are given by the local Weyl law. The deviations are `η N` with
`η` fixed, so no rate is obtained.

## References

M. Levi, J. Marzo, J. Ortega-Cerdà, *Linear statistics of determinantal point processes and norm
representations*, Proposition 2.1; see items 1.12 and 2.12 of `NOTEBOOK.md`.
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

/-- The balls of radius `r ≤ 1` of a compact manifold have volume at least `c r^m`. -/
private theorem discr_exists_le_volume_ball :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ z : M,
      c * r ^ finrank ℝ E ≤ (TauCeti.riemannianVolume I M).real (Metric.ball z r) := by
  obtain ⟨c₀, hc₀, h⟩ := BL.exists_volume_ball I M
  obtain ⟨r₀, hr₀, h⟩ := h (c₀ / 2) (by positivity)
  have hsmall : ∀ r : ℝ, 0 < r → r < r₀ → ∀ z : M,
      c₀ / 2 * r ^ finrank ℝ E ≤ (TauCeti.riemannianVolume I M).real (Metric.ball z r) := by
    intro r hr hrr z
    have := (abs_le.1 (h r hr hrr z)).1
    linarith
  set s : ℝ := min (r₀ / 2) 1
  have hs0 : 0 < s := lt_min (by positivity) one_pos
  refine ⟨c₀ / 2 * s ^ finrank ℝ E, by positivity, fun r hr hr1 z ↦ ?_⟩
  have hsr : s * r ≤ s := mul_le_of_le_one_right hs0.le hr1
  have hsr' : s * r ≤ r := mul_le_of_le_one_left hr.le (min_le_right _ _)
  have hlt : s * r < r₀ := hsr.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  calc c₀ / 2 * s ^ finrank ℝ E * r ^ finrank ℝ E = c₀ / 2 * (s * r) ^ finrank ℝ E := by
        rw [mul_pow, mul_assoc]
    _ ≤ (TauCeti.riemannianVolume I M).real (Metric.ball z (s * r)) :=
        hsmall _ (mul_pos hs0 hr) hlt z
    _ ≤ _ := measureReal_mono (Metric.ball_subset_ball hsr')

include I in
/-- Nets of mesh `1/N` with at most `C N^m` points. -/
private theorem discr_exists_net :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∃ F : Finset M,
      (F.card : ℝ) ≤ C * (N : ℝ) ^ finrank ℝ E ∧ ∀ z : M, ∃ a ∈ F, dist a z < 1 / (N : ℝ) := by
  classical
  obtain ⟨c, hc, hball⟩ := discr_exists_le_volume_ball (I := I) (M := M)
  set v := (TauCeti.riemannianVolume I M).real univ
  have : 0 ≤ v := measureReal_nonneg
  set m := finrank ℝ E
  refine ⟨v * 2 ^ m / c + 1, by positivity, fun N hN ↦ ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set ε : ℝ := 1 / (N : ℝ) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one hN0]
    exact_mod_cast hN
  let sep (F : Finset M) : Prop := (F : Set M).Pairwise fun a b ↦ ε ≤ dist a b
  have hcard (F : Finset M) (hF : sep F) : (F.card : ℝ) ≤ (v * 2 ^ m / c + 1) * (N : ℝ) ^ m := by
    have hdisj : (F : Set M).PairwiseDisjoint fun a ↦ Metric.ball a (ε / 2) :=
      fun a ha b hb hab ↦ Metric.ball_disjoint_ball (by linarith [hF ha hb hab])
    have hsum : ∑ a ∈ F, (TauCeti.riemannianVolume I M).real (Metric.ball a (ε / 2)) ≤ v := by
      rw [← measureReal_biUnion_finset hdisj fun _ _ ↦ Metric.isOpen_ball.measurableSet]
      exact measureReal_mono (subset_univ _)
    have h1 : (F.card : ℝ) * (c * (ε / 2) ^ m) ≤ v := by
      refine le_trans ?_ hsum
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun a _ ↦ hball _ (by positivity) (by linarith) a
    have h2 : (F.card : ℝ) ≤ v * 2 ^ m / c * (N : ℝ) ^ m := by
      have e : v * 2 ^ m / c * (N : ℝ) ^ m = v / (c * (ε / 2) ^ m) := by
        rw [hε, div_pow, div_pow, one_pow]
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      exact h1
    exact h2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity))
  -- a separated set of maximal cardinality is a net
  set B := ⌊(v * 2 ^ m / c + 1) * (N : ℝ) ^ m⌋₊
  let P (k : ℕ) : Prop := ∃ F : Finset M, sep F ∧ F.card = k
  have hP0 : P 0 := ⟨∅, by simp [sep], rfl⟩
  have hPk : P (Nat.findGreatest P B) := Nat.findGreatest_spec (Nat.zero_le B) hP0
  obtain ⟨F, hF, hFk⟩ := hPk
  refine ⟨F, hcard F hF, fun z ↦ ?_⟩
  by_contra hz
  push Not at hz
  have hzF : z ∉ F := fun h ↦ by
    have := hz z h
    rw [dist_self] at this
    linarith
  have hsep : sep (insert z F) := by
    have : ((insert z F : Finset M) : Set M).Pairwise fun a b ↦ ε ≤ dist a b := by
      rw [Finset.coe_insert]
      exact hF.insert fun b hb _ ↦ ⟨dist_comm b z ▸ hz b hb, hz b hb⟩
    exact this
  have hle : (insert z F).card ≤ B := Nat.le_floor (hcard _ hsep)
  have := Nat.le_findGreatest (P := P) hle ⟨_, hsep, rfl⟩
  rw [Finset.card_insert_of_notMem hzF, hFk] at this
  omega

omit [MeasurableSpace M] [BorelSpace M] in
/-- If `a` is within `1 / N` of `z`, the ball `B(z, r)` lies between two balls centred at `a` whose
radii are multiples of `1 / N` that differ by `3 / N` at most. -/
private theorem discr_exists_ball_between {z a : M} {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 1 ≤ N)
    (haz : dist a z < 1 / (N : ℝ)) :
    ∃ j : ℕ, j + 2 ≤ ⌈Metric.diam (univ : Set M) * N⌉₊ + 4 ∧
      Metric.ball a (((j - 1 : ℕ) : ℝ) / N) ⊆ Metric.ball z r ∧
      Metric.ball z r ⊆ Metric.ball a (((j + 2 : ℕ) : ℝ) / N) := by
  set D₀ := Metric.diam (univ : Set M)
  have hD₀0 : 0 ≤ D₀ := Metric.diam_nonneg
  have hdist (a b : M) : dist a b ≤ D₀ :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ a) (mem_univ b)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  -- a radius at most `D₀ + 1 / N` gives the same ball
  set ρ := min r (D₀ + 1 / N) with hρ
  have : 0 < ρ := lt_min hr (by positivity)
  have hball : Metric.ball z r = Metric.ball z ρ := by
    rcases le_total r (D₀ + 1 / N) with h | h
    · rw [hρ, min_eq_left h]
    · have huniv (s : ℝ) (hs : D₀ < s) : Metric.ball z s = univ :=
        eq_univ_of_forall fun x ↦ (hdist x z).trans_lt hs
      have hlt : D₀ < D₀ + 1 / (N : ℝ) := lt_add_of_pos_right _ (by positivity)
      rw [hρ, min_eq_right h, huniv r (hlt.trans_le h), huniv _ hlt]
  set j := ⌊ρ * N⌋₊ with hj
  have hj1 : (j : ℝ) ≤ ρ * N := Nat.floor_le (by positivity)
  have hj2 : ρ * N < j + 1 := Nat.lt_floor_add_one _
  have hρN : ρ * N ≤ D₀ * N + 1 := by
    have := mul_le_mul_of_nonneg_right (min_le_right r (D₀ + 1 / N)) hN0.le
    rwa [add_mul, one_div_mul_cancel hN0.ne'] at this
  have hjJ : j + 2 ≤ ⌈D₀ * N⌉₊ + 4 := by
    have h1 : (j : ℝ) ≤ (⌈D₀ * N⌉₊ : ℝ) + 1 := by
      linarith [Nat.le_ceil (D₀ * N)]
    have h2 : j ≤ ⌈D₀ * N⌉₊ + 1 := by exact_mod_cast h1
    omega
  refine ⟨j, hjJ, ?_, ?_⟩
  · rw [hball]
    intro x hx
    rw [Metric.mem_ball] at hx ⊢
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0] at hx
      simp only [zero_tsub, CharP.cast_eq_zero, zero_div] at hx
      exact absurd hx dist_nonneg.not_gt
    · have h1 : ((j - 1 : ℕ) : ℝ) / N + 1 / N = j / N := by
        rw [Nat.cast_sub h0, ← add_div, Nat.cast_one, sub_add_cancel]
      have h2 : (j : ℝ) / N ≤ ρ := (div_le_iff₀ hN0).2 hj1
      linarith [dist_triangle x a z]
  · rw [hball]
    intro x hx
    rw [Metric.mem_ball] at hx ⊢
    have h1 : ρ < ((j + 1 : ℕ) : ℝ) / N := (lt_div_iff₀ hN0).2 (by exact_mod_cast hj2)
    have h2 : ((j + 1 : ℕ) : ℝ) / N + 1 / N = ((j + 2 : ℕ) : ℝ) / N := by
      push_cast
      ring
    rw [dist_comm] at haz
    linarith [dist_triangle x z a]

/-- The annuli between the balls of `discr_exists_ball_between` have volume `O(1 / N)`. -/
private theorem discr_exists_volume_annulus_le (hm : 1 ≤ finrank ℝ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ (a : M) (j : ℕ),
      j + 2 ≤ ⌈Metric.diam (univ : Set M) * N⌉₊ + 4 →
      (normVolume I M).real (Metric.ball a (((j + 2 : ℕ) : ℝ) / N) \
        Metric.ball a (((j - 1 : ℕ) : ℝ) / N)) ≤ C / N := by
  obtain ⟨CA, hCA, hann⟩ := BL.exists_volume_annulus_le I M hm
  set D₀ := Metric.diam (univ : Set M)
  have hD₀0 : 0 ≤ D₀ := Metric.diam_nonneg
  set m := finrank ℝ E
  set v := (TauCeti.riemannianVolume I M).real univ
  have : 0 ≤ v := measureReal_nonneg
  refine ⟨v⁻¹ * (CA * 3 * (D₀ + 6) ^ (m - 1)), by positivity, fun N hN a j hj ↦ ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set s : ℝ := ((j - 1 : ℕ) : ℝ) / N with hs
  set t : ℝ := ((j + 2 : ℕ) : ℝ) / N - s with ht
  have hs0 : 0 ≤ s := by positivity
  have hjj : ((j - 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j 1
  have hjj' : (j : ℝ) ≤ ((j - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show j ≤ j - 1 + 1 by omega)
  have ht0 : 0 < t := by
    rw [ht, hs, div_sub_div_same]
    refine div_pos ?_ hN0
    push_cast
    linarith
  have ht3 : t ≤ 3 / N := by
    rw [ht, hs, div_sub_div_same]
    gcongr
    push_cast
    linarith
  have hst : s + t = ((j + 2 : ℕ) : ℝ) / N := by rw [ht]; ring
  have hst3 : s + t ≤ D₀ + 6 := by
    have h1 : ((j + 2 : ℕ) : ℝ) ≤ ((⌈D₀ * N⌉₊ + 4 : ℕ) : ℝ) := by exact_mod_cast hj
    have h2 := (Nat.ceil_lt_add_one (mul_nonneg hD₀0 hN0.le)).le
    rw [hst, div_le_iff₀ hN0]
    push_cast at h1 ⊢
    nlinarith
  have h := hann a s t hs0 ht0
  rw [hst] at h hst3
  have h' : (TauCeti.riemannianVolume I M).real
      (Metric.ball a (((j + 2 : ℕ) : ℝ) / N) \ Metric.ball a s) ≤
        CA * (3 / N) * (D₀ + 6) ^ (m - 1) := by
    refine h.trans ?_
    gcongr
  rw [normVolume, measureReal_ennreal_smul_apply, ENNReal.toReal_inv]
  change v⁻¹ * _ ≤ _
  calc _ ≤ v⁻¹ * (CA * (3 / N) * (D₀ + 6) ^ (m - 1)) := by gcongr
    _ = _ := by ring

/-- A finite family of balls that approximates all the balls from inside and from outside: at most
`C N^{m+1}` balls, with an error `C/N` in the volume. The empty set is also allowed. -/
theorem exists_finset_balls (hm : 1 ≤ finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∃ 𝒜 : Finset (Set M),
      (𝒜.card : ℝ) ≤ C * (N : ℝ) ^ (finrank ℝ E + 1) ∧ (∀ D ∈ 𝒜, MeasurableSet D) ∧
      ∀ (z : M) (r : ℝ), ∃ D₁ ∈ 𝒜, ∃ D₂ ∈ 𝒜, D₁ ⊆ Metric.ball z r ∧ Metric.ball z r ⊆ D₂ ∧
        (normVolume I M).real (D₂ \ D₁) ≤ C / N := by
  obtain ⟨CN, hCN, hnet⟩ := discr_exists_net (I := I) (M := M)
  obtain ⟨C₂, hC₂0, hann⟩ := discr_exists_volume_annulus_le (I := I) (M := M) hm
  set D₀ := Metric.diam (univ : Set M)
  have hD₀0 : 0 ≤ D₀ := Metric.diam_nonneg
  set m := finrank ℝ E
  set C₁ := CN * (D₀ + 6) + 1 with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  refine ⟨C₁ + C₂, by positivity, fun N hN ↦ ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨F, hFc, hFn⟩ := hnet N hN
  set J := ⌈D₀ * N⌉₊ + 4 with hJ
  let ball' (p : M × ℕ) : Set M := Metric.ball p.1 (p.2 / N)
  set 𝒜 : Finset (Set M) := insert ∅ ((F ×ˢ Finset.range (J + 1)).image ball')
  have hmem (a : M) (ha : a ∈ F) (j : ℕ) (hj : j ≤ J) : Metric.ball a (j / N) ∈ 𝒜 :=
    Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(a, j),
      Finset.mem_product.2 ⟨ha, Finset.mem_range.2 (by omega)⟩, rfl⟩)
  refine ⟨𝒜, ?_, ?_, fun z r ↦ ?_⟩
  · have hJ1 : ((J + 1 : ℕ) : ℝ) ≤ (D₀ + 6) * N := by
      have := (Nat.ceil_lt_add_one (mul_nonneg hD₀0 hN0.le)).le
      rw [hJ]
      push_cast
      nlinarith
    have h1 : 𝒜.card ≤ F.card * (J + 1) + 1 := by
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_range]
    have h2 : (𝒜.card : ℝ) ≤ (F.card : ℝ) * ((J + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    have h3 : (F.card : ℝ) * ((J + 1 : ℕ) : ℝ) ≤ CN * (N : ℝ) ^ m * ((D₀ + 6) * N) :=
      mul_le_mul hFc hJ1 (by positivity) (by positivity)
    have h4 : (1 : ℝ) ≤ (N : ℝ) ^ (m + 1) := one_le_pow₀ hN1
    calc (𝒜.card : ℝ) ≤ CN * (N : ℝ) ^ m * ((D₀ + 6) * N) + (N : ℝ) ^ (m + 1) := by linarith
      _ = C₁ * (N : ℝ) ^ (m + 1) := by rw [hC₁, pow_succ]; ring
      _ ≤ (C₁ + C₂) * (N : ℝ) ^ (m + 1) := by gcongr; linarith
  · intro D hD
    rcases Finset.mem_insert.1 hD with rfl | hD
    · exact MeasurableSet.empty
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hD
      exact Metric.isOpen_ball.measurableSet
  rcases le_or_gt r 0 with hr | hr
  · refine ⟨∅, Finset.mem_insert_self _ _, ∅, Finset.mem_insert_self _ _, empty_subset _,
      (Metric.ball_eq_empty.2 hr).subset, ?_⟩
    rw [empty_sdiff, measureReal_empty]
    positivity
  obtain ⟨a, ha, haz⟩ := hFn z
  obtain ⟨j, hj, h1, h2⟩ := discr_exists_ball_between hr hN haz
  have hjJ : j + 2 ≤ J := hj
  refine ⟨_, hmem a ha (j - 1) (by omega), _, hmem a ha (j + 2) hjJ, h1, h2,
    (hann N hN a j hj).trans ?_⟩
  gcongr
  linarith

/-- The number of points in a set is monotone in the set. -/
private theorem discr_countIn_mono {X ι : Type*} [Fintype ι] {A B : Set X} (h : A ⊆ B)
    (x : ι → X) : countIn A x ≤ countIn B x :=
  Finset.sum_le_sum fun i _ ↦ indicator_le_indicator_of_subset h (fun _ ↦ zero_le_one) (x i)

/-- The variance of the number of points in a set is at most the number of points. -/
private theorem discr_variance_countIn_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {K : X → X → ℂ} {n : ℕ} (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n)
    {A : Set X} (hA : MeasurableSet A) :
    variance (countIn A) (dppMeasure μ K n) ≤ n := by
  rw [variance_countIn_dppMeasure hK hn hA]
  have hi := hK.integrable_norm_sq hn
  refine (setIntegral_le_integral hi (.of_forall fun p ↦ sq_nonneg _)).trans_eq ?_
  rw [integral_prod _ hi]
  simp_rw [hK.integral_norm_sq]
  have h := integral_re hn.1
  simp only [RCLike.re_to_complex] at h
  rw [h, hn.2, Complex.natCast_re]

/-- Let `X_k` be drawn from determinantal processes with `n_k` points, `n_k` increasing, and let
`𝒜_k` be a family of at most `C n_k^p` sets. Almost surely, for large `k`, the numbers of points of
`X_k` in all the sets of `𝒜_k` differ from their means by less than `η n_k`. -/
private theorem discr_ae_eventually_abs_countIn_sub_lt {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {n : ℕ → ℕ} (hn : StrictMono n) {K : ℕ → X → X → ℂ}
    (hK : ∀ k, IsProjectionKernel μ (K k)) (htr : ∀ k, HasTrace μ (K k) (n k))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ∀ k, Ω → Fin (n k) → X}
    (hY : ∀ k, HasLaw (Y k) (dppMeasure μ (K k) (n k)) P) {𝒜 : ℕ → Finset (Set X)} {C : ℝ}
    (hC : 0 ≤ C) {p : ℕ} (hcard : ∀ k, ((𝒜 k).card : ℝ) ≤ C * (n k : ℝ) ^ p)
    (hmeas : ∀ k, ∀ D ∈ 𝒜 k, MeasurableSet D) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᵐ o ∂P, ∀ᶠ k in atTop, ∀ D ∈ 𝒜 k,
      |countIn D (Y k o) - ∫ y, countIn D y ∂dppMeasure μ (K k) (n k)| < η * n k := by
  set mean : ℕ → Set X → ℝ := fun k D ↦ ∫ y, countIn D y ∂dppMeasure μ (K k) (n k)
  set s : ℕ → Set Ω := fun k ↦ ⋃ D ∈ 𝒜 k,
    {o | η * n k ≤ |countIn D (Y k o) - mean k D|}
  set g : ℕ → ℝ := fun j ↦ 2 * C * ((j : ℝ) ^ p * Real.exp (-(η ^ 2 / 4) * j)) with hg
  have hgs : Summable fun k ↦ g (n k) :=
    ((Real.summable_pow_mul_exp_neg_nat_mul p (by positivity : (0 : ℝ) < η ^ 2 / 4)
      ).mul_left (2 * C)).comp_injective hn.injective
  have hg0 (k : ℕ) : 0 ≤ g (n k) := by positivity
  have hPs (k : ℕ) : P (s k) ≤ ENNReal.ofReal (g (n k)) := by
    have hD (D : Set X) (hD : D ∈ 𝒜 k) :
        P {o | η * n k ≤ |countIn D (Y k o) - mean k D|} ≤
          ENNReal.ofReal (2 * Real.exp (-(η ^ 2 * n k / 4))) := by
      have hDm := hmeas k D hD
      have hm : MeasurableSet {x : Fin (n k) → X | η * n k ≤ |countIn D x - mean k D|} :=
        measurableSet_le measurable_const ((measurable_countIn hDm).sub_const _).norm
      have hlaw : P {o | η * n k ≤ |countIn D (Y k o) - mean k D|} =
          dppMeasure μ (K k) (n k) {x | η * n k ≤ |countIn D x - mean k D|} := by
        rw [← (hY k).map_eq, Measure.map_apply_of_aemeasurable (hY k).aemeasurable hm]
        rfl
      rw [hlaw]
      exact measure_le_abs_countIn_sub_le_exp (hK k) (htr k) hDm hη hη1
        (discr_variance_countIn_le (hK k) (htr k) hDm)
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hD).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
      (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have he : -(η ^ 2 / 4) * n k = -(η ^ 2 * n k / 4) := by ring
    refine (mul_le_mul_of_nonneg_right (hcard k) (by positivity)).trans_eq ?_
    simp only [hg, he]
    ring
  have hfin : ∑' k, P (s k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hPs)
    rw [← ENNReal.ofReal_tsum_of_nonneg hg0 hgs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfin] with o ho
  filter_upwards [ho] with k hk D hD
  by_contra hlt
  exact hk (mem_biUnion hD (not_lt.1 hlt))

/-- If `D₁ ⊆ B ⊆ D₂` and the proportions of points of `x` in `D₁` and in `D₂` are within `δ` of
their measures, the one in `B` is within `δ + μ(D₂ \ D₁)` of `μ(B)`. -/
private theorem discr_abs_countIn_div_sub_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {ι : Type*} [Fintype ι] {x : ι → X} {n δ : ℝ} (hn : 0 ≤ n)
    {B D₁ D₂ : Set X} (h1 : D₁ ⊆ B) (h2 : B ⊆ D₂) (g1 : |countIn D₁ x / n - μ.real D₁| ≤ δ)
    (g2 : |countIn D₂ x / n - μ.real D₂| ≤ δ) :
    |countIn B x / n - μ.real B| ≤ δ + μ.real (D₂ \ D₁) := by
  have hV1 := measureReal_mono (μ := μ) h1
  have hV2 := measureReal_mono (μ := μ) h2
  have hdiff := le_measureReal_sdiff (μ := μ) (s₁ := D₂) (s₂ := D₁)
  have hc1 : countIn D₁ x / n ≤ countIn B x / n := by
    gcongr
    exact discr_countIn_mono h1 _
  have hc2 : countIn B x / n ≤ countIn D₂ x / n := by
    gcongr
    exact discr_countIn_mono h2 _
  rw [abs_le] at g1 g2 ⊢
  constructor
  · linarith [g1.1]
  · linarith [g2.2]

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- If the numbers of eigenfunctions of frequency at most `L_k` increase, then `L_k → ∞`. -/
private theorem discr_tendsto_atTop_frequency
    (S : BL.SpectralSystem M (TauCeti.riemannianVolume I M)) {L : ℕ → ℝ}
    (hL : StrictMono fun k ↦ (S.idx (L k)).card) : Tendsto L atTop atTop := by
  refine tendsto_atTop.2 fun L₀ ↦ ?_
  filter_upwards [eventually_gt_atTop (S.idx L₀).card] with k hk
  by_contra hlt
  have hsub : S.idx (L k) ⊆ S.idx L₀ := fun i hi ↦ by
    simp only [BL.SpectralSystem.idx, Set.Finite.mem_toFinset, mem_ofPred_eq] at hi ⊢
    exact hi.trans (not_le.1 hlt).le
  have h1 := Finset.card_le_card hsub
  have h2 : k ≤ (S.idx (L k)).card := hL.id_le k
  omega

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- The kernel of the harmonic ensemble is a projection kernel whose trace is the number of
eigenfunctions. -/
private theorem discr_laplaceKernel_projection [Nonempty M]
    (S : BL.SpectralSystem M (TauCeti.riemannianVolume I M)) (L : ℝ) :
    IsProjectionKernel (normVolume I M) (laplaceKernel S L) ∧
      HasTrace (normVolume I M) (laplaceKernel S L) (S.idx L).card := by
  have := isProbabilityMeasure_normVolume (I := I) (M := M)
  set v := (TauCeti.riemannianVolume I M).real univ with hv
  have hv0 : 0 < v := ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _ univ_nonempty)
    (measure_ne_top _ _)
  set e := (S.idx L).equivFin
  set ψ : Fin (S.idx L).card → M → ℂ := fun i x ↦ ((√v * S.φ (e.symm i).val x : ℝ) : ℂ) with hψ
  have hcont (i : Fin (S.idx L).card) : Continuous (ψ i) :=
    Complex.continuous_ofReal.comp (continuous_const.mul (S.continuous_φ _))
  have hmem (i : Fin (S.idx L).card) : MemLp (ψ i) 2 (normVolume I M) :=
    (hcont i).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsq : ((√v : ℝ) : ℂ) * ((√v : ℝ) : ℂ) = v := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv0.le]
  have horth (i j : Fin (S.idx L).card) :
      ∫ x, ψ i x * star (ψ j x) ∂normVolume I M = if i = j then 1 else 0 := by
    have h1 : (fun x ↦ ψ i x * star (ψ j x)) =
        fun x ↦ ((v * (S.φ (e.symm i).val x * S.φ (e.symm j).val x) : ℝ) : ℂ) := by
      funext x
      simp only [hψ, Complex.star_def, Complex.conj_ofReal]
      push_cast
      linear_combination (S.φ (e.symm i).val x : ℂ) * (S.φ (e.symm j).val x : ℂ) * hsq
    have h2 : ∫ x, v * (S.φ (e.symm i).val x * S.φ (e.symm j).val x) ∂normVolume I M =
        if i = j then 1 else 0 := by
      have h3 : (TauCeti.riemannianVolume I M univ)⁻¹.toReal = v⁻¹ := by
        rw [ENNReal.toReal_inv]; rfl
      rw [integral_const_mul, normVolume, integral_smul_measure, h3, S.integral_mul, smul_eq_mul,
        mul_inv_cancel_left₀ hv0.ne']
      simp only [Subtype.coe_inj, e.symm.injective.eq_iff]
    rw [h1, integral_complex_ofReal, h2]
    split_ifs <;> simp
  have hker : laplaceKernel S L = TauCeti.finiteRankKernel ψ := by
    funext x y
    have h1 : ∑ i, ψ i x * star (ψ i y) =
        ∑ i : S.idx L, ((v * (S.φ i.val x * S.φ i.val y) : ℝ) : ℂ) := by
      refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
      simp only [hψ, Complex.star_def, Complex.conj_ofReal]
      push_cast
      linear_combination (S.φ (e.symm i).val x : ℂ) * (S.φ (e.symm i).val y : ℂ) * hsq
    rw [TauCeti.finiteRankKernel_def, h1,
      Finset.sum_coe_sort (S.idx L) fun i ↦ ((v * (S.φ i x * S.φ i y) : ℝ) : ℂ)]
    simp only [laplaceKernel, ← hv, BL.SpectralSystem.K, Finset.mul_sum, Complex.ofReal_sum]
  rw [hker]
  refine ⟨isProjectionKernel_of_orthonormal (fun i ↦ (hcont i).measurable) hmem horth, ?_⟩
  simpa using hasTrace_finiteRankKernel hmem horth

omit [IsRiemannianManifold I M] in
/-- By the local Weyl law, `K_L(x, x)` divided by the number of points tends to one, uniformly. -/
private theorem discr_exists_abs_diag_sub_one_le [Nonempty M] (hm : 1 ≤ finrank ℝ E)
    {S : BL.SpectralSystem M (TauCeti.riemannianVolume I M)} (hS : S.IsLaplace I) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → 0 < (S.idx L).card → ∀ z : M,
      |(laplaceKernel S L z z).re / (S.idx L).card - 1| ≤ δ := by
  set v := (TauCeti.riemannianVolume I M).real univ with hv
  have hv0 : 0 < v := ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _ univ_nonempty)
    (measure_ne_top _ _)
  set m := finrank ℝ E
  set κ : ℝ := (4 * Real.pi) ^ (-(m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1)
  have hκ0 : 0 < κ := div_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.Gamma_pos_of_pos (by positivity))
  set η : ℝ := κ * δ / 4 with hη
  have hη0 : 0 < η := by positivity
  have hηκ : η ≤ κ / 2 := by
    have := mul_le_of_le_one_right hκ0.le hδ1
    rw [hη]
    linarith
  obtain ⟨L₀, hL₀, h⟩ := hS.weyl hm hη0
  refine ⟨L₀, fun L hL hN z ↦ ?_⟩
  have hLm : 0 < L ^ m := pow_pos (hL₀.trans_le hL) _
  have hN0 : (0 : ℝ) < (S.idx L).card := by exact_mod_cast hN
  have htr := (discr_laplaceKernel_projection (I := I) S L).2.2
  have hre (x : M) : (laplaceKernel S L x x).re = v * S.K L x x := Complex.ofReal_re _
  have hint : Integrable (fun x ↦ S.K L x x) (TauCeti.riemannianVolume I M) := by
    have : Continuous fun x ↦ S.K L x x :=
      continuous_finsetSum _ fun i _ ↦ (S.continuous_φ i).mul (S.continuous_φ i)
    exact this.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : ∫ x, S.K L x x ∂TauCeti.riemannianVolume I M = (S.idx L).card := by
    have h1 : ∫ x, laplaceKernel S L x x ∂normVolume I M =
        ((∫ x, v * S.K L x x ∂normVolume I M : ℝ) : ℂ) := integral_complex_ofReal
    have h3 : (TauCeti.riemannianVolume I M univ)⁻¹.toReal = v⁻¹ := by
      rw [ENNReal.toReal_inv]; rfl
    rw [h1, integral_const_mul, normVolume, integral_smul_measure, h3, smul_eq_mul,
      mul_inv_cancel_left₀ hv0.ne'] at htr
    exact_mod_cast htr
  have htot : |((S.idx L).card : ℝ) - v * (κ * L ^ m)| ≤ v * (η * L ^ m) := by
    have h1 : ∫ x, (S.K L x x - κ * L ^ m) ∂TauCeti.riemannianVolume I M =
        ((S.idx L).card : ℝ) - v * (κ * L ^ m) := by
      rw [integral_sub hint (integrable_const _), hsum, integral_const, smul_eq_mul, ← hv]
    have h2 := norm_integral_le_of_norm_le_const (μ := TauCeti.riemannianVolume I M)
      (f := fun x ↦ S.K L x x - κ * L ^ m) (C := η * L ^ m) (.of_forall fun x ↦ h L hL x)
    rw [h1, Real.norm_eq_abs, ← hv] at h2
    exact h2.trans_eq (by ring)
  have hz : |v * S.K L z z - v * (κ * L ^ m)| ≤ v * (η * L ^ m) := by
    rw [← mul_sub, abs_mul, abs_of_pos hv0]
    exact mul_le_mul_of_nonneg_left (h L hL z) hv0.le
  have hlow : v * (κ / 2 * L ^ m) ≤ (S.idx L).card := by
    have h1 := (abs_le.1 htot).1
    have h2 : v * (η * L ^ m) ≤ v * (κ / 2 * L ^ m) := by gcongr
    linarith
  have hdiff : |v * S.K L z z - (S.idx L).card| ≤ δ * (S.idx L).card := by
    have h1 := abs_sub_le (v * S.K L z z) (v * (κ * L ^ m)) (S.idx L).card
    rw [abs_sub_comm (v * (κ * L ^ m))] at h1
    have h2 : δ * (v * (κ / 2 * L ^ m)) = v * (η * L ^ m) + v * (η * L ^ m) := by
      rw [hη]; ring
    have h3 := mul_le_mul_of_nonneg_left hlow hδ.le
    linarith
  rw [hre, div_sub_one hN0.ne', abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
  exact hdiff

omit [IsRiemannianManifold I M] in
/-- The expected proportion of points in a set tends to its volume, uniformly in the set. -/
private theorem discr_exists_abs_mean_sub_le [Nonempty M] (hm : 1 ≤ finrank ℝ E)
    {S : BL.SpectralSystem M (TauCeti.riemannianVolume I M)} (hS : S.IsLaplace I) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → 0 < (S.idx L).card → ∀ A : Set M, MeasurableSet A →
      |(∫ y, countIn A y ∂laplaceEnsemble S L) / (S.idx L).card -
        (normVolume I M).real A| ≤ δ := by
  have := isProbabilityMeasure_normVolume (I := I) (M := M)
  obtain ⟨L₀, h⟩ := discr_exists_abs_diag_sub_one_le hm hS hδ hδ1
  refine ⟨L₀, fun L hL hN A hA ↦ ?_⟩
  obtain ⟨hK, htr⟩ := discr_laplaceKernel_projection (I := I) S L
  have hi : Integrable (fun x ↦ (laplaceKernel S L x x).re) (normVolume I M) := htr.1.re
  have heq : (∫ y, countIn A y ∂laplaceEnsemble S L) / (S.idx L).card - (normVolume I M).real A =
      ∫ x in A, ((laplaceKernel S L x x).re / (S.idx L).card - 1) ∂normVolume I M := by
    rw [laplaceEnsemble, integral_countIn_dppMeasure hK htr hA,
      integral_sub (hi.integrableOn.div_const _) (integrable_const _).integrableOn,
      integral_div, setIntegral_const, smul_eq_mul, mul_one]
  rw [heq, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := δ) (measure_lt_top _ _)
    fun x _ ↦ h L hL hN x).trans ?_
  exact mul_le_of_le_one_right hδ.le measureReal_le_one

/-- **Proposition 2.1**: let `X_k` be drawn from the harmonic ensemble of frequency `L_k`, and let
the numbers of points increase. Then `D_∞(X_k) → 0` almost surely. The variables `X_k` are defined
on the same probability space (the condition on the laws implies that `P` is a probability), and
their joint law is arbitrary. -/
theorem ae_tendsto_discrepancy (hm : 1 ≤ finrank ℝ E)
    {S : BL.SpectralSystem M (TauCeti.riemannianVolume I M)} (hS : S.IsLaplace I)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℕ → ℝ}
    (hL : StrictMono fun k ↦ (S.idx (L k)).card) {X : ∀ k, Ω → Fin (S.idx (L k)).card → M}
    (hX : ∀ k, HasLaw (X k) (laplaceEnsemble S (L k)) P) :
    ∀ᵐ o ∂P, Tendsto (fun k ↦ discrepancy I (X k o)) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · refine .of_forall fun o ↦ ?_
    simp only [discrepancy, Real.iSup_of_isEmpty]
    exact tendsto_const_nhds
  have := isProbabilityMeasure_normVolume (I := I) (M := M)
  obtain ⟨C, hC, h𝒜⟩ := exists_finset_balls (I := I) (M := M) hm
  set m := finrank ℝ E
  -- it is enough to consider the indices `k + 1`, where there are points
  suffices ∀ᵐ o ∂P, Tendsto (fun k ↦ discrepancy I (X (k + 1) o)) atTop (𝓝 0) by
    filter_upwards [this] with o ho
    exact (tendsto_add_atTop_iff_nat (f := fun k ↦ discrepancy I (X k o)) 1).1 ho
  set N : ℕ → ℕ := fun k ↦ (S.idx (L (k + 1))).card
  have hNmono : StrictMono N := fun a b hab ↦ hL (Nat.add_lt_add_right hab 1)
  have hNpos (k : ℕ) : 0 < N k := (Nat.succ_pos k).trans_le (hL.id_le (k + 1))
  have hNtop : Tendsto (fun k ↦ (N k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hNmono.tendsto_atTop
  have hLtop : Tendsto (fun k ↦ L (k + 1)) atTop atTop :=
    (discr_tendsto_atTop_frequency S hL).comp (tendsto_add_atTop_nat 1)
  choose 𝒜 h𝒜card h𝒜meas h𝒜ball using fun k ↦ h𝒜 (N k) (hNpos k)
  set mean : ℕ → Set M → ℝ := fun k D ↦ ∫ y, countIn D y ∂laplaceEnsemble S (L (k + 1))
  -- concentration and Borel–Cantelli
  have hall : ∀ᵐ o ∂P, ∀ j : ℕ, ∀ᶠ k in atTop, ∀ D ∈ 𝒜 k,
      |countIn D (X (k + 1) o) - mean k D| < 1 / (j + 1) * N k := by
    have hproj (k : ℕ) := discr_laplaceKernel_projection (I := I) S (L (k + 1))
    refine ae_all_iff.2 fun j ↦ discr_ae_eventually_abs_countIn_sub_lt hNmono
      (fun k ↦ (hproj k).1) (fun k ↦ (hproj k).2) (fun k ↦ hX (k + 1)) hC.le h𝒜card h𝒜meas
      (by positivity) ?_
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  filter_upwards [hall] with o ho
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 4 by positivity)
  set δ := min (ε / 4) 1
  have hδ0 : 0 < δ := lt_min (by positivity) one_pos
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  obtain ⟨L₀, hmeanerr⟩ := discr_exists_abs_mean_sub_le hm hS hδ0 (min_le_right _ _)
  have hCN : ∀ᶠ k in atTop, C / (N k : ℝ) < ε / 4 :=
    (hNtop.const_div_atTop C).eventually (gt_mem_nhds (by positivity))
  filter_upwards [ho j, hLtop.eventually_ge_atTop L₀, hCN] with k hk hkL hkC
  have hN0 : (0 : ℝ) < N k := by exact_mod_cast hNpos k
  have hgood (D : Set M) (hD : D ∈ 𝒜 k) :
      |countIn D (X (k + 1) o) / N k - (normVolume I M).real D| ≤ ε / 4 + ε / 4 := by
    have h1 : |countIn D (X (k + 1) o) / N k - mean k D / N k| ≤ ε / 4 := by
      rw [← sub_div, abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
      exact (hk D hD).le.trans (mul_le_mul_of_nonneg_right hj.le hN0.le)
    have h2 : |mean k D / N k - (normVolume I M).real D| ≤ ε / 4 :=
      (hmeanerr _ hkL (hNpos k) D (h𝒜meas k D hD)).trans hδε
    exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)
  have hbound (p : M × ℝ) : |countIn (Metric.ball p.1 p.2) (X (k + 1) o) / N k -
      (normVolume I M).real (Metric.ball p.1 p.2)| ≤ 3 * (ε / 4) := by
    obtain ⟨D₁, hD₁, D₂, hD₂, h1, h2, h12⟩ := h𝒜ball k p.1 p.2
    refine (discr_abs_countIn_div_sub_le hN0.le h1 h2 (hgood D₁ hD₁) (hgood D₂ hD₂)).trans ?_
    linarith
  have hsup : discrepancy I (X (k + 1) o) ≤ 3 * (ε / 4) := Real.iSup_le hbound (by positivity)
  have h0 : 0 ≤ discrepancy I (X (k + 1) o) := Real.iSup_nonneg fun _ ↦ abs_nonneg _
  rw [Real.dist_0_eq_abs, abs_of_nonneg h0]
  linarith

end LinearStatistics
