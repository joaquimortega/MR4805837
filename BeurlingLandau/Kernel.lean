/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Basics
public import BeurlingLandau.Multiplier
public import BeurlingLandau.Summation

/-!
# The kernel estimates from finite propagation speed

**Lemma 1** and its Lipschitz version for a complete spectral system, from three facts: finite
propagation speed of `cos (t √Δ)`, the bound `|f(x)|² ≤ C L^m ‖f‖²` and the bound
`|f(x) - f(y)|² ≤ C L^{m+2} d(x, y)² ‖f‖²` for `f ∈ E_L`.

## Implementation notes

The bound on the coefficients of the normalised indicator of a small ball is proved by testing
against functions of `E_Λ`, not by Jensen's inequality. In both kernel estimates the times are cut
at `|t| = L d(z, w) / c - 5 - 2 / c`, for radii of the balls `1 / n` with `n ≥ 4 L / c`; no separate
case is needed for small `L d(z, w)`.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

namespace SpectralSystem

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (S : SpectralSystem M μ)

/-- The functions `φ_i` are a basis of `L²(μ)`: Parseval's identity holds. -/
def IsComplete : Prop := ∀ f : M → ℝ, MemLp f 2 μ →
    HasSum (fun i ↦ S.coef f i ^ 2) (∫ x, f x ^ 2 ∂μ)

/-- The operators `cos (t √Δ)` have propagation speed at most `c`: if the supports of `f` and `v`
are at distance at least `r > c |t|`, then `⟨cos (t √Δ) f, v⟩ = 0`. -/
def HasPropagation (c : ℝ) : Prop :=
  ∀ f v : M → ℝ, MemLp f 2 μ → MemLp v 2 μ → ∀ t r : ℝ, c * |t| < r →
    (∀ x y, f x ≠ 0 → v y ≠ 0 → r ≤ dist x y) →
      ∑' i, Real.cos (t * S.lam i) * S.coef f i * S.coef v i = 0

/-- `|f(x)|² ≤ C L^m ‖f‖₂²` for `f ∈ E_L`. -/
def HasSupBound (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E L, ∀ x, f x ^ 2 ≤ C * L ^ m * ∫ y, f y ^ 2 ∂μ

/-- `|f(x) - f(y)|² ≤ C L^{m+2} d(x, y)² ‖f‖₂²` for `f ∈ E_L`. -/
def HasLipschitzBound (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E L, ∀ x y,
    (f x - f y) ^ 2 ≤ C * L ^ (m + 2) * dist x y ^ 2 * ∫ z, f z ^ 2 ∂μ

variable {S}

omit [BorelSpace M] in
/-- The functions `φ_i` are in `L²(μ)`. -/
private theorem memLp_φ [OpensMeasurableSpace M] (i : S.ι) : MemLp (S.φ i) 2 μ :=
  (S.continuous_φ i).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The product of an `L²` function with `φ_i` is integrable. -/
private theorem integrable_mul_φ {f : M → ℝ} (hf : MemLp f 2 μ) (i : S.ι) :
    Integrable (fun x ↦ f x * S.φ i x) μ :=
  hf.integrable_mul (memLp_φ i)

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- The coefficients of almost everywhere equal functions agree. -/
private theorem coef_congr {f g : M → ℝ} (h : f =ᵐ[μ] g) (i : S.ι) : S.coef f i = S.coef g i :=
  integral_congr_ae (h.mono fun x hx ↦ by simp only [hx])

/-- The coefficients are additive for differences in `L²`. -/
private theorem coef_sub {f g : M → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (i : S.ι) :
    S.coef (f - g) i = S.coef f i - S.coef g i := by
  unfold coef
  rw [← integral_sub (integrable_mul_φ hf i) (integrable_mul_φ hg i)]
  simp only [Pi.sub_apply, sub_mul]

/-- Parseval's identity for a scalar product, by polarization. -/
theorem IsComplete.hasSum_mul (h : S.IsComplete) {f v : M → ℝ} (hf : MemLp f 2 μ)
    (hv : MemLp v 2 μ) :
    HasSum (fun i ↦ S.coef f i * S.coef v i) (∫ x, f x * v x ∂μ) := by
  have h1 := h (f + v) (hf.add hv)
  have h2 := h (f - v) (hf.sub hv)
  have hadd : ∀ i, S.coef (f + v) i = S.coef f i + S.coef v i := by
    intro i
    unfold coef
    rw [← integral_add (integrable_mul_φ hf i) (integrable_mul_φ hv i)]
    simp only [Pi.add_apply, add_mul]
  have h3 := (h1.sub h2).div_const 4
  have e1 : (fun i ↦ (S.coef (f + v) i ^ 2 - S.coef (f - v) i ^ 2) / 4)
      = fun i ↦ S.coef f i * S.coef v i := by
    funext i
    rw [hadd, coef_sub hf hv]
    ring
  have e2 : ((∫ x, (f + v) x ^ 2 ∂μ) - ∫ x, (f - v) x ^ 2 ∂μ) / 4 = ∫ x, f x * v x ∂μ := by
    rw [← integral_sub (hf.add hv).integrable_sq (hf.sub hv).integrable_sq,
      ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rwa [e1, e2] at h3

/-- Riesz–Fischer: a bounded multiplier acts on `L²(μ)`. -/
theorem IsComplete.exists_multiplier (h : S.IsComplete) {f : M → ℝ} (hf : MemLp f 2 μ) {a : S.ι → ℝ}
    {A : ℝ} (ha : ∀ i, |a i| ≤ A) :
    ∃ U : M → ℝ, MemLp U 2 μ ∧ ∀ i, S.coef U i = a i * S.coef f i := by
  set e : S.ι → Lp ℝ 2 μ := fun i ↦ (memLp_φ i).toLp (S.φ i) with he
  have hinner : ∀ (U : Lp ℝ 2 μ) (i : S.ι), inner ℝ (e i) U = S.coef U i := by
    intro U i
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_φ (S := S) i).coeFn_toLp] with x hx
    simp only [he, hx, RCLike.inner_apply, conj_trivial]
  have horth : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hinner]
    have : S.coef (e j) i = ∫ x, S.φ j x * S.φ i x ∂μ :=
      coef_congr (memLp_φ (S := S) j).coeFn_toLp i
    rw [this, S.integral_mul]
    by_cases hij : i = j
    · subst hij; simp only [ite_true]
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]
  have hsq : Summable fun i ↦ ‖a i * S.coef f i‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun i ↦ sq_nonneg _) (fun i ↦ ?_)
      ((h f hf).summable.mul_left (A ^ 2))
    rw [Real.norm_eq_abs, sq_abs, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
  have hs : Summable fun i ↦ (a i * S.coef f i) • e i := by
    have := (horth.orthogonalFamily.summable_iff_norm_sq_summable
      (fun i ↦ a i * S.coef f i)).2 hsq
    simpa only [LinearIsometry.toSpanSingleton_apply] using this
  set U : Lp ℝ 2 μ := ∑' i, (a i * S.coef f i) • e i with hU
  refine ⟨U, Lp.memLp U, fun j ↦ ?_⟩
  rw [← hinner]
  have h1 := (hs.hasSum.mapL (innerSL ℝ (e j)))
  simp only [innerSL_apply_apply, inner_smul_right] at h1
  rw [← hU] at h1
  refine h1.unique ?_
  have h2 : ∀ i, i ≠ j → a i * S.coef f i * inner ℝ (e j) (e i) = 0 := by
    intro i hij
    rw [horth.inner_eq_zero (Ne.symm hij), mul_zero]
  have h3 := hasSum_single j h2
  rwa [real_inner_self_eq_norm_sq, horth.norm_eq_one, one_pow, mul_one] at h3

/-- The sup bound gives `K_L(z, z) ≤ C L^m`. -/
theorem HasSupBound.diag_le {m : ℕ} (h : S.HasSupBound m) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ z, S.K L z z ≤ C * L ^ m := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨C, hC, fun L hL z ↦ ?_⟩
  have h1 := hb L hL _ (S.K_mem_E L z) z
  rw [S.integral_K_sq] at h1
  have h0 : 0 ≤ S.K L z z := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hCL : 0 ≤ C * L ^ m := mul_nonneg hC.le (pow_nonneg (by linarith) _)
  rcases h0.eq_or_lt with h2 | h2
  · rwa [← h2]
  · rw [sq] at h1
    exact le_of_mul_le_mul_right h1 h2

/-- If `f ↦ ⟨f, w⟩` is bounded by `D ‖f‖₂` on `E_Λ`, the coefficients of `w` below `Λ` have square
sum at most `D²`. -/
private theorem sum_coef_sq_le {w : M → ℝ} (hw : MemLp w 2 μ) {Λ D : ℝ}
    (h : ∀ f ∈ S.E Λ, |∫ x, f x * w x ∂μ| ≤ D * Real.sqrt (∫ x, f x ^ 2 ∂μ))
    {F : Finset S.ι} (hF : ∀ i ∈ F, S.lam i ≤ Λ) : ∑ i ∈ F, S.coef w i ^ 2 ≤ D ^ 2 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (s := F) (t := S.idx Λ)
    (fun i hi ↦ (S.mem_idx).2 (hF i hi)) fun i _ _ ↦ sq_nonneg _).trans ?_
  set f : M → ℝ := fun z ↦ ∑ j ∈ S.idx Λ, S.coef w j * S.φ j z with hf
  set T : ℝ := ∑ i ∈ S.idx Λ, S.coef w i ^ 2
  have hfE : f ∈ S.E Λ := S.sum_mem_E _
  have h1 : ∫ x, f x * w x ∂μ = T := by
    have : ∀ x, f x * w x = ∑ j ∈ S.idx Λ, S.coef w j * (w x * S.φ j x) := by
      intro x
      rw [hf, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [this]
    rw [integral_finsetSum _ fun j _ ↦ (integrable_mul_φ hw j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, sq]
    rfl
  have h2 : ∫ x, f x ^ 2 ∂μ = T := by
    rw [S.integral_sq_eq_sum hfE]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hf, S.coef_sum, ite_eq_left ((S.mem_idx).1 hj)]
  have h3 := h f hfE
  rw [h1, h2] at h3
  have h4 : 0 ≤ T := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [abs_of_nonneg h4] at h3
  have h5 := Real.sq_sqrt h4
  have h6 := Real.sqrt_nonneg T
  rcases h6.eq_or_lt with h7 | h7
  · rw [← h5, ← h7, zero_pow two_ne_zero]
    exact sq_nonneg D
  · have h8 : Real.sqrt T ≤ D := by
      refine le_of_mul_le_mul_right ?_ h7
      rw [← sq, h5]
      exact h3
    rw [← h5]
    exact pow_le_pow_left₀ h6 h8 2

/-- The normalised indicator function of the ball `B(z, r)`. -/
private noncomputable def bump (μ : Measure M) (z : M) (r : ℝ) : M → ℝ :=
  (Metric.ball z r).indicator fun _ ↦ (μ.real (Metric.ball z r))⁻¹

omit [CompactSpace M] in
/-- The normalised indicator of a ball is in `L²(μ)`. -/
private theorem memLp_bump (z : M) (r : ℝ) : MemLp (bump μ z r) 2 μ :=
  memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet _ (Or.inr (measure_ne_top _ _))

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- The normalised indicator of `B(z, r)` vanishes outside the ball. -/
private theorem bump_support {z x : M} {r : ℝ} (h : bump μ z r x ≠ 0) : dist z x < r := by
  have := Set.mem_of_indicator_ne_zero h
  rwa [Metric.mem_ball'] at this

omit [CompactSpace M] [IsFiniteMeasure μ] in
/-- The pairing with the normalised indicator of a ball is the average over the ball. -/
private theorem integral_mul_bump (f : M → ℝ) (z : M) (r : ℝ) :
    ∫ x, f x * bump μ z r x ∂μ = ⨍ x in Metric.ball z r, f x ∂μ := by
  have : (fun x ↦ f x * bump μ z r x)
      = (Metric.ball z r).indicator fun x ↦ (μ.real (Metric.ball z r))⁻¹ * f x := by
    funext x
    by_cases hx : x ∈ Metric.ball z r
    · simp only [bump, Set.indicator_of_mem hx, mul_comm]
    · simp only [bump, Set.indicator_of_notMem hx, mul_zero]
  rw [this, integral_indicator Metric.isOpen_ball.measurableSet, integral_const_mul,
    setAverage_eq, smul_eq_mul]

variable [μ.IsOpenPosMeasure]

omit [CompactSpace M] [BorelSpace M] in
/-- Balls have positive measure. -/
private theorem measureReal_ball_pos (z : M) {r : ℝ} (hr : 0 < r) :
    0 < μ.real (Metric.ball z r) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos μ z hr).ne' (measure_ne_top _ _)

/-- The average over a ball of a continuous function is as close to `a` as the function is on the
ball. -/
private theorem abs_average_sub_le {f : M → ℝ} (hf : Continuous f) (z : M) {r : ℝ} (hr : 0 < r)
    {a D : ℝ} (h : ∀ x ∈ Metric.ball z r, |f x - a| ≤ D) :
    |(⨍ x in Metric.ball z r, f x ∂μ) - a| ≤ D := by
  have hpos := measureReal_ball_pos (μ := μ) z hr
  have hint : IntegrableOn f (Metric.ball z r) μ :=
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  have e : (⨍ x in Metric.ball z r, f x ∂μ) - a
      = (μ.real (Metric.ball z r))⁻¹ * ∫ x in Metric.ball z r, (f x - a) ∂μ := by
    rw [integral_sub hint (integrableOn_const (measure_ne_top _ _)), setIntegral_const,
      setAverage_eq, smul_eq_mul, smul_eq_mul]
    field_simp
  have h1 : ‖∫ x in Metric.ball z r, (f x - a) ∂μ‖ ≤ D * μ.real (Metric.ball z r) :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun x hx ↦ h x hx
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hpos), inv_mul_le_iff₀ hpos, mul_comm _ D]
  exact h1

/-- The coefficients of the normalised indicators of small balls tend to the values of `φ_i`. -/
private theorem tendsto_coef_bump (z : M) (i : S.ι) :
    Tendsto (fun n : ℕ ↦ S.coef (bump μ z (1 / n)) i) atTop (𝓝 (S.φ i z)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 (S.continuous_φ i) z (ε / 2) (half_pos hε)
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hδ
  refine ⟨n₀ + 1, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hnδ : 1 / (n : ℝ) < δ := by
    refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) hn₀
    exact_mod_cast hn
  have e : S.coef (bump μ z (1 / n)) i = ⨍ x in Metric.ball z (1 / n), S.φ i x ∂μ := by
    rw [← integral_mul_bump]
    unfold coef
    simp only [mul_comm]
  rw [e, Real.dist_eq]
  refine lt_of_le_of_lt (abs_average_sub_le (S.continuous_φ i) z (by positivity)
    (D := ε / 2) fun x hx ↦ ?_) (half_lt_self hε)
  have := h x ((Metric.mem_ball.1 hx).trans hnδ)
  rw [Real.dist_eq] at this
  exact this.le

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The support of a difference of functions supported in balls with near centres. -/
private theorem dist_lt_of_sub_ne_zero {X X' : M → ℝ} {z z' : M} {ρ d : ℝ}
    (h : ∀ x, X x ≠ 0 → dist z x < ρ) (h' : ∀ x, X' x ≠ 0 → dist z' x < ρ) (hd : 0 ≤ d)
    (hz : dist z z' ≤ d) (x : M) (hx : (X - X') x ≠ 0) : dist z x < ρ + d := by
  by_cases h0 : X x = 0
  · have h1 := h' x fun h1 ↦ hx (by rw [Pi.sub_apply, h0, h1, sub_zero])
    linarith [dist_triangle z z' x]
  · linarith [h x h0]

/-- The kernel of a multiplier is the limit of the pairings of normalised indicators. -/
private theorem tendsto_sum_coef_bump (H : ℝ → ℝ) (L : ℝ) (z w : M) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ S.idx L, H (S.lam i / L) *
      S.coef (bump μ z (1 / n)) i * S.coef (bump μ w (1 / n)) i) atTop
      (𝓝 (S.kernel H L z w)) :=
  tendsto_finsetSum _ fun i _ ↦
    ((tendsto_coef_bump z i).const_mul _).mul (tendsto_coef_bump w i)

/-- The coefficients of a normalised indicator below `Λ` have square sum at most `C Λ^m`. -/
private theorem sum_coef_bump_le {m : ℕ} {C : ℝ} (hC : 0 < C)
    (hsup : ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E L, ∀ x, f x ^ 2 ≤ C * L ^ m * ∫ y, f y ^ 2 ∂μ)
    (z : M) {r : ℝ} (hr : 0 < r) {Λ : ℝ} (hΛ : 1 ≤ Λ) {F : Finset S.ι} (hF : ∀ i ∈ F, S.lam i ≤ Λ) :
    ∑ i ∈ F, S.coef (bump μ z r) i ^ 2 ≤ C * Λ ^ m := by
  have h0 : 0 ≤ C * Λ ^ m := mul_nonneg hC.le (pow_nonneg (by linarith) _)
  refine (sum_coef_sq_le (memLp_bump z r) (fun f hf ↦ ?_)
    hF).trans_eq (Real.sq_sqrt h0)
  rw [integral_mul_bump, ← Real.sqrt_mul h0]
  have := abs_average_sub_le (μ := μ) (S.continuous_of_mem_E hf) z hr (a := 0)
    (D := Real.sqrt (C * Λ ^ m * ∫ y, f y ^ 2 ∂μ)) fun x _ ↦ by
    rw [sub_zero]
    exact Real.abs_le_sqrt (hsup Λ hΛ f hf x)
  rwa [sub_zero] at this

/-- The same for the difference of two normalised indicators, with the Lipschitz bound. -/
private theorem sum_coef_bump_sub_le {m : ℕ} {C : ℝ} (hC : 0 < C)
    (hlip : ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E L, ∀ x y,
      (f x - f y) ^ 2 ≤ C * L ^ (m + 2) * dist x y ^ 2 * ∫ z, f z ^ 2 ∂μ)
    (z z' : M) {r : ℝ} (hr : 0 < r) {Λ : ℝ} (hΛ : 1 ≤ Λ) {F : Finset S.ι}
    (hF : ∀ i ∈ F, S.lam i ≤ Λ) :
    ∑ i ∈ F, S.coef (bump μ z r - bump μ z' r) i ^ 2
      ≤ C * Λ ^ (m + 2) * (dist z z' + 2 * r) ^ 2 := by
  set δ : ℝ := dist z z' + 2 * r
  have h0 : 0 ≤ C * Λ ^ (m + 2) := mul_nonneg hC.le (pow_nonneg (by linarith) _)
  have h0' : 0 ≤ C * Λ ^ (m + 2) * δ ^ 2 := mul_nonneg h0 (sq_nonneg _)
  refine (sum_coef_sq_le ((memLp_bump z r).sub (memLp_bump z' r))
    (fun f hf ↦ ?_) hF).trans_eq (Real.sq_sqrt h0')
  have hfc := S.continuous_of_mem_E hf
  have hf2 : MemLp f 2 μ := hfc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : ∀ y, Integrable (fun x ↦ f x * bump μ y r x) μ :=
    fun y ↦ hf2.integrable_mul (memLp_bump y r)
  have e : ∫ x, f x * (bump μ z r - bump μ z' r) x ∂μ
      = (⨍ x in Metric.ball z r, f x ∂μ) - ⨍ x in Metric.ball z' r, f x ∂μ := by
    rw [← integral_mul_bump, ← integral_mul_bump, ← integral_sub (hi z) (hi z')]
    simp only [Pi.sub_apply, mul_sub]
  rw [e, ← Real.sqrt_mul h0']
  set D : ℝ := Real.sqrt (C * Λ ^ (m + 2) * δ ^ 2 * ∫ y, f y ^ 2 ∂μ)
  have hI : 0 ≤ ∫ y, f y ^ 2 ∂μ := integral_nonneg fun y ↦ sq_nonneg _
  have hxy : ∀ x ∈ Metric.ball z r, ∀ y ∈ Metric.ball z' r, |f x - f y| ≤ D := by
    intro x hx y hy
    refine Real.abs_le_sqrt ((hlip Λ hΛ f hf x y).trans ?_)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ h0) hI
    refine pow_le_pow_left₀ dist_nonneg ?_ 2
    have h1 := dist_triangle4 x z z' y
    rw [Metric.mem_ball] at hx
    rw [Metric.mem_ball'] at hy
    linarith
  refine abs_average_sub_le hfc z hr fun x hx ↦ ?_
  rw [abs_sub_comm]
  exact abs_average_sub_le hfc z' hr fun y hy ↦ by
    rw [abs_sub_comm]
    exact hxy x hx y hy

/-- Exchange of a sum and an integral against cosines. -/
private theorem tsum_mul_integral_cos {ι : Type*} {p x : ι → ℝ} (hp : Summable fun i ↦ |p i|)
    {g : ℝ → ℝ} (hg : Integrable g) :
    ∑' i, p i * ∫ t, g t * Real.cos (t * x i) = ∫ t, g t * ∑' i, Real.cos (t * x i) * p i := by
  have hsupp : (Function.support p).Countable := by
    have e : Function.support (fun i ↦ |p i|) = Function.support p := by
      ext i
      simp only [Function.mem_support, ne_eq, abs_eq_zero]
    exact e ▸ hp.countable_support
  have := hsupp.to_subtype
  have h1 : ∑' i : Function.support p, p i * ∫ t, g t * Real.cos (t * x i)
      = ∑' i, p i * ∫ t, g t * Real.cos (t * x i) :=
    tsum_subtype_eq_of_support_subset (f := fun i ↦ p i * ∫ t, g t * Real.cos (t * x i))
      (Function.support_mul_subset_left _ _)
  have h2 : ∀ t : ℝ, ∑' i : Function.support p, Real.cos (t * x i) * p i
      = ∑' i, Real.cos (t * x i) * p i := fun t ↦
    tsum_subtype_eq_of_support_subset (f := fun i ↦ Real.cos (t * x i) * p i)
      (Function.support_mul_subset_right _ _)
  rw [← h1]
  simp only [← h2, ← tsum_mul_left, ← integral_const_mul]
  have hb : ∀ (i : Function.support p) (t : ℝ),
      ‖g t * (Real.cos (t * x i) * p i)‖ ≤ ‖g t‖ * |p i| := by
    intro i t
    rw [norm_mul, norm_mul, Real.norm_eq_abs (Real.cos _), Real.norm_eq_abs (p i)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)) (norm_nonneg _)
  have hi : ∀ i : Function.support p,
      Integrable (fun t ↦ g t * (Real.cos (t * x i) * p i)) := by
    intro i
    refine Integrable.mono' (hg.norm.mul_const |p i|)
      (hg.aestronglyMeasurable.mul (by fun_prop)) (Eventually.of_forall (hb i))
  rw [← integral_tsum_of_summable_integral_norm hi]
  · refine tsum_congr fun i ↦ ?_
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    ring
  · refine Summable.of_nonneg_of_le (fun i ↦ integral_nonneg fun t ↦ norm_nonneg _) (fun i ↦ ?_)
      ((hp.comp_injective Subtype.val_injective).mul_left (∫ t, ‖g t‖))
    rw [Function.comp_apply, ← integral_mul_const]
    exact integral_mono (hi i).norm (hg.norm.mul_const _) (hb i)

omit [μ.IsOpenPosMeasure] in
/-- The smoothed average `Φ(√Δ / L) u_r^z`, supported in a small ball around `z`. -/
private theorem exists_smoothed {c : ℝ} (hc : 0 < c) (hcomp : S.IsComplete)
    (hprop : S.HasPropagation c) {η Φ : ℝ → ℝ} (hΦ : IsLocalizer η Φ) {L : ℝ} (hL : 0 < L)
    (z : M) {r : ℝ} (hr : 0 < r) :
    ∃ X : M → ℝ, MemLp X 2 μ ∧ (∀ i, S.coef X i = Φ (S.lam i / L) * S.coef (bump μ z r) i) ∧
      ∀ x, X x ≠ 0 → dist z x < 2 * c / L + 2 * r := by
  obtain ⟨A, -, hΦb⟩ := hΦ.decay 0
  have hΦb' : ∀ i, |Φ (S.lam i / L)| ≤ A := fun i ↦ by
    have := hΦb (S.lam i / L)
    rwa [pow_zero, div_one] at this
  set u : M → ℝ := bump μ z r
  have huL : MemLp u 2 μ := memLp_bump z r
  obtain ⟨U, hU, hUc⟩ := hcomp.exists_multiplier huL hΦb'
  set ρ : ℝ := 2 * c / L + 2 * r
  set B : Set M := Metric.ball z ρ with hB
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  set v : M → ℝ := Bᶜ.indicator U with hv
  have hvL : MemLp v 2 μ := hU.indicator hBm.compl.nullMeasurableSet
  have hηi : Integrable η := by
    refine hΦ.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht ↦ hΦ.eq_zero t ?_)
    by_contra hlt
    exact ht (abs_le.1 (not_le.1 hlt).le)
  set p : S.ι → ℝ := fun i ↦ S.coef u i * S.coef v i with hp
  have hps : Summable fun i ↦ |p i| := (hcomp.hasSum_mul huL hvL).summable.abs
  have hzero : ∫ x, U x * v x ∂μ = 0 := by
    rw [← (hcomp.hasSum_mul hU hvL).tsum_eq]
    have e : ∀ i, S.coef U i * S.coef v i = p i * ∫ t, η t * Real.cos (t * (S.lam i / L)) := by
      intro i
      rw [← hΦ.eq_integral, hUc, hp]
      ring
    simp only [e]
    rw [tsum_mul_integral_cos hps hηi]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_)
    rcases le_or_gt 1 |t| with ht | ht
    · simp only [hΦ.eq_zero t ht, zero_mul, Pi.zero_apply]
    have hρr : c * |t / L| < ρ - r := by
      rw [abs_div, abs_of_pos hL]
      have h1 : c * (|t| / L) ≤ c / L := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hc.le ht.le) hL.le
      have h2 : c / L < 2 * c / L := div_lt_div_of_pos_right (by linarith) hL
      linarith
    have h0 := hprop u v huL hvL (t / L) (ρ - r) hρr fun x y hx hy ↦ by
      have h1 := bump_support hx
      have h2 : y ∈ Bᶜ := Set.mem_of_indicator_ne_zero hy
      rw [Set.mem_compl_iff, hB, Metric.mem_ball', not_lt] at h2
      have h3 := dist_triangle z x y
      linarith
    have e2 : ∑' i, Real.cos (t * (S.lam i / L)) * p i = 0 := by
      rw [← h0]
      refine tsum_congr fun i ↦ ?_
      rw [hp, div_mul_eq_mul_div, mul_div_assoc', mul_assoc]
    simp only [e2, mul_zero, Pi.zero_apply]
  have hae : ∀ᵐ x ∂μ, x ∉ B → U x = 0 := by
    have e : (fun x ↦ U x * v x) = fun x ↦ v x ^ 2 := by
      funext x
      by_cases hx : x ∈ Bᶜ
      · simp only [hv, Set.indicator_of_mem hx, sq]
      · simp only [hv, Set.indicator_of_notMem hx, mul_zero, zero_pow two_ne_zero]
    rw [e, integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (v x)) hvL.integrable_sq] at hzero
    filter_upwards [hzero] with x hx hxB
    have : v x = 0 := pow_eq_zero_iff two_ne_zero |>.1 hx
    rwa [hv, Set.indicator_of_mem (show x ∈ Bᶜ from hxB)] at this
  have haeq : B.indicator U =ᵐ[μ] U := by
    filter_upwards [hae] with x hx
    by_cases h : x ∈ B
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, hx h]
  refine ⟨B.indicator U, hU.indicator hBm.nullMeasurableSet, fun i ↦ ?_, fun x hx ↦ ?_⟩
  · rw [coef_congr haeq, hUc]
  · have := Set.mem_of_indicator_ne_zero hx
    rwa [hB, Metric.mem_ball'] at this

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] in
/-- The norm of a function whose coefficients are those of `w` damped by `Φ(λ_i / L)`. -/
private theorem exists_norm_bound (hcomp : S.IsComplete) {η Φ : ℝ → ℝ} (hΦ : IsLocalizer η Φ)
    (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L B : ℝ), 1 ≤ L → 0 ≤ B → ∀ (w X : M → ℝ), MemLp X 2 μ →
      (∀ i, S.coef X i = Φ (S.lam i / L) * S.coef w i) →
      (∀ Λ : ℝ, 1 ≤ Λ → ∀ F : Finset S.ι, (∀ i ∈ F, S.lam i ≤ Λ) →
        ∑ i ∈ F, S.coef w i ^ 2 ≤ B * Λ ^ p) →
      ∫ x, X x ^ 2 ∂μ ≤ C * B * L ^ p := by
  obtain ⟨C₁, hC₁, hsw⟩ := exists_sum_weight_le p
  obtain ⟨A, hA, hΦb⟩ := hΦ.decay (p + 2)
  refine ⟨C₁ * A ^ 2, mul_pos hC₁ (pow_pos hA _), fun L B hL hB w X hX hXc hw ↦ ?_⟩
  have hW : ∀ t : ℝ, 0 ≤ t → 0 ≤ Φ t ^ 2 ∧ Φ t ^ 2 ≤ A ^ 2 / (1 + t) ^ (p + 2) := by
    intro t ht
    refine ⟨sq_nonneg _, ?_⟩
    have h1 := hΦb t
    rw [abs_of_nonneg ht] at h1
    have h2 : (1 : ℝ) ≤ (1 + t) ^ (p + 2) := one_le_pow₀ (by linarith)
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, div_pow] at h3
    refine h3.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_)
    exact le_self_pow₀ h2 two_ne_zero
  rw [← (hcomp X hX).tsum_eq]
  refine (hcomp X hX).summable.tsum_le_of_sum_le fun F ↦ ?_
  have h1 := hsw S.lam (fun i ↦ S.coef w i ^ 2) (A ^ 2) B (fun t ↦ Φ t ^ 2) S.lam_nonneg
    (fun i ↦ sq_nonneg _) (sq_nonneg _) hB hw hW L hL 0 le_rfl F fun i _ ↦ by
      rw [zero_mul]; exact S.lam_nonneg i
  rw [add_zero, div_one] at h1
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) h1
  rw [hXc, mul_pow]

omit [μ.IsOpenPosMeasure] in
/-- The core estimate: the sum `∑ G(λ_i / L) c_i(X) c_i(Y)` for functions `X`, `Y` supported near
`z` and `w` only sees the large times of the Fourier representation of `G`. -/
private theorem abs_tsum_le {c : ℝ} (hc : 0 < c) (hcomp : S.IsComplete)
    (hprop : S.HasPropagation c) {g G : ℝ → ℝ} (hg : Integrable g)
    (hG : ∀ x, G x = ∫ t, g t * Real.cos (t * x)) {L : ℝ} (hL : 0 < L) {z w : M} {X Y : M → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) {ρ₁ ρ₂ : ℝ} (hXs : ∀ x, X x ≠ 0 → dist z x < ρ₁)
    (hYs : ∀ y, Y y ≠ 0 → dist w y < ρ₂) {P α : ℝ} (hα : 0 < α)
    (hXn : ∫ x, X x ^ 2 ∂μ ≤ P * α ^ 2) (hYn : ∫ x, Y x ^ 2 ∂μ ≤ P) {T : ℝ}
    (hT : c * T / L ≤ dist z w - ρ₁ - ρ₂) :
    |∑' i, G (S.lam i / L) * (S.coef X i * S.coef Y i)|
      ≤ P * α * ∫ t in {t | T ≤ |t|}, |g t| := by
  set p : S.ι → ℝ := fun i ↦ S.coef X i * S.coef Y i with hp
  have hps : Summable fun i ↦ |p i| := (hcomp.hasSum_mul hX hY).summable.abs
  have hsum : ∑' i, |p i| ≤ P * α := by
    have h1 := ((hcomp X hX).div_const α).add ((hcomp Y hY).mul_left α)
    have h2 := h1.div_const 2
    have h3 : ∑' i, |p i| ≤ ((∫ x, X x ^ 2 ∂μ) / α + α * ∫ x, Y x ^ 2 ∂μ) / 2 := by
      refine hasSum_le (fun i ↦ ?_) hps.hasSum h2
      have h4 : 0 ≤ (|S.coef X i| - α * |S.coef Y i|) ^ 2 / α := div_nonneg (sq_nonneg _) hα.le
      have h5 : (|S.coef X i| - α * |S.coef Y i|) ^ 2 / α
          = S.coef X i ^ 2 / α + α * S.coef Y i ^ 2 - 2 * (|S.coef X i| * |S.coef Y i|) := by
        rw [← sq_abs (S.coef X i), ← sq_abs (S.coef Y i)]
        field_simp
        ring
      rw [hp, abs_mul]
      linarith
    refine h3.trans ?_
    have h6 : (∫ x, X x ^ 2 ∂μ) / α ≤ P * α := by
      rw [div_le_iff₀ hα]
      linarith [show P * α * α = P * α ^ 2 by ring]
    have h7 := mul_le_mul_of_nonneg_left hYn hα.le
    linarith [mul_comm P α]
  have e : ∑' i, G (S.lam i / L) * p i = ∫ t, g t * ∑' i, Real.cos (t * (S.lam i / L)) * p i := by
    rw [← tsum_mul_integral_cos hps hg]
    exact tsum_congr fun i ↦ by rw [hG, mul_comm]
  set s : Set ℝ := {t | T ≤ |t|}
  have hsm : MeasurableSet s := measurableSet_le measurable_const continuous_abs.measurable
  have hb : ‖∫ t, g t * ∑' i, Real.cos (t * (S.lam i / L)) * p i‖
      ≤ ∫ t, s.indicator (fun t ↦ P * α * |g t|) t := by
    refine norm_integral_le_of_norm_le ((hg.abs.const_mul _).indicator hsm)
      (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ s
    · rw [Set.indicator_of_mem ht, norm_mul, Real.norm_eq_abs, mul_comm (P * α)]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hsum) (abs_nonneg _)
      refine tsum_of_norm_bounded hps.hasSum fun i ↦ ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    · rw [Set.indicator_of_notMem ht]
      have ht' : |t| < T := not_le.1 ht
      have hr : c * |t / L| < dist z w - ρ₁ - ρ₂ := by
        refine lt_of_lt_of_le ?_ hT
        rw [abs_div, abs_of_pos hL, mul_div_assoc']
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ht' hc) hL
      have h0 := hprop X Y hX hY (t / L) _ hr fun x y hx hy ↦ by
        have h1 := hXs x hx
        have h2 := hYs y hy
        have h3 := dist_triangle4 z x y w
        rw [dist_comm y w] at h3
        linarith
      have e2 : ∑' i, Real.cos (t * (S.lam i / L)) * p i = 0 := by
        rw [← h0]
        refine tsum_congr fun i ↦ ?_
        rw [hp, div_mul_eq_mul_div, mul_div_assoc', mul_assoc]
      rw [e2, mul_zero, norm_zero]
  rw [e, ← Real.norm_eq_abs]
  refine hb.trans_eq ?_
  rw [integral_indicator hsm, integral_const_mul]

/-- A continuous function with `|g t| ≤ C (1 + |t|)⁻²` is integrable. -/
private theorem integrable_of_decay {g : ℝ → ℝ} (hgc : Continuous g)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ t, |g t| ≤ C / (1 + |t|) ^ 2) : Integrable g := by
  obtain ⟨C, -, h⟩ := h
  have h2 : Integrable fun t : ℝ ↦ (1 + ‖t‖) ^ (-(2 : ℝ)) := integrable_one_add_norm (by simp)
  refine Integrable.mono' (h2.const_mul C) hgc.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv, Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact h t

/-- The tails of an integrable function with fast decay. -/
private theorem exists_tail {g : ℝ → ℝ} (hg : Integrable g) {N : ℕ} {C : ℝ} (hC : 0 < C)
    (hgd : ∀ t, |g t| ≤ C / (1 + |t|) ^ (N + 2)) :
    ∃ J : ℝ, 0 < J ∧ ∀ T : ℝ, ∫ t in {t | T ≤ |t|}, |g t| ≤ J / (1 + max T 0) ^ N := by
  set w : ℝ → ℝ := fun t ↦ (1 + ‖t‖) ^ (-(2 : ℝ)) with hw
  have hwi : Integrable w := integrable_one_add_norm (by simp)
  have hw0 : ∀ t, 0 ≤ w t := fun t ↦ Real.rpow_nonneg (by positivity) _
  have : 0 ≤ ∫ t, w t := integral_nonneg hw0
  refine ⟨C * (∫ t, w t) + 1, by positivity, fun T ↦ ?_⟩
  set s : Set ℝ := {t | T ≤ |t|}
  have hsm : MeasurableSet s := measurableSet_le measurable_const continuous_abs.measurable
  set K : ℝ := C / (1 + max T 0) ^ N with hK
  have hm : 0 < 1 + max T 0 := by positivity
  have hK0 : 0 ≤ K := div_nonneg hC.le (pow_nonneg hm.le _)
  have h1 : ∫ t in s, |g t| ≤ ∫ t in s, K * w t := by
    refine setIntegral_mono_on hg.abs.integrableOn (hwi.const_mul _).integrableOn hsm
      fun t ht ↦ ?_
    have ht' : max T 0 ≤ |t| := max_le ht (abs_nonneg _)
    have e : w t = ((1 + |t|) ^ 2)⁻¹ := by
      simp only [hw, Real.norm_eq_abs]
      rw [Real.rpow_neg (by positivity), Real.rpow_two]
    refine (hgd t).trans ?_
    rw [e, hK, pow_add, div_mul_eq_div_div, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (sq_nonneg _))
    exact div_le_div_of_nonneg_left hC.le (pow_pos hm _)
      (pow_le_pow_left₀ hm.le (by linarith) _)
  have h2 : ∫ t in s, K * w t ≤ K * ∫ t, w t := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hwi (Eventually.of_forall hw0)) hK0
  refine (h1.trans h2).trans ?_
  rw [hK, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg hm.le _)

/-- The Fourier representation of a multiplier, with the decay of its tails. -/
private theorem exists_fourier_tail {H : ℝ → ℝ} (hH : IsMultiplier H) (N : ℕ) :
    ∃ η Φ g : ℝ → ℝ, ∃ J : ℝ, IsLocalizer η Φ ∧ Integrable g ∧
      (∀ x, H x = Φ x ^ 2 * ∫ t, g t * Real.cos (t * x)) ∧ 0 < J ∧
      ∀ T : ℝ, ∫ t in {t | T ≤ |t|}, |g t| ≤ J / (1 + max T 0) ^ N := by
  obtain ⟨η, Φ, hΦ⟩ := exists_isLocalizer
  obtain ⟨g, hgc, hgd, hHg⟩ := hH.exists_fourier hΦ
  obtain ⟨Cg, hCg, hg2⟩ := hgd (N + 2)
  have hgi : Integrable g := integrable_of_decay hgc (hgd 2)
  obtain ⟨J, hJ, htail⟩ := exists_tail hgi hCg hg2
  exact ⟨η, Φ, g, J, hΦ, hgi, hHg, hJ, htail⟩

/-- The threshold of times in Lemma 1 and the resulting decay. -/
private theorem one_div_threshold_le {c L d : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (hd : 0 ≤ d) (N : ℕ)
    {J : ℝ} (hJ : 0 ≤ J) :
    J / (1 + max (L * d / c - 5 - 2 / c) 0) ^ N ≤ J * (6 * c + 3) ^ N / (1 + L * d) ^ N := by
  set T : ℝ := L * d / c - 5 - 2 / c with hT
  have hm : 0 < 1 + max T 0 := by positivity
  have h1 : 1 + L * d ≤ (6 * c + 3) * (1 + max T 0) := by
    have e : L * d = c * T + 5 * c + 2 := by
      rw [hT]
      field_simp
      ring
    have h2 : c * T ≤ c * max T 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hc.le
    have h3 : 0 ≤ max T 0 := le_max_right _ _
    nlinarith
  have h4 : 0 ≤ 1 + L * d := by
    have := mul_nonneg hL hd
    linarith
  rw [div_le_div_iff₀ (pow_pos hm _) (pow_pos (by positivity) _), mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h4 h1 _) hJ

/-- For `n ≥ 4 L / c` the radius `1 / n` is at most `c / (4 L)`. -/
private theorem four_div_le {c L n : ℝ} (hc : 0 < c) (hL : 0 < L) (hn : 0 < n)
    (h : 4 * L / c ≤ n) : 4 * (1 / n) ≤ c / L := by
  rw [div_le_iff₀ hc] at h
  rw [mul_one_div, div_le_div_iff₀ hn hL, mul_comm c]
  exact h

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] in
/-- The terms of the kernel of a multiplier with `λ_i > L` vanish. -/
private theorem tsum_kernel {H : ℝ → ℝ} (hH : IsMultiplier H) {L : ℝ} (hL : 0 < L)
    (a b : S.ι → ℝ) :
    ∑' i, H (S.lam i / L) * (a i * b i) = ∑ i ∈ S.idx L, H (S.lam i / L) * a i * b i := by
  rw [tsum_eq_sum (s := S.idx L)]
  · exact Finset.sum_congr rfl fun i _ ↦ by ring
  · intro i hi
    rw [S.mem_idx, not_le] at hi
    have : 1 ≤ |S.lam i / L| := by
      refine le_trans ?_ (le_abs_self _)
      rw [le_div_iff₀ hL, one_mul]
      exact hi.le
    rw [hH.eq_zero _ this, zero_mul]

/-- **Lemma 1.** -/
theorem kernel_decay_of_propagation {c : ℝ} (hc : 0 < c) (hcomp : S.IsComplete)
    (hprop : S.HasPropagation c) {m : ℕ}
    (hsup : S.HasSupBound m) {H : ℝ → ℝ} (hH : IsMultiplier H) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      ∀ z w : M, |S.kernel H L z w| ≤ C * L ^ m / (1 + L * dist z w) ^ N := by
  obtain ⟨η, Φ, g, J, hΦ, hgi, hHg, hJ, htail⟩ := exists_fourier_tail hH N
  obtain ⟨Cs, hCs, hs⟩ := hsup
  obtain ⟨Cn, hCn, hn⟩ := exists_norm_bound (S := S) hcomp hΦ m
  set G : ℝ → ℝ := fun x ↦ ∫ t, g t * Real.cos (t * x)
  refine ⟨Cn * Cs * (J * (6 * c + 3) ^ N), by positivity, fun L hL z w ↦ ?_⟩
  have hL0 : 0 < L := by linarith
  set P : ℝ := Cn * Cs * L ^ m with hP
  have hP0 : 0 ≤ P := mul_nonneg (mul_nonneg hCn.le hCs.le) (pow_nonneg hL0.le _)
  have hlim := tendsto_sum_coef_bump (S := S) (μ := μ) H L z w
  refine le_of_tendsto hlim.abs ?_
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (4 * L / c)
  filter_upwards [eventually_ge_atTop n₀] with n hnn
  have hnL : 4 * L / c ≤ n := hn₀.trans (Nat.cast_le.2 hnn)
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (div_pos (by linarith) hc) hnL
  have hr : (0 : ℝ) < 1 / n := one_div_pos.2 hn0
  have hsm : ∀ y : M, ∃ X : M → ℝ, MemLp X 2 μ ∧
      (∀ i, S.coef X i = Φ (S.lam i / L) * S.coef (bump μ y (1 / n)) i) ∧
      (∀ x, X x ≠ 0 → dist y x < 2 * c / L + 2 * (1 / n)) ∧ ∫ x, X x ^ 2 ∂μ ≤ P := by
    intro y
    obtain ⟨X, hX, hXc, hXs⟩ := exists_smoothed hc hcomp hprop hΦ hL0 y hr
    exact ⟨X, hX, hXc, hXs, hn L Cs hL hCs.le _ X hX hXc fun Λ hΛ F hF ↦
      sum_coef_bump_le hCs hs y hr hΛ hF⟩
  obtain ⟨X, hX, hXc, hXs, hXn⟩ := hsm z
  obtain ⟨Y, hY, hYc, hYs, hYn⟩ := hsm w
  have hT : c * (L * dist z w / c - 5 - 2 / c) / L
      ≤ dist z w - (2 * c / L + 2 * (1 / n)) - (2 * c / L + 2 * (1 / n)) := by
    have h1 := four_div_le hc hL0 hn0 hnL
    have e : c * (L * dist z w / c - 5 - 2 / c) / L
        = dist z w - 5 * (c / L) - 2 / L := by
      field_simp
    have h2 : 0 ≤ 2 / L := div_nonneg zero_le_two hL0.le
    have : 0 ≤ c / L := div_nonneg hc.le hL0.le
    rw [e, mul_div_assoc]
    linarith
  have key := abs_tsum_le (G := G) hc hcomp hprop hgi (fun x ↦ rfl) hL0 hX hY hXs hYs
    (P := P) (α := 1) one_pos (by rwa [one_pow, mul_one]) hYn hT
  have e : ∑' i, G (S.lam i / L) * (S.coef X i * S.coef Y i)
      = ∑ i ∈ S.idx L, H (S.lam i / L) *
        S.coef (bump μ z (1 / n)) i * S.coef (bump μ w (1 / n)) i := by
    rw [← tsum_kernel hH hL0]
    refine tsum_congr fun i ↦ ?_
    rw [hXc, hYc, hHg]
    ring
  rw [e, mul_one] at key
  refine (key.trans (mul_le_mul_of_nonneg_left ((htail _).trans
    (one_div_threshold_le hc hL0.le dist_nonneg N hJ.le)) hP0)).trans_eq ?_
  rw [hP]
  ring

/-- The Lipschitz version of **Lemma 1**. -/
theorem kernel_lipschitz_of_propagation {c : ℝ} (hc : 0 < c) (hcomp : S.IsComplete)
    (hprop : S.HasPropagation c) {m : ℕ} (hsup : S.HasSupBound m) (hlip : S.HasLipschitzBound m)
    {H : ℝ → ℝ} (hH : IsMultiplier H) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ z z' w : M, dist z z' ≤ 1 / L →
      |S.kernel H L z w - S.kernel H L z' w| ≤
        C * L ^ m * (L * dist z z') / (1 + L * dist z w) ^ N := by
  obtain ⟨η, Φ, g, J, hΦ, hgi, hHg, hJ, htail⟩ := exists_fourier_tail hH N
  obtain ⟨Cs, hCs, hs⟩ := hsup
  obtain ⟨Cl, hCl, hl⟩ := hlip
  obtain ⟨Cn, hCn, hn⟩ := exists_norm_bound (S := S) hcomp hΦ m
  obtain ⟨Cn', -, hn'⟩ := exists_norm_bound (S := S) hcomp hΦ (m + 2)
  set G : ℝ → ℝ := fun x ↦ ∫ t, g t * Real.cos (t * x)
  set Q : ℝ := max (Cn * Cs) (Cn' * Cl)
  have hQ0 : 0 < Q := lt_max_of_lt_left (mul_pos hCn hCs)
  refine ⟨Q * (J * (6 * c + 3) ^ N), by positivity, fun L hL z z' w hzz ↦ ?_⟩
  have hL0 : 0 < L := by linarith
  set P : ℝ := Q * L ^ m with hP
  have hP0 : 0 ≤ P := mul_nonneg hQ0.le (pow_nonneg hL0.le _)
  have hlim : Tendsto (fun n : ℕ ↦
      (∑ i ∈ S.idx L, H (S.lam i / L) *
        S.coef (bump μ z (1 / n)) i * S.coef (bump μ w (1 / n)) i)
      - ∑ i ∈ S.idx L, H (S.lam i / L) *
        S.coef (bump μ z' (1 / n)) i * S.coef (bump μ w (1 / n)) i) atTop
      (𝓝 (S.kernel H L z w - S.kernel H L z' w)) :=
    (tendsto_sum_coef_bump H L z w).sub (tendsto_sum_coef_bump H L z' w)
  have hlim2 : Tendsto (fun n : ℕ ↦
      P * (L * (dist z z' + 2 * (1 / n))) * (J * (6 * c + 3) ^ N / (1 + L * dist z w) ^ N))
      atTop (𝓝 (P * (L * (dist z z' + 2 * 0)) *
        (J * (6 * c + 3) ^ N / (1 + L * dist z w) ^ N))) :=
    (((tendsto_one_div_atTop_nhds_zero_nat.const_mul 2).const_add _).const_mul L
      |>.const_mul P).mul_const _
  have hfin : |S.kernel H L z w - S.kernel H L z' w|
      ≤ P * (L * (dist z z' + 2 * 0)) * (J * (6 * c + 3) ^ N / (1 + L * dist z w) ^ N) := by
    refine le_of_tendsto_of_tendsto hlim.abs hlim2 ?_
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (4 * L / c)
    filter_upwards [eventually_ge_atTop n₀] with n hnn
    have hnL : 4 * L / c ≤ n := hn₀.trans (Nat.cast_le.2 hnn)
    have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (div_pos (by linarith) hc) hnL
    have hr : (0 : ℝ) < 1 / n := one_div_pos.2 hn0
    set δ : ℝ := dist z z' + 2 * (1 / n) with hδ
    have hδ0 : 0 < δ := add_pos_of_nonneg_of_pos dist_nonneg (by linarith)
    obtain ⟨X, hX, hXc, hXs⟩ := exists_smoothed hc hcomp hprop hΦ hL0 z hr
    obtain ⟨X', hX', hXc', hXs'⟩ := exists_smoothed hc hcomp hprop hΦ hL0 z' hr
    obtain ⟨Y, hY, hYc, hYs⟩ := exists_smoothed hc hcomp hprop hΦ hL0 w hr
    have hYn : ∫ x, Y x ^ 2 ∂μ ≤ P := by
      refine (hn L Cs hL hCs.le _ Y hY hYc fun Λ hΛ F hF ↦
        sum_coef_bump_le hCs hs w hr hΛ hF).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hL0.le _)
    have hDc : ∀ i, S.coef (X - X') i
        = Φ (S.lam i / L) * S.coef (bump μ z (1 / n) - bump μ z' (1 / n)) i := by
      intro i
      rw [coef_sub hX hX', coef_sub (memLp_bump _ _) (memLp_bump _ _), hXc, hXc', mul_sub]
    have hDn : ∫ x, (X - X') x ^ 2 ∂μ ≤ P * (L * δ) ^ 2 := by
      have h1 := hn' L (Cl * δ ^ 2) hL (mul_nonneg hCl.le (sq_nonneg _)) _ (X - X')
        (hX.sub hX') hDc fun Λ hΛ F hF ↦ by
          refine (sum_coef_bump_sub_le hCl hl z z' hr hΛ hF).trans_eq ?_
          rw [hδ]
          ring
      refine h1.trans ?_
      have e1 : Cn' * (Cl * δ ^ 2) * L ^ (m + 2) = (Cn' * Cl) * (L ^ m * (L * δ) ^ 2) := by ring
      rw [e1, hP, mul_assoc Q]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg (pow_nonneg hL0.le _) (sq_nonneg _))
    have hDs : ∀ x, (X - X') x ≠ 0 → dist z x < 2 * c / L + 2 * (1 / n) + 2 / L :=
      dist_lt_of_sub_ne_zero hXs hXs' (div_pos two_pos hL0).le
        (hzz.trans (div_le_div_of_nonneg_right one_le_two hL0.le))
    have hT : c * (L * dist z w / c - 5 - 2 / c) / L
        ≤ dist z w - (2 * c / L + 2 * (1 / n) + 2 / L) - (2 * c / L + 2 * (1 / n)) := by
      have h1 := four_div_le hc hL0 hn0 hnL
      have e : c * (L * dist z w / c - 5 - 2 / c) / L
          = dist z w - 5 * (c / L) - 2 / L := by
        field_simp
      have : 0 ≤ c / L := div_nonneg hc.le hL0.le
      rw [e, mul_div_assoc]
      linarith
    have key := abs_tsum_le (G := G) hc hcomp hprop hgi (fun x ↦ rfl) hL0 (hX.sub hX') hY hDs hYs
      (P := P) (α := L * δ) (mul_pos hL0 hδ0) hDn hYn hT
    have e : ∑' i, G (S.lam i / L) * (S.coef (X - X') i * S.coef Y i)
        = (∑ i ∈ S.idx L, H (S.lam i / L) *
            S.coef (bump μ z (1 / n)) i * S.coef (bump μ w (1 / n)) i)
          - ∑ i ∈ S.idx L, H (S.lam i / L) *
            S.coef (bump μ z' (1 / n)) i * S.coef (bump μ w (1 / n)) i := by
      rw [← Finset.sum_sub_distrib]
      have : ∑' i, G (S.lam i / L) * (S.coef (X - X') i * S.coef Y i)
          = ∑' i, H (S.lam i / L) *
              (S.coef (bump μ z (1 / n) - bump μ z' (1 / n)) i * S.coef (bump μ w (1 / n)) i) := by
        refine tsum_congr fun i ↦ ?_
        rw [hDc, hYc, hHg]
        ring
      rw [this, tsum_kernel hH hL0]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coef_sub (memLp_bump _ _) (memLp_bump _ _)]
      ring
    rw [e] at key
    exact key.trans (mul_le_mul_of_nonneg_left ((htail _).trans
      (one_div_threshold_le hc hL0.le dist_nonneg N hJ.le)) (mul_nonneg hP0 (mul_pos hL0 hδ0).le))
  refine hfin.trans_eq ?_
  rw [hP]
  ring

end SpectralSystem

end BL
