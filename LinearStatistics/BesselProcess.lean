/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.BesselAsymptotics
public import LinearStatistics.RiemannLebesgue
public import LinearStatistics.Variance
public import LinearStatistics.NormRepresentation
public import LinearStatistics.EssentialBoundary

/-!
# The Bessel process

Proposition 2.12 and Theorem 2.13 of the paper, with the kernel normalized so that it is a
projection.

For the process with kernel `K_L` in `ℝ^d`: `Var (∑ f(x)) / L^{d-1} → (2^{d+1} π²)⁻¹ [f]²_{1/2}`
and `Var (n_A) / (L^{d-1} log L) → C_d H^{d-1}(∂_* A)`, with
`C_d = π^{(d-5)/2} / (2^d Γ((d+1)/2))`.

For Proposition 2.12 there is no splitting into the regions `L |x - y| < 1` and `L |x - y| ≥ 1`
(see item 2.8 of `NOTEBOOK.md`): the bound `|K_L|² |x - y|^{d+1} / L^{d-1} ≤ M` holds everywhere
off the diagonal, so dominated convergence applies on all of `ℝ^d × ℝ^d` to the difference between
this quotient and its oscillating main term, which tends to zero pointwise. The main term is
treated with the Riemann–Lebesgue lemma, and the case `[f]_{1/2} = ∞` by exhaustion of the
complement of the diagonal. For Theorem 2.13 the functions `ϱ_L(t) = K_L(t)² t / (2 C_L)` are
weak radial mollifiers: the condition (a) follows from the same bound, and in the condition (b)
the integral of the oscillating term is bounded by an integration by parts.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal InnerProductSpace
open ProbabilityTheory

namespace LinearStatistics

variable {d : ℕ}

/-- `|K_L(x, y)|² ≤ M L^{d-1} |x - y|^{-(d+1)}` off the diagonal, near and far from it. -/
private lemma exists_norm_besselKernel_sq_le (hd : 1 ≤ d) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : ℝ, 0 < L → ∀ x y : EuclideanSpace ℝ (Fin d), x ≠ y →
      ‖besselKernel d L x y‖ ^ 2 * dist x y ^ (d + 1) / L ^ (d - 1) ≤ M := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_norm_besselKernel_sq_sub_le hd
  set κ := Real.pi ^ ((d : ℝ) / 2) / (2 ^ d * Real.Gamma ((d : ℝ) / 2 + 1)) with hκ
  refine ⟨2 / (2 ^ d * Real.pi ^ 2) + C + κ ^ 2, by positivity, fun L hL x y hxy ↦ ?_⟩
  have hr : 0 < dist x y := dist_pos.2 hxy
  have hc : 0 ≤ 2 / (2 ^ d * Real.pi ^ 2) := by positivity
  rcases le_or_gt 1 (L * dist x y) with h1 | h1
  · have h2 := (le_abs_self _).trans (hC L hL x y h1)
    have h3 : (1 + Real.cos (2 * Real.pi * L * dist x y - (d + 1) * Real.pi / 2)) /
        (2 ^ d * Real.pi ^ 2) ≤ 2 / (2 ^ d * Real.pi ^ 2) := by
      gcongr
      linarith [Real.cos_le_one (2 * Real.pi * L * dist x y - (d + 1) * Real.pi / 2)]
    have h4 : C / (L * dist x y) ≤ C := div_le_self hC0.le h1
    nlinarith [sq_nonneg κ]
  · have h2 : ‖besselKernel d L x y‖ ≤ κ * L ^ d := by
      have := norm_besselKernel_le hd hL x y
      rwa [besselIntensity, ← hκ] at this
    have h3 : ‖besselKernel d L x y‖ ^ 2 * dist x y ^ (d + 1) / L ^ (d - 1) ≤
        κ ^ 2 * (L * dist x y) ^ (d + 1) := by
      rw [div_le_iff₀ (by positivity)]
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h2 2)
        (by positivity)).trans_eq ?_
      have e : (L ^ d) ^ 2 = L ^ (d + 1) * L ^ (d - 1) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      rw [mul_pow, e, mul_pow]
      ring
    have h4 : (L * dist x y) ^ (d + 1) ≤ 1 := pow_le_one₀ (by positivity) h1.le
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg κ)]

/-- `|x|^{-(d+1)}` is integrable at infinity in `ℝ^d`. -/
private lemma lintegral_inv_norm_pow_lt_top (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ z in {z : EuclideanSpace ℝ (Fin d) | δ ≤ ‖z‖}, ENNReal.ofReal ((‖z‖ ^ (d + 1))⁻¹)
      < ∞ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hm : MeasurableSet {z : EuclideanSpace ℝ (Fin d) | δ ≤ ‖z‖} :=
    measurableSet_le measurable_const measurable_norm
  have h : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      (Ici δ).indicator (fun r : ℝ ↦ (r ^ (d + 1))⁻¹) ‖z‖) volume := by
    rw [integrable_fun_norm_addHaar volume
      (f := (Ici δ).indicator (fun r : ℝ ↦ (r ^ (d + 1))⁻¹))]
    have h2 : IntegrableOn (fun y : ℝ ↦ y ^ (-2 : ℝ)) (Ioi (δ / 2)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by positivity)
    have h3 : IntegrableOn ((Ici δ).indicator fun y : ℝ ↦ y ^ (-2 : ℝ)) (Ioi 0) := by
      refine (IntegrableOn.integrable_indicator (h2.mono_set ?_) measurableSet_Ici).integrableOn
      exact fun y (hy : δ ≤ y) ↦ show δ / 2 < y by linarith
    refine h3.congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
    by_cases h : y ∈ Ici δ
    · simp only [indicator_of_mem h, finrank_euclideanSpace_fin, smul_eq_mul]
      have e : y ^ (d + 1) = y ^ (d - 1) * y ^ 2 := by
        rw [← pow_add]
        congr 1
        omega
      rw [Real.rpow_neg hy.le, Real.rpow_two, e, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hy.ne'), one_mul]
    · simp only [indicator_of_notMem h, smul_zero]
  refine lt_of_eq_of_lt ?_ h.lintegral_lt_top
  rw [← lintegral_indicator hm]
  refine lintegral_congr fun z ↦ ?_
  by_cases h : δ ≤ ‖z‖
  · rw [indicator_of_mem (show z ∈ {z : EuclideanSpace ℝ (Fin d) | δ ≤ ‖z‖} from h),
      indicator_of_mem (show ‖z‖ ∈ Ici δ from h)]
  · rw [indicator_of_notMem (show z ∉ {z : EuclideanSpace ℝ (Fin d) | δ ≤ ‖z‖} from h),
      indicator_of_notMem (show ‖z‖ ∉ Ici δ from h), ENNReal.ofReal_zero]

/-- The integrand `|f(x) - f(y)|² / |x - y|^{d+1}` of the Gagliardo seminorm. -/
private def gagDensity (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  (f p.1 - f p.2) ^ 2 / dist p.1 p.2 ^ (d + 1)

private lemma gagDensity_nonneg (f : EuclideanSpace ℝ (Fin d) → ℝ) (p) : 0 ≤ gagDensity f p := by
  unfold gagDensity
  positivity

private lemma measurable_gagDensity {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    Measurable (gagDensity f) := by
  unfold gagDensity
  fun_prop

/-- Away from the diagonal the integrand is integrable if `f ∈ L²`. -/
private lemma integrableOn_gagDensity (hd : 1 ≤ d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) (hf2 : MemLp f 2) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (gagDensity f) {p | δ ≤ dist p.1 p.2} (volume.prod volume) := by
  set g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    {z | δ ≤ ‖z‖}.indicator fun z ↦ ENNReal.ofReal ((‖z‖ ^ (d + 1))⁻¹) with hg
  have hgm : Measurable g :=
    (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal ((‖z‖ ^ (d + 1))⁻¹)).indicator
      (measurableSet_le measurable_const measurable_norm)
  set T := ∫⁻ z, g z with hT
  have hTt : T ≠ ∞ := by
    rw [hT, hg, lintegral_indicator (measurableSet_le measurable_const measurable_norm)]
    exact (lintegral_inv_norm_pow_lt_top hd hδ).ne
  set w : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (2 * f x ^ 2) with hw
  have hwm : Measurable w := by fun_prop
  have hwt : ∫⁻ x, w x ≠ ∞ := (hf2.integrable_sq.const_mul 2).lintegral_lt_top.ne
  have h1 : ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      w p.1 * g (p.1 - p.2) ∂(volume.prod volume) = (∫⁻ x, w x) * T := by
    rw [lintegral_prod _ (by fun_prop), ← lintegral_mul_const _ hwm]
    refine lintegral_congr fun x ↦ ?_
    dsimp only
    rw [lintegral_const_mul _ (by fun_prop), lintegral_sub_left_eq_self g x]
  have h2 : ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      w p.2 * g (p.1 - p.2) ∂(volume.prod volume) = (∫⁻ x, w x) * T := by
    rw [lintegral_prod_symm _ (by fun_prop), ← lintegral_mul_const _ hwm]
    refine lintegral_congr fun y ↦ ?_
    dsimp only
    rw [lintegral_const_mul _ (by fun_prop), lintegral_sub_right_eq_self g y]
  have hS : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      δ ≤ dist p.1 p.2} := measurableSet_le measurable_const (by fun_prop)
  refine (lintegral_ofReal_ne_top_iff_integrable
    (measurable_gagDensity hf).aestronglyMeasurable
    (ae_of_all _ (gagDensity_nonneg f))).1 (ne_top_of_le_ne_top (b :=
      (∫⁻ x, w x) * T + (∫⁻ x, w x) * T) ?_ ?_)
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hwt hTt, ENNReal.mul_ne_top hwt hTt⟩
  nth_rw 1 [← h1]
  rw [← h2, ← lintegral_add_left (by fun_prop), ← lintegral_indicator hS]
  refine lintegral_mono fun p ↦ indicator_apply_le' (fun hp ↦ ?_) (fun _ ↦ zero_le)
  have hp' : p.1 - p.2 ∈ {z : EuclideanSpace ℝ (Fin d) | δ ≤ ‖z‖} := by
    rw [mem_ofPred_eq, ← dist_eq_norm]
    exact hp
  rw [← add_mul, hg, indicator_of_mem hp', hw, ← ENNReal.ofReal_add (by positivity)
    (by positivity), ← ENNReal.ofReal_mul (by positivity), ← dist_eq_norm, gagDensity,
    div_eq_mul_inv]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
  nlinarith [sq_nonneg (f p.1 + f p.2)]

/-- The quotient `|K_L(x, y)|² |x - y|^{d+1} / L^{d-1}`. -/
private def besselQuot (d : ℕ) (L : ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖besselKernel d L p.1 p.2‖ ^ 2 * dist p.1 p.2 ^ (d + 1) / L ^ (d - 1)

/-- The oscillating part `cos (2πL|x - y| - (d+1)π/2)` of the main term of `besselQuot`. -/
private def besselCos (d : ℕ) (L : ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.cos (2 * Real.pi * L * dist p.1 p.2 - (d + 1) * Real.pi / 2)

private lemma besselQuot_nonneg {L : ℝ} (hL : 0 < L) (p) : 0 ≤ besselQuot d L p := by
  unfold besselQuot
  positivity

private lemma measurable_besselQuot (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) :
    Measurable (besselQuot d L) := by
  have hK : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      besselKernel d L p.1 p.2 := (isProjectionKernel_besselKernel hd hL).measurable
  unfold besselQuot
  fun_prop

private lemma measurable_besselCos (L : ℝ) : Measurable (besselCos d L) := by
  unfold besselCos
  fun_prop

/-- The integrand of the variance, divided by `L^{d-1}`, is dominated by that of the seminorm. -/
private lemma exists_norm_gagDensity_mul_besselQuot_le (hd : 1 ≤ d) :
    ∃ M : ℝ, ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ), 0 < L → ∀ p,
      ‖gagDensity f p * besselQuot d L p‖ ≤ M * gagDensity f p := by
  obtain ⟨M, -, hM⟩ := exists_norm_besselKernel_sq_le hd
  refine ⟨M, fun f L hL p ↦ ?_⟩
  have h0 : 0 ≤ gagDensity f p := gagDensity_nonneg f p
  rw [Real.norm_of_nonneg (mul_nonneg h0 (besselQuot_nonneg hL p))]
  by_cases hp : p.1 = p.2
  · have : gagDensity f p = 0 := by simp [gagDensity, hp]
    simp [this]
  rw [mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM L hL _ _ hp) h0

private lemma integrableOn_gagDensity_mul_besselQuot (hd : 1 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hS : IntegrableOn (gagDensity f) S (volume.prod volume)) {L : ℝ} (hL : 0 < L) :
    IntegrableOn (fun p ↦ gagDensity f p * besselQuot d L p) S (volume.prod volume) := by
  obtain ⟨M, hM⟩ := exists_norm_gagDensity_mul_besselQuot_le hd
  exact (hS.const_mul M).mono'
    ((measurable_gagDensity hf).mul (measurable_besselQuot hd hL)).aestronglyMeasurable
    (ae_of_all _ (hM f L hL))

/-- The oscillating term tends to zero, by the Riemann–Lebesgue lemma. -/
private lemma tendsto_setIntegral_gagDensity_mul_besselCos (hd : 1 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hS : IntegrableOn (gagDensity f) S (volume.prod volume)) :
    Tendsto (fun L : ℝ ↦ ∫ p in S, gagDensity f p * besselCos d L p ∂(volume.prod volume))
      atTop (𝓝 0) := by
  set μ := ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume).restrict S
  have hac : μ.map (fun p ↦ dist p.1 p.2) ≪ volume := by
    refine Measure.AbsolutelyContinuous.trans ?_ (map_dist_absolutelyContinuous hd)
    exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).map (by fun_prop)
  exact tendsto_integral_mul_cos (μ := μ) (F := gagDensity f) hS (δ := fun p ↦ dist p.1 p.2)
    (by fun_prop) hac (Λ := fun L ↦ 2 * Real.pi * L) (φ := fun _ ↦ (d + 1) * Real.pi / 2)
    (tendsto_id.const_mul_atTop Real.two_pi_pos)

/-- The difference between the quotient and its main term tends to zero in the mean. -/
private lemma tendsto_setIntegral_gagDensity_mul_sub (hd : 1 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hS : IntegrableOn (gagDensity f) S (volume.prod volume)) :
    Tendsto (fun L : ℝ ↦ ∫ p in S, gagDensity f p *
        (besselQuot d L p - 1 / (2 ^ d * Real.pi ^ 2) * (1 + besselCos d L p))
        ∂(volume.prod volume)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := exists_norm_gagDensity_mul_besselQuot_le hd
  obtain ⟨C, -, hC⟩ := exists_abs_norm_besselKernel_sq_sub_le hd
  set c := 1 / (2 ^ d * Real.pi ^ 2) with hc
  have hc0 : 0 ≤ c := by positivity
  set μ := ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume).restrict S
  set h := gagDensity f with hh
  have hhm : Measurable h := measurable_gagDensity hf
  have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun L p ↦ h p * (besselQuot d L p - c * (1 + besselCos d L p))) (f := fun _ ↦ 0)
    (fun p ↦ (M + 2 * c) * h p) ?_ ?_ (hS.const_mul _) ?_
  · simpa using this
  · filter_upwards [eventually_gt_atTop 0] with L hL
    exact (hhm.mul ((measurable_besselQuot hd hL).sub
      (((measurable_besselCos L).const_add 1).const_mul c))).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with L hL
    refine ae_of_all _ fun p ↦ ?_
    have h0 : 0 ≤ h p := gagDensity_nonneg f p
    have h3 : ‖h p * (c * (1 + besselCos d L p))‖ ≤ 2 * c * h p := by
      have h4 : |1 + besselCos d L p| ≤ 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_one]
        linarith [show |besselCos d L p| ≤ 1 from Real.abs_cos_le_one _]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg hc0, mul_comm]
      exact mul_le_mul_of_nonneg_right (by nlinarith) h0
    rw [mul_sub, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hM f L hL p) h3)
  · refine ae_of_all _ fun p ↦ ?_
    by_cases hp : p.1 = p.2
    · have : h p = 0 := by simp [hh, gagDensity, hp]
      simp [this]
    have hr : 0 < dist p.1 p.2 := dist_pos.2 hp
    suffices Tendsto (fun L ↦ besselQuot d L p - c * (1 + besselCos d L p)) atTop (𝓝 0) by
      simpa using this.const_mul (h p)
    have h3 : Tendsto (fun L : ℝ ↦ C / (L * dist p.1 p.2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const hr)
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (1 / dist p.1 p.2)] with L hL hL1
    refine le_of_eq_of_le ?_ (hC L hL p.1 p.2 ((div_le_iff₀ hr).1 hL1))
    rw [Real.norm_eq_abs, hc, one_div_mul_eq_div]
    rfl

/-- The limit of the variance on a set where the Gagliardo integrand is integrable. -/
private lemma tendsto_setIntegral_gagDensity_mul (hd : 1 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hS : IntegrableOn (gagDensity f) S (volume.prod volume)) :
    Tendsto (fun L : ℝ ↦ ∫ p in S, gagDensity f p * besselQuot d L p ∂(volume.prod volume)) atTop
      (𝓝 (1 / (2 ^ d * Real.pi ^ 2) * ∫ p in S, gagDensity f p ∂(volume.prod volume))) := by
  set c := 1 / (2 ^ d * Real.pi ^ 2) with hc
  set μ := ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume).restrict S
  set h := gagDensity f
  have h1 := tendsto_setIntegral_gagDensity_mul_besselCos hd hS
  have h2 := tendsto_setIntegral_gagDensity_mul_sub hd hf hS
  have h3 := (h2.add (tendsto_const_nhds (x := c * ∫ p, h p ∂μ))).add (h1.const_mul c)
  rw [zero_add, mul_zero, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have e : (fun p ↦ h p * (besselQuot d L p - c * (1 + besselCos d L p))) =
      fun p ↦ h p * besselQuot d L p - (c * h p + c * (h p * besselCos d L p)) := by
    funext p
    ring
  have i0 : Integrable (fun p ↦ h p * besselQuot d L p) μ :=
    integrableOn_gagDensity_mul_besselQuot hd hf hS hL
  have i1 : Integrable (fun p ↦ c * h p) μ := hS.const_mul c
  have i2 : Integrable (fun p ↦ c * (h p * besselCos d L p)) μ :=
    (hS.mul_bdd (c := 1) (measurable_besselCos L).aestronglyMeasurable
      (ae_of_all _ fun p ↦ Real.abs_cos_le_one _)).const_mul c
  have i3 : Integrable (fun p ↦ c * h p + c * (h p * besselCos d L p)) μ := i1.add i2
  rw [← hc, e, integral_sub i0 i3, integral_add i1 i2, integral_const_mul, integral_const_mul]
  ring

/-- The seminorm `[f]²_{1/2}` is the integral of `gagDensity f` on the product. -/
private lemma gagliardoHalf_eq_lintegral_gagDensity {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) :
    gagliardoHalf f = ∫⁻ p, ENNReal.ofReal (gagDensity f p) ∂(volume.prod volume) := by
  have hhm : Measurable (gagDensity f) := measurable_gagDensity hf
  rw [lintegral_prod _ (by fun_prop), gagliardoHalf, finrank_euclideanSpace_fin]
  refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
  by_cases hxy : x = y
  · simp [gagDensity, hxy]
  have hr : 0 < dist x y := dist_pos.2 hxy
  rw [gagDensity, ENNReal.ofReal_div_of_pos (by positivity), edist_dist,
    ENNReal.ofReal_pow dist_nonneg, ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _),
    ← Real.norm_eq_abs, ofReal_norm]

/-- The variance divided by `L^{d-1}` as an integral of `gagDensity f` times `besselQuot`. -/
private lemma varianceForm_besselKernel_div (hd : 1 ≤ d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) {L : ℝ} (hL : 0 < L) :
    varianceForm volume (besselKernel d L) f / ENNReal.ofReal (L ^ (d - 1)) =
      2⁻¹ * ∫⁻ p, ENNReal.ofReal (gagDensity f p * besselQuot d L p) ∂(volume.prod volume) := by
  have hK : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      besselKernel d L p.1 p.2 := (isProjectionKernel_besselKernel hd hL).measurable
  have hL' : 0 < L ^ (d - 1) := by positivity
  rw [varianceForm, ← lintegral_prod (fun p : EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin d) ↦ ‖f p.1 - f p.2‖ₑ ^ 2 * ‖besselKernel d L p.1 p.2‖ₑ ^ 2)
    (by fun_prop), mul_div_assoc, div_eq_mul_inv,
    ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hL').ne')]
  congr 1
  refine lintegral_congr fun p ↦ ?_
  by_cases hp : p.1 = p.2
  · simp [gagDensity, hp]
  have hr : 0 < dist p.1 p.2 := dist_pos.2 hp
  have e : gagDensity f p * besselQuot d L p =
      (f p.1 - f p.2) ^ 2 * ‖besselKernel d L p.1 p.2‖ ^ 2 / L ^ (d - 1) := by
    simp only [gagDensity, besselQuot]
    field_simp
  rw [e, ENNReal.ofReal_div_of_pos hL', ENNReal.ofReal_mul (sq_nonneg _), ← sq_abs,
    ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ← Real.norm_eq_abs,
    ofReal_norm, ofReal_norm, div_eq_mul_inv]

/-- If `[f]²_{1/2} = ∞`, the integrals of `gagDensity f` away from the diagonal are unbounded. -/
private lemma iSup_setLIntegral_gagDensity_eq_top {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f)
    (hfin : ∫⁻ p, ENNReal.ofReal (gagDensity f p) ∂(volume.prod volume) = ∞) :
    ⨆ n : ℕ, ∫⁻ p in {p | 1 / ((n : ℝ) + 1) ≤ dist p.1 p.2},
      ENNReal.ofReal (gagDensity f p) ∂(volume.prod volume) = ∞ := by
  have hhm : Measurable (gagDensity f) := measurable_gagDensity hf
  set S : ℕ → Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := fun n ↦
    {p | 1 / ((n : ℝ) + 1) ≤ dist p.1 p.2}
  have hSm : ∀ n, MeasurableSet (S n) := fun n ↦
    measurableSet_le measurable_const (by fun_prop)
  have hsub : Monotone S := fun n m hnm p hp ↦
    le_trans (Nat.one_div_le_one_div hnm) (show 1 / ((n : ℝ) + 1) ≤ dist p.1 p.2 from hp)
  change ⨆ n, ∫⁻ p in S n, ENNReal.ofReal (gagDensity f p) ∂(volume.prod volume) = ∞
  rw [← hfin]
  simp_rw [← lintegral_indicator (hSm _)]
  rw [← lintegral_iSup (fun n ↦ (by fun_prop : Measurable fun p ↦
    ENNReal.ofReal (gagDensity f p)).indicator (hSm n))]
  · refine lintegral_congr fun p ↦ le_antisymm (iSup_le fun n ↦ indicator_le_self _ _ _) ?_
    by_cases hp : p.1 = p.2
    · simp [gagDensity, hp]
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hp)
    refine le_iSup_of_le n ?_
    rw [indicator_of_mem (show p ∈ S n from hn.le)]
  · intro n m hnm p
    exact indicator_le_indicator_of_subset (hsub hnm) (fun _ ↦ zero_le) p

/-- The limit of the integrals of `gagDensity f` times `besselQuot`, finite or infinite. -/
private lemma tendsto_lintegral_gagDensity_mul_besselQuot (hd : 1 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hf2 : MemLp f 2) :
    Tendsto (fun L ↦ ∫⁻ p, ENNReal.ofReal (gagDensity f p * besselQuot d L p)
        ∂(volume.prod volume)) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 ^ d * Real.pi ^ 2)) * gagliardoHalf f)) := by
  set c := 1 / (2 ^ d * Real.pi ^ 2)
  have hc0 : 0 < c := by positivity
  set h := gagDensity f
  have hhm : Measurable h := measurable_gagDensity hf
  have hh0 : ∀ p, 0 ≤ h p := gagDensity_nonneg f
  have hJ : gagliardoHalf f = ∫⁻ p, ENNReal.ofReal (h p) ∂(volume.prod volume) :=
    gagliardoHalf_eq_lintegral_gagDensity hf
  -- on a set where `h` is integrable
  have key : ∀ S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      IntegrableOn h S (volume.prod volume) →
      Tendsto (fun L ↦ ∫⁻ p in S, ENNReal.ofReal (h p * besselQuot d L p) ∂(volume.prod volume))
        atTop (𝓝 (ENNReal.ofReal c * ∫⁻ p in S, ENNReal.ofReal (h p) ∂(volume.prod volume))) := by
    intro S hS
    rw [← ofReal_integral_eq_lintegral_ofReal hS (ae_of_all _ hh0), ← ENNReal.ofReal_mul hc0.le]
    refine (ENNReal.tendsto_ofReal (tendsto_setIntegral_gagDensity_mul hd hf hS)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    exact ofReal_integral_eq_lintegral_ofReal
      (integrableOn_gagDensity_mul_besselQuot hd hf hS hL)
      (ae_of_all _ fun p ↦ mul_nonneg (hh0 p) (besselQuot_nonneg hL p))
  by_cases hfin : gagliardoHalf f = ∞
  swap
  · have hi : Integrable h (volume.prod volume) :=
      (lintegral_ofReal_ne_top_iff_integrable hhm.aestronglyMeasurable
        (ae_of_all _ hh0)).1 (hJ ▸ hfin)
    have := key univ hi.integrableOn
    simp only [Measure.restrict_univ] at this
    rwa [← hJ] at this
  rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc0).ne']
  set S : ℕ → Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := fun n ↦
    {p | 1 / ((n : ℝ) + 1) ≤ dist p.1 p.2}
  have hsup : ⨆ n, ∫⁻ p in S n, ENNReal.ofReal (h p) ∂(volume.prod volume) = ∞ :=
    iSup_setLIntegral_gagDensity_eq_top hf (hJ ▸ hfin)
  refine ENNReal.tendsto_nhds_top_iff_nnreal.2 fun b ↦ ?_
  have h1 : Tendsto (fun n ↦ ENNReal.ofReal c *
      ∫⁻ p in S n, ENNReal.ofReal (h p) ∂(volume.prod volume)) atTop (𝓝 ∞) := by
    have hmono : Monotone fun n ↦
        ∫⁻ p in S n, ENNReal.ofReal (h p) ∂(volume.prod volume) := fun n m hnm ↦
      lintegral_mono_set fun p hp ↦
        le_trans (Nat.one_div_le_one_div hnm) (show 1 / ((n : ℝ) + 1) ≤ dist p.1 p.2 from hp)
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c) (tendsto_atTop_iSup hmono)
      (Or.inr ENNReal.ofReal_ne_top)
    rwa [hsup, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc0).ne'] at this
  obtain ⟨n, hn⟩ := (h1.eventually (lt_mem_nhds (ENNReal.coe_lt_top (r := b)))).exists
  have h2 := key (S n) (integrableOn_gagDensity hd hf hf2 (by positivity))
  filter_upwards [h2.eventually (lt_mem_nhds hn)] with L hL
  exact hL.trans_le (setLIntegral_le_lintegral _ _)

/-- **Proposition 2.12**, for the quadratic form of the variance:
`½ ∬ |f(x) - f(y)|² |K_L(x, y)|² / L^{d-1} → (2^{d+1} π²)⁻¹ [f]²_{1/2}`. -/
theorem tendsto_varianceForm_besselKernel (hd : 1 ≤ d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) (hf2 : MemLp f 2) :
    Tendsto (fun L : ℝ ↦ varianceForm volume (besselKernel d L) f / ENNReal.ofReal (L ^ (d - 1)))
      atTop (𝓝 (ENNReal.ofReal (1 / (2 ^ (d + 1) * Real.pi ^ 2)) * gagliardoHalf f)) := by
  have e : ENNReal.ofReal (1 / (2 ^ (d + 1) * Real.pi ^ 2)) =
      2⁻¹ * ENNReal.ofReal (1 / (2 ^ d * Real.pi ^ 2)) := by
    rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ by
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by norm_num), pow_succ]
    congr 1
    field_simp
  rw [e, mul_assoc]
  refine (ENNReal.Tendsto.const_mul (tendsto_lintegral_gagDensity_mul_besselQuot hd hf hf2)
    (Or.inr (by simp))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  exact (varianceForm_besselKernel_div hd hf hL).symm

/-- The modulus of the Bessel kernel depends only on the distance. -/
private lemma besselKernel_eq_of_dist_eq (L : ℝ) {a b x y : EuclideanSpace ℝ (Fin d)}
    (h : dist a b = dist x y) : besselKernel d L a b = besselKernel d L x y := by
  have e : a = b ↔ x = y := by rw [← dist_eq_zero, h, dist_eq_zero]
  simp only [besselKernel, e, h]

private lemma besselKernel_single_dist (hd : 1 ≤ d) (L : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    besselKernel d L (EuclideanSpace.single ⟨0, hd⟩ (dist x y)) 0 = besselKernel d L x y := by
  refine besselKernel_eq_of_dist_eq L ?_
  rw [dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg dist_nonneg]

private lemma besselKernel_single_norm (hd : 1 ≤ d) (L : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    besselKernel d L (EuclideanSpace.single ⟨0, hd⟩ ‖x‖) 0 = besselKernel d L x 0 := by
  rw [← dist_zero_right x, besselKernel_single_dist]

/-- The radial profile of the Bessel kernel is measurable, for every `L`. -/
private lemma measurable_besselKernel_single (hd : 1 ≤ d) (L : ℝ) :
    Measurable fun t : ℝ ↦ besselKernel d L (EuclideanSpace.single ⟨0, hd⟩ t) 0 := by
  have hJ : Measurable (Complex.besselJ ((d : ℂ) / 2)) := by
    have h : Continuous (Complex.regularizedHGFun 0 {((d : ℂ) / 2 + 1 : ℂ)}) :=
      continuousOn_univ.1 Complex.analyticOnNhd_regularizedHGFun_zero.continuousOn
    unfold Complex.besselJ
    fun_prop
  have hs : Measurable fun t : ℝ ↦
      (EuclideanSpace.single ⟨0, hd⟩ t : EuclideanSpace ℝ (Fin d)) := by
    have e : (fun t : ℝ ↦ (EuclideanSpace.single ⟨0, hd⟩ t : EuclideanSpace ℝ (Fin d))) =
        fun t ↦ t • EuclideanSpace.single ⟨0, hd⟩ 1 := by
      funext t
      rw [← PiLp.single_smul, smul_eq_mul, mul_one]
    rw [e]
    fun_prop
  unfold besselKernel
  refine Measurable.ite ?_ measurable_const ?_
  · exact hs (measurableSet_singleton 0)
  · fun_prop

/-- `∫_{1/L}^1 r^{-2} dr = L - 1`. -/
private lemma integral_inv_sq_one_div {L : ℝ} (hL : 1 ≤ L) :
    ∫ r in (1 / L)..1, (r ^ 2)⁻¹ = L - 1 := by
  have hL0 : 0 < L := by linarith
  have h1L : 1 / L ≤ 1 := (div_le_one hL0).2 hL
  have hne : ∀ r ∈ uIcc (1 / L) 1, r ≠ 0 := by
    intro r hr
    rw [uIcc_of_le h1L] at hr
    exact ((one_div_pos.2 hL0).trans_le hr.1).ne'
  have h : ∀ r ∈ uIcc (1 / L) 1, HasDerivAt (fun r : ℝ ↦ -r⁻¹) ((r ^ 2)⁻¹) r := fun r hr ↦
    (hasDerivAt_inv (hne r hr)).fun_neg.congr_deriv (neg_neg _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (ContinuousOn.inv₀ (by fun_prop) fun r hr ↦ pow_ne_zero 2 (hne r hr)).intervalIntegrable,
    inv_one, one_div, inv_inv]
  ring

/-- The integral of the cosine in the condition (b) is bounded: integrate by parts. -/
private lemma abs_integral_cos_div_le {L : ℝ} (hL : 1 ≤ L) (φ : ℝ) :
    |∫ r in (1 / L)..1, Real.cos (2 * Real.pi * L * r - φ) / r| ≤ 1 := by
  have hL0 : 0 < L := by linarith
  have h1L : 1 / L ≤ 1 := (div_le_one hL0).2 hL
  have hL1 : 0 < 1 / L := by positivity
  set a := 2 * Real.pi * L with ha
  have ha0 : 0 < a := by positivity
  have hpos : ∀ r ∈ uIcc (1 / L) 1, 0 < r := by
    intro r hr
    rw [uIcc_of_le h1L] at hr
    exact hL1.trans_le hr.1
  have hne : ∀ r ∈ uIcc (1 / L) 1, r ≠ 0 := fun r hr ↦ (hpos r hr).ne'
  set F : ℝ → ℝ := fun r ↦ Real.sin (a * r - φ) / (a * r) with hF
  have hd : ∀ r ∈ uIcc (1 / L) 1, HasDerivAt F
      (Real.cos (a * r - φ) / r - Real.sin (a * r - φ) / (a * r ^ 2)) r := by
    intro r hr
    have hr0 := hne r hr
    have h1 : HasDerivAt (fun r ↦ Real.sin (a * r - φ)) (Real.cos (a * r - φ) * a) r := by
      simpa using (((hasDerivAt_id r).const_mul a).sub_const φ).sin
    have h2 : HasDerivAt (fun r ↦ a * r) a r := by
      simpa using (hasDerivAt_id r).const_mul a
    refine (h1.div h2 (mul_ne_zero ha0.ne' hr0)).congr_deriv ?_
    field_simp
  have i1 : IntervalIntegrable (fun r ↦ Real.cos (a * r - φ) / r) volume (1 / L) 1 :=
    (ContinuousOn.div (by fun_prop) continuousOn_id hne).intervalIntegrable
  have i2 : IntervalIntegrable (fun r ↦ Real.sin (a * r - φ) / (a * r ^ 2)) volume (1 / L) 1 :=
    (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun r hr ↦ mul_ne_zero ha0.ne' (pow_ne_zero 2 (hne r hr))).intervalIntegrable
  have i3 : IntervalIntegrable (fun r : ℝ ↦ a⁻¹ * (r ^ 2)⁻¹) volume (1 / L) 1 :=
    (ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ (by fun_prop)
      fun r hr ↦ pow_ne_zero 2 (hne r hr))).intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (i1.sub i2)
  rw [intervalIntegral.integral_sub i1 i2, sub_eq_iff_eq_add] at h
  have hb : |∫ r in (1 / L)..1, Real.sin (a * r - φ) / (a * r ^ 2)| ≤ a⁻¹ * (L - 1) := by
    have e : ∫ r in (1 / L)..1, a⁻¹ * (r ^ 2)⁻¹ = a⁻¹ * (L - 1) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_sq_one_div hL]
    rw [← e, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le h1L (ae_of_all _ fun r hr ↦ ?_) i3
    have hr0 : 0 < r := hL1.trans hr.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < a * r ^ 2), ← mul_inv,
      div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)
  have hF1 : |F 1| ≤ a⁻¹ := by
    rw [hF]
    dsimp only
    rw [mul_one, abs_div, abs_of_pos ha0, div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)
  have hF2 : |F (1 / L)| ≤ a⁻¹ * L := by
    have e : a * (1 / L) = 2 * Real.pi := by
      rw [ha]
      field_simp
    have e' : a⁻¹ * L = (2 * Real.pi)⁻¹ := by
      rw [ha]
      field_simp
    rw [hF, e']
    dsimp only
    rw [e, abs_div, abs_of_pos Real.two_pi_pos, div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)
  rw [h]
  have htot : a⁻¹ * (L - 1) + (a⁻¹ + a⁻¹ * L) ≤ 1 := by
    have e : a⁻¹ * (L - 1) + (a⁻¹ + a⁻¹ * L) = Real.pi⁻¹ := by
      rw [ha]
      field_simp
      ring
    rw [e]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  exact (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add hF1 hF2)) hb).trans
    ((add_comm _ _).trans_le htot))

/-- The radial integrand `|K_L(r)|² r^d / L^{d-1}`. -/
private def besselRadial (hd : 1 ≤ d) (L r : ℝ) : ℝ :=
  ‖besselKernel d L (EuclideanSpace.single ⟨0, hd⟩ r) 0‖ ^ 2 * r ^ d / L ^ (d - 1)

private lemma measurable_besselRadial (hd : 1 ≤ d) (L : ℝ) : Measurable (besselRadial hd L) := by
  have := measurable_besselKernel_single hd L
  unfold besselRadial
  fun_prop

private lemma besselRadial_nonneg (hd : 1 ≤ d) {L r : ℝ} (hL : 0 < L) (hr : 0 ≤ r) :
    0 ≤ besselRadial hd L r := by
  unfold besselRadial
  positivity

private lemma dist_single_zero (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    dist (EuclideanSpace.single ⟨0, hd⟩ r : EuclideanSpace ℝ (Fin d)) 0 = r := by
  rw [dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg hr.le]

/-- Near the origin, `r ≤ 1/L`, the radial integrand is at most `κ² L`, where `κ` is the
intensity at `L = 1`. -/
private lemma besselRadial_le_of_le (hd : 1 ≤ d) {L r : ℝ} (hL : 0 < L) (hr : r ∈ Ioc 0 (1 / L)) :
    besselRadial hd L r ≤ besselIntensity d 1 ^ 2 * L := by
  set κ := besselIntensity d 1 with hκ
  have hK : ‖besselKernel d L (EuclideanSpace.single ⟨0, hd⟩ r) 0‖ ≤ κ * L ^ d := by
    refine (norm_besselKernel_le hd hL _ 0).trans_eq ?_
    rw [hκ, besselIntensity, besselIntensity, one_pow, mul_one]
  have hrd : r ^ d ≤ (1 / L) ^ d := pow_le_pow_left₀ hr.1.le hr.2 d
  have h1 : ‖besselKernel d L (EuclideanSpace.single ⟨0, hd⟩ r) 0‖ ^ 2 * r ^ d ≤
      (κ * L ^ d) ^ 2 * (1 / L) ^ d :=
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hK 2) hrd (pow_nonneg hr.1.le d)
      (by positivity)
  have e1 : (κ * L ^ d) ^ 2 * (1 / L) ^ d = κ ^ 2 * L * L ^ (d - 1) := by
    have h2 : L ^ d = L ^ (d - 1) * L := by rw [← pow_succ, Nat.sub_add_cancel hd]
    rw [one_div_pow, mul_one_div, mul_pow, sq (L ^ d), ← mul_assoc,
      mul_div_cancel_right₀ _ (pow_ne_zero d hL.ne'), h2]
    ring
  unfold besselRadial
  rw [div_le_iff₀ (by positivity), ← e1]
  exact h1

/-- Far from the origin the radial integrand is `c (1 + cos (2πLr - (d+1)π/2)) / r` up to
`O(1 / (L r²))`, where `c = 1 / (2^d π²)`. -/
private lemma exists_abs_besselRadial_sub_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ r ∈ Ioc (1 / L) 1,
      |besselRadial hd L r - (1 / (2 ^ d * Real.pi ^ 2) * r⁻¹ + 1 / (2 ^ d * Real.pi ^ 2) *
        (Real.cos (2 * Real.pi * L * r - (d + 1) * Real.pi / 2) / r))| ≤ C / L * (r ^ 2)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_norm_besselKernel_sq_sub_le hd
  refine ⟨C, hC0, fun L hL r hr ↦ ?_⟩
  have hL0 : 0 < L := by linarith
  have hr0 : 0 < r := (one_div_pos.2 hL0).trans hr.1
  have hd1 := dist_single_zero hd hr0
  have hLr : 1 ≤ L * r := by
    have := (div_lt_iff₀ hL0).1 hr.1
    linarith
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ r with he
  have h := hC L hL0 e 0 (hd1.symm ▸ hLr)
  rw [hd1] at h
  set c := 1 / (2 ^ d * Real.pi ^ 2) with hc
  have e1 : besselRadial hd L r -
        (c * r⁻¹ + c * (Real.cos (2 * Real.pi * L * r - (d + 1) * Real.pi / 2) / r)) =
      (‖besselKernel d L e 0‖ ^ 2 * r ^ (d + 1) / L ^ (d - 1) -
        (1 + Real.cos (2 * Real.pi * L * r - (d + 1) * Real.pi / 2)) /
          (2 ^ d * Real.pi ^ 2)) * r⁻¹ := by
    rw [besselRadial, ← he, hc, pow_succ]
    field_simp
    ring
  have e2 : C / L * (r ^ 2)⁻¹ = C / (L * r) * r⁻¹ := by
    field_simp
  rw [e1, e2, abs_mul, abs_of_pos (inv_pos.2 hr0)]
  exact mul_le_mul_of_nonneg_right h (by positivity)

private lemma intervalIntegrable_besselRadial (hd : 1 ≤ d) {L : ℝ} (hL : 1 ≤ L) :
    IntervalIntegrable (besselRadial hd L) volume 0 1 := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_besselKernel_sq_le hd
  have hL0 : 0 < L := by linarith
  set κ := besselIntensity d 1
  have hbound : ∀ r ∈ Ioc (0 : ℝ) 1, besselRadial hd L r ≤ (M + κ ^ 2) * L := by
    intro r hr
    rcases le_or_gt r (1 / L) with h1 | h1
    · exact (besselRadial_le_of_le hd hL0 ⟨hr.1, h1⟩).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM0.le) hL0.le)
    have hd1 := dist_single_zero hd hr.1
    have h := hM L hL0 (EuclideanSpace.single ⟨0, hd⟩ r) 0 (dist_pos.1 (hd1.symm ▸ hr.1))
    rw [hd1] at h
    have e1 : besselRadial hd L r =
        ‖besselKernel d L (EuclideanSpace.single ⟨0, hd⟩ r) 0‖ ^ 2 * r ^ (d + 1) / L ^ (d - 1) *
          r⁻¹ := by
      have : r ≠ 0 := hr.1.ne'
      rw [besselRadial, pow_succ]
      field_simp
      ring
    have h2 : r⁻¹ ≤ L := by
      rw [inv_le_comm₀ hr.1 hL0, ← one_div]
      exact h1.le
    rw [e1]
    exact mul_le_mul (h.trans (le_add_of_nonneg_right (sq_nonneg κ))) h2
      (inv_nonneg.2 hr.1.le) (add_nonneg hM0.le (sq_nonneg κ))
  refine (intervalIntegrable_const (c := (M + κ ^ 2) * L)).mono_fun'
    (measurable_besselRadial hd L).aestronglyMeasurable ?_
  rw [uIoc_of_le zero_le_one]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_of_nonneg (besselRadial_nonneg hd hL0 hr.1.le)]
  exact hbound r hr

/-- The integral `∫_0^1 |K_L(r)|² r^d / L^{d-1}` is `log L / (2^d π²) + O(1)`. -/
private lemma exists_abs_integral_besselRadial_sub_le (hd : 1 ≤ d) :
    ∃ B : ℝ, ∀ L : ℝ, 1 ≤ L →
      |(∫ r in (0 : ℝ)..1, besselRadial hd L r) - 1 / (2 ^ d * Real.pi ^ 2) * Real.log L| ≤ B := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_besselRadial_sub_le hd
  set c := 1 / (2 ^ d * Real.pi ^ 2)
  have hc0 : 0 ≤ c := by positivity
  set κ := besselIntensity d 1
  refine ⟨κ ^ 2 + C + c, fun L hL ↦ ?_⟩
  have hL0 : 0 < L := by linarith
  have h1L : 1 / L ≤ 1 := (div_le_one hL0).2 hL
  have hL1 : 0 < 1 / L := by positivity
  set g : ℝ → ℝ := besselRadial hd L with hg
  have hint : IntervalIntegrable g volume 0 1 := intervalIntegrable_besselRadial hd hL
  have i1 : IntervalIntegrable g volume 0 (1 / L) := by
    refine hint.mono_set (uIcc_subset_uIcc_left ?_)
    rw [uIcc_of_le zero_le_one]
    exact ⟨hL1.le, h1L⟩
  have i2 : IntervalIntegrable g volume (1 / L) 1 := by
    refine hint.mono_set (uIcc_subset_uIcc_right ?_)
    rw [uIcc_of_le zero_le_one]
    exact ⟨hL1.le, h1L⟩
  have hne : ∀ r ∈ uIcc (1 / L) 1, r ≠ 0 := by
    intro r hr
    rw [uIcc_of_le h1L] at hr
    exact (hL1.trans_le hr.1).ne'
  have hA : |∫ r in (0 : ℝ)..(1 / L), g r| ≤ κ ^ 2 := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := κ ^ 2 * L)
      fun r hr ↦ ?_).trans_eq ?_
    · rw [uIoc_of_le hL1.le] at hr
      rw [hg, Real.norm_of_nonneg (besselRadial_nonneg hd hL0 hr.1.le)]
      exact besselRadial_le_of_le hd hL0 hr
    · rw [sub_zero, abs_of_pos hL1]
      field_simp
  set v : ℝ → ℝ := fun r ↦ Real.cos (2 * Real.pi * L * r - (d + 1) * Real.pi / 2) / r
  have j1 : IntervalIntegrable (fun r : ℝ ↦ c * r⁻¹) volume (1 / L) 1 :=
    (ContinuousOn.mul continuousOn_const
      (ContinuousOn.inv₀ continuousOn_id hne)).intervalIntegrable
  have j2 : IntervalIntegrable (fun r ↦ c * v r) volume (1 / L) 1 :=
    (ContinuousOn.mul continuousOn_const
      (ContinuousOn.div (by fun_prop) continuousOn_id hne)).intervalIntegrable
  have j3 : IntervalIntegrable (fun r : ℝ ↦ C / L * (r ^ 2)⁻¹) volume (1 / L) 1 :=
    (ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ (by fun_prop)
      fun r hr ↦ pow_ne_zero 2 (hne r hr))).intervalIntegrable
  have hmain : ∫ r in (1 / L)..1, c * r⁻¹ = c * Real.log L := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hL1 one_pos, one_div_one_div]
  have hE : |(∫ r in (1 / L)..1, g r) - (c * Real.log L + c * ∫ r in (1 / L)..1, v r)| ≤ C := by
    have h3 : ∫ r in (1 / L)..1, C / L * (r ^ 2)⁻¹ = C / L * (L - 1) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_sq_one_div hL]
    have h5 : C / L * (L - 1) ≤ C := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL0]
      nlinarith
    rw [← hmain, ← intervalIntegral.integral_const_mul c v,
      ← intervalIntegral.integral_add j1 j2, ← intervalIntegral.integral_sub i2 (j1.add j2),
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le h1L (ae_of_all _ fun r hr ↦ ?_) j3).trans
      (h3.trans_le h5)
    rw [Real.norm_eq_abs]
    exact hC L hL r hr
  have hV : |c * ∫ r in (1 / L)..1, v r| ≤ c := by
    rw [abs_mul, abs_of_nonneg hc0]
    exact mul_le_of_le_one_right hc0 (abs_integral_cos_div_le hL _)
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have e1 : (∫ r in (0 : ℝ)..(1 / L), g r) + (∫ r in (1 / L)..1, g r) - c * Real.log L =
      (∫ r in (0 : ℝ)..(1 / L), g r) +
        ((∫ r in (1 / L)..1, g r) - (c * Real.log L + c * ∫ r in (1 / L)..1, v r)) +
        c * ∫ r in (1 / L)..1, v r := by ring
  rw [e1]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hA hE)) hV)

/-- The constant `C' = π^{d/2-2} / (2^d Γ(d/2))` of the normalization of the mollifiers. -/
private def besselConst (d : ℕ) : ℝ :=
  Real.pi ^ ((d : ℝ) / 2 - 2) / (2 ^ d * Real.Gamma ((d : ℝ) / 2))

private lemma besselConst_pos (hd : 1 ≤ d) : 0 < besselConst d := by
  have : 0 < Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (div_pos (by exact_mod_cast hd) two_pos)
  unfold besselConst
  positivity

/-- Condition (a) for the functions `ϱ_L`. -/
private lemma tendsto_setLIntegral_compl_ball_besselKernel (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L : ℝ ↦ ∫⁻ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ,
      ENNReal.ofReal (‖besselKernel d L (EuclideanSpace.single ⟨0, hd⟩ ‖x‖) 0‖ ^ 2 * ‖x‖ /
        (2 * (besselConst d * L ^ (d - 1) * Real.log L))) / ‖x‖ₑ ^ (1 : ℝ))
      atTop (𝓝 0) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hC'0 := besselConst_pos hd
  set C' := besselConst d
  have : 0 < Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (div_pos (by exact_mod_cast hd) two_pos)
  obtain ⟨M, hM0, hM⟩ := exists_norm_besselKernel_sq_le hd
  set T := ∫⁻ z in {z : EuclideanSpace ℝ (Fin d) | δ ≤ ‖z‖},
    ENNReal.ofReal ((‖z‖ ^ (d + 1))⁻¹) with hT
  have hTt : T ≠ ∞ := (lintegral_inv_norm_pow_lt_top hd hδ).ne
  have hlim : Tendsto (fun L ↦ ENNReal.ofReal (M / (2 * C') / Real.log L) * T) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal
      (tendsto_const_nhds (x := M / (2 * C')) |>.div_atTop Real.tendsto_log_atTop)
    rw [ENNReal.ofReal_zero] at h1
    have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr hTt)
    rwa [zero_mul] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop 1] with L hL
  have hL0 : 0 < L := by linarith
  have hlog : 0 < Real.log L := Real.log_pos hL
  have hS : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ =
      {z : EuclideanSpace ℝ (Fin d) | δ ≤ ‖z‖} := by
    ext z
    simp
  rw [hS, hT, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (measurableSet_le measurable_const measurable_norm)
    fun x (hx : δ ≤ ‖x‖) ↦ ?_
  have hr : 0 < ‖x‖ := hδ.trans_le hx
  have hx0 : x ≠ 0 := norm_pos_iff.1 hr
  have h := hM L hL0 x 0 hx0
  rw [dist_zero_right, div_le_iff₀ (by positivity)] at h
  rw [besselKernel_single_norm, ENNReal.rpow_one, ← ofReal_norm x, ← ENNReal.ofReal_div_of_pos hr,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : ‖besselKernel d L x 0‖ ^ 2 * ‖x‖ / (2 * (C' * L ^ (d - 1) * Real.log L)) / ‖x‖ =
      ‖besselKernel d L x 0‖ ^ 2 / (2 * (C' * L ^ (d - 1) * Real.log L)) := by
    field_simp
  have e2 : M / (2 * C') / Real.log L * (‖x‖ ^ (d + 1))⁻¹ =
      M * L ^ (d - 1) / ‖x‖ ^ (d + 1) / (2 * (C' * L ^ (d - 1) * Real.log L)) := by
    field_simp
  rw [e1, e2]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rwa [le_div_iff₀ (by positivity)]

/-- Polar coordinates in the unit ball for a radial function. -/
private lemma setIntegral_ball_comp_norm (hd : 1 ≤ d) (φ : ℝ → ℝ) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, φ ‖x‖ =
      d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ∫ y in (0 : ℝ)..1, y ^ (d - 1) * φ y := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, φ ‖x‖ =
      ∫ x : EuclideanSpace ℝ (Fin d), (Iio 1).indicator φ ‖x‖ := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [indicator, mem_ball_zero_iff, mem_Iio]
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) • (Iio 1).indicator φ y =
      ∫ y in (0 : ℝ)..1, y ^ (d - 1) * φ y := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← Ioi_inter_Iio, ← setIntegral_indicator measurableSet_Iio]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    by_cases hy : y ∈ Iio (1 : ℝ)
    · simp only [indicator_of_mem hy, smul_eq_mul]
    · simp only [indicator_of_notMem hy, smul_zero]
  rw [h1, integral_fun_norm_addHaar volume ((Iio 1).indicator φ), finrank_euclideanSpace_fin,
    h2, nsmul_eq_mul, smul_eq_mul]
  ring

/-- Condition (b) for the functions `ϱ_L`: their mass in the unit ball tends to one. -/
private lemma tendsto_setLIntegral_ball_besselKernel (hd : 1 ≤ d) :
    Tendsto (fun L : ℝ ↦ ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      ENNReal.ofReal (‖besselKernel d L (EuclideanSpace.single ⟨0, hd⟩ ‖x‖) 0‖ ^ 2 * ‖x‖ /
        (2 * (besselConst d * L ^ (d - 1) * Real.log L)))) atTop (𝓝 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : 0 < Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (div_pos (by exact_mod_cast hd) two_pos)
  have hC'0 := besselConst_pos hd
  set C' := besselConst d with hC'
  rw [besselConst] at hC'
  obtain ⟨B, hB⟩ := exists_abs_integral_besselRadial_sub_le hd
  set c := 1 / (2 ^ d * Real.pi ^ 2) with hc
  set V := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) with hV
  set I : ℝ → ℝ := fun L ↦ ∫ r in (0 : ℝ)..1, besselRadial hd L r with hI
  have hconst : (d : ℝ) * V * c / (2 * C') = 1 := by
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hVv : V = Real.pi ^ ((d : ℝ) / 2) / ((d : ℝ) / 2 * Real.Gamma ((d : ℝ) / 2)) := by
      have h := volume_real_ball_half hd (two_pos (α := ℝ))
      rw [div_self two_ne_zero, besselIntensity, Real.Gamma_add_one (by positivity)] at h
      rw [hV, h]
      field_simp
    rw [hVv, hc, hC', Real.rpow_sub Real.pi_pos, Real.rpow_two]
    field_simp
  have hlim : Tendsto (fun L ↦ (d : ℝ) * V / (2 * C') * (I L / Real.log L)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun L ↦ I L / Real.log L - c) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (tendsto_const_nhds (x := B) |>.div_atTop Real.tendsto_log_atTop)
      filter_upwards [eventually_gt_atTop 1] with L hL
      have hlog : 0 < Real.log L := Real.log_pos hL
      rw [Real.norm_eq_abs, div_sub' hlog.ne', abs_div, abs_of_pos hlog, mul_comm]
      exact div_le_div_of_nonneg_right (hB L hL.le) hlog.le
    have h2 := (h1.add_const c).const_mul ((d : ℝ) * V / (2 * C'))
    simp only [sub_add_cancel, zero_add] at h2
    rwa [div_mul_eq_mul_div, hconst] at h2
  have h3 := ENNReal.tendsto_ofReal hlim
  rw [ENNReal.ofReal_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with L hL
  have hL0 : 0 < L := by linarith
  have hlog : 0 < Real.log L := Real.log_pos hL
  set N := 2 * (C' * L ^ (d - 1) * Real.log L) with hN
  have hN0 : 0 < N := by positivity
  set φ : ℝ → ℝ := fun r ↦
    ‖besselKernel d L (EuclideanSpace.single ⟨0, hd⟩ r) 0‖ ^ 2 * r / N with hφ
  have hφm : Measurable φ := by
    have := measurable_besselKernel_single hd L
    fun_prop
  have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ φ ‖x‖)
      (Metric.ball 0 1) volume := by
    refine IntegrableOn.of_bound measure_ball_lt_top
      (hφm.comp measurable_norm).aestronglyMeasurable (besselIntensity d L ^ 2 / N) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [mem_ball_zero_iff] at hx
    have hK := norm_besselKernel_le hd hL0 x 0
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [hφ, besselKernel_single_norm]
    refine div_le_div_of_nonneg_right ?_ hN0.le
    exact (mul_le_of_le_one_right (sq_nonneg _) hx.le).trans
      (pow_le_pow_left₀ (norm_nonneg _) hK 2)
  have hpolar : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, φ ‖x‖ =
      (d : ℝ) * V / (2 * C') * (I L / Real.log L) := by
    have h3 : ∫ y in (0 : ℝ)..1, y ^ (d - 1) * φ y = I L / (2 * C' * Real.log L) := by
      rw [hI]
      dsimp only
      rw [← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have e : y ^ d = y ^ (d - 1) * y := by rw [← pow_succ, Nat.sub_add_cancel hd]
      simp only [hφ, hN, besselRadial, e]
      field_simp
    rw [setIntegral_ball_comp_norm hd, h3, ← hV]
    field_simp
  rw [← hpolar, ofReal_integral_eq_lintegral_ofReal hint]
  refine ae_of_all _ fun x ↦ ?_
  positivity

/-- The functions `ϱ_L(t) = K_L(t)² t / (2 C_L)`, with
`C_L = π^{d/2-2} / (2^d Γ(d/2)) L^{d-1} log L`, satisfy the conditions (a) and (b) for `p = 1`. -/
theorem isWeakRadialMollifier_besselKernel (hd : 1 ≤ d) :
    IsWeakRadialMollifier (EuclideanSpace ℝ (Fin d)) (atTop : Filter ℝ) 1 fun L t ↦
      ENNReal.ofReal (‖besselKernel d L (EuclideanSpace.single ⟨0, hd⟩ t) 0‖ ^ 2 * t /
        (2 * (Real.pi ^ ((d : ℝ) / 2 - 2) / (2 ^ d * Real.Gamma ((d : ℝ) / 2)) *
          L ^ (d - 1) * Real.log L))) := by
  refine ⟨fun L ↦ ?_, fun δ hδ ↦ by
    simpa only [besselConst] using tendsto_setLIntegral_compl_ball_besselKernel hd hδ,
    by simpa only [besselConst] using tendsto_setLIntegral_ball_besselKernel hd⟩
  have := measurable_besselKernel_single hd L
  fun_prop

/-- The diagonal of the Bessel kernel is bounded by the intensity. -/
private lemma re_besselKernel_self_le (L : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (besselKernel d L x x).re ≤ besselIntensity d L := by
  simp [besselKernel]

variable {Ω : ℝ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)}
  {N : ∀ L, Ω L → TauCeti.PointMeasure (EuclideanSpace ℝ (Fin d))}

/-- **Proposition 2.12**: `Var (∑ f(x)) / L^{d-1} → (2^{d+1} π²)⁻¹ [f]²_{1/2}` for the Bessel
process and `f ∈ L²(ℝ^d)`; the variable is the centred linear statistic. The limit is `∞` if
`f ∉ H^{1/2}`. -/
theorem tendsto_evariance_bessel (hd : 1 ≤ d)
    (h : ∀ᶠ L in atTop, TauCeti.IsDeterminantal (P L) (N L) (besselKernel d L) volume)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hf2 : MemLp f 2) {Y : ∀ L, Ω L → ℝ}
    (hY : ∀ᶠ L in atTop, IsCentredStat (P L) (N L) volume f (Y L)) :
    Tendsto (fun L ↦ evariance (Y L) (P L) / ENNReal.ofReal (L ^ (d - 1))) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 ^ (d + 1) * Real.pi ^ 2)) * gagliardoHalf f)) := by
  refine (tendsto_varianceForm_besselKernel hd hf hf2).congr' ?_
  filter_upwards [h, hY, eventually_gt_atTop 0] with L hL hYL hL0
  rw [hYL.evariance_eq hL (isProjectionKernel_besselKernel hd hL0) (re_besselKernel_self_le L)
    hf hf2]

/-- **Theorem 2.13**: `Var (n_A) / (L^{d-1} log L) → C_d H^{d-1}(∂_* A)` for the Bessel process and
a Borel set of finite volume, where `C_d = π^{(d-5)/2} / (2^d Γ((d+1)/2))`. -/
theorem tendsto_evariance_count_bessel (hd : 1 ≤ d)
    (h : ∀ᶠ L in atTop, TauCeti.IsDeterminantal (P L) (N L) (besselKernel d L) volume)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hv : volume A ≠ ∞) :
    Tendsto (fun L ↦ evariance (pointStat (N L) (A.indicator 1)) (P L) /
        ENNReal.ofReal (L ^ (d - 1) * Real.log L)) atTop
      (𝓝 (ENNReal.ofReal (Real.pi ^ (((d : ℝ) - 5) / 2) /
          (2 ^ d * Real.Gamma (((d : ℝ) + 1) / 2))) *
        μHE[d - 1] (TauCeti.essentialBoundary volume A))) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : 0 < Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (div_pos (by exact_mod_cast hd) two_pos)
  set C' := Real.pi ^ ((d : ℝ) / 2 - 2) / (2 ^ d * Real.Gamma ((d : ℝ) / 2)) with hC'
  have hC'0 : 0 < C' := by positivity
  set f : EuclideanSpace ℝ (Fin d) → ℝ := A.indicator 1 with hfdef
  have hf : Measurable f := measurable_one.indicator hA
  have hf1 : Integrable f := (integrableOn_const hv).integrable_indicator hA
  have hf2 : MemLp f 2 := memLp_indicator_const 2 hA.nullMeasurableSet 1 (Or.inr hv)
  set ϱ : ℝ → ℝ → ℝ≥0∞ := fun L t ↦
    ENNReal.ofReal (‖besselKernel d L (EuclideanSpace.single ⟨0, hd⟩ t) 0‖ ^ 2 * t /
      (2 * (C' * L ^ (d - 1) * Real.log L))) with hϱ
  have hmol : IsWeakRadialMollifier (EuclideanSpace ℝ (Fin d)) (atTop : Filter ℝ) 1 ϱ :=
    isWeakRadialMollifier_besselKernel hd
  have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C')
    (tendsto_interaction_one_of_weak hf1 hmol) (Or.inr ENNReal.ofReal_ne_top)
  have hbbm : C' * bbmConst d 1 = Real.pi ^ (((d : ℝ) - 5) / 2) /
      (2 ^ d * Real.Gamma (((d : ℝ) + 1) / 2)) := by
    have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < ((d : ℝ) + 1) / 2)
    have e : Real.pi ^ ((d : ℝ) / 2 - 2) = Real.pi ^ (((d : ℝ) - 5) / 2) * √Real.pi := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
      congr 1
      ring
    have h1 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
    have := Real.sqrt_pos.2 Real.pi_pos
    rw [hC', bbmConst, h1, Real.Gamma_one, e]
    field_simp
  have hvar : totalVar f = μHE[d - 1] (TauCeti.essentialBoundary volume A) := by
    have h1 := perimeter_eq_euclideanHausdorffMeasure hA
    rwa [finrank_euclideanSpace_fin] at h1
  rw [finrank_euclideanSpace_fin, ← mul_assoc, ← ENNReal.ofReal_mul hC'0.le, hbbm, hvar] at hlim
  refine hlim.congr' ?_
  filter_upwards [h, eventually_gt_atTop 1] with L hL hL1
  have hL0 : 0 < L := by linarith
  have hlog : 0 < Real.log L := Real.log_pos hL1
  have hP := isProjectionKernel_besselKernel hd hL0
  set a := L ^ (d - 1) * Real.log L with ha
  have ha0 : 0 < a := by positivity
  have hCa : 0 < C' * a := by positivity
  have hVI : varianceForm volume (besselKernel d L) f =
      ENNReal.ofReal (C' * a) * interaction 1 (fun x y ↦ ϱ L (dist x y)) f := by
    rw [varianceForm, interaction, ← lintegral_const_mul' _ _ (by simp),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x ↦ ?_
    rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y ↦ ?_
    by_cases hxy : x = y
    · simp [hxy]
    have hr : 0 < dist x y := dist_pos.2 hxy
    have h01 : ‖f x - f y‖ₑ = 0 ∨ ‖f x - f y‖ₑ = 1 := by
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hfdef, hx, hy]
    rcases h01 with h0 | h0
    · simp [h0]
    simp only [hϱ, h0, ENNReal.rpow_one, one_pow, one_mul, besselKernel_single_dist]
    rw [edist_dist, one_div, ← ENNReal.ofReal_inv_of_pos hr,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hr.le), ← ENNReal.ofReal_mul hCa.le,
      ← ofReal_norm (besselKernel d L x y), ← ENNReal.ofReal_pow (norm_nonneg _),
      show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    rw [ha]
    field_simp
  rw [(evariance_pointStat hL hP (re_besselKernel_self_le L) hf hf1 hf2).2, hVI,
    ENNReal.ofReal_mul hC'0.le, mul_right_comm,
    ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 ha0).ne' ENNReal.ofReal_ne_top]

end LinearStatistics
