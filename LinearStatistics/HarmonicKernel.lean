/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Kernels
public import HarmonicEnsemble.Special.JacobiBounds
public import HarmonicEnsemble.Special.JacobiMean.Value
public import HarmonicEnsemble.Kernel.Reproducing
public import HarmonicEnsemble.Linear.Constant
import HarmonicEnsemble.Sphere.Jacobi
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import LinearStatistics.RoughHarmonic.Weight

/-!
# The kernel of the harmonic ensemble

The properties of the reproducing kernel `K_L` of the spherical harmonics of degree at most `L`
(formula (4) of the paper), the bound (16), and the asymptotic formula (17) (Szegő 8.21.13) in the
form that the proofs of Theorems 2.2 and 2.3 use: for the square of the kernel, with a free phase
`φ_L` and an amplitude `κ_L → 1` (`exists_abs_norm_harmonicKernel_sq_sub_le`).

Neither Szegő's formula nor the exact phase is quoted (see item 2.6 of `NOTEBOOK.md`). Let
`y = u` be the normalized Jacobi function. The differential equation of `y` gives, by variation of
constants, the phase and the amplitude of `y` at `π/2`, up to `O(E₀ / (L m(t)))`, where `E₀` is
the energy `y² + y'² / N²` at `π/2` and `m(t)` the distance to the ends. The limit `L E₀ → 1/π`
then follows from the norm `∫ y²`, integrating that formula.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

namespace LinearStatistics

/-- `Γ(L+1+s) / (L! L^s) → 1`. -/
private lemma tendsto_Gamma_add_one_add_div (s : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.Gamma (n + 1 + s) / (n.factorial * (n : ℝ) ^ s)) atTop (𝓝 1) := by
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).1
    ((Real.isEquivalent_Gamma_natCast_add_one_add s).congr_right
      (.of_forall fun n ↦ mul_comm _ _))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

/-- `Γ(L+1+a) = (L+a) Γ(L+a)`. -/
private lemma Gamma_natCast_add_one_add (L : ℕ) {a : ℝ} (ha : 0 < a) :
    Real.Gamma ((L : ℝ) + 1 + a) = (L + a) * Real.Gamma (L + a) := by
  rw [show (L : ℝ) + 1 + a = (L + a) + 1 by ring, Real.Gamma_add_one (by positivity)]

/-- `2 L ∫ u_L² → 1`. -/
theorem tendsto_two_mul_integral_jacobiU_sq (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun L : ℕ ↦ 2 * (L : ℝ) * ∫ θ in (0 : ℝ)..Real.pi, HarmonicEnsemble.jacobiU d L θ ^ 2)
      atTop (𝓝 1) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := tendsto_Gamma_add_one_add_div (d / 2)
  have h2 := tendsto_Gamma_add_one_add_div d
  have hc : ∀ c : ℝ, Tendsto (fun L : ℕ ↦ (L : ℝ) / (L + c)) atTop (𝓝 1) := fun c ↦
    tendsto_natCast_div_add_atTop c
  have h3 := (((h1.mul h1).div h2 one_ne_zero).mul
    ((hc (d / 2)).mul (hc (d / 2)))).mul ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (d : ℝ))).div_atTop tendsto_natCast_atTop_atTop))
  norm_num at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [HarmonicEnsemble.integral_jacobiU_sq hd,
    show (L : ℝ) + d / 2 + 1 = L + 1 + d / 2 by ring]
  have e1 := Gamma_natCast_add_one_add L (show (0 : ℝ) < d / 2 by positivity)
  have e2 := Gamma_natCast_add_one_add L hd'
  have e3 : (L : ℝ) ^ (d : ℝ) = (L : ℝ) ^ ((d : ℝ) / 2) * (L : ℝ) ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_add hL']; ring_nf
  have : (0 : ℝ) < (L : ℝ) ^ ((d : ℝ) / 2) := by positivity
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < L + d / 2 by positivity)
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < L + d by positivity)
  have : (0 : ℝ) < L.factorial := by positivity
  simp only [e1, e2, ← Real.rpow_natCast (L : ℝ) d]
  rw [e3]
  field_simp

/-- The derivatives of `y = √G v` and `y₁ = √G z` (the exact equation, no error terms). -/
theorem hasDerivAt_sqrt_meanG_mul {d L : ℕ} (hd : 1 ≤ d) {t : ℝ} (h0 : 0 < t) (hπ : t < Real.pi) :
    HasDerivAt (fun s ↦ √(HarmonicEnsemble.JacobiMean.meanG d s) *
        HarmonicEnsemble.JacobiMean.meanV d L s)
      (√(HarmonicEnsemble.JacobiMean.meanG d t) * HarmonicEnsemble.JacobiMean.meanZ d L t) t ∧
    HasDerivAt (fun s ↦ √(HarmonicEnsemble.JacobiMean.meanG d s) *
        HarmonicEnsemble.JacobiMean.meanZ d L s)
      (-(HarmonicEnsemble.JacobiMean.meanN d L ^ 2 + HarmonicEnsemble.JacobiMean.meanQ d t) *
        (√(HarmonicEnsemble.JacobiMean.meanG d t) *
          HarmonicEnsemble.JacobiMean.meanV d L t)) t := by
  obtain ⟨hs, hc⟩ := HarmonicEnsemble.sin_cos_half_pos h0 hπ
  have hG : 0 < HarmonicEnsemble.JacobiMean.meanG d t :=
    mul_pos (pow_pos hs _) (pow_pos hc _)
  have h1 := (HarmonicEnsemble.JacobiMean.hasDerivAt_meanG hd hs.ne' hc.ne').sqrt hG.ne'
  have hsq := Real.sq_sqrt hG.le
  have := Real.sqrt_pos.2 hG
  constructor
  · refine (h1.mul (HarmonicEnsemble.JacobiMean.hasDerivAt_meanV (d := d) (L := L))).congr_deriv ?_
    field_simp
    rw [hsq]; ring
  · refine (h1.mul (HarmonicEnsemble.JacobiMean.hasDerivAt_meanZ (d := d) (L := L)
      hs.ne' hc.ne')).congr_deriv ?_
    field_simp
    rw [hsq]; ring

variable {d : ℕ}

/-- The kernel is a projection kernel. -/
theorem isProjectionKernel_harmonicKernel (hd : 1 ≤ d) (L : ℕ) :
    IsProjectionKernel (normSphereMeasure d) (harmonicKernel d L) :=
  have h := HarmonicEnsemble.isProjectionKernel_harmonicKernel hd L
  ⟨h.measurable, h.memLp, h.conj_apply, h.integral_mul⟩

/-- The harmonic ensemble has `π_L` points. -/
theorem hasTrace_harmonicKernel (d L : ℕ) :
    HasTrace (normSphereMeasure d) (harmonicKernel d L) (spherePolysDim d L) :=
  HarmonicEnsemble.hasTrace_harmonicKernel d L

/-- `K_L(x, x) = π_L`. -/
theorem harmonicKernel_self (d L : ℕ) (x : Sph d) :
    harmonicKernel d L x x = (spherePolysDim d L : ℂ) :=
  HarmonicEnsemble.harmonicKernel_self d L x

/-- `π_L / L^d → 2/Γ(d+1)`, formula (4). -/
theorem tendsto_spherePolysDim_div (hd : 1 ≤ d) :
    Tendsto (fun L : ℕ ↦ (spherePolysDim d L : ℝ) / (L : ℝ) ^ d) atTop
      (𝓝 (2 / Real.Gamma (d + 1))) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := tendsto_Gamma_add_one_add_div d
  have h2 : Tendsto (fun L : ℕ ↦ 2 - (d : ℝ) / (L + d)) atTop (𝓝 (2 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have h3 := (h2.mul h).div_const (Real.Gamma (d + 1))
  rw [sub_zero, mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have : (0 : ℝ) < L := by exact_mod_cast hL
  have e : (spherePolysDim d L : ℝ) =
      (2 * L + d) * Real.Gamma (L + d) / (Real.Gamma (d + 1) * Real.Gamma (L + 1)) :=
    HarmonicEnsemble.dimPoly_eq_Gamma hd L
  have e2 := Gamma_natCast_add_one_add L hd'
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < d + 1 by positivity)
  have : (0 : ℝ) < L.factorial := by positivity
  rw [e, e2, Real.Gamma_nat_eq_factorial L, Real.rpow_natCast]
  field_simp
  ring

/-- `π_L → ∞`. -/
theorem tendsto_spherePolysDim_atTop (hd : 1 ≤ d) :
    Tendsto (fun L : ℕ ↦ (spherePolysDim d L : ℝ)) atTop atTop := by
  have hG := Real.Gamma_pos_of_pos (show (0 : ℝ) < d + 1 by positivity)
  refine ((tendsto_spherePolysDim_div hd).pos_mul_atTop (div_pos two_pos hG)
    ((tendsto_pow_atTop (show d ≠ 0 by omega)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  exact div_mul_cancel₀ _ (pow_pos hL0 d).ne'

/-- `(t^d)^{1-1/d} = t^{d-1}`. -/
theorem pow_rpow_one_sub_inv (hd : 1 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    (t ^ d) ^ (1 - 1 / (d : ℝ)) = t ^ (d - 1) := by
  have hd0 : (d : ℝ) ≠ 0 := by
    have : 0 < d := hd
    positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht, mul_sub, mul_one, mul_one_div, div_self hd0,
    ← Nat.cast_one, ← Nat.cast_sub hd, Real.rpow_natCast]

/-- `L^{d-1} / π_L^{1-1/d} → (Γ(d+1)/2)^{1-1/d}`. -/
theorem tendsto_pow_div_spherePolysDim_rpow (hd : 1 ≤ d) :
    Tendsto (fun L : ℕ ↦ (L : ℝ) ^ (d - 1) / (spherePolysDim d L : ℝ) ^ (1 - 1 / (d : ℝ))) atTop
      (𝓝 ((Real.Gamma (d + 1) / 2) ^ (1 - 1 / (d : ℝ)))) := by
  have hG := Real.Gamma_pos_of_pos (show (0 : ℝ) < d + 1 by positivity)
  have hν : 0 < 2 / Real.Gamma (d + 1) := div_pos two_pos hG
  have h := ((tendsto_spherePolysDim_div hd).rpow_const (p := 1 - 1 / (d : ℝ))
    (.inl hν.ne')).inv₀ (Real.rpow_pos_of_pos hν _).ne'
  rw [← Real.inv_rpow hν.le, inv_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  rw [Real.div_rpow (Nat.cast_nonneg _) (by positivity), pow_rpow_one_sub_inv hd hL0.le, inv_div]

/-- The bound (16): `|K_L(x, y)| ≤ C L^d / (1 + L θ)`, where `θ = d(x, y)`. -/
theorem exists_norm_harmonicKernel_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ x y : Sph d,
      ‖harmonicKernel d L x y‖ ≤ C * (L : ℝ) ^ d / (1 + L * geoDist x y) := by
  obtain ⟨CP, hCP⟩ := HarmonicEnsemble.exists_abs_eval_cos_jacobiPoly_mul_le hd
  obtain ⟨B, hB⟩ := (tendsto_spherePolysDim_div hd).bddAbove_range
  refine ⟨|CP| * |B| + 1, by positivity, fun L hL x y ↦ ?_⟩
  have : (0 : ℝ) < L := by exact_mod_cast hL
  have hπL : (spherePolysDim d L : ℝ) ≤ |B| * (L : ℝ) ^ d := by
    have h := (hB ⟨L, rfl⟩).trans (le_abs_self B)
    rwa [div_le_iff₀ (by positivity)] at h
  set θ := geoDist x y
  have hθ0 : 0 ≤ θ := geoDist_nonneg x y
  have hcos : Real.cos θ = inner ℝ (x : EuclideanSpace ℝ (Fin (d + 1))) y := cos_geoDist x y
  have hP1 := HarmonicEnsemble.eval_one_jacobiPoly_pos d L
  have hP := hCP L θ hθ0 (geoDist_le_pi x y)
  have hnorm : ‖harmonicKernel d L x y‖ =
      (spherePolysDim d L : ℝ) / (HarmonicEnsemble.jacobiPoly d L).eval 1 *
        |(HarmonicEnsemble.jacobiPoly d L).eval (Real.cos θ)| := by
    rw [hcos]
    refine (Complex.norm_real _).trans ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact congrArg (· * _) (abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hP1.le))
  rw [le_div_iff₀ (by positivity), hnorm, mul_assoc]
  refine (mul_le_mul_of_nonneg_left hP (div_nonneg (Nat.cast_nonneg _) hP1.le)).trans ?_
  have e : (spherePolysDim d L : ℝ) / (HarmonicEnsemble.jacobiPoly d L).eval 1 *
      (CP * (HarmonicEnsemble.jacobiPoly d L).eval 1) = spherePolysDim d L * CP := by
    field_simp
  rw [e]
  calc (spherePolysDim d L : ℝ) * CP ≤ (spherePolysDim d L : ℝ) * |CP| := by
        gcongr; exact le_abs_self _
    _ ≤ |B| * (L : ℝ) ^ d * |CP| := by gcongr
    _ ≤ (|CP| * |B| + 1) * (L : ℝ) ^ d := by
        have : (0 : ℝ) ≤ (L : ℝ) ^ d := by positivity
        linarith

/-! ### The asymptotic formula -/

/-- If `|f'| ≤ F'` on an interval, `f` varies at most as much as `F`. -/
private lemma abs_sub_le_abs_sub_of_abs_deriv_le {f f' F F' : ℝ → ℝ} {a b x y : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hF : ∀ t ∈ Icc a b, HasDerivAt F (F' t) t)
    (h : ∀ t ∈ Icc a b, |f' t| ≤ F' t) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x - f y| ≤ |F x - F y| := by
  have key : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → |f v - f u| ≤ F v - F u := by
    intro u hu v hv huv
    have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
    have hsub' : ∀ t ∈ Ico u v, t ∈ Icc a b := fun t ht ↦ hsub (Ico_subset_Icc_self ht)
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun t ↦ f t - f u)
      (f' := f') (B := fun t ↦ F t - F u) (B' := F')
      (fun t ht ↦ ((hf t (hsub ht)).sub_const _).continuousAt.continuousWithinAt)
      (fun t ht ↦ ((hf t (hsub' t ht)).sub_const _).hasDerivWithinAt) (by simp)
      (fun t ht ↦ ((hF t (hsub ht)).sub_const _).continuousAt.continuousWithinAt)
      (fun t ht ↦ ((hF t (hsub' t ht)).sub_const _).hasDerivWithinAt)
      (fun t ht ↦ h t (hsub' t ht)) (right_mem_Icc.2 huv)
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (f x), abs_sub_comm (F x)]
    exact (key x hx y hy hxy).trans (le_abs_self _)
  · exact (key y hy x hx hyx).trans (le_abs_self _)

/-- If `|g'| ≤ K / m²` on `[1/L, π - 1/L]`, then `|g t - g(π/2)| ≤ K / m(t)`. -/
private lemma abs_sub_pi_div_two_le {g g' : ℝ → ℝ} {K t : ℝ} (hK : 0 ≤ K) {L : ℕ} (hL : 2 ≤ L)
    (hg : ∀ s ∈ Icc (1 / (L : ℝ)) (Real.pi - 1 / L), HasDerivAt g (g' s) s)
    (hb : ∀ s ∈ Icc (1 / (L : ℝ)) (Real.pi - 1 / L),
      |g' s| ≤ K / HarmonicEnsemble.JacobiMean.meanDist s ^ 2)
    (ht : t ∈ Icc (1 / (L : ℝ)) (Real.pi - 1 / L)) :
    |g t - g (Real.pi / 2)| ≤ K / HarmonicEnsemble.JacobiMean.meanDist t := by
  have hpi := Real.pi_gt_three
  obtain ⟨h1, h2⟩ := HarmonicEnsemble.JacobiMean.one_div_natCast_mem hL
  obtain ⟨ht0, htπ, _⟩ := HarmonicEnsemble.JacobiMean.mem_Icc_facts hL ht
  unfold HarmonicEnsemble.JacobiMean.meanDist at hb ⊢
  rcases le_total t (Real.pi / 2) with h | h
  · have hsub : Icc (1 / (L : ℝ)) (Real.pi / 2) ⊆ Icc (1 / (L : ℝ)) (Real.pi - 1 / L) :=
      Icc_subset_Icc_right (by linarith)
    have hF : ∀ s ∈ Icc (1 / (L : ℝ)) (Real.pi / 2),
        HasDerivAt (fun s ↦ -(K / s)) (K / s ^ 2) s := by
      intro s hs
      have hs0 : 0 < s := h1.trans_le hs.1
      refine (((hasDerivAt_const s K).div (hasDerivAt_id s) hs0.ne').neg).congr_deriv ?_
      rw [id_eq]
      ring
    have hb' : ∀ s ∈ Icc (1 / (L : ℝ)) (Real.pi / 2), |g' s| ≤ K / s ^ 2 := by
      intro s hs
      have h := hb s (hsub hs)
      rwa [min_eq_left (by linarith [hs.2])] at h
    refine (abs_sub_le_abs_sub_of_abs_deriv_le (fun s hs ↦ hg s (hsub hs)) hF hb' ⟨ht.1, h⟩
      ⟨by linarith, le_rfl⟩).trans ?_
    have hle : K / (Real.pi / 2) ≤ K / t := div_le_div_of_nonneg_left hK ht0 h
    have h0 : 0 ≤ K / (Real.pi / 2) := by positivity
    rw [min_eq_left (by linarith), abs_le]
    constructor <;> linarith
  · have hsub : Icc (Real.pi / 2) (Real.pi - 1 / L) ⊆ Icc (1 / (L : ℝ)) (Real.pi - 1 / L) :=
      Icc_subset_Icc_left (by linarith)
    have hF : ∀ s ∈ Icc (Real.pi / 2) (Real.pi - 1 / L),
        HasDerivAt (fun s ↦ K / (Real.pi - s)) (K / (Real.pi - s) ^ 2) s := by
      intro s hs
      have hs0 : 0 < Real.pi - s := by linarith [hs.2]
      refine ((hasDerivAt_const s K).div ((hasDerivAt_id s).const_sub Real.pi)
        hs0.ne').congr_deriv ?_
      rw [id_eq]
      ring
    have hb' : ∀ s ∈ Icc (Real.pi / 2) (Real.pi - 1 / L), |g' s| ≤ K / (Real.pi - s) ^ 2 := by
      intro s hs
      have h := hb s (hsub hs)
      rwa [min_eq_right (by linarith [hs.1])] at h
    refine (abs_sub_le_abs_sub_of_abs_deriv_le (fun s hs ↦ hg s (hsub hs)) hF hb' ⟨h, ht.2⟩
      ⟨le_rfl, by linarith⟩).trans ?_
    have hle : K / (Real.pi - Real.pi / 2) ≤ K / (Real.pi - t) :=
      div_le_div_of_nonneg_left hK (by linarith [ht.2]) (by linarith)
    have h0 : 0 ≤ K / (Real.pi - Real.pi / 2) := by
      rw [sub_half]
      positivity
    rw [min_eq_right (by linarith), abs_le]
    constructor <;> linarith

/-- Variation of constants for `y'' + (N² + q) y = 0` with `|q| ≤ Q/m²` and `|y| ≤ Y`: on
`[1/L, π - 1/L]` the solution stays within `2 Q Y / (N m(t))` of the free solution with the same
data at `π/2`. -/
private lemma abs_sub_free_solution_le {y w q : ℝ → ℝ} {N Q Y t : ℝ} {L : ℕ} (hN : 0 < N)
    (hQ : 0 ≤ Q) (hY : 0 ≤ Y) (hL : 2 ≤ L)
    (hy : ∀ s ∈ Icc (1 / (L : ℝ)) (Real.pi - 1 / L), HasDerivAt y (w s) s)
    (hw : ∀ s ∈ Icc (1 / (L : ℝ)) (Real.pi - 1 / L), HasDerivAt w (-(N ^ 2 + q s) * y s) s)
    (hyb : ∀ s ∈ Icc (1 / (L : ℝ)) (Real.pi - 1 / L), |y s| ≤ Y)
    (hq : ∀ s ∈ Icc (1 / (L : ℝ)) (Real.pi - 1 / L),
      |q s| ≤ Q / HarmonicEnsemble.JacobiMean.meanDist s ^ 2)
    (ht : t ∈ Icc (1 / (L : ℝ)) (Real.pi - 1 / L)) :
    |y t - (y (Real.pi / 2) * Real.cos (N * (t - Real.pi / 2)) +
        w (Real.pi / 2) / N * Real.sin (N * (t - Real.pi / 2)))| ≤
      2 * (Q * Y / N / HarmonicEnsemble.JacobiMean.meanDist t) := by
  set K : ℝ := Q * Y / N with hKdef
  have hK : 0 ≤ K := by positivity
  have hqb : ∀ s ∈ Icc (1 / (L : ℝ)) (Real.pi - 1 / L), ∀ c : ℝ, |c| ≤ 1 →
      |q s * y s * c / N| ≤ K / HarmonicEnsemble.JacobiMean.meanDist s ^ 2 := by
    intro s hs c hc
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hN]
    have h := mul_le_mul (mul_le_mul (hq s hs) (hyb s hs) (abs_nonneg _) (by positivity)) hc
      (abs_nonneg _) (by positivity)
    refine (div_le_div_of_nonneg_right h hN.le).trans_eq ?_
    rw [hKdef]
    ring
  -- the two coefficients of the rotating frame
  set a : ℝ → ℝ := fun s ↦ y s * Real.cos (N * (s - Real.pi / 2)) -
    w s / N * Real.sin (N * (s - Real.pi / 2)) with ha
  set b : ℝ → ℝ := fun s ↦ y s * Real.sin (N * (s - Real.pi / 2)) +
    w s / N * Real.cos (N * (s - Real.pi / 2)) with hb
  have harg : ∀ s : ℝ, HasDerivAt (fun s ↦ N * (s - Real.pi / 2)) N s := fun s ↦ by
    simpa using ((hasDerivAt_id s).sub_const (Real.pi / 2)).const_mul N
  have haa : |a t - a (Real.pi / 2)| ≤ K / HarmonicEnsemble.JacobiMean.meanDist t := by
    refine abs_sub_pi_div_two_le (g' := fun s ↦ q s * y s *
      Real.sin (N * (s - Real.pi / 2)) / N) hK hL (fun s hs ↦ ?_)
      (fun s hs ↦ hqb s hs _ (Real.abs_sin_le_one _)) ht
    refine (((hy s hs).mul (harg s).cos).sub
      (((hw s hs).div_const N).mul (harg s).sin)).congr_deriv ?_
    field_simp
    ring
  have hbb : |b t - b (Real.pi / 2)| ≤ K / HarmonicEnsemble.JacobiMean.meanDist t := by
    refine abs_sub_pi_div_two_le (g' := fun s ↦ -(q s * y s *
      Real.cos (N * (s - Real.pi / 2)) / N)) hK hL (fun s hs ↦ ?_)
      (fun s hs ↦ by
        rw [abs_neg]
        exact hqb s hs _ (Real.abs_cos_le_one _)) ht
    refine (((hy s hs).mul (harg s).sin).add
      (((hw s hs).div_const N).mul (harg s).cos)).congr_deriv ?_
    field_simp
    ring
  have ha0 : a (Real.pi / 2) = y (Real.pi / 2) := by simp [ha]
  have hb0 : b (Real.pi / 2) = w (Real.pi / 2) / N := by simp [hb]
  set c := Real.cos (N * (t - Real.pi / 2)) with hc
  set s := Real.sin (N * (t - Real.pi / 2)) with hs
  have hyt : y t = a t * c + b t * s := by
    simp only [ha, hb, ← hc, ← hs]
    linear_combination -(y t) * Real.sin_sq_add_cos_sq (N * (t - Real.pi / 2))
  have e : y t - (y (Real.pi / 2) * c + w (Real.pi / 2) / N * s) =
      (a t - a (Real.pi / 2)) * c + (b t - b (Real.pi / 2)) * s := by
    rw [hyt, ha0, hb0]
    ring
  rw [e, two_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans haa
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hbb

/-- `(Re z cos x + Im z sin x)² = |z|²/2 (1 + cos (2 (x - arg z)))`. -/
private lemma re_mul_cos_add_im_mul_sin_sq (z : ℂ) (x : ℝ) :
    (z.re * Real.cos x + z.im * Real.sin x) ^ 2 =
      ‖z‖ ^ 2 / 2 * (1 + Real.cos (2 * (x - Complex.arg z))) := by
  have h : z.re * Real.cos x + z.im * Real.sin x = ‖z‖ * Real.cos (x - Complex.arg z) := by
    rw [Real.cos_sub]
    linear_combination -(Real.cos x) * Complex.norm_mul_cos_arg z -
      Real.sin x * Complex.norm_mul_sin_arg z
  rw [h, mul_pow, Real.cos_sq]
  ring

/-- On `[1/L, π - 1/L]`, `u²` is `E₀/2 (1 + cos ((2L+d) t - φ))` up to `C E₀ / (L m(t))`. -/
private lemma exists_abs_jacobiU_sq_sub_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, ∃ φ : ℝ, 2 ≤ L → ∀ t ∈ Icc (1 / (L : ℝ)) (Real.pi - 1 / L),
      |HarmonicEnsemble.jacobiU d L t ^ 2 -
          HarmonicEnsemble.JacobiMean.meanE d L (Real.pi / 2) / 2 *
            (1 + Real.cos ((2 * L + d) * t - φ))| ≤
        C * HarmonicEnsemble.JacobiMean.meanE d L (Real.pi / 2) /
          (L * HarmonicEnsemble.JacobiMean.meanDist t) := by
  set Q := HarmonicEnsemble.JacobiMean.meanBigQ d
  set M := HarmonicEnsemble.JacobiMean.meanBigM d with hMdef
  have hQ : 0 ≤ Q := HarmonicEnsemble.JacobiMean.meanBigQ_nonneg d
  have hM : 0 ≤ M := HarmonicEnsemble.JacobiMean.meanBigM_nonneg d
  refine ⟨2 * Q * √M * (√M + 1), by positivity, fun L ↦ ?_⟩
  set N := HarmonicEnsemble.JacobiMean.meanN d L with hNdef
  set y : ℝ → ℝ := fun s ↦ √(HarmonicEnsemble.JacobiMean.meanG d s) *
    HarmonicEnsemble.JacobiMean.meanV d L s with hy
  set w : ℝ → ℝ := fun s ↦ √(HarmonicEnsemble.JacobiMean.meanG d s) *
    HarmonicEnsemble.JacobiMean.meanZ d L s with hw
  set z : ℂ := ⟨y (Real.pi / 2), w (Real.pi / 2) / N⟩
  refine ⟨(2 * L + d) * (Real.pi / 2) + 2 * Complex.arg z, fun hL t ht ↦ ?_⟩
  set E₀ := HarmonicEnsemble.JacobiMean.meanE d L (Real.pi / 2) with hE₀
  have hE₀0 : 0 ≤ E₀ := HarmonicEnsemble.JacobiMean.meanE_pi_div_two_nonneg d L
  have hN : 0 < N := HarmonicEnsemble.JacobiMean.meanN_pos hd
  have hNL : (L : ℝ) ≤ N := HarmonicEnsemble.JacobiMean.natCast_le_meanN d L
  have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨ht0, htπ, _⟩ := HarmonicEnsemble.JacobiMean.mem_Icc_facts hL ht
  have hm := HarmonicEnsemble.JacobiMean.meanDist_pos ht0 htπ
  -- the energy in terms of `y` and `w`
  have hEs : ∀ s ∈ Icc 0 Real.pi,
      HarmonicEnsemble.JacobiMean.meanE d L s = y s ^ 2 + (w s / N) ^ 2 := by
    intro s hs
    have hG := HarmonicEnsemble.JacobiMean.meanG_nonneg d hs.1 hs.2
    simp only [HarmonicEnsemble.JacobiMean.meanE, hy, hw, div_pow, mul_pow, Real.sq_sqrt hG,
      ← hNdef]
    ring
  have hyb : ∀ s ∈ Icc (1 / (L : ℝ)) (Real.pi - 1 / L), |y s| ≤ √M * √E₀ := by
    intro s hs
    obtain ⟨hs0, hsπ, _⟩ := HarmonicEnsemble.JacobiMean.mem_Icc_facts hL hs
    have h1 := (HarmonicEnsemble.JacobiMean.meanE_bounds hd hL hs).2.2
    rw [hEs s ⟨hs0.le, hsπ.le⟩, ← hE₀, ← hMdef] at h1
    rw [← Real.sqrt_mul hM]
    exact Real.abs_le_sqrt (by linarith [sq_nonneg (w s / N)])
  have hzE : z.re ^ 2 + z.im ^ 2 = E₀ :=
    (hEs _ ⟨by positivity, half_le_self Real.pi_pos.le⟩).symm
  have hznorm : ‖z‖ ^ 2 = E₀ := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← hzE]
    ring
  set x : ℝ := N * (t - Real.pi / 2) with hx
  set y₀ := z.re * Real.cos x + z.im * Real.sin x with hy₀
  have hy₀sq : y₀ ^ 2 = E₀ / 2 *
      (1 + Real.cos ((2 * L + d) * t - ((2 * L + d) * (Real.pi / 2) + 2 * Complex.arg z))) := by
    have h : (2 * L + d) * t - ((2 * L + d) * (Real.pi / 2) + 2 * Complex.arg z) =
        2 * (x - Complex.arg z) := by
      rw [hx, hNdef, HarmonicEnsemble.JacobiMean.meanN]
      ring
    rw [hy₀, re_mul_cos_add_im_mul_sin_sq, hznorm, h]
  have hsq : HarmonicEnsemble.jacobiU d L t ^ 2 = y t ^ 2 := by
    rw [HarmonicEnsemble.JacobiMean.jacobiU_sq hd ht0.le htπ.le]
    simp only [hy, mul_pow,
      Real.sq_sqrt (HarmonicEnsemble.JacobiMean.meanG_nonneg d ht0.le htπ.le)]
  have hdiff : |y t - y₀| ≤
      2 * (Q * (√M * √E₀) / N / HarmonicEnsemble.JacobiMean.meanDist t) := by
    refine abs_sub_free_solution_le (w := w) (q := HarmonicEnsemble.JacobiMean.meanQ d) hN hQ
      (by positivity) hL (fun s hs ↦ ?_) (fun s hs ↦ ?_) hyb (fun s hs ↦ ?_) ht
    all_goals obtain ⟨hs0, hsπ, _⟩ := HarmonicEnsemble.JacobiMean.mem_Icc_facts hL hs
    · exact (hasDerivAt_sqrt_meanG_mul hd hs0 hsπ).1
    · exact (hasDerivAt_sqrt_meanG_mul hd hs0 hsπ).2
    · exact HarmonicEnsemble.JacobiMean.abs_meanQ_le hd hs0 hsπ
  have hsum : |y t + y₀| ≤ (√M + 1) * √E₀ := by
    rw [add_one_mul]
    refine (abs_add_le _ _).trans (add_le_add (hyb t ht) (Real.abs_le_sqrt ?_))
    have e : E₀ = y₀ ^ 2 + (z.re * Real.sin x - z.im * Real.cos x) ^ 2 := by
      rw [← hzE, hy₀]
      linear_combination -(z.re ^ 2 + z.im ^ 2) * Real.sin_sq_add_cos_sq x
    linarith [sq_nonneg (z.re * Real.sin x - z.im * Real.cos x)]
  rw [hsq, ← hy₀sq, sq_sub_sq, abs_mul, mul_comm]
  refine (mul_le_mul hdiff hsum (abs_nonneg _) (by positivity)).trans ?_
  have e : 2 * (Q * (√M * √E₀) / N / HarmonicEnsemble.JacobiMean.meanDist t) *
      ((√M + 1) * √E₀) =
      2 * Q * √M * (√M + 1) * E₀ / (N * HarmonicEnsemble.JacobiMean.meanDist t) := by
    field_simp
    rw [Real.sq_sqrt hE₀0]
  rw [e]
  gcongr

/-- The square of the Jacobi function is continuous. -/
private lemma continuous_jacobiU_sq (hd : 1 ≤ d) (L : ℕ) :
    Continuous fun θ ↦ HarmonicEnsemble.jacobiU d L θ ^ 2 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold HarmonicEnsemble.jacobiU
  refine ((((Real.continuous_sin.comp (continuous_id.div_const 2)).rpow_const
    fun _ ↦ Or.inr (by linarith)).mul
    ((Real.continuous_cos.comp (continuous_id.div_const 2)).rpow_const
    fun _ ↦ Or.inr (by linarith))).mul
    ((HarmonicEnsemble.jacobiPoly d L).continuous.comp Real.continuous_cos)).pow 2

/-- The integral of the main term `E/2 (1 + cos ((2L+d) t - φ))` over `[1/L, π - 1/L]` is
`E π/2` up to `3E/(2L)`. -/
private lemma abs_integral_mul_one_add_cos_sub_le (d : ℕ) {L : ℕ} (hL : 2 ≤ L) {E : ℝ}
    (hE : 0 ≤ E) (φ : ℝ) :
    |(∫ t in (1 / (L : ℝ))..(Real.pi - 1 / L), E / 2 * (1 + Real.cos ((2 * L + d) * t - φ))) -
        E * (Real.pi / 2)| ≤ E * (3 / 2 / L) := by
  have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set a : ℝ := 1 / L with ha
  have : 0 < a := by positivity
  set Λ : ℝ := 2 * L + d with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have hcos : ∫ θ in a..(Real.pi - a), Real.cos (Λ * θ - φ) =
      (Real.sin (Λ * (Real.pi - a) - φ) - Real.sin (Λ * a - φ)) / Λ := by
    rw [intervalIntegral.integral_comp_mul_sub (f := Real.cos) hΛ0.ne', integral_cos,
      smul_eq_mul, inv_mul_eq_div]
  have hI1 : ∫ θ in a..(Real.pi - a), E / 2 * (1 + Real.cos (Λ * θ - φ)) = E / 2 *
      ((Real.pi - 2 * a) + ∫ θ in a..(Real.pi - a), Real.cos (Λ * θ - φ)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      intervalIntegrable_const (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  have hcb : |∫ θ in a..(Real.pi - a), Real.cos (Λ * θ - φ)| ≤ a := by
    rw [hcos, abs_div, abs_of_pos hΛ0, div_le_iff₀ hΛ0]
    have h3 : a * Λ = 2 + a * d := by
      rw [ha, hΛ]
      field_simp
    have h4 : 0 ≤ a * d := by positivity
    have h5 := abs_sub (Real.sin (Λ * (Real.pi - a) - φ)) (Real.sin (Λ * a - φ))
    linarith [Real.abs_sin_le_one (Λ * (Real.pi - a) - φ), Real.abs_sin_le_one (Λ * a - φ)]
  have e : (∫ θ in a..(Real.pi - a), E / 2 * (1 + Real.cos (Λ * θ - φ))) - E * (Real.pi / 2) =
      E / 2 * ((∫ θ in a..(Real.pi - a), Real.cos (Λ * θ - φ)) - 2 * a) := by
    rw [hI1]
    ring
  have e2 : E * (3 / 2 / L) = E / 2 * (3 * a) := by
    rw [ha]
    ring
  rw [e, e2, abs_mul, abs_of_nonneg (by positivity : 0 ≤ E / 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos (by positivity : 0 < 2 * a)]
  linarith

/-- The norm `∫₀^π u²` in terms of the energy: it is `E₀ π/2` up to `E₀ O(log L / L) + O(L⁻²)`. -/
private lemma exists_abs_integral_jacobiU_sq_sub_le (hd : 1 ≤ d) :
    ∃ C B : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 2 ≤ L →
      |(∫ θ in (0 : ℝ)..Real.pi, HarmonicEnsemble.jacobiU d L θ ^ 2) -
          HarmonicEnsemble.JacobiMean.meanE d L (Real.pi / 2) * (Real.pi / 2)| ≤
        HarmonicEnsemble.JacobiMean.meanE d L (Real.pi / 2) *
          (3 / 2 / L + 2 * C * (Real.log (Real.pi * L) / L)) + B / L ^ 2 := by
  have hpi := Real.pi_gt_three
  obtain ⟨C, hC, hmain⟩ := exists_abs_jacobiU_sq_sub_le hd
  obtain ⟨Cu, _, hu⟩ := HarmonicEnsemble.abs_jacobiU_le hd
  refine ⟨C, 2 * Cu ^ 2, hC, fun L hL ↦ ?_⟩
  have hL' : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨φ, hφ⟩ := hmain L
  obtain ⟨h1, h2⟩ := HarmonicEnsemble.JacobiMean.one_div_natCast_mem hL
  set a : ℝ := 1 / L with ha
  set E : ℝ := HarmonicEnsemble.JacobiMean.meanE d L (Real.pi / 2)
  have hab : a ≤ Real.pi - a := by linarith
  have hE0 : 0 ≤ E := HarmonicEnsemble.JacobiMean.meanE_pi_div_two_nonneg d L
  have hint : ∀ x y : ℝ, IntervalIntegrable (fun θ ↦ HarmonicEnsemble.jacobiU d L θ ^ 2)
      volume x y := fun x y ↦ (continuous_jacobiU_sq hd L).intervalIntegrable x y
  have hend : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ Real.pi → y - x = a →
      |∫ θ in x..y, HarmonicEnsemble.jacobiU d L θ ^ 2| ≤ Cu ^ 2 / L ^ 2 := by
    intro x y hx hxy hy hxa
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y)
      (C := Cu ^ 2 / L) (f := fun θ ↦ HarmonicEnsemble.jacobiU d L θ ^ 2) fun θ hθ ↦ by
        rw [uIoc_of_le hxy] at hθ
        have h := hu L (by omega) θ ⟨hx.trans hθ.1.le, hθ.2.trans hy⟩
        have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
        rw [sq_abs, div_pow, Real.sq_sqrt hL'.le] at h'
        rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [hxa, abs_of_pos h1, Real.norm_eq_abs] at h
    refine h.trans_eq ?_
    rw [ha]
    ring
  have he1 := hend 0 a le_rfl h1.le (by linarith) (sub_zero a)
  have he2 := hend (Real.pi - a) Real.pi (by linarith) (by linarith) le_rfl (sub_sub_cancel _ _)
  set F : ℝ → ℝ := fun t ↦ E / 2 * (1 + Real.cos ((2 * L + d) * t - φ)) with hF
  have hFc : Continuous F := by fun_prop
  have hmid : |(∫ θ in a..(Real.pi - a), HarmonicEnsemble.jacobiU d L θ ^ 2) -
      ∫ θ in a..(Real.pi - a), F θ| ≤ C * E / L * (2 * Real.log (Real.pi * L)) := by
    rw [← intervalIntegral.integral_sub (hint _ _) (hFc.intervalIntegrable _ _)]
    obtain ⟨hi, heq⟩ := integral_inv_add_inv_sub h1 hab
    have h := intervalIntegral.norm_integral_le_of_norm_le hab
      (f := fun θ ↦ HarmonicEnsemble.jacobiU d L θ ^ 2 - F θ)
      (g := fun θ ↦ C * E / L * (θ⁻¹ + (Real.pi - θ)⁻¹)) (.of_forall fun θ hθ ↦ by
        have hθ' : θ ∈ Icc a (Real.pi - a) := Ioc_subset_Icc_self hθ
        obtain ⟨ht0, htπ, _⟩ := HarmonicEnsemble.JacobiMean.mem_Icc_facts hL hθ'
        refine (hφ hL θ hθ').trans ?_
        have h4 : (HarmonicEnsemble.JacobiMean.meanDist θ)⁻¹ ≤ θ⁻¹ + (Real.pi - θ)⁻¹ := by
          have h5 : 0 ≤ θ⁻¹ := inv_nonneg.2 ht0.le
          have h6 : 0 ≤ (Real.pi - θ)⁻¹ := inv_nonneg.2 (by linarith)
          unfold HarmonicEnsemble.JacobiMean.meanDist
          rcases min_choice θ (Real.pi - θ) with h | h <;> rw [h] <;> linarith
        have h7 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ C * E / L by positivity)
        refine le_of_eq_of_le ?_ h7
        ring) (hi.const_mul _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, heq] at h
    refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      (by positivity))
    refine Real.log_le_log (div_pos (by linarith) h1) ?_
    have e : Real.pi * L = Real.pi / a := by rw [ha, div_div_eq_mul_div, div_one]
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) h1.le
  have hFint : |(∫ θ in a..(Real.pi - a), F θ) - E * (Real.pi / 2)| ≤ E * (3 / 2 / L) :=
    abs_integral_mul_one_add_cos_sub_le d hL hE0 φ
  have hsplit : ∫ θ in (0 : ℝ)..Real.pi, HarmonicEnsemble.jacobiU d L θ ^ 2 =
      (∫ θ in (0 : ℝ)..a, HarmonicEnsemble.jacobiU d L θ ^ 2) +
      (∫ θ in a..(Real.pi - a), HarmonicEnsemble.jacobiU d L θ ^ 2) +
      ∫ θ in (Real.pi - a)..Real.pi, HarmonicEnsemble.jacobiU d L θ ^ 2 := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  have e : E * (3 / 2 / L + 2 * C * (Real.log (Real.pi * L) / L)) + 2 * Cu ^ 2 / L ^ 2 =
      Cu ^ 2 / L ^ 2 + C * E / L * (2 * Real.log (Real.pi * L)) + E * (3 / 2 / L) +
      Cu ^ 2 / L ^ 2 := by ring
  rw [e, hsplit]
  rw [abs_le] at he1 he2 hmid hFint ⊢
  constructor <;> linarith [he1.1, he1.2, he2.1, he2.2, hmid.1, hmid.2, hFint.1, hFint.2]

/-- `L E₀ → 1/π`. -/
private lemma tendsto_natCast_mul_meanE (hd : 1 ≤ d) :
    Tendsto (fun L : ℕ ↦ (L : ℝ) * HarmonicEnsemble.JacobiMean.meanE d L (Real.pi / 2)) atTop
      (𝓝 Real.pi⁻¹) := by
  have hpi := Real.pi_gt_three
  obtain ⟨C, B, hC, key⟩ := exists_abs_integral_jacobiU_sq_sub_le hd
  set ε : ℕ → ℝ := fun L ↦ 3 / 2 / L + 2 * C * (Real.log (Real.pi * L) / L) with hε
  set δ : ℕ → ℝ := fun L ↦ B / L ^ 2 with hδ
  set I : ℕ → ℝ := fun L ↦ ∫ θ in (0 : ℝ)..Real.pi, HarmonicEnsemble.jacobiU d L θ ^ 2
  set E : ℕ → ℝ := fun L ↦ HarmonicEnsemble.JacobiMean.meanE d L (Real.pi / 2)
  have hlog : Tendsto (fun L : ℕ ↦ Real.log (Real.pi * L) / L) atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop Real.pi_pos)).const_mul Real.pi
    rw [mul_zero] at h
    refine h.congr fun L ↦ ?_
    simp only [Function.comp_apply, id_eq]
    have := Real.pi_ne_zero
    field_simp
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (3 / 2 : ℝ)).add (hlog.const_mul (2 * C))
    rwa [mul_zero, add_zero] at h
  have hLδ : Tendsto (fun L : ℕ ↦ 2 * (L : ℝ) * δ L) atTop (𝓝 0) := by
    refine (tendsto_const_div_atTop_nhds_zero_nat (2 * B)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have : (0 : ℝ) < L := by exact_mod_cast hL
    simp only [hδ]
    field_simp
  have h2I : Tendsto (fun L : ℕ ↦ 2 * (L : ℝ) * I L) atTop (𝓝 1) :=
    tendsto_two_mul_integral_jacobiU_sq d hd
  have hlo := (h2I.sub hLδ).div (tendsto_const_nhds.add (hε0.const_mul 2))
    (show Real.pi + 2 * 0 ≠ 0 by positivity)
  have hup := (h2I.add hLδ).div (tendsto_const_nhds.sub (hε0.const_mul 2))
    (show Real.pi - 2 * 0 ≠ 0 by
      rw [mul_zero, sub_zero]
      exact Real.pi_ne_zero)
  simp only [mul_zero, sub_zero, add_zero, one_div] at hlo hup
  have hsmall : ∀ᶠ L in atTop, 2 * ε L < Real.pi := by
    have h := hε0.const_mul 2
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds Real.pi_pos)
  have hbounds : ∀ᶠ L : ℕ in atTop,
      (2 * (L : ℝ) * I L - 2 * L * δ L) / (Real.pi + 2 * ε L) ≤ L * E L ∧
        L * E L ≤ (2 * (L : ℝ) * I L + 2 * L * δ L) / (Real.pi - 2 * ε L) := by
    filter_upwards [eventually_ge_atTop 2, hsmall] with L hL hεL
    have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have hε' : 0 ≤ ε L := by
      have h3 : 0 ≤ Real.log (Real.pi * L) := by
        refine Real.log_nonneg ?_
        have h4 : (2 : ℝ) ≤ L := by exact_mod_cast hL
        nlinarith
      simp only [hε]
      positivity
    have h := key L hL
    rw [abs_le] at h
    have h1 := mul_le_mul_of_nonneg_left h.1 (show 0 ≤ 2 * (L : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left h.2 (show 0 ≤ 2 * (L : ℝ) by positivity)
    constructor
    · rw [div_le_iff₀ (by positivity)]
      nlinarith
    · rw [le_div_iff₀ (by linarith)]
      nlinarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup (hbounds.mono fun _ h ↦ h.1)
    (hbounds.mono fun _ h ↦ h.2)

/-- `π_L / (P_L(1) L^{d/2}) → Γ(d/2) / Γ(d)`. -/
private lemma tendsto_dimPoly_div_eval_one (hd : 1 ≤ d) :
    Tendsto (fun L : ℕ ↦ (HarmonicEnsemble.dimPoly d L : ℝ) /
      (HarmonicEnsemble.jacobiPoly d L).eval 1 / (L : ℝ) ^ ((d : ℝ) / 2)) atTop
      (𝓝 (Real.Gamma ((d : ℝ) / 2) / Real.Gamma d)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := tendsto_Gamma_add_one_add_div (d / 2)
  have h2 := tendsto_Gamma_add_one_add_div d
  have h3 : Tendsto (fun L : ℕ ↦ 1 - (d : ℝ) / 2 / (L + d)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have h := ((h2.div h1 one_ne_zero).mul h3).const_mul
    (Real.Gamma ((d : ℝ) / 2) / Real.Gamma d)
  simp only [sub_zero, div_one, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have e1 := Gamma_natCast_add_one_add L (show (0 : ℝ) < d / 2 by positivity)
  have e2 := Gamma_natCast_add_one_add L hd'
  have e3 : (L : ℝ) ^ (d : ℝ) = (L : ℝ) ^ ((d : ℝ) / 2) * (L : ℝ) ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_add hL']; ring_nf
  have : (0 : ℝ) < (L : ℝ) ^ ((d : ℝ) / 2) := by positivity
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < L + d / 2 by positivity)
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < L + d by positivity)
  have := Real.Gamma_pos_of_pos hd'
  have : (0 : ℝ) < L.factorial := by positivity
  simp only [Pi.div_apply]
  rw [HarmonicEnsemble.dimPoly_div_eval_one hd, e1, e2, e3]
  field_simp
  ring

/-- The limit constant `2 Γ(d/2+1)² / (π Γ(d+1)²)` of `|K_L|²`. -/
def jacobiConst (d : ℕ) : ℝ :=
  2 * Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 / (Real.pi * Real.Gamma (d + 1) ^ 2)

/-- The constant of the asymptotic formula is positive. -/
theorem jacobiConst_pos (d : ℕ) : 0 < jacobiConst d := by
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < d / 2 + 1 by positivity)
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < d + 1 by positivity)
  unfold jacobiConst
  positivity

/-- The amplitudes `(π_L / P_L(1))² E₀ / (2 L^{d-1} c_d)` tend to `1`. -/
private lemma tendsto_amplitude (hd : 1 ≤ d) :
    Tendsto (fun L : ℕ ↦ ((HarmonicEnsemble.dimPoly d L : ℝ) /
        (HarmonicEnsemble.jacobiPoly d L).eval 1) ^ 2 *
        HarmonicEnsemble.JacobiMean.meanE d L (Real.pi / 2) /
        (2 * (L : ℝ) ^ (d - 1) * jacobiConst d)) atTop (𝓝 1) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hc := jacobiConst_pos d
  have h := (((tendsto_dimPoly_div_eval_one hd).pow 2).mul
    (tendsto_natCast_mul_meanE hd)).div_const (2 * jacobiConst d)
  have e : (Real.Gamma ((d : ℝ) / 2) / Real.Gamma d) ^ 2 * Real.pi⁻¹ / (2 * jacobiConst d) =
      1 := by
    have := (Real.Gamma_pos_of_pos (show (0 : ℝ) < d / 2 by positivity)).ne'
    have := (Real.Gamma_pos_of_pos hd').ne'
    have := Real.pi_ne_zero
    rw [jacobiConst, Real.Gamma_add_one hd'.ne',
      Real.Gamma_add_one (show (d : ℝ) / 2 ≠ 0 by positivity)]
    field_simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 : ((L : ℝ) ^ ((d : ℝ) / 2)) ^ 2 = (L : ℝ) ^ (d - 1) * L := by
    rw [← pow_succ, Nat.sub_add_cancel hd, ← Real.rpow_mul_natCast hL'.le, Nat.cast_ofNat,
      div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  rw [div_pow, h1]
  field_simp

/-- The asymptotic formula (17): there are amplitudes `κ_L → 1` and phases `φ_L` such that
`|K_L|² sin^{d+1}(θ/2) cos^{d-1}(θ/2) / L^{d-1}` is
`c_d κ_L (1 + cos ((2L+d) θ - φ_L)) + O(1/(L sin θ))`, uniformly in `1/L ≤ θ ≤ π - 1/L`. -/
theorem exists_abs_norm_harmonicKernel_sq_sub_le (hd : 1 ≤ d) :
    ∃ (C : ℝ) (κ φ : ℕ → ℝ), 0 < C ∧ Tendsto κ atTop (𝓝 1) ∧ ∀ L : ℕ, 2 ≤ L → ∀ x y : Sph d,
      1 / (L : ℝ) ≤ geoDist x y → geoDist x y ≤ Real.pi - 1 / L →
      |‖harmonicKernel d L x y‖ ^ 2 * (Real.sin (geoDist x y / 2) ^ (d + 1) *
          Real.cos (geoDist x y / 2) ^ (d - 1)) / (L : ℝ) ^ (d - 1) -
        jacobiConst d * κ L * (1 + Real.cos ((2 * L + d) * geoDist x y - φ L))| ≤
        C / (L * Real.sin (geoDist x y)) := by
  obtain ⟨C, hC, hmain⟩ := exists_abs_jacobiU_sq_sub_le hd
  choose φ hφ using hmain
  set A : ℕ → ℝ := fun L ↦ (HarmonicEnsemble.dimPoly d L : ℝ) /
    (HarmonicEnsemble.jacobiPoly d L).eval 1
  set E : ℕ → ℝ := fun L ↦ HarmonicEnsemble.JacobiMean.meanE d L (Real.pi / 2)
  have hc := jacobiConst_pos d
  set κ : ℕ → ℝ := fun L ↦ A L ^ 2 * E L / (2 * (L : ℝ) ^ (d - 1) * jacobiConst d) with hκ
  have hκ1 : Tendsto κ atTop (𝓝 1) := tendsto_amplitude hd
  obtain ⟨B, hB⟩ := hκ1.bddAbove_range
  refine ⟨2 * jacobiConst d * |B| * C + 1, κ, φ, by positivity, hκ1,
    fun L hL x y h1 h2 ↦ ?_⟩
  have hL' : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set θ := geoDist x y
  have hθI : θ ∈ Icc (1 / (L : ℝ)) (Real.pi - 1 / L) := ⟨h1, h2⟩
  obtain ⟨ht0, htπ, _⟩ := HarmonicEnsemble.JacobiMean.mem_Icc_facts hL hθI
  have := HarmonicEnsemble.JacobiMean.meanDist_pos ht0 htπ
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
  have hsm : Real.sin θ ≤ HarmonicEnsemble.JacobiMean.meanDist θ := by
    refine le_min (Real.sin_le ht0.le) ?_
    have h := Real.sin_le (show 0 ≤ Real.pi - θ by linarith)
    rwa [Real.sin_pi_sub] at h
  have : 0 ≤ E L := HarmonicEnsemble.JacobiMean.meanE_pi_div_two_nonneg d L
  have hcos : Real.cos θ = HarmonicEnsemble.sphInner x y := cos_geoDist x y
  have hK : ‖harmonicKernel d L x y‖ ^ 2 * (Real.sin (θ / 2) ^ (d + 1) *
      Real.cos (θ / 2) ^ (d - 1)) = A L ^ 2 * HarmonicEnsemble.jacobiU d L θ ^ 2 := by
    have h : ‖harmonicKernel d L x y‖ ^ 2 = A L ^ 2 *
        (HarmonicEnsemble.jacobiPoly d L).eval (HarmonicEnsemble.sphInner x y) ^ 2 :=
      HarmonicEnsemble.norm_sq_harmonicKernel d L x y
    rw [h, ← hcos, HarmonicEnsemble.jacobiU_sq hd L ht0.le htπ.le]
    ring
  have : (0 : ℝ) < (L : ℝ) ^ (d - 1) := by positivity
  have hcκ : jacobiConst d * κ L = A L ^ 2 / (L : ℝ) ^ (d - 1) * (E L / 2) := by
    simp only [hκ]
    field_simp
  have e : ‖harmonicKernel d L x y‖ ^ 2 * (Real.sin (θ / 2) ^ (d + 1) *
        Real.cos (θ / 2) ^ (d - 1)) / (L : ℝ) ^ (d - 1) -
      jacobiConst d * κ L * (1 + Real.cos ((2 * L + d) * θ - φ L)) =
      A L ^ 2 / (L : ℝ) ^ (d - 1) * (HarmonicEnsemble.jacobiU d L θ ^ 2 -
        E L / 2 * (1 + Real.cos ((2 * L + d) * θ - φ L))) := by
    rw [hK, hcκ]
    ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ A L ^ 2 / (L : ℝ) ^ (d - 1))]
  refine (mul_le_mul_of_nonneg_left (hφ L hL θ hθI) (by positivity)).trans ?_
  have e2 : A L ^ 2 / (L : ℝ) ^ (d - 1) *
        (C * E L / (L * HarmonicEnsemble.JacobiMean.meanDist θ)) =
      2 * jacobiConst d * κ L * C / (L * HarmonicEnsemble.JacobiMean.meanDist θ) := by
    rw [show 2 * jacobiConst d * κ L * C = 2 * (jacobiConst d * κ L) * C by ring, hcκ]
    ring
  rw [e2]
  have hκB : κ L ≤ |B| := (hB ⟨L, rfl⟩).trans (le_abs_self B)
  have hnum : 2 * jacobiConst d * κ L * C ≤ 2 * jacobiConst d * |B| * C + 1 := by
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hκB (show 0 ≤ 2 * jacobiConst d by positivity)) hC
    linarith
  exact div_le_div₀ (by positivity) hnum (by positivity)
    (mul_le_mul_of_nonneg_left hsm hL'.le)

end LinearStatistics
