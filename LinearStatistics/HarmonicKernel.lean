/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Kernels
public import HarmonicEnsemble.Special.JacobiBounds
public import HarmonicEnsemble.Special.JacobiMean.Energy
public import HarmonicEnsemble.Special.JacobiMean.Value
public import HarmonicEnsemble.Kernel.Reproducing
public import HarmonicEnsemble.Linear.Constant
import HarmonicEnsemble.Sphere.Jacobi

/-!
# The kernel of the harmonic ensemble

The bound (16) and the asymptotic formula of the Jacobi polynomials (Szegő 8.21.13), in the form
that the proofs of Theorems 2.2 and 2.3 use: for the square of the kernel, with a free phase.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

namespace LinearStatistics

/-- `∏_{j<n} (s + j) = Γ(s + n) / Γ(s)`. -/
theorem prod_add_natCast_eq_Gamma_div (s : ℝ) (hs : 0 < s) (n : ℕ) :
    (∏ j ∈ Finset.range n, (s + j)) = Real.Gamma (s + n) / Real.Gamma s := by
  induction n with
  | zero => simp [(Real.Gamma_pos_of_pos hs).ne']
  | succ n ih =>
    have h : s + (n : ℝ) ≠ 0 := by positivity
    rw [Finset.prod_range_succ, ih, Nat.cast_succ, ← add_assoc, Real.Gamma_add_one h]; ring

/-- `Γ(L+1+s) / (L! L^s) → 1`. -/
theorem tendsto_Gamma_add_one_add_div (s : ℝ) (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ Real.Gamma (n + 1 + s) / (n.factorial * (n : ℝ) ^ s)) atTop (𝓝 1) := by
  have hG := Real.Gamma_pos_of_pos hs
  have h := (tendsto_const_nhds (x := Real.Gamma s)).div (Real.GammaSeq_tendsto_Gamma s) hG.ne'
  rw [div_self hG.ne'] at h
  refine h.congr fun n ↦ ?_
  have h1 := prod_add_natCast_eq_Gamma_div s hs (n + 1)
  push_cast at h1
  simp only [Pi.div_apply, Real.GammaSeq]
  rw [h1, show s + ((n : ℝ) + 1) = n + 1 + s by ring]
  rcases eq_or_ne ((n : ℝ) ^ s) 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- `2 L ∫ u_L² → 1`. -/
theorem tendsto_two_mul_integral_jacobiU_sq (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun L : ℕ ↦ 2 * (L : ℝ) * ∫ θ in (0 : ℝ)..Real.pi, HarmonicEnsemble.jacobiU d L θ ^ 2)
      atTop (𝓝 1) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := tendsto_Gamma_add_one_add_div (d / 2) (by positivity)
  have h2 := tendsto_Gamma_add_one_add_div d hd'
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
  have e1 : Real.Gamma ((L : ℝ) + 1 + d / 2) = (L + d / 2) * Real.Gamma (L + d / 2) := by
    rw [show (L : ℝ) + 1 + d / 2 = (L + d / 2) + 1 by ring, Real.Gamma_add_one (by positivity)]
  have e2 : Real.Gamma ((L : ℝ) + 1 + d) = (L + d) * Real.Gamma (L + d) := by
    rw [show (L : ℝ) + 1 + d = (L + d) + 1 by ring, Real.Gamma_add_one (by positivity)]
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
    IsProjectionKernel (normSphereMeasure d) (harmonicKernel d L) := by
  sorry

/-- The harmonic ensemble has `π_L` points. -/
theorem hasTrace_harmonicKernel (d L : ℕ) :
    HasTrace (normSphereMeasure d) (harmonicKernel d L) (spherePolysDim d L) := by
  sorry

/-- `K_L(x, x) = π_L`. -/
theorem harmonicKernel_self (d L : ℕ) (x : Sph d) :
    harmonicKernel d L x x = (spherePolysDim d L : ℂ) := by
  sorry

/-- `π_L / L^d → 2/Γ(d+1)`, formula (4). -/
theorem tendsto_spherePolysDim_div (hd : 1 ≤ d) :
    Tendsto (fun L : ℕ ↦ (spherePolysDim d L : ℝ) / (L : ℝ) ^ d) atTop
      (𝓝 (2 / Real.Gamma (d + 1))) := by
  sorry

/-- The bound (16): `|K_L(x, y)| ≤ C L^d / (1 + L θ)`, where `θ = d(x, y)`. -/
theorem exists_norm_harmonicKernel_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ x y : Sph d,
      ‖harmonicKernel d L x y‖ ≤ C * (L : ℝ) ^ d / (1 + L * geoDist x y) := by
  sorry

/-- The limit constant `2 Γ(d/2+1)² / (π Γ(d+1)²)` of `|K_L|²`. -/
def jacobiConst (d : ℕ) : ℝ :=
  2 * Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 / (Real.pi * Real.Gamma (d + 1) ^ 2)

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
  sorry

end LinearStatistics
