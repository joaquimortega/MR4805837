/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import LinearStatistics.Variance
public import LinearStatistics.NormRepresentationSphere
public import LinearStatistics.SphereBoundary
public import AnalysisToolkit.Sphere.Stereographic
public import AnalysisToolkit.Sphere.PolynomialKernel

/-!
# The spherical ensemble

Lemma 2.16 and Theorems 2.5 and 2.6 of the paper.

## Implementation notes

* The orthonormal functions of the kernel are pulled back to the plane, where they are the
  conjugates of the coordinates of `AnalysisToolkit.sphereCoherentVector`.
* SIMPLIFICATION: the mollifiers have mass one as soon as `0 < C_{p,N} < ∞`, which follows from
  the convergence of `C_{p,N}`; no separate study of the masses at finite `N` is needed.
* The hypothesis `1 ≤ N` of `isProjectionKernel_sphericalKernel` is not used: for `N = 0` the
  kernel is zero. It is kept because the statements are frozen; the linter reports it.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal InnerProductSpace
open ProbabilityTheory

namespace LinearStatistics

/-! ### The kernel -/

private theorem spinor_coherent_coord (x : Sph 2) :
    (x : Amb 2) 0 ^ 2 + (x : Amb 2) 1 ^ 2 + (x : Amb 2) 2 ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (x : Amb 2)
  rw [norm_eq_of_mem_sphere x, Fin.sum_univ_three] at h
  linarith

/-- The Hopf map: `|⟨s(x), s(y)⟩|² = (1 + ⟨x, y⟩) / 2`. -/
private theorem normSq_spinor_inner (x y : Sph 2) :
    Complex.normSq ((spinor x).1 * (starRingEnd ℂ) (spinor y).1 +
      (spinor x).2 * (starRingEnd ℂ) (spinor y).2) = (1 + ⟪(x : Amb 2), (y : Amb 2)⟫_ℝ) / 2 := by
  have hx := spinor_coherent_coord x
  have hy := spinor_coherent_coord y
  have hxy : ⟪(x : Amb 2), (y : Amb 2)⟫_ℝ = (x : Amb 2) 0 * (y : Amb 2) 0 +
      (x : Amb 2) 1 * (y : Amb 2) 1 + (x : Amb 2) 2 * (y : Amb 2) 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hpole (z : Sph 2) (hz : (z : Amb 2) 2 = 1) : (z : Amb 2) 0 = 0 ∧ (z : Amb 2) 1 = 0 := by
    have h := spinor_coherent_coord z
    rw [hz] at h
    have := sq_nonneg ((z : Amb 2) 0)
    have := sq_nonneg ((z : Amb 2) 1)
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith),
      pow_eq_zero_iff two_ne_zero |>.1 (by linarith)⟩
  have hlt (z : Sph 2) (hz : ¬(z : Amb 2) 2 = 1) : 0 < 1 - (z : Amb 2) 2 := by
    have := spinor_coherent_coord z
    have := sq_nonneg ((z : Amb 2) 0)
    have := sq_nonneg ((z : Amb 2) 1)
    have h2 : (z : Amb 2) 2 ≤ 1 := by nlinarith
    exact sub_pos.2 (lt_of_le_of_ne h2 hz)
  -- the case of one point at the north pole
  have hone (w : Sph 2) (hw : ¬(w : Amb 2) 2 = 1) :
      (((w : Amb 2) 0 ^ 2 + (w : Amb 2) 1 ^ 2) / (2 * (1 - (w : Amb 2) 2))) =
        (1 + (w : Amb 2) 2) / 2 := by
    have h := spinor_coherent_coord w
    have h' := (hlt w hw).ne'
    field_simp
    linear_combination h
  have hsq (t : ℝ) (ht : 0 ≤ t) : √t * √t = t := Real.mul_self_sqrt ht
  rw [hxy]
  by_cases h2x : (x : Amb 2) 2 = 1 <;> by_cases h2y : (y : Amb 2) 2 = 1
  · obtain ⟨a, b⟩ := hpole x h2x
    simp [spinor, h2x, h2y, a, b]
  · obtain ⟨a, b⟩ := hpole x h2x
    have hv := hlt y h2y
    simp only [spinor, h2x, h2y, ↓reduceIte, a, b, one_mul, zero_mul, add_zero, zero_add]
    rw [Complex.normSq_conj, Complex.normSq_div, Complex.normSq_add_mul_I,
      Complex.normSq_ofReal, hsq _ (by positivity), hone y h2y]
  · obtain ⟨a, b⟩ := hpole y h2y
    have hu := hlt x h2x
    simp only [spinor, h2x, h2y, ↓reduceIte, a, b, map_one, map_zero, mul_one, mul_zero, zero_add,
      add_zero]
    rw [Complex.normSq_div, Complex.normSq_add_mul_I, Complex.normSq_ofReal,
      hsq _ (by positivity), hone x h2x]
  · have hu := hlt x h2x
    have hv := hlt y h2y
    have hrew (u : ℝ) (hu : 0 < u) : (√(u / 2) : ℝ) = u / √(2 * u) := by
      rw [eq_div_iff (Real.sqrt_pos.2 (by positivity)).ne', ← Real.sqrt_mul (by positivity),
        show u / 2 * (2 * u) = u ^ 2 by ring, Real.sqrt_sq hu.le]
    simp only [spinor, h2x, h2y, ↓reduceIte]
    rw [hrew _ hu, hrew _ hv]
    set a := (x : Amb 2) 0
    set b := (x : Amb 2) 1
    set c := (y : Amb 2) 0
    set e := (y : Amb 2) 1
    set u := 1 - (x : Amb 2) 2 with hu'
    set v := 1 - (y : Amb 2) 2 with hv'
    have hsu : 0 < √(2 * u) := Real.sqrt_pos.2 (by positivity)
    have hsv : 0 < √(2 * v) := Real.sqrt_pos.2 (by positivity)
    have hz : ((a : ℂ) + b * Complex.I) / (√(2 * u) : ℝ) *
          (starRingEnd ℂ) (((c : ℂ) + e * Complex.I) / (√(2 * v) : ℝ)) +
          ((u / √(2 * u) : ℝ) : ℂ) * (starRingEnd ℂ) ((v / √(2 * v) : ℝ) : ℂ) =
        (((a * c + b * e + u * v : ℝ) : ℂ) + ((b * c - a * e : ℝ) : ℂ) * Complex.I) /
          ((√(2 * u) * √(2 * v) : ℝ) : ℂ) := by
      simp only [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      have h1 : ((√(2 * u) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsu.ne'
      have h2 : ((√(2 * v) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsv.ne'
      field_simp
      linear_combination (-(b : ℂ) * e) * Complex.I_sq
    rw [hz, Complex.normSq_div, Complex.normSq_add_mul_I, Complex.normSq_ofReal,
      mul_mul_mul_comm, hsq _ (by positivity), hsq _ (by positivity)]
    have hx2 : (x : Amb 2) 2 = 1 - u := by rw [hu']; ring
    have hy2 : (y : Amb 2) 2 = 1 - v := by rw [hv']; ring
    rw [hx2] at hx ⊢
    rw [hy2] at hy ⊢
    have hu0 := hu.ne'
    have hv0 := hv.ne'
    field_simp
    linear_combination (c ^ 2 + e ^ 2) * hx + (u * (2 - u)) * hy

/-- `|K_N(x, y)|² = N² (1 - |x - y|²/4)^{N-1}`. -/
theorem norm_sphericalKernel_sq (N : ℕ) (x y : Sph 2) :
    ‖sphericalKernel N x y‖ ^ 2 = N ^ 2 * (1 - dist x y ^ 2 / 4) ^ (N - 1) := by
  have h : 1 - dist x y ^ 2 / 4 = (1 + ⟪(x : Amb 2), (y : Amb 2)⟫_ℝ) / 2 := by
    rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, norm_eq_of_mem_sphere x,
      norm_eq_of_mem_sphere y]
    ring
  rw [h, ← normSq_spinor_inner, sphericalKernel, norm_mul, Complex.norm_natCast, norm_pow,
    mul_pow, ← pow_mul, mul_comm (N - 1), pow_mul, Complex.sq_norm]

/-- `|K_N(x, y)|² = N² cos^{2(N-1)}(d(x, y)/2)`, with the geodesic distance. -/
theorem norm_sphericalKernel_sq_eq_cos (N : ℕ) (x y : Sph 2) :
    ‖sphericalKernel N x y‖ ^ 2 = N ^ 2 * Real.cos (geoDist x y / 2) ^ (2 * (N - 1)) := by
  have h1 := abs_le.1 (abs_real_inner_le_norm (x : Amb 2) (y : Amb 2))
  rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one] at h1
  have h : Real.cos (geoDist x y / 2) ^ 2 = 1 - dist x y ^ 2 / 4 := by
    rw [Real.cos_sq, mul_div_cancel₀ _ (two_ne_zero' ℝ), geoDist, Real.cos_arccos h1.1 h1.2,
      Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, norm_eq_of_mem_sphere x,
      norm_eq_of_mem_sphere y]
    ring
  rw [norm_sphericalKernel_sq, pow_mul, h]

/-- The orthonormal functions `√(N (N-1 choose k)) s₁ᵏ s₂^{N-1-k}`. -/
private def sphericalBasis (N : ℕ) (k : Fin N) (x : Sph 2) : ℂ :=
  (√(N * (N - 1).choose k) : ℝ) * (spinor x).1 ^ (k : ℕ) * (spinor x).2 ^ (N - 1 - k)

private theorem sphericalKernel_eq_finiteRankKernel (N : ℕ) :
    sphericalKernel N = TauCeti.finiteRankKernel (sphericalBasis N) := by
  ext x y
  rw [TauCeti.finiteRankKernel_def]
  cases N with
  | zero => simp [sphericalKernel]
  | succ n =>
    rw [sphericalKernel, Nat.add_sub_cancel, add_pow, Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h : ((√((n + 1 : ℕ) * n.choose k) : ℝ) : ℂ) * (√((n + 1 : ℕ) * n.choose k) : ℝ) =
        ((n + 1 : ℕ) : ℂ) * (n.choose k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast
      ring
    simp only [sphericalBasis, Nat.add_sub_cancel, star_mul', star_pow, RCLike.star_def,
      Complex.conj_ofReal, mul_pow]
    linear_combination (-((spinor x).1 ^ (k : ℕ) * (spinor x).2 ^ (n - k) *
      (starRingEnd ℂ) (spinor y).1 ^ (k : ℕ) * (starRingEnd ℂ) (spinor y).2 ^ (n - k))) * h

private theorem measurable_spinor : Measurable spinor := by
  unfold spinor
  refine Measurable.ite ?_ measurable_const (by fun_prop)
  exact measurableSet_eq_fun (by fun_prop) measurable_const

private theorem measurable_sphericalBasis (N : ℕ) (k : Fin N) :
    Measurable (sphericalBasis N k) := by
  have h := measurable_spinor
  unfold sphericalBasis
  fun_prop

private theorem norm_spinor_le (x : Sph 2) : ‖(spinor x).1‖ ≤ 1 ∧ ‖(spinor x).2‖ ≤ 1 := by
  have h := normSq_spinor_inner x x
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, Complex.mul_conj, Complex.mul_conj,
    ← Complex.ofReal_add, Complex.normSq_ofReal] at h
  have h1 := Complex.normSq_nonneg (spinor x).1
  have h2 := Complex.normSq_nonneg (spinor x).2
  have h3 : Complex.normSq (spinor x).1 + Complex.normSq (spinor x).2 = 1 := by nlinarith
  simp only [Complex.normSq_eq_norm_sq] at h1 h2 h3
  constructor <;>
    nlinarith [norm_nonneg (spinor x).1, norm_nonneg (spinor x).2]

private theorem memLp_sphericalBasis (N : ℕ) (k : Fin N) :
    MemLp (sphericalBasis N k) 2 (normSphereMeasure 2) := by
  refine MemLp.of_bound (measurable_sphericalBasis N k).aestronglyMeasurable
    (√(N * (N - 1).choose k)) (Eventually.of_forall fun x ↦ ?_)
  rw [sphericalBasis, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
  refine mul_le_of_le_one_right (Real.sqrt_nonneg _) ?_
  have h1 : ‖(spinor x).1‖ ^ (k : ℕ) ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_spinor_le x).1
  have h2 : ‖(spinor x).2‖ ^ (N - 1 - k) ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (norm_spinor_le x).2
  exact (mul_le_of_le_one_left (by positivity) h1).trans h2

/-- The normalized area of `𝕊²` is the image of the chordal measure of the plane. -/
private theorem normSphereMeasure_two_eq_map :
    normSphereMeasure 2 = chordalMeasure.map sphereOfComplex := by
  have h : (sphereMeasure 2) univ = ENNReal.ofReal (4 * Real.pi) := toSphere_univ_fin_three
  rw [map_sphereOfComplex_chordalMeasure, normSphereMeasure, h]

private theorem spinor_sphereOfComplex (z : ℂ) :
    spinor (sphereOfComplex z) =
      (z / (√(1 + ‖z‖ ^ 2) : ℝ), 1 / ((√(1 + ‖z‖ ^ 2) : ℝ) : ℂ)) := by
  have hpos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have hs : 0 < √(1 + ‖z‖ ^ 2) := Real.sqrt_pos.2 hpos
  have h0 : (sphereOfComplex z : Amb 2) 0 = 2 * z.re / (1 + ‖z‖ ^ 2) := rfl
  have h1 : (sphereOfComplex z : Amb 2) 1 = 2 * z.im / (1 + ‖z‖ ^ 2) := rfl
  have h2 : (sphereOfComplex z : Amb 2) 2 = (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) := rfl
  have hne : ¬(sphereOfComplex z : Amb 2) 2 = 1 := by
    rw [h2, div_eq_one_iff_eq hpos.ne']
    intro h
    linarith
  have hu : 1 - (sphereOfComplex z : Amb 2) 2 = 2 / (1 + ‖z‖ ^ 2) := by
    rw [h2]
    field_simp
    ring
  have hA : √(2 * (2 / (1 + ‖z‖ ^ 2))) = 2 / √(1 + ‖z‖ ^ 2) := by
    rw [show 2 * (2 / (1 + ‖z‖ ^ 2)) = 2 ^ 2 / (1 + ‖z‖ ^ 2) by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq zero_le_two]
  have hB : √(2 / (1 + ‖z‖ ^ 2) / 2) = 1 / √(1 + ‖z‖ ^ 2) := by
    rw [show 2 / (1 + ‖z‖ ^ 2) / 2 = 1 / (1 + ‖z‖ ^ 2) by ring,
      Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [spinor, ite_eq_right hne, hu, hA, hB, h0, h1]
  refine Prod.ext ?_ (by push_cast; rfl)
  have hz : ((2 * z.re / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) +
      ((2 * z.im / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I = ((2 / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * z := by
    conv_rhs => rw [← Complex.re_add_im z]
    rw [Complex.re_add_im z]
    conv_rhs => arg 2; rw [← Complex.re_add_im z]
    push_cast
    ring
  have hs' : (√(1 + ‖z‖ ^ 2)) ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt hpos.le
  have hc : (2 / (1 + ‖z‖ ^ 2)) / (2 / √(1 + ‖z‖ ^ 2)) = 1 / √(1 + ‖z‖ ^ 2) := by
    rw [div_div_div_eq, div_eq_div_iff (by positivity) hs.ne']
    linear_combination 2 * hs'
  change (_ + _ * Complex.I) / _ = _
  rw [hz, mul_div_right_comm, ← Complex.ofReal_div, hc]
  push_cast
  ring

private theorem sphericalBasis_sphereOfComplex {n : ℕ} (k : Fin (n + 1)) (z : ℂ) :
    sphericalBasis (n + 1) k (sphereOfComplex z) =
      (starRingEnd ℂ) (sphereCoherentVector n z k) := by
  have hk : (k : ℕ) ≤ n := Nat.le_of_lt_succ k.isLt
  have hs : ((√(1 + ‖z‖ ^ 2) : ℝ) : ℂ) ^ (k : ℕ) * ((√(1 + ‖z‖ ^ 2) : ℝ) : ℂ) ^ (n - k) =
      ((√(1 + ‖z‖ ^ 2) : ℝ) : ℂ) ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  simp only [sphericalBasis, spinor_sphereOfComplex, Nat.add_sub_cancel, sphereCoherentVector,
    map_div₀, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_conj]
  rw [div_pow, div_pow, one_pow, mul_assoc, div_mul_div_comm, mul_one, hs, Complex.ofReal_pow,
    mul_div_assoc]
  push_cast
  rfl

private theorem integral_sphericalBasis_mul_star (N : ℕ) (j k : Fin N) :
    ∫ x, sphericalBasis N j x * star (sphericalBasis N k x) ∂normSphereMeasure 2 =
      if j = k then 1 else 0 := by
  cases N with
  | zero => exact j.elim0
  | succ n =>
    have hm : AEStronglyMeasurable
        (fun x ↦ sphericalBasis (n + 1) j x * star (sphericalBasis (n + 1) k x))
        (chordalMeasure.map sphereOfComplex) :=
      ((measurable_sphericalBasis _ j).mul
        (continuous_star.measurable.comp (measurable_sphericalBasis _ k))).aestronglyMeasurable
    rw [normSphereMeasure_two_eq_map,
      integral_map continuous_sphereOfComplex.measurable.aemeasurable hm]
    have h := integral_inner_sphereCoherentVector n (EuclideanSpace.single k (1 : ℂ))
      (EuclideanSpace.single j (1 : ℂ))
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one,
      one_mul, PiLp.single_apply] at h
    refine (integral_congr_ae (Eventually.of_forall fun z ↦ ?_)).trans (h.trans (by simp))
    simp only [sphericalBasis_sphereOfComplex, RCLike.star_def, Complex.conj_conj]
    exact mul_comm _ _

/-- The kernel of the spherical ensemble is a projection kernel. -/
theorem isProjectionKernel_sphericalKernel {N : ℕ} (hN : 1 ≤ N) :
    IsProjectionKernel (normSphereMeasure 2) (sphericalKernel N) := by
  rw [sphericalKernel_eq_finiteRankKernel]
  exact isProjectionKernel_of_orthonormal (measurable_sphericalBasis N) (memLp_sphericalBasis N)
    (integral_sphericalBasis_mul_star N)

/-- The spherical ensemble has `N` points. -/
theorem hasTrace_sphericalKernel (N : ℕ) :
    HasTrace (normSphereMeasure 2) (sphericalKernel N) N := by
  rw [sphericalKernel_eq_finiteRankKernel]
  simpa only [Fintype.card_fin] using
    hasTrace_finiteRankKernel (memLp_sphericalBasis N) (integral_sphericalBasis_mul_star N)

/-- The constant `C_{p,N} = N^{(p-2)/2} ∫ |K_N(x, y)|² d(x, y)^p dσ(x)` of Lemma 2.16. -/
def sphericalMass (p : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((N : ℝ) ^ ((p - 2) / 2)) * sphereMass 2 fun r ↦
    ENNReal.ofReal (N ^ 2 * Real.cos (r / 2) ^ (2 * (N - 1)) * r ^ p)

/-- The mollifiers `ϱ_{p,N}(r) = N^{(p-2)/2} K_N(r)² r^p / C_{p,N}` of Lemma 2.16. -/
def sphericalMollifier (p : ℝ) (N : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((N : ℝ) ^ ((p - 2) / 2) *
    (N ^ 2 * Real.cos (r / 2) ^ (2 * (N - 1)) * r ^ p)) / sphericalMass p N

/-! ### The masses -/

private theorem sphereArea_one_div_two_normRep :
    sphereArea 1 / sphereArea 2 = 1 / 2 ∧ sphereArea 2 = 4 * Real.pi := by
  have h1 : sphereArea 1 = 2 * Real.pi := by
    rw [sphereArea]
    norm_num
  have h2 : sphereArea 2 = 4 * Real.pi := by
    have h : Real.Gamma (3 / 2) = √Real.pi / 2 := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    have h' : Real.pi ^ (3 / 2 : ℝ) = Real.pi * √Real.pi := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hs : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    rw [sphereArea, show (((2 : ℕ) : ℝ) + 1) / 2 = 3 / 2 by norm_num, h, h']
    field_simp
    ring
  refine ⟨?_, h2⟩
  rw [h1, h2]
  field_simp
  ring

/-- The integration by parts of Lemma 2.16. -/
private theorem integral_cos_pow_mul_sin {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    ∫ r in (0 : ℝ)..Real.pi, (N : ℝ) ^ 2 * Real.cos (r / 2) ^ (2 * (N - 1)) * r ^ (k + 1) *
        Real.sin r =
      2 * N * (k + 1) * ∫ r in (0 : ℝ)..Real.pi, Real.cos (r / 2) ^ (2 * N) * r ^ k := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  set u : ℝ → ℝ := fun r ↦ r ^ (k + 1)
  set u' : ℝ → ℝ := fun r ↦ (k + 1) * r ^ k
  set v : ℝ → ℝ := fun r ↦ -(Real.cos (r / 2) ^ (2 * N)) / N
  set v' : ℝ → ℝ := fun r ↦ Real.cos (r / 2) ^ (2 * N - 1) * Real.sin (r / 2)
  have hu (r : ℝ) : HasDerivAt u (u' r) r := by
    simpa [u, u'] using hasDerivAt_pow (k + 1) r
  have hv (r : ℝ) : HasDerivAt v (v' r) r := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2) r := (hasDerivAt_id r).div_const 2
    have h2 := ((h1.cos.pow (2 * N)).neg).div_const (N : ℝ)
    refine h2.congr_deriv ?_
    simp only [v']
    push_cast
    field_simp
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := Real.pi)
    (fun r _ ↦ hu r) (fun r _ ↦ hv r)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h0 : u 0 = 0 := by simp [u]
  have hπ : v Real.pi = 0 := by
    simp [v, Real.cos_pi_div_two, show N ≠ 0 by omega]
  rw [h0, hπ, mul_zero, zero_mul, sub_zero, zero_sub] at h
  have e1 : ∫ r in (0 : ℝ)..Real.pi, (N : ℝ) ^ 2 * Real.cos (r / 2) ^ (2 * (N - 1)) *
        r ^ (k + 1) * Real.sin r =
      2 * (N : ℝ) ^ 2 * ∫ r in (0 : ℝ)..Real.pi, u r * v' r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hs : Real.sin r = 2 * Real.sin (r / 2) * Real.cos (r / 2) := by
      rw [← Real.sin_two_mul, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
    have hp : 2 * N - 1 = 2 * (N - 1) + 1 := by omega
    simp only [u, v', hs, hp, pow_succ]
    ring
  have e2 : ∫ r in (0 : ℝ)..Real.pi, u' r * v r =
      -(((k : ℝ) + 1) / N) * ∫ r in (0 : ℝ)..Real.pi, Real.cos (r / 2) ^ (2 * N) * r ^ k := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    simp only [u', v]
    ring
  rw [e1, h, e2]
  field_simp

/-- The mass after the integration by parts. -/
private theorem sphericalMass_eq {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    sphericalMass (k + 1 : ℕ) N = ENNReal.ofReal ((k + 1) *
      (√N ^ (k + 1) * ∫ r in (0 : ℝ)..Real.pi, Real.cos (r / 2) ^ (2 * N) * r ^ k)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set g : ℝ → ℝ := fun r ↦ (N : ℝ) ^ 2 * Real.cos (r / 2) ^ (2 * (N - 1)) * r ^ (k + 1) *
    Real.sin r with hg
  have hgc : Continuous g := by fun_prop
  have h1 : (sphereMass 2 fun r ↦ ENNReal.ofReal
        (N ^ 2 * Real.cos (r / 2) ^ (2 * (N - 1)) * r ^ ((k + 1 : ℕ) : ℝ))) =
      ENNReal.ofReal (1 / 2 * ∫ r in (0 : ℝ)..Real.pi, g r) := by
    have h0 : ∀ r ∈ Ioo 0 Real.pi, 0 ≤ g r := fun r hr ↦ by
      have h2 : 0 ≤ Real.cos (r / 2) ^ (2 * (N - 1)) := by
        rw [pow_mul]
        positivity
      have h3 := Real.sin_pos_of_mem_Ioo hr
      have h4 := hr.1
      positivity
    rw [sphereMass, show (2 : ℕ) - 1 = 1 from rfl, sphereArea_one_div_two_normRep.1,
      ENNReal.ofReal_mul (by positivity), intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_Ioc_eq_integral_Ioo, ofReal_integral_eq_lintegral_ofReal
        (hgc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall h0))]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have h2 : 0 ≤ Real.cos (r / 2) ^ (2 * (N - 1)) := by
      rw [pow_mul]
      positivity
    have h4 := hr.1
    rw [Real.rpow_natCast, pow_one, hg, ← ENNReal.ofReal_mul (by positivity)]
  have h2 : (N : ℝ) ^ ((((k + 1 : ℕ) : ℝ) - 2) / 2) * N = √N ^ (k + 1) := by
    nth_rewrite 2 [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN0, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hN0.le]
    congr 1
    push_cast
    ring
  rw [sphericalMass, h1, ← ENNReal.ofReal_mul (by positivity), hg, integral_cos_pow_mul_sin hN,
    ← h2]
  congr 1
  ring

/-- `cos u ≤ e^{-u²/2}` on `[0, π/2)`. -/
private theorem cos_le_exp_neg_sq_div_two_normRep {u : ℝ} (h0 : 0 ≤ u) (h1 : u < Real.pi / 2) :
    Real.cos u ≤ Real.exp (-(u ^ 2 / 2)) := by
  have hanti : AntitoneOn (fun x ↦ Real.cos x * Real.exp (x ^ 2 / 2)) (Ico 0 (Real.pi / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico _ _)
      (f' := fun x ↦ -Real.sin x * Real.exp (x ^ 2 / 2) +
        Real.cos x * (Real.exp (x ^ 2 / 2) * x)) (by fun_prop) (fun x _ ↦ ?_) fun x hx ↦ ?_
    · have h : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) x x := by
        simpa using (hasDerivAt_pow 2 x).div_const 2
      exact ((Real.hasDerivAt_cos x).mul h.exp).hasDerivWithinAt
    · rw [interior_Ico] at hx
      have hc : 0 < Real.cos x :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
      have ht := Real.le_tan hx.1.le hx.2
      rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
      nlinarith [Real.exp_pos (x ^ 2 / 2)]
  have h := hanti ⟨le_rfl, by positivity⟩ ⟨h0, h1⟩ h0
  simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Real.exp_zero, mul_one] at h
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  exact h

private theorem tendsto_cos_pow_normRep (s : ℝ) :
    Tendsto (fun N : ℕ ↦ Real.cos (s / (2 * √N)) ^ (2 * N)) atTop
      (𝓝 (Real.exp (-(s ^ 2 / 4)))) := by
  have hu : Tendsto (fun N : ℕ ↦ s / (2 * √N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop two_pos)
  set g : ℕ → ℝ := fun N ↦ -Real.sin (s / (2 * √N)) ^ 2
  have hg : Tendsto (fun N : ℕ ↦ N * g N) atTop (𝓝 (-(s ^ 2 / 4))) := by
    have h1 : Tendsto (fun N : ℕ ↦ -(s ^ 2 / 4) * Real.sinc (s / (2 * √N)) ^ 2) atTop
        (𝓝 (-(s ^ 2 / 4) * Real.sinc 0 ^ 2)) :=
      tendsto_const_nhds.mul (((Real.continuous_sinc.tendsto 0).comp hu).pow 2)
    rw [Real.sinc_zero, one_pow, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hs : √(N : ℝ) ^ 2 = N := Real.sq_sqrt hN0.le
    have : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.2 hN0).ne'
    have hsin : Real.sin (s / (2 * √N)) =
        Real.sinc (s / (2 * √N)) * (s / (2 * √N)) := by
      rcases eq_or_ne (s / (2 * √N)) 0 with h | h
      · simp [h]
      · rw [Real.sinc_of_ne_zero h, div_mul_cancel₀ _ h]
    simp only [g]
    rw [hsin, mul_pow, div_pow, mul_pow, hs]
    field_simp
    ring
  refine (Real.tendsto_one_add_pow_exp_of_tendsto hg).congr fun N ↦ ?_
  rw [pow_mul, Real.cos_sq']
  rfl

/-- The limit of the rescaled integrals of Lemma 2.16. -/
private theorem tendsto_sqrt_pow_mul_integral (k : ℕ)
    (hi : IntegrableOn (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 4)) * s ^ k) (Ioi 0)) :
    Tendsto (fun N : ℕ ↦
        √N ^ (k + 1) * ∫ r in (0 : ℝ)..Real.pi, Real.cos (r / 2) ^ (2 * N) * r ^ k) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), Real.exp (-(s ^ 2 / 4)) * s ^ k)) := by
  set F : ℕ → ℝ → ℝ := fun N ↦ (Iio (Real.pi * √N)).indicator
    fun s ↦ Real.cos (s / (2 * √N)) ^ (2 * N) * s ^ k
  have hlim : Tendsto (fun N ↦ ∫ s in Ioi (0 : ℝ), F N s) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), Real.exp (-(s ^ 2 / 4)) * s ^ k)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s ↦ Real.exp (-(s ^ 2 / 4)) * s ^ k) (Eventually.of_forall fun N ↦ ?_) ?_ hi ?_
    · have hc : Continuous fun s ↦ Real.cos (s / (2 * √N)) ^ (2 * N) * s ^ k := by fun_prop
      exact hc.aestronglyMeasurable.indicator measurableSet_Iio
    · filter_upwards [eventually_ge_atTop 1] with N hN
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s (hs : 0 < s) ↦ ?_)
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      have : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
      simp only [F, indicator]
      split_ifs with h
      swap
      · rw [norm_zero]
        positivity
      have hu0 : 0 ≤ s / (2 * √N) := by positivity
      have hu1 : s / (2 * √N) < Real.pi / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        calc s < Real.pi * √N := h
          _ = Real.pi / 2 * (2 * √N) := by ring
      have hc : 0 ≤ Real.cos (s / (2 * √N)) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hu1.le⟩
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine (pow_le_pow_left₀ hc (cos_le_exp_neg_sq_div_two_normRep hu0 hu1) _).trans_eq ?_
      rw [← Real.exp_natCast_mul]
      congr 1
      have hs2 : √(N : ℝ) ^ 2 = N := Real.sq_sqrt hN0.le
      rw [div_pow, mul_pow, hs2]
      push_cast
      field_simp
      ring
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s _ ↦ ?_)
      have hev : ∀ᶠ N : ℕ in atTop, s < Real.pi * √N :=
        ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
          Real.pi_pos).eventually_gt_atTop s
      refine ((tendsto_cos_pow_normRep s).mul_const (s ^ k)).congr' ?_
      filter_upwards [hev] with N hN
      exact (indicator_of_mem (show s ∈ Iio (Real.pi * √N) from hN)
        fun s ↦ Real.cos (s / (2 * √N)) ^ (2 * N) * s ^ k).symm
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hsq : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
  have hb : 0 ≤ Real.pi * √N := by positivity
  have h1 : ∫ s in Ioi (0 : ℝ), F N s =
      ∫ s in (0 : ℝ)..Real.pi * √N, Real.cos (s / (2 * √N)) ^ (2 * N) * s ^ k := by
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
      intervalIntegral.integral_of_le hb, integral_Ioc_eq_integral_Ioo]
  have h2 : (fun s ↦ Real.cos (s / (2 * √N)) ^ (2 * N) * s ^ k) =
      fun s ↦ √N ^ k * (fun r ↦ Real.cos (r / 2) ^ (2 * N) * r ^ k) (s / √N) := by
    ext s
    change _ = √N ^ k * (Real.cos (s / √N / 2) ^ (2 * N) * (s / √N) ^ k)
    rw [div_div, mul_comm (√(N : ℝ)) 2, div_pow]
    field_simp
  rw [h1, h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun r ↦ Real.cos (r / 2) ^ (2 * N) * r ^ k) hsq.ne',
    zero_div, mul_div_cancel_right₀ _ hsq.ne', smul_eq_mul, pow_succ, mul_assoc]

private theorem tendsto_sphericalMass_nat (k : ℕ)
    (hi : IntegrableOn (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 4)) * s ^ k) (Ioi 0)) :
    Tendsto (sphericalMass (k + 1 : ℕ)) atTop (𝓝 (ENNReal.ofReal
      ((k + 1) * ∫ s in Ioi (0 : ℝ), Real.exp (-(s ^ 2 / 4)) * s ^ k))) := by
  refine (ENNReal.tendsto_ofReal ((tendsto_sqrt_pow_mul_integral k hi).const_mul _)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (sphericalMass_eq hN k).symm

/-- **Lemma 2.16**: `C_{1,N} → √π`. -/
theorem tendsto_sphericalMass_one :
    Tendsto (sphericalMass 1) atTop (𝓝 (ENNReal.ofReal √Real.pi)) := by
  have hexp : (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 4)) * s ^ 0) =
      fun s ↦ Real.exp (-(1 / 4) * s ^ 2) := by
    ext s
    rw [pow_zero, mul_one]
    ring_nf
  have hi : IntegrableOn (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 4)) * s ^ 0) (Ioi 0) := by
    rw [hexp]
    exact (integrable_exp_neg_mul_sq (by norm_num)).integrableOn
  have h := tendsto_sphericalMass_nat 0 hi
  rw [hexp, integral_gaussian_Ioi] at h
  have h4 : √(Real.pi / (1 / 4)) = 2 * √Real.pi := by
    rw [show Real.pi / (1 / 4) = 2 ^ 2 * Real.pi by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]
  rw [h4] at h
  simpa using h

/-- **Lemma 2.16**: `C_{2,N} → 4`. -/
theorem tendsto_sphericalMass_two : Tendsto (sphericalMass 2) atTop (𝓝 4) := by
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ ↦ -2 * Real.exp (-(s ^ 2 / 4)))
      (Real.exp (-(s ^ 2 / 4)) * s ^ 1) s := by
    have h : HasDerivAt (fun s : ℝ ↦ -(s ^ 2 / 4)) (-(s / 2)) s := by
      refine (((hasDerivAt_pow 2 s).div_const 4).neg).congr_deriv ?_
      ring
    refine (h.exp.const_mul (-2)).congr_deriv ?_
    ring
  have hi : IntegrableOn (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 4)) * s ^ 1) (Ioi 0) := by
    have h := (integrable_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num)).integrableOn
      (s := Ioi (0 : ℝ))
    refine h.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    change s * Real.exp (-(1 / 4) * s ^ 2) = Real.exp (-(s ^ 2 / 4)) * s ^ 1
    rw [pow_one, mul_comm]
    ring_nf
  have hI : ∫ s in Ioi (0 : ℝ), Real.exp (-(s ^ 2 / 4)) * s ^ 1 = 2 := by
    have h0 : Tendsto (fun s : ℝ ↦ -2 * Real.exp (-(s ^ 2 / 4))) atTop (𝓝 (-2 * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num))).const_mul _
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ ↦ hd s) hi h0]
    norm_num
  have h := tendsto_sphericalMass_nat 1 hi
  rw [hI] at h
  norm_num at h
  exact h

/-! ### The mollifiers -/

private theorem tendsto_sphericalMass_pos {p : ℝ} (hp : p = 1 ∨ p = 2) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ Tendsto (sphericalMass p) atTop (𝓝 c) := by
  rcases hp with rfl | rfl
  · exact ⟨_, (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 Real.pi_pos)).ne', ENNReal.ofReal_ne_top,
      tendsto_sphericalMass_one⟩
  · exact ⟨4, by norm_num, by norm_num, tendsto_sphericalMass_two⟩

private theorem measurable_sphericalMollifier (p : ℝ) (N : ℕ) :
    Measurable (sphericalMollifier p N) := by
  unfold sphericalMollifier
  fun_prop

/-- The mass of the mollifier is one. -/
private theorem sphereMass_sphericalMollifier {p : ℝ} {N : ℕ} (h0 : sphericalMass p N ≠ 0)
    (ht : sphericalMass p N ≠ ⊤) : sphereMass 2 (sphericalMollifier p N) = 1 := by
  set g : ℝ → ℝ := fun r ↦ (N : ℝ) ^ 2 * Real.cos (r / 2) ^ (2 * (N - 1)) * r ^ p
  have hgm : Measurable fun r ↦ ENNReal.ofReal (g r) := by
    unfold g
    fun_prop
  set a := ENNReal.ofReal ((N : ℝ) ^ ((p - 2) / 2))
  set C := ENNReal.ofReal (sphereArea (2 - 1) / sphereArea 2)
  have hsm : sphericalMollifier p N =
      fun r ↦ a * ENNReal.ofReal (g r) * (sphericalMass p N)⁻¹ := by
    ext r
    rw [sphericalMollifier, ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      div_eq_mul_inv]
  have h : sphereMass 2 (sphericalMollifier p N) =
      sphericalMass p N * (sphericalMass p N)⁻¹ := by
    have e : sphericalMass p N = a * sphereMass 2 fun r ↦ ENNReal.ofReal (g r) := rfl
    have e' : sphereMass 2 (sphericalMollifier p N) =
        a * (sphereMass 2 fun r ↦ ENNReal.ofReal (g r)) * (sphericalMass p N)⁻¹ := by
      have hm : Measurable fun r ↦ ENNReal.ofReal (g r) *
          ENNReal.ofReal (Real.sin r ^ (2 - 1)) := hgm.mul (by fun_prop)
      have hr (r : ℝ) : a * ENNReal.ofReal (g r) * (sphericalMass p N)⁻¹ *
            ENNReal.ofReal (Real.sin r ^ (2 - 1)) =
          a * (sphericalMass p N)⁻¹ *
            (ENNReal.ofReal (g r) * ENNReal.ofReal (Real.sin r ^ (2 - 1))) := by
        ring
      rw [hsm, sphereMass, sphereMass]
      simp only [hr]
      rw [lintegral_const_mul _ hm]
      ring
    rw [e', ← e]
  rw [h, ENNReal.mul_inv_cancel h0 ht]

/-- **Lemma 2.16**: the functions `ϱ_{p,N}` are radial mollifiers on `𝕊²`, `p ∈ {1, 2}`. -/
theorem isSphereMollifier_sphericalMollifier {p : ℝ} (hp : p = 1 ∨ p = 2) :
    IsSphereMollifier 2 atTop (sphericalMollifier p) := by
  obtain ⟨c, hc0, hct, hc⟩ := tendsto_sphericalMass_pos hp
  have hev : ∀ᶠ N in atTop, sphericalMass p N ≠ 0 ∧ sphericalMass p N ≠ ⊤ :=
    (hc.eventually_ne hc0).and (hc.eventually_ne hct)
  refine ⟨measurable_sphericalMollifier p, fun y ↦ ?_, fun y δ hδ ↦ ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with N hN
    rw [lintegral_comp_geoDist one_le_two y (measurable_sphericalMollifier p N)]
    exact (sphereMass_sphericalMollifier hN.1 hN.2).symm
  set ε := min δ 1
  have hε0 : 0 < ε := lt_min hδ one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  set q := Real.cos (ε / 2) ^ 2
  have hcos : 0 < Real.cos (ε / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (x := 0) (y := ε / 2) le_rfl
      (by linarith [Real.pi_gt_three]) (by positivity)
    rw [Real.cos_zero] at h
    exact pow_lt_one₀ hcos.le h two_ne_zero
  set b : ℕ → ℝ := fun N ↦ q⁻¹ * Real.pi ^ p * ((N : ℝ) ^ 2 * q ^ N) with hb
  have hb0 : Tendsto (fun N ↦ ENNReal.ofReal (b N) / sphericalMass p N) atTop (𝓝 0) := by
    have h1 : Tendsto b atTop (𝓝 (q⁻¹ * Real.pi ^ p * 0)) :=
      (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
        (by rwa [abs_of_pos hq0])).const_mul _
    rw [mul_zero] at h1
    have h2 := ENNReal.Tendsto.div (ENNReal.tendsto_ofReal h1)
      (Or.inr hc0) hc (Or.inr (by simp))
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb0
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hgeo : Measurable fun x : Sph 2 ↦ geoDist x y :=
    (Real.continuous_arccos.comp (by fun_prop)).measurable
  refine (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal (b N) / sphericalMass p N)
    (hgeo measurableSet_Ici) fun x (hx : δ ≤ geoDist x y) ↦ ?_).trans ?_
  swap
  · rw [setLIntegral_const]
    exact mul_le_of_le_one_right' prob_le_one
  refine ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal ?_) _
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp0 : 0 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  have hp2 : p ≤ 2 := by rcases hp with rfl | rfl <;> norm_num
  set θ := geoDist x y
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθπ : θ ≤ Real.pi := Real.arccos_le_pi _
  have hεθ : ε ≤ θ := (min_le_left _ _).trans hx
  have hcθ : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hle : Real.cos (θ / 2) ^ (2 * (N - 1)) ≤ q ^ (N - 1) := by
    rw [pow_mul]
    refine pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hcθ ?_ 2) _
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by linarith)
  have hpow : (N : ℝ) ^ ((p - 2) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hqN : q ^ (N - 1) = q⁻¹ * q ^ N := by
    rw [eq_inv_mul_iff_mul_eq₀ hq0.ne', ← pow_succ', Nat.sub_add_cancel hN]
  have hθp : θ ^ p ≤ Real.pi ^ p := Real.rpow_le_rpow hθ0 hθπ hp0
  have : 0 ≤ Real.cos (θ / 2) ^ (2 * (N - 1)) := by
    rw [pow_mul]
    positivity
  have : 0 ≤ θ ^ p := Real.rpow_nonneg hθ0 _
  calc (N : ℝ) ^ ((p - 2) / 2) * (N ^ 2 * Real.cos (θ / 2) ^ (2 * (N - 1)) * θ ^ p)
      ≤ 1 * (N ^ 2 * q ^ (N - 1) * Real.pi ^ p) := by gcongr
    _ = b N := by
      simp only [hb, hqN]
      ring

/-! ### The variance -/

private theorem sphericalKernel_self_re (N : ℕ) (x : Sph 2) :
    (sphericalKernel N x x).re = N := by
  have h := normSq_spinor_inner x x
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, Complex.mul_conj, Complex.mul_conj,
    ← Complex.ofReal_add, Complex.normSq_ofReal] at h
  have := Complex.normSq_nonneg (spinor x).1
  have := Complex.normSq_nonneg (spinor x).2
  have h3 : Complex.normSq (spinor x).1 + Complex.normSq (spinor x).2 = 1 := by nlinarith
  rw [sphericalKernel, Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, h3,
    Complex.ofReal_one, one_pow, mul_one, Complex.natCast_re]

/-- The mass times the mollifier is the density `N^{(p-2)/2} |K_N|² d^p`. -/
private theorem sphericalMass_mul_sphericalMollifier {p : ℝ} {N : ℕ} (h0 : sphericalMass p N ≠ 0)
    (ht : sphericalMass p N ≠ ⊤) (x y : Sph 2) :
    sphericalMass p N * sphericalMollifier p N (geoDist x y) =
      ENNReal.ofReal ((N : ℝ) ^ ((p - 2) / 2)) *
        (‖sphericalKernel N x y‖ₑ ^ 2 * ENNReal.ofReal (geoDist x y) ^ p) ∨ p < 0 := by
  by_cases hp : p < 0
  · exact Or.inr hp
  refine Or.inl ?_
  have hθ : 0 ≤ geoDist x y := Real.arccos_nonneg _
  have hK : ‖sphericalKernel N x y‖ₑ ^ 2 =
      ENNReal.ofReal (N ^ 2 * Real.cos (geoDist x y / 2) ^ (2 * (N - 1))) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_sphericalKernel_sq_eq_cos]
  have hc : 0 ≤ Real.cos (geoDist x y / 2) ^ (2 * (N - 1)) := by
    rw [pow_mul]
    positivity
  rw [sphericalMollifier, ENNReal.mul_div_cancel h0 ht,
    ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hc), hK,
    ENNReal.ofReal_rpow_of_nonneg hθ (not_lt.1 hp)]

/-- The quadratic form of the kernel in terms of the interaction of the mollifiers. -/
private theorem lintegral_sub_rpow_mul_kernel_eq {p : ℝ} (hp : p = 1 ∨ p = 2) {N : ℕ}
    (hN : 1 ≤ N) (h0 : sphericalMass p N ≠ 0) (ht : sphericalMass p N ≠ ⊤) (f : Sph 2 → ℝ) :
    ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p * ‖sphericalKernel N x y‖ₑ ^ 2
        ∂normSphereMeasure 2 ∂normSphereMeasure 2 =
      ENNReal.ofReal (√N ^ (2 - p)) *
        (sphericalMass p N * sphereInteraction p (sphericalMollifier p N) f) := by
  have hp0 : 0 < p := by rcases hp with rfl | rfl <;> norm_num
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hA : ENNReal.ofReal (√N ^ (2 - p)) * ENNReal.ofReal ((N : ℝ) ^ ((p - 2) / 2)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.sqrt_nonneg _) _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0,
      show 1 / 2 * (2 - p) + (p - 2) / 2 = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
  rw [sphereInteraction, ← lintegral_const_mul' _ _ ht,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x ↦ ?_
  rw [← lintegral_const_mul' _ _ ht, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y ↦ ?_
  have hm := (sphericalMass_mul_sphericalMollifier h0 ht x y).resolve_right (not_lt.2 hp0.le)
  rcases eq_or_ne x y with rfl | hxy
  · simp [ENNReal.zero_rpow_of_pos hp0]
  have hθ : 0 < geoDist x y := by
    refine Real.arccos_pos.2 (lt_of_le_of_ne ?_ fun h ↦ hxy ?_)
    · have h := real_inner_le_norm (x : Amb 2) (y : Amb 2)
      rwa [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one] at h
    · exact Subtype.ext ((inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere x)
        (norm_eq_of_mem_sphere y)).1 h)
  set D := ENNReal.ofReal (geoDist x y) ^ p
  have hD0 : D ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hθ) ENNReal.ofReal_ne_top).ne'
  have hDt : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  set Δ := ‖f x - f y‖ₑ ^ p
  set K := ‖sphericalKernel N x y‖ₑ ^ 2
  calc Δ * K = ENNReal.ofReal (√N ^ (2 - p)) * ENNReal.ofReal ((N : ℝ) ^ ((p - 2) / 2)) *
        (Δ * K) * (D⁻¹ * D) := by
        rw [hA, ENNReal.inv_mul_cancel hD0 hDt, one_mul, mul_one]
    _ = ENNReal.ofReal (√N ^ (2 - p)) * (Δ * D⁻¹ *
          (ENNReal.ofReal ((N : ℝ) ^ ((p - 2) / 2)) * (K * D))) := by
        ring
    _ = ENNReal.ofReal (√N ^ (2 - p)) * (sphericalMass p N *
          (Δ / D * sphericalMollifier p N (geoDist x y))) := by
        rw [← hm, div_eq_mul_inv]
        ring

/-- **Theorem 2.5**: `Var (∑ f(x_i)) → ∫ |∇f|² dσ` for the spherical ensemble and `f ∈ L²(𝕊²)`; the
limit is `∞` if `f ∉ H¹`. -/
theorem tendsto_evariance_sphericalEnsemble {f : Sph 2 → ℝ} (hf : Measurable f)
    (hf2 : MemLp f 2 (normSphereMeasure 2)) :
    Tendsto (fun N : ℕ ↦ evariance (linStat f) (sphericalEnsemble N)) atTop
      (𝓝 (sphereGradEnergy 2 f)) := by
  have hint : Integrable f (normSphereMeasure 2) := hf2.integrable one_le_two
  have hp : (2 : ℝ) = 1 ∨ (2 : ℝ) = 2 := Or.inr rfl
  have hI := tendsto_sphereInteraction one_le_two hint one_lt_two
    (isSphereMollifier_sphericalMollifier hp)
  have hK : bbmConst 2 2 = 1 / 2 := by
    have h : Real.Gamma (3 / 2) = √Real.pi / 2 := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    have hs : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    rw [bbmConst, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num,
      show ((2 : ℝ) + 1) / 2 = 3 / 2 by norm_num,
      show (((2 : ℕ) : ℝ) + 2) / 2 = 2 by norm_num, Real.Gamma_one, Real.Gamma_two, h]
    field_simp
  rw [hK] at hI
  have h := ENNReal.Tendsto.mul tendsto_sphericalMass_two (Or.inl (by norm_num)) hI
    (Or.inr (by norm_num))
  have h' := ENNReal.Tendsto.const_mul (a := 2⁻¹) h (Or.inr (by simp))
  have e : (2⁻¹ : ℝ≥0∞) * (4 * (ENNReal.ofReal (1 / 2) * sphereGradEnergy 2 f)) =
      sphereGradEnergy 2 f := by
    have h2 : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]
      simp
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    have h3 : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
    rw [h2, h4, show (2⁻¹ : ℝ≥0∞) * (2 * 2 * (2⁻¹ * sphereGradEnergy 2 f)) =
      (2⁻¹ * 2) * (2⁻¹ * 2) * sphereGradEnergy 2 f by ring, h3, one_mul, one_mul]
  rw [e] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    tendsto_sphericalMass_two.eventually_ne (show (4 : ℝ≥0∞) ≠ 0 by norm_num),
    tendsto_sphericalMass_two.eventually_ne (show (4 : ℝ≥0∞) ≠ ⊤ by norm_num)]
    with N hN h0 ht
  have hdiag : Integrable (fun x ↦ (sphericalKernel N x x).re * f x ^ 2) (normSphereMeasure 2) := by
    simp only [sphericalKernel_self_re]
    exact hf2.integrable_sq.const_mul _
  rw [sphericalEnsemble, evariance_linStat_dppMeasure (isProjectionKernel_sphericalKernel hN)
    (hasTrace_sphericalKernel N) hf hdiag, varianceForm]
  have hq := lintegral_sub_rpow_mul_kernel_eq hp hN h0 ht f
  simp only [ENNReal.rpow_two, sub_self, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hq
  rw [hq]

/-- **Theorem 2.6**: `Var (n_A) / √N → H¹(∂_* A) / (4 π √π)` for the spherical ensemble and a Borel
set `A ⊆ 𝕊²`; both sides are `∞` if `A` is not a Caccioppoli set. -/
theorem tendsto_evariance_countIn_sphericalEnsemble {A : Set (Sph 2)} (hA : MeasurableSet A) :
    Tendsto (fun N : ℕ ↦ evariance (countIn A) (sphericalEnsemble N) / ENNReal.ofReal √N) atTop
      (𝓝 (ENNReal.ofReal (1 / (4 * Real.pi * √Real.pi)) *
        μHE[1] (TauCeti.essentialBoundary (normSphereMeasure 2) A))) := by
  set χ : Sph 2 → ℝ := A.indicator 1 with hχ
  have hχm : Measurable χ := measurable_one.indicator hA
  have hint : Integrable χ (normSphereMeasure 2) := (integrable_const 1).indicator hA
  have hp : (1 : ℝ) = 1 ∨ (1 : ℝ) = 2 := Or.inl rfl
  have hI := tendsto_sphereInteraction_one one_le_two hint
    (isSphereMollifier_sphericalMollifier hp)
  have hK : bbmConst 2 1 = 2 / Real.pi := by
    have h : Real.Gamma (3 / 2) = √Real.pi / 2 := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    have hs : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    have hsq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    rw [bbmConst, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num,
      show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
      show (((2 : ℕ) : ℝ) + 1) / 2 = 3 / 2 by norm_num, Real.Gamma_one, h]
    field_simp
    linear_combination -hsq
  have hper : sphereTotalVar χ = ENNReal.ofReal (4 * Real.pi)⁻¹ *
      μHE[1] (TauCeti.essentialBoundary (normSphereMeasure 2) A) := by
    have h := spherePerimeter_eq_euclideanHausdorffMeasure le_rfl hA
    rwa [sphereArea_one_div_two_normRep.2] at h
  rw [hK, hper] at hI
  have hc : ENNReal.ofReal √Real.pi ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 Real.pi_pos)).ne'
  have h := ENNReal.Tendsto.mul tendsto_sphericalMass_one (Or.inl hc) hI
    (Or.inr ENNReal.ofReal_ne_top)
  have h' := ENNReal.Tendsto.const_mul (a := 2⁻¹) h (Or.inr (by simp))
  have e : (2⁻¹ : ℝ≥0∞) * (ENNReal.ofReal √Real.pi * (ENNReal.ofReal (2 / Real.pi) *
        (ENNReal.ofReal (4 * Real.pi)⁻¹ *
          μHE[1] (TauCeti.essentialBoundary (normSphereMeasure 2) A)))) =
      ENNReal.ofReal (1 / (4 * Real.pi * √Real.pi)) *
        μHE[1] (TauCeti.essentialBoundary (normSphereMeasure 2) A) := by
    have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos two_pos]
      simp
    rw [h2, ← mul_assoc (ENNReal.ofReal (2 / Real.pi)), ← mul_assoc (ENNReal.ofReal √Real.pi),
      ← mul_assoc (ENNReal.ofReal 2⁻¹), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have hs : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    have hsq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    field_simp
    linear_combination hsq
  rw [e] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop 1, tendsto_sphericalMass_one.eventually_ne hc,
    tendsto_sphericalMass_one.eventually_ne ENNReal.ofReal_ne_top] with N hN h0 ht
  have hdiag : Integrable (fun x ↦ (sphericalKernel N x x).re * χ x ^ 2) (normSphereMeasure 2) := by
    have hi : Integrable (fun x ↦ χ x ^ 2) (normSphereMeasure 2) := by
      refine (integrable_const (1 : ℝ)).mono' (hχm.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ A <;> simp [hχ, hx]
    simp only [sphericalKernel_self_re]
    exact hi.const_mul _
  have hcount : countIn A = linStat (X := Sph 2) (ι := Fin N) χ := rfl
  have hq := lintegral_sub_rpow_mul_kernel_eq hp hN h0 ht χ
  simp only [ENNReal.rpow_one] at hq
  have hs : ENNReal.ofReal √N ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hN))).ne'
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hq
  rw [hcount, sphericalEnsemble, evariance_linStat_dppMeasure
    (isProjectionKernel_sphericalKernel hN) (hasTrace_sphericalKernel N) hχm hdiag,
    varianceForm_indicator, hq]
  have hcomm (X : ℝ≥0∞) : 2⁻¹ * (ENNReal.ofReal √N * X) = 2⁻¹ * X * ENNReal.ofReal √N := by
    ring
  rw [hcomm, ENNReal.mul_div_cancel_right hs ENNReal.ofReal_ne_top]

end LinearStatistics
