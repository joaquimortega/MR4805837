/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Sphere.Jacobi.Basic

/-!
# Sonin's method for `u(θ) = g(θ) P_n(cos θ)`, `d ≥ 2` (M05)

With `g² = sin (θ/2) ^ (d+1) cos (θ/2) ^ (d-1)` the function `u` satisfies `u'' + φ u = 0`, and the
energy `u² + u'² / φ` is at most its value at one of the ends of the interval. Hence `g² P_n(cos
θ)²` is bounded on `[θ₁, θ₂]` by its size at the ends
(`HarmonicEnsemble.sq_eval_jacobiPoly_cos_le_max_endpoints`). This is the step of Szegő's proof of
the bound (3) of the paper (Szegő, *Orthogonal polynomials*, Theorem 7.32.2) used in Proposition
2.1.

## Implementation notes

`g` itself does not appear: the energy is written as `g² (v² + z²/φ)` with `v = P_n(cos θ)` and
`z = v' + (g'/g) v`, so that only natural powers are differentiated. These functions are those of
the namespace `JacobiMean` (for `d = m + 2`): `g² = meanG`, `g'/g = meanW`, `z = meanZ`, and they
are defined here, for every `d ≥ 1`, with their derivatives; `φ = meanN² + meanQ`.
Instead of the point `θ₀` where
`φ'` changes sign, one uses that `φ' ≥ 0` at `θ` implies `φ' ≥ 0` before `θ`.
-/

@[expose] public noncomputable section

open Set
open scoped Polynomial

namespace HarmonicEnsemble

/-- Jordan's inequality on `[0, π]`: `θ / π ≤ sin (θ/2)` and `(π - θ) / π ≤ cos (θ/2)`. -/
lemma div_pi_le_sin_half_and_cos_half {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    θ / Real.pi ≤ Real.sin (θ / 2) ∧ (Real.pi - θ) / Real.pi ≤ Real.cos (θ / 2) := by
  constructor
  · have h := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith)
    exact le_of_eq_of_le (by ring) h
  · have h := Real.mul_le_sin (x := (Real.pi - θ) / 2) (by linarith) (by linarith)
    rw [sub_div Real.pi θ 2, Real.sin_pi_div_two_sub] at h
    exact le_of_eq_of_le (by ring) h

/-- The derivative of `sin (t/2)` is `cos (t/2) / 2`. -/
lemma hasDerivAt_sin_half (θ : ℝ) :
    HasDerivAt (fun t => Real.sin (t / 2)) (Real.cos (θ / 2) / 2) θ :=
  ((hasDerivAt_id θ).div_const 2).sin.congr_deriv (by simp only [id_eq]; ring)

/-- The derivative of `cos (t/2)` is `-sin (t/2) / 2`. -/
lemma hasDerivAt_cos_half (θ : ℝ) :
    HasDerivAt (fun t => Real.cos (t / 2)) (-(Real.sin (θ / 2) / 2)) θ :=
  ((hasDerivAt_id θ).div_const 2).cos.congr_deriv (by simp only [id_eq]; ring)

/-- The derivative of `p (cos t)` is `-sin t * p' (cos t)`. -/
lemma hasDerivAt_eval_cos (p : ℝ[X]) (θ : ℝ) :
    HasDerivAt (fun t => p.eval (Real.cos t))
      (-Real.sin θ * p.derivative.eval (Real.cos θ)) θ :=
  ((p.hasDerivAt _).comp θ (Real.hasDerivAt_cos θ)).congr_deriv (by ring)

/-- `sin θ` and `cos θ` in terms of `sin (θ/2)` and `cos (θ/2)`, and
`sin² (θ/2) + cos² (θ/2) = 1`. -/
lemma sin_cos_eq_half_angle (θ : ℝ) :
    Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) ∧
      Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 ∧
      Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := by
  have h : θ = 2 * (θ / 2) := by ring
  refine ⟨?_, ?_, Real.sin_sq_add_cos_sq _⟩
  · conv_lhs => rw [h, Real.sin_two_mul]
  · conv_lhs => rw [h, Real.cos_two_mul']

/-- The energy `G (v² + z²/φ)` of the system `v' = z - w v`, `z' = -w z - φ v`, `G' = 2 w G`. -/
private lemma hasDerivAt_energy {G v z φ : ℝ → ℝ} {w p θ : ℝ}
    (hG : HasDerivAt G (2 * w * G θ) θ) (hv : HasDerivAt v (z θ - w * v θ) θ)
    (hz : HasDerivAt z (-w * z θ - φ θ * v θ) θ) (hφ : HasDerivAt φ p θ) (h0 : φ θ ≠ 0) :
    HasDerivAt (fun t => G t * (v t ^ 2 + z t ^ 2 / φ t))
      (-(G θ * p * (z θ / φ θ) ^ 2)) θ := by
  refine (hG.mul ((hv.pow 2).add ((hz.pow 2).div hφ h0))).congr_deriv ?_
  simp only [Pi.add_apply, Pi.pow_apply, Pi.div_apply, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one]
  field_simp
  ring

/-- The potential `φ = K - w' - w²` in closed form, for `K = n (n + d)` and
`w = (A cot (θ/2) - B tan (θ/2)) / 2`, where `s = sin (θ/2)`, `k = cos (θ/2)`,
`A = (d + 1) / 2` and `B = (d - 1) / 2`. -/
private lemma potential_identity (n d A B s k : ℝ) (hs : s ≠ 0) (hk : k ≠ 0)
    (h1 : s ^ 2 + k ^ 2 = 1) (hA : A = (d + 1) / 2) (hB : B = (d - 1) / 2) :
    n * (n + d) - (-(1 / 4) * (A / s ^ 2 + B / k ^ 2)) - ((A * k / s - B * s / k) / 2) ^ 2 =
      (n + d / 2) ^ 2 - (A ^ 2 - A) / 4 / s ^ 2 - (B ^ 2 - B) / 4 / k ^ 2 := by
  have h2 : (A * k / s - B * s / k) ^ 2 = A ^ 2 / s ^ 2 + B ^ 2 / k ^ 2 - (A + B) ^ 2 := by
    field_simp
    linear_combination (A ^ 2 * k ^ 2 + B ^ 2 * s ^ 2) * h1
  rw [div_pow, h2, hA, hB]
  ring

/-- The derivative of a potential of the form `N - a / (4 sin² (t/2)) - b / (4 cos² (t/2))`. -/
private lemma hasDerivAt_potential (N a b : ℝ) {θ : ℝ} (hs : Real.sin (θ / 2) ≠ 0)
    (hk : Real.cos (θ / 2) ≠ 0) :
    HasDerivAt (fun t => N - a / 4 / Real.sin (t / 2) ^ 2 - b / 4 / Real.cos (t / 2) ^ 2)
      ((a * Real.cos (θ / 2) ^ 4 - b * Real.sin (θ / 2) ^ 4) /
        (4 * Real.sin (θ / 2) ^ 3 * Real.cos (θ / 2) ^ 3)) θ := by
  refine ((((hasDerivAt_const θ (a / 4)).div ((hasDerivAt_sin_half θ).pow 2)
    (pow_ne_zero _ hs)).const_sub N).sub ((hasDerivAt_const θ (b / 4)).div
    ((hasDerivAt_cos_half θ).pow 2) (pow_ne_zero _ hk))).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  ring

/-- The numerator of `φ'` changes sign at most once, from positive to negative. -/
private lemma potential_numerator_antitone {a b s s' k k' : ℝ} (ha : 0 ≤ a) (hs' : 0 ≤ s')
    (hs : s' ≤ s) (hk : 0 ≤ k) (hk' : k ≤ k') (h : 0 ≤ a * k ^ 4 - b * s ^ 4) :
    0 ≤ a * k' ^ 4 - b * s' ^ 4 := by
  have h1 : a * k ^ 4 ≤ a * k' ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk hk' 4) ha
  rcases le_total b 0 with hb | hb
  · have h2 := mul_nonpos_of_nonpos_of_nonneg hb (pow_nonneg hs' 4)
    have h3 := mul_nonneg ha (pow_nonneg (hk.trans hk') 4)
    linarith
  · have h2 : b * s' ^ 4 ≤ b * s ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs' hs 4) hb
    linarith

namespace JacobiMean

/-- `G = sin(t/2)^{d+1} cos(t/2)^{d-1}`. -/
noncomputable def meanG (d : ℕ) (t : ℝ) : ℝ :=
  Real.sin (t / 2) ^ (d + 1) * Real.cos (t / 2) ^ (d - 1)

/-- `v = P_L(cos t)`. -/
noncomputable def meanV (d L : ℕ) (t : ℝ) : ℝ := (jacobiPoly d L).eval (Real.cos t)

/-- `W`, the logarithmic derivative of `√G`. -/
noncomputable def meanW (d : ℕ) (t : ℝ) : ℝ :=
  (((d : ℝ) + 1) / 2 * Real.cos (t / 2) / Real.sin (t / 2) -
    ((d : ℝ) - 1) / 2 * Real.sin (t / 2) / Real.cos (t / 2)) / 2

/-- `z = u' / √G`. -/
noncomputable def meanZ (d L : ℕ) (t : ℝ) : ℝ :=
  -Real.sin t * (jacobiPoly d L).derivative.eval (Real.cos t) + meanW d t * meanV d L t

/-- The potential `q` of the equation `u'' + (N² + q) u = 0`. -/
noncomputable def meanQ (d : ℕ) (t : ℝ) : ℝ :=
  (1 / 4 - ((d : ℝ) / 2) ^ 2) / (4 * Real.sin (t / 2) ^ 2) +
    (1 / 4 - ((d : ℝ) / 2 - 1) ^ 2) / (4 * Real.cos (t / 2) ^ 2)

/-- `N = L + d/2`. -/
noncomputable def meanN (d L : ℕ) : ℝ := L + (d : ℝ) / 2

variable {d L : ℕ} {t : ℝ}

/-- `G' = 2 W G`. -/
lemma hasDerivAt_meanG (hd : 1 ≤ d) (hs : Real.sin (t / 2) ≠ 0) (hk : Real.cos (t / 2) ≠ 0) :
    HasDerivAt (meanG d) (2 * meanW d t * meanG d t) t := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hG : meanG (m + 1) = fun t => Real.sin (t / 2) ^ (m + 2) * Real.cos (t / 2) ^ m := by
    funext t
    rw [meanG, Nat.add_sub_cancel]
  rw [hG]
  refine (((hasDerivAt_sin_half t).pow (m + 2)).mul
    ((hasDerivAt_cos_half t).pow m)).congr_deriv ?_
  rcases m with _ | m
  · simp only [meanW, Pi.pow_apply, pow_zero, mul_one, Nat.cast_zero, zero_mul, mul_zero,
      add_zero, zero_add]
    push_cast
    field_simp
    ring
  · simp only [meanW, Pi.pow_apply, show m + 1 + 2 - 1 = m + 2 from rfl, Nat.add_sub_cancel,
      pow_succ]
    push_cast
    field_simp
    ring

/-- `v' = z - W v`. -/
lemma hasDerivAt_meanV : HasDerivAt (meanV d L) (meanZ d L t - meanW d t * meanV d L t) t :=
  (hasDerivAt_eval_cos _ t).congr_deriv (by rw [meanZ, meanV]; ring)

/-- The derivative of `W`. -/
private lemma hasDerivAt_meanW (hs : Real.sin (t / 2) ≠ 0) (hk : Real.cos (t / 2) ≠ 0) :
    HasDerivAt (meanW d) (-(1 / 4) * (((d : ℝ) + 1) / 2 / Real.sin (t / 2) ^ 2 +
      ((d : ℝ) - 1) / 2 / Real.cos (t / 2) ^ 2)) t := by
  refine (((((hasDerivAt_cos_half t).const_mul (((d : ℝ) + 1) / 2)).div
    (hasDerivAt_sin_half t) hs).sub (((hasDerivAt_sin_half t).const_mul
    (((d : ℝ) - 1) / 2)).div (hasDerivAt_cos_half t) hk)).div_const 2).congr_deriv ?_
  have h1 := Real.sin_sq_add_cos_sq (t / 2)
  field_simp
  linear_combination (-(4 * ((d : ℝ) + 1) * Real.cos (t / 2) ^ 2) -
    4 * ((d : ℝ) - 1) * Real.sin (t / 2) ^ 2) * h1

/-- The equation `u'' + (N² + q) u = 0`, written for `z`. -/
lemma hasDerivAt_meanZ (hs : Real.sin (t / 2) ≠ 0) (hk : Real.cos (t / 2) ≠ 0) :
    HasDerivAt (meanZ d L) (-meanW d t * meanZ d L t -
      (meanN d L ^ 2 + meanQ d t) * meanV d L t) t := by
  set p := jacobiPoly d L with hp
  have hz : meanZ d L = fun t => -Real.sin t * p.derivative.eval (Real.cos t) +
      meanW d t * p.eval (Real.cos t) := rfl
  rw [hz]
  refine (((Real.hasDerivAt_sin t).neg.mul (hasDerivAt_eval_cos p.derivative t)).add
    ((hasDerivAt_meanW hs hk).mul (hasDerivAt_eval_cos p t))).congr_deriv ?_
  obtain ⟨hsin, hcos, h1⟩ := sin_cos_eq_half_angle t
  have hS : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := Real.sin_sq t
  have hwS : 2 * meanW d t * Real.sin t = 1 + (d : ℝ) * Real.cos t := by
    have h2 : 2 * meanW d t * (2 * Real.sin (t / 2) * Real.cos (t / 2)) =
        (d + 1) * Real.cos (t / 2) ^ 2 - (d - 1) * Real.sin (t / 2) ^ 2 := by
      rw [meanW]
      field_simp
    rw [hsin, h2, hcos]
    linear_combination h1
  have ode := jacobiPoly_ode d L (Real.cos t)
  rw [← hp] at ode
  have hpot : meanN d L ^ 2 + meanQ d t = L * (L + d) -
      (-(1 / 4) * (((d : ℝ) + 1) / 2 / Real.sin (t / 2) ^ 2 +
        ((d : ℝ) - 1) / 2 / Real.cos (t / 2) ^ 2)) - meanW d t ^ 2 := by
    have h := potential_identity L d _ _ _ _ hs hk h1 (rfl : ((d : ℝ) + 1) / 2 = _)
      (rfl : ((d : ℝ) - 1) / 2 = _)
    rw [meanW, h, meanN, meanQ]
    field_simp
    ring
  rw [hpot]
  simp only [meanV, ← hp, Pi.neg_apply]
  linear_combination ode + p.derivative.derivative.eval (Real.cos t) * hS -
    p.derivative.eval (Real.cos t) * hwS

end JacobiMean

open JacobiMean

/-- `α² - 1/4`. -/
private def coeffSin (m : ℕ) : ℝ := ((m + 3) / 2) ^ 2 - (m + 3) / 2

/-- `β² - 1/4`. -/
private def coeffCos (m : ℕ) : ℝ := ((m + 1) / 2) ^ 2 - (m + 1) / 2

/-- The potential `φ` of the equation `u'' + φ u = 0`. -/
private def potential (m n : ℕ) (t : ℝ) : ℝ :=
  (n + (m + 2) / 2) ^ 2 - coeffSin m / 4 / Real.sin (t / 2) ^ 2 -
    coeffCos m / 4 / Real.cos (t / 2) ^ 2

/-- The potential is `N² + q`. -/
private lemma meanN_sq_add_meanQ {m n : ℕ} {t : ℝ} :
    meanN (m + 2) n ^ 2 + meanQ (m + 2) t = potential m n t := by
  simp only [meanN, meanQ, potential, coeffSin, coeffCos]
  push_cast
  ring

/-- The energy `u² + u'² / φ`. -/
private def energy (m n : ℕ) (t : ℝ) : ℝ :=
  meanG (m + 2) t *
    ((jacobiPoly (m + 2) n).eval (Real.cos t) ^ 2 + meanZ (m + 2) n t ^ 2 / potential m n t)

/-- The equation `u'' + φ u = 0`, written for `u' / g`. -/
private lemma hasDerivAt_slope {m n : ℕ} {t : ℝ} (hs : Real.sin (t / 2) ≠ 0)
    (hk : Real.cos (t / 2) ≠ 0) :
    HasDerivAt (meanZ (m + 2) n) (-meanW (m + 2) t * meanZ (m + 2) n t -
      potential m n t * (jacobiPoly (m + 2) n).eval (Real.cos t)) t := by
  rw [← meanN_sq_add_meanQ]
  exact hasDerivAt_meanZ hs hk

/-- `n² / 2 ≤ φ` away from the ends. -/
private lemma le_potential {m n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (hs : ((m : ℝ) + 3) / n ≤ Real.sin (t / 2)) (hk : ((m : ℝ) + 3) / n ≤ Real.cos (t / 2)) :
    (n : ℝ) ^ 2 / 2 ≤ potential m n t := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  have key : ∀ c x : ℝ, c ≤ (m + 2) ^ 2 / 4 → ((m : ℝ) + 3) / n ≤ x →
      c / 4 / x ^ 2 ≤ (n : ℝ) ^ 2 / 16 := by
    intro c x hc hx
    have h0 : (0 : ℝ) < (m + 3) / n := by positivity
    have hx0 : 0 < x := h0.trans_le hx
    have h1 : (m : ℝ) + 3 ≤ x * n := (div_le_iff₀ hn').1 hx
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h1 := key (coeffSin m) _ (by rw [coeffSin]; nlinarith) hs
  have h2 := key (coeffCos m) _ (by rw [coeffCos]; nlinarith) hk
  have h3 : (n : ℝ) ^ 2 ≤ (n + (m + 2) / 2) ^ 2 := pow_le_pow_left₀ hn'.le (by linarith) 2
  rw [potential]
  linarith [sq_nonneg (n : ℝ)]

/-- `E' = -g² φ' (u'/(g φ))²`. -/
private lemma hasDerivAt_energy_jacobiPoly {m n : ℕ} {t : ℝ} (hs : Real.sin (t / 2) ≠ 0)
    (hk : Real.cos (t / 2) ≠ 0) (h0 : potential m n t ≠ 0) :
    HasDerivAt (energy m n) (-(meanG (m + 2) t *
      ((coeffSin m * Real.cos (t / 2) ^ 4 - coeffCos m * Real.sin (t / 2) ^ 4) /
        (4 * Real.sin (t / 2) ^ 3 * Real.cos (t / 2) ^ 3)) *
      (meanZ (m + 2) n t / potential m n t) ^ 2)) t := by
  have hv : HasDerivAt (fun t => (jacobiPoly (m + 2) n).eval (Real.cos t))
      (meanZ (m + 2) n t - meanW (m + 2) t * (jacobiPoly (m + 2) n).eval (Real.cos t)) t :=
    hasDerivAt_meanV
  exact hasDerivAt_energy (hasDerivAt_meanG (by omega) hs hk) hv (hasDerivAt_slope hs hk)
    (hasDerivAt_potential _ (coeffSin m) (coeffCos m) hs hk) h0

/-- The energy is comparable with the bound of Sonin's function on `[-1, 1]`. -/
private lemma energy_le {m n : ℕ} (hn : 1 ≤ n) (hmn : (m : ℝ) + 3 ≤ n) {t M : ℝ}
    (hs : ((m : ℝ) + 3) / n ≤ Real.sin (t / 2)) (hk : ((m : ℝ) + 3) / n ≤ Real.cos (t / 2))
    (hS : sonin (m + 2) n (Real.cos t) ≤ n * (n + (m + 2 : ℕ)) * M ^ 2)
    (hv : |(jacobiPoly (m + 2) n).eval (Real.cos t)| ≤ |M|) :
    energy m n t ≤ 11 * (meanG (m + 2) t * M ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < (m + 3) / n := by positivity
  have hs0 : 0 < Real.sin (t / 2) := h0.trans_le hs
  have hk0 : 0 < Real.cos (t / 2) := h0.trans_le hk
  have hφ := le_potential hn hs hk
  have hφ0 : 0 < potential m n t :=
    (by positivity : (0 : ℝ) < (n : ℝ) ^ 2 / 2).trans_le hφ
  have hv2 : (jacobiPoly (m + 2) n).eval (Real.cos t) ^ 2 ≤ M ^ 2 := sq_le_sq.2 hv
  have hw : meanW (m + 2) t ^ 2 ≤ (n : ℝ) ^ 2 / 4 := by
    have key : ∀ c x y : ℝ, 0 ≤ c → c ≤ (m + 3) / 2 → ((m : ℝ) + 3) / n ≤ x → 0 ≤ y →
        y ≤ 1 → 0 ≤ c * y / x ∧ c * y / x ≤ n / 2 := by
      intro c x y hc0 hc hx hy0 hy1
      have hx0 : 0 < x := h0.trans_le hx
      have h1 : (m : ℝ) + 3 ≤ x * n := (div_le_iff₀ hn').1 hx
      refine ⟨div_nonneg (mul_nonneg hc0 hy0) hx0.le, ?_⟩
      rw [div_le_iff₀ hx0]
      nlinarith [mul_le_of_le_one_right hc0 hy1]
    have h1 := key ((m + 3) / 2) _ _ (by positivity) le_rfl hs hk0.le (Real.cos_le_one _)
    have h2 := key ((m + 1) / 2) _ _ (by positivity) (by linarith) hk hs0.le (Real.sin_le_one _)
    have h3 : |meanW (m + 2) t| ≤ n / 2 := by
      have e : meanW (m + 2) t = ((m + 3) / 2 * Real.cos (t / 2) / Real.sin (t / 2) -
          (m + 1) / 2 * Real.sin (t / 2) / Real.cos (t / 2)) / 2 := by
        rw [meanW]
        push_cast
        ring
      rw [abs_le, e]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs] at h4
    linarith
  have hd : (Real.sin t * (jacobiPoly (m + 2) n).derivative.eval (Real.cos t)) ^ 2 ≤
      2 * n ^ 2 * M ^ 2 := by
    have h1 := (bounds_of_sonin_le (m + 2) hn ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩ hS).2
    rw [← Real.sin_sq, ← mul_pow] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg M))
    push_cast
    linarith [mul_le_mul_of_nonneg_left (show (m : ℝ) + 2 ≤ n by linarith) hn'.le]
  have hz : meanZ (m + 2) n t ^ 2 ≤ 5 * n ^ 2 * M ^ 2 := by
    have h1 : (meanW (m + 2) t * (jacobiPoly (m + 2) n).eval (Real.cos t)) ^ 2 ≤
        n ^ 2 / 4 * M ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul hw hv2 (sq_nonneg _) (by positivity)
    have h2 := add_sq_le
      (a := Real.sin t * (jacobiPoly (m + 2) n).derivative.eval (Real.cos t) * -1)
      (b := meanW (m + 2) t * (jacobiPoly (m + 2) n).eval (Real.cos t))
    rw [mul_neg_one, neg_sq, ← neg_mul] at h2
    have h3 := mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg M)
    rw [meanZ, meanV]
    linarith
  have hzφ : meanZ (m + 2) n t ^ 2 / potential m n t ≤ 10 * M ^ 2 := by
    rw [div_le_iff₀ hφ0]
    have h1 := mul_le_mul_of_nonneg_left hφ (by positivity : (0 : ℝ) ≤ 10 * M ^ 2)
    linarith
  have hG : 0 ≤ meanG (m + 2) t := mul_nonneg (pow_nonneg hs0.le _) (pow_nonneg hk0.le _)
  rw [energy]
  exact (mul_le_mul_of_nonneg_left (add_le_add hv2 hzφ) hG).trans_eq (by ring)

/-- Where `φ' ≥ 0` the energy decreases and where `φ' ≤ 0` it increases, hence on `[θ₁, θ₂]` it
is at most its value at one of the ends. -/
private lemma energy_le_max_endpoints {m n : ℕ} {θ₁ θ₂ θ : ℝ} (hθ : θ ∈ Icc θ₁ θ₂)
    (hθ₁ : 0 < θ₁) (hθ₂ : θ₂ < Real.pi) (hφ0 : ∀ t ∈ Icc θ₁ θ₂, 0 < potential m n t) :
    energy m n θ ≤ max (energy m n θ₁) (energy m n θ₂) := by
  have := Real.pi_pos
  have hpos : ∀ t ∈ Icc θ₁ θ₂, 0 < Real.sin (t / 2) ∧ 0 < Real.cos (t / 2) := fun t ht =>
    ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2]),
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have hE : ∀ t ∈ Icc θ₁ θ₂, HasDerivAt (energy m n) (-(meanG (m + 2) t *
      ((coeffSin m * Real.cos (t / 2) ^ 4 - coeffCos m * Real.sin (t / 2) ^ 4) /
        (4 * Real.sin (t / 2) ^ 3 * Real.cos (t / 2) ^ 3)) *
      (meanZ (m + 2) n t / potential m n t) ^ 2)) t := fun t ht =>
    hasDerivAt_energy_jacobiPoly (hpos t ht).1.ne' (hpos t ht).2.ne' (hφ0 t ht).ne'
  have hG0 : ∀ t ∈ Icc θ₁ θ₂, 0 ≤ meanG (m + 2) t := fun t ht =>
    mul_nonneg (pow_nonneg (hpos t ht).1.le _) (pow_nonneg (hpos t ht).2.le _)
  have ha0 : 0 ≤ coeffSin m := by
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    rw [coeffSin]
    nlinarith
  have hsign : ∀ t ∈ Icc θ₁ θ₂, ∀ t' ∈ Icc θ₁ θ₂, t' ≤ t →
      0 ≤ coeffSin m * Real.cos (t / 2) ^ 4 - coeffCos m * Real.sin (t / 2) ^ 4 →
      0 ≤ coeffSin m * Real.cos (t' / 2) ^ 4 - coeffCos m * Real.sin (t' / 2) ^ 4 := by
    intro t ht t' ht' hle h
    refine potential_numerator_antitone ha0 (hpos t' ht').1.le ?_ (hpos t ht).2.le ?_ h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht'.1]) (by linarith [ht.2])
        (by linarith)
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [ht'.1]) (by linarith [ht.2])
        (by linarith)
  have hden : ∀ t ∈ Icc θ₁ θ₂, 0 < 4 * Real.sin (t / 2) ^ 3 * Real.cos (t / 2) ^ 3 :=
    fun t ht => by
      obtain ⟨hs0, hk0⟩ := hpos t ht
      positivity
  have hcont : ContinuousOn (energy m n) (Icc θ₁ θ₂) := fun t ht =>
    (hE t ht).continuousAt.continuousWithinAt
  have hleft : 0 ≤ coeffSin m * Real.cos (θ / 2) ^ 4 - coeffCos m * Real.sin (θ / 2) ^ 4 →
      energy m n θ ≤ energy m n θ₁ := by
    intro h
    have hsub : Icc θ₁ θ ⊆ Icc θ₁ θ₂ := Icc_subset_Icc_right hθ.2
    have hanti : AntitoneOn (energy m n) (Icc θ₁ θ) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (hcont.mono hsub)
        (fun t ht => (hE t (hsub (interior_subset ht))).hasDerivWithinAt) fun t ht => ?_
      have ht' := interior_subset ht
      refine neg_nonpos.2 (mul_nonneg (mul_nonneg (hG0 t (hsub ht')) (div_nonneg ?_
        (hden t (hsub ht')).le)) (sq_nonneg _))
      exact hsign θ hθ t (hsub ht') ht'.2 h
    exact hanti (left_mem_Icc.2 hθ.1) (right_mem_Icc.2 hθ.1) hθ.1
  have hright : coeffSin m * Real.cos (θ / 2) ^ 4 - coeffCos m * Real.sin (θ / 2) ^ 4 < 0 →
      energy m n θ ≤ energy m n θ₂ := by
    intro h
    have hsub : Icc θ θ₂ ⊆ Icc θ₁ θ₂ := Icc_subset_Icc_left hθ.1
    have hmono : MonotoneOn (energy m n) (Icc θ θ₂) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (hcont.mono hsub)
        (fun t ht => (hE t (hsub (interior_subset ht))).hasDerivWithinAt) fun t ht => ?_
      have ht' := interior_subset ht
      refine neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (hG0 t (hsub ht')) (div_nonpos_of_nonpos_of_nonneg ?_ (hden t (hsub ht')).le))
        (sq_nonneg _))
      by_contra hc
      exact h.not_ge (hsign t (hsub ht') θ hθ ht'.1 (le_of_not_ge hc))
    exact hmono (left_mem_Icc.2 hθ.2) (right_mem_Icc.2 hθ.2) hθ.2
  rcases lt_or_ge (coeffSin m * Real.cos (θ / 2) ^ 4 - coeffCos m * Real.sin (θ / 2) ^ 4) 0
    with h | h
  · exact (hright h).trans (le_max_right _ _)
  · exact (hleft h).trans (le_max_left _ _)

/-- Sonin's method: on `[θ₁, θ₂]` the energy is at most its value at one of the ends, hence so is
`sin (θ/2) ^ (d+1) cos (θ/2) ^ (d-1) P_n(cos θ)²`. The bound at the ends is given in terms of
`M₁`, `M₂`. -/
lemma sq_eval_jacobiPoly_cos_le_max_endpoints (m n : ℕ) {θ₁ θ₂ θ M₁ M₂ : ℝ} (hθ : θ ∈ Icc θ₁ θ₂)
    (hθ₁ : 0 < θ₁) (hθ₂ : θ₂ < Real.pi)
    (hsn : ((m : ℝ) + 3) / n ≤ Real.sin (θ₁ / 2)) (hkn : ((m : ℝ) + 3) / n ≤ Real.cos (θ₂ / 2))
    (hn : 1 ≤ n)
    (h₁ : sonin (m + 2) n (Real.cos θ₁) ≤ n * (n + (m + 2 : ℕ)) * M₁ ^ 2)
    (h₁' : |(jacobiPoly (m + 2) n).eval (Real.cos θ₁)| ≤ |M₁|)
    (h₂ : sonin (m + 2) n (Real.cos θ₂) ≤ n * (n + (m + 2 : ℕ)) * M₂ ^ 2)
    (h₂' : |(jacobiPoly (m + 2) n).eval (Real.cos θ₂)| ≤ |M₂|) :
    Real.sin (θ / 2) ^ (m + 3) * Real.cos (θ / 2) ^ (m + 1) *
        (jacobiPoly (m + 2) n).eval (Real.cos θ) ^ 2 ≤
      11 * max (Real.sin (θ₁ / 2) ^ (m + 3) * Real.cos (θ₁ / 2) ^ (m + 1) * M₁ ^ 2)
        (Real.sin (θ₂ / 2) ^ (m + 3) * Real.cos (θ₂ / 2) ^ (m + 1) * M₂ ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h12 : θ₁ ≤ θ₂ := hθ.1.trans hθ.2
  have hbounds : ∀ t ∈ Icc θ₁ θ₂, ((m : ℝ) + 3) / n ≤ Real.sin (t / 2) ∧
      ((m : ℝ) + 3) / n ≤ Real.cos (t / 2) := by
    intro t ht
    refine ⟨hsn.trans ?_, hkn.trans ?_⟩
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [ht.2])
        (by linarith [ht.1])
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith)
        (by linarith [ht.2])
  have hmn : (m : ℝ) + 3 ≤ n := by
    have h := (hbounds θ hθ).1.trans (Real.sin_le_one _)
    rwa [div_le_one hn'] at h
  have h0 : (0 : ℝ) < (m + 3) / n := by positivity
  have hφ0 : ∀ t ∈ Icc θ₁ θ₂, 0 < potential m n t := fun t ht =>
    (by positivity : (0 : ℝ) < (n : ℝ) ^ 2 / 2).trans_le
      (le_potential hn (hbounds t ht).1 (hbounds t ht).2)
  have hG0 : 0 ≤ meanG (m + 2) θ :=
    mul_nonneg (pow_nonneg ((h0.trans_le (hbounds θ hθ).1).le) _)
      (pow_nonneg ((h0.trans_le (hbounds θ hθ).2).le) _)
  have hlow : meanG (m + 2) θ * (jacobiPoly (m + 2) n).eval (Real.cos θ) ^ 2 ≤ energy m n θ :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (div_nonneg (sq_nonneg _) (hφ0 θ hθ).le)) hG0
  have hend : ∀ t ∈ Icc θ₁ θ₂, ∀ M : ℝ,
      sonin (m + 2) n (Real.cos t) ≤ n * (n + (m + 2 : ℕ)) * M ^ 2 →
      |(jacobiPoly (m + 2) n).eval (Real.cos t)| ≤ |M| →
      energy m n t ≤ 11 * (meanG (m + 2) t * M ^ 2) := fun t ht M hS hv =>
    energy_le hn hmn (hbounds t ht).1 (hbounds t ht).2 hS hv
  change meanG (m + 2) θ * _ ≤ 11 * max (meanG (m + 2) θ₁ * M₁ ^ 2) (meanG (m + 2) θ₂ * M₂ ^ 2)
  refine hlow.trans ((energy_le_max_endpoints hθ hθ₁ hθ₂ hφ0).trans ?_)
  rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 11)]
  exact max_le_max (hend θ₁ (left_mem_Icc.2 h12) M₁ h₁ h₁')
    (hend θ₂ (right_mem_Icc.2 h12) M₂ h₂ h₂')

end HarmonicEnsemble
