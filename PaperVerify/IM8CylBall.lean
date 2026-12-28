import Mathlib

/-!
# Small geometric steps in the last part of lem:cyl and in prop:matrix

* **`cyl_ball`**: `‖x₀‖ ≤ R`, `0 ≤ r ≤ R/2`, `x̄ = (1 − 2r/R)x₀`, `‖y‖ ≤ r` ⇒ `‖x̄ + y‖ ≤ R − r ≤ R`
  and `‖x̄ + y − x₀‖ ≤ 3r`; that is, the closed ball of radius `r_*` about `x̄` is contained in the
  admissible ball, and its points are at distance at most `3r_*` from `x₀`.
* **`speed_lt_radius`**: `c′J > 2 log 2` ⇒ `2e^{−c′J} < e^{−c′J/2} = r_*`; in the proof of prop:matrix this
  places the limit at distance `≤ 2e^{−c′J} < r_*` from the initial point.
-/

namespace PaperVerify.IM8

theorem cyl_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ y : E} {R r : ℝ}
    (hR : 0 < R) (hx : ‖x₀‖ ≤ R) (hr : 0 ≤ r) (hr2 : r ≤ R / 2) (hy : ‖y‖ ≤ r) :
    ‖(1 - 2 * r / R) • x₀ + y‖ ≤ R - r ∧ ‖(1 - 2 * r / R) • x₀ + y - x₀‖ ≤ 3 * r := by
  have hc0 : 0 ≤ 1 - 2 * r / R := by
    rw [sub_nonneg, div_le_one hR]; linarith
  have hc1 : 2 * r / R * R = 2 * r := by field_simp
  have hq : 0 ≤ 2 * r / R := by positivity
  constructor
  · calc ‖(1 - 2 * r / R) • x₀ + y‖ ≤ (1 - 2 * r / R) * ‖x₀‖ + ‖y‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
      _ ≤ (1 - 2 * r / R) * R + r := add_le_add (mul_le_mul_of_nonneg_left hx hc0) hy
      _ = R - r := by rw [sub_mul, one_mul, hc1]; ring
  · have e : (1 - 2 * r / R) • x₀ + y - x₀ = -((2 * r / R) • x₀) + y := by
      rw [sub_smul, one_smul]; abel
    rw [e]
    calc ‖-((2 * r / R) • x₀) + y‖ ≤ (2 * r / R) * ‖x₀‖ + ‖y‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hq]
      _ ≤ (2 * r / R) * R + r := add_le_add (mul_le_mul_of_nonneg_left hx hq) hy
      _ = 3 * r := by rw [hc1]; ring

theorem speed_lt_radius {a : ℝ} (ha : 2 * Real.log 2 < a) :
    2 * Real.exp (-a) < Real.exp (-a / 2) := by
  have h1 : Real.log 2 < a / 2 := by linarith
  have h2 : 2 < Real.exp (a / 2) := by
    have := Real.exp_lt_exp.mpr h1
    rwa [Real.exp_log (by norm_num : (0:ℝ) < 2)] at this
  have e : Real.exp (-a) = Real.exp (-a / 2) * Real.exp (-a / 2) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-a / 2) * Real.exp (a / 2) = 1 := by
    rw [← Real.exp_add, show -a / 2 + a / 2 = 0 by ring, Real.exp_zero]
  rw [e]
  have hp := Real.exp_pos (-a / 2)
  nlinarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.cyl_ball
#print axioms PaperVerify.IM8.speed_lt_radius
