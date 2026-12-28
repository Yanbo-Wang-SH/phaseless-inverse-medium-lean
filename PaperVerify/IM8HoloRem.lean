import Mathlib

/-!
# Second-order remainder bound for holomorphic functions of one variable (from boundedness, explicit constant)

If `g` is holomorphic on `B(c,R)` and `|g| ≤ M`, then for `z ∈ B(c,R)`:
`|g z − g c − g'(c)(z−c)| ≤ 4M/R² · |z−c|²`. The Schwarz lemma in the form
`Complex.norm_dslope_le_div_of_mapsTo_ball` is applied twice (to `g` and to `dslope g c`).
Used for input (c) of lem:analytic: it lifts pointwise holomorphy to `L²(D)`-valued holomorphy.
-/

open Metric Set

namespace PaperVerify.IM8

theorem dslope_bound {g : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ g (ball c R)) (hM : ∀ z ∈ ball c R, ‖g z‖ ≤ M) :
    ∀ z ∈ ball c R, ‖dslope g c z‖ ≤ 2 * M / R := by
  intro z hz
  refine Complex.norm_dslope_le_div_of_mapsTo_ball hd ?_ hz
  intro w hw
  rw [mem_closedBall, dist_eq_norm]
  calc ‖g w - g c‖ ≤ ‖g w‖ + ‖g c‖ := norm_sub_le _ _
    _ ≤ M + M := add_le_add (hM w hw) (hM c (mem_ball_self hR))
    _ = 2 * M := by ring

theorem holo_rem {g : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ g (ball c R)) (hM : ∀ z ∈ ball c R, ‖g z‖ ≤ M) :
    ∀ z ∈ ball c R, ‖g z - g c - deriv g c * (z - c)‖ ≤ 4 * M / R ^ 2 * ‖z - c‖ ^ 2 := by
  intro z hz
  set d1 := dslope g c with hd1
  have hd1d : DifferentiableOn ℂ d1 (ball c R) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds c hR)).mpr hd
  have hb2 := dslope_bound hR hd1d (dslope_bound hR hd hM) z hz
  have e1 : g z - g c = (z - c) * d1 z := (sub_smul_dslope g c z).symm
  have e2 : d1 z - d1 c = (z - c) * dslope d1 c z := (sub_smul_dslope d1 c z).symm
  have e3 : d1 c = deriv g c := dslope_same g c
  have key : g z - g c - deriv g c * (z - c) = (z - c) ^ 2 * dslope d1 c z := by
    rw [e1, ← e3]; linear_combination (z - c) * e2
  rw [key, norm_mul, norm_pow, mul_comm]
  have : 2 * (2 * M / R) / R = 4 * M / R ^ 2 := by field_simp; ring
  rw [← this]
  exact mul_le_mul_of_nonneg_right hb2 (by positivity)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.holo_rem
