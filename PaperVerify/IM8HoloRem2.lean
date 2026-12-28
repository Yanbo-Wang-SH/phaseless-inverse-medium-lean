import PaperVerify.IM8HoloRem

/-!
# First-derivative and second-order remainder bounds for holomorphic functions on a Banach space `E`

`F : E → ℂ` is holomorphic on `B(y,r)` and `|F| ≤ M`. Restrict to the complex line `t ↦ y + t h` and use `IM8HoloRem`:
* `fderiv_bound`: `|DF(y)h| ≤ 2M/r · ‖h‖`;
* `multi_rem`: `‖h‖ < r ⇒ |F(y+h) − F(y) − DF(y)h| ≤ 4M/r² · ‖h‖²`.
-/

open Metric Set

namespace PaperVerify.IM8

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem line_setup {F : E → ℂ} {y : E} {r : ℝ} (hd : DifferentiableOn ℂ F (ball y r))
    {h : E} (hn : 0 < ‖h‖) :
    (∀ t ∈ ball (0 : ℂ) (r / ‖h‖), y + t • h ∈ ball y r) ∧
    DifferentiableOn ℂ (fun t : ℂ => F (y + t • h)) (ball 0 (r / ‖h‖)) := by
  have hmaps : ∀ t ∈ ball (0 : ℂ) (r / ‖h‖), y + t • h ∈ ball y r := by
    intro t ht
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    rw [mem_ball, dist_zero_right] at ht
    calc ‖t‖ * ‖h‖ < r / ‖h‖ * ‖h‖ := mul_lt_mul_of_pos_right ht hn
      _ = r := div_mul_cancel₀ r hn.ne'
  refine ⟨hmaps, ?_⟩
  intro t ht
  have hline : DifferentiableAt ℂ (fun t : ℂ => y + t • h) t := by fun_prop
  exact ((hd.differentiableAt (isOpen_ball.mem_nhds (hmaps t ht))).comp t hline).differentiableWithinAt

theorem line_deriv {F : E → ℂ} {y : E} {r : ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ F (ball y r))
    (h : E) : HasDerivAt (fun t : ℂ => F (y + t • h)) (fderiv ℂ F y h) 0 := by
  have hline : HasDerivAt (fun t : ℂ => y + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const h).const_add y
  have hF : HasFDerivAt F (fderiv ℂ F y) (y + (0 : ℂ) • h) := by
    rw [zero_smul, add_zero]
    exact (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasFDerivAt
  exact hF.comp_hasDerivAt (0 : ℂ) hline

theorem fderiv_bound {F : E → ℂ} {y : E} {r M : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ F (ball y r)) (hM : ∀ w ∈ ball y r, ‖F w‖ ≤ M) (h : E) :
    ‖fderiv ℂ F y h‖ ≤ 2 * M / r * ‖h‖ := by
  rcases eq_or_ne h 0 with rfl | h0
  · simp
  have hn : 0 < ‖h‖ := norm_pos_iff.mpr h0
  obtain ⟨hmaps, hgd⟩ := line_setup hd hn
  have hρ : 0 < r / ‖h‖ := div_pos hr hn
  have hb := dslope_bound hρ hgd (fun t ht => hM _ (hmaps t ht)) 0 (mem_ball_self hρ)
  rw [dslope_same, (line_deriv hr hd h).deriv] at hb
  refine hb.trans (le_of_eq ?_)
  field_simp

theorem multi_rem {F : E → ℂ} {y : E} {r M : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ F (ball y r)) (hM : ∀ w ∈ ball y r, ‖F w‖ ≤ M) {h : E}
    (hh : ‖h‖ < r) :
    ‖F (y + h) - F y - fderiv ℂ F y h‖ ≤ 4 * M / r ^ 2 * ‖h‖ ^ 2 := by
  rcases eq_or_ne h 0 with rfl | h0
  · simp
  have hn : 0 < ‖h‖ := norm_pos_iff.mpr h0
  obtain ⟨hmaps, hgd⟩ := line_setup hd hn
  have hρ : 0 < r / ‖h‖ := div_pos hr hn
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) (r / ‖h‖) := by
    rw [mem_ball, dist_zero_right, norm_one, lt_div_iff₀ hn, one_mul]; exact hh
  have hrem := holo_rem hρ hgd (fun t ht => hM _ (hmaps t ht)) 1 h1
  rw [(line_deriv hr hd h).deriv] at hrem
  simp only [one_smul, zero_smul, add_zero, sub_zero, mul_one, norm_one, one_pow] at hrem
  refine hrem.trans (le_of_eq ?_)
  field_simp

end PaperVerify.IM8

#print axioms PaperVerify.IM8.multi_rem
#print axioms PaperVerify.IM8.fderiv_bound
