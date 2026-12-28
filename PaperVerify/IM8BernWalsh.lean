import Mathlib

/-!
# Bounds for trigonometric polynomials on complex strips (Bernstein–Walsh)

* `disk_bound`: a polynomial that is `≤ S` on the unit circle is `≤ S` on the closed unit disk
  (maximum modulus principle);
* `bw_poly`: `deg p ≤ n` and `≤ S` on the unit circle ⇒ `|p(w)| ≤ S|w|^n` for `|w| ≥ 1`
  (`disk_bound` after `reflect`);
* **`trig_bound`**: `p(e^{iθ}) = e^{ilθ}g(θ)`, `deg p ≤ 2l`, `|g| ≤ S` on the real axis ⇒
  `|g(θ)| ≤ S·e^{l|Im θ|}` (for all complex `θ`).
This is stronger than the bound `(2l+1)²·S·e^{2lδ}` obtained from Fourier coefficients in step 3 of steerlem
in the paper.
-/

open Complex Polynomial Metric

namespace PaperVerify.IM8

theorem disk_bound (p : ℂ[X]) {S : ℝ} (hS : ∀ w : ℂ, ‖w‖ = 1 → ‖p.eval w‖ ≤ S) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : ‖p.eval w‖ ≤ S := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1) isBounded_ball
    (p.differentiable.diffContOnCl) (fun z hz => ?_) ?_
  · rw [frontier_ball (0 : ℂ) one_ne_zero] at hz
    exact hS z (by simpa using hz)
  · rw [closure_ball (0 : ℂ) one_ne_zero]; simpa using hw

theorem bw_poly (p : ℂ[X]) {n : ℕ} (hn : p.natDegree ≤ n) {S : ℝ}
    (hS : ∀ w : ℂ, ‖w‖ = 1 → ‖p.eval w‖ ≤ S) {w : ℂ} (hw : 1 ≤ ‖w‖) :
    ‖p.eval w‖ ≤ S * ‖w‖ ^ n := by
  set q := reflect n p with hq
  have key : ∀ x : ℂ, x ≠ 0 → q.eval x⁻¹ * x ^ n = p.eval x := by
    intro x hx
    haveI := invertibleOfNonzero hx
    have := eval₂_reflect_mul_pow (RingHom.id ℂ) x n p hn
    rw [invOf_eq_inv] at this
    simpa [eval₂_eq_eval_map, map_id] using this
  have hqS : ∀ v : ℂ, ‖v‖ = 1 → ‖q.eval v‖ ≤ S := by
    intro v hv
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv
    have hvi : v⁻¹ ≠ 0 := inv_ne_zero hv0
    have h := key v⁻¹ hvi
    rw [inv_inv] at h
    have hn1 : ‖v⁻¹‖ = 1 := by rw [norm_inv, hv, inv_one]
    calc ‖q.eval v‖ = ‖q.eval v * v⁻¹ ^ n‖ := by rw [norm_mul, norm_pow, hn1, one_pow, mul_one]
      _ = ‖p.eval v⁻¹‖ := by rw [h]
      _ ≤ S := hS _ hn1
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw; linarith
  have hwi : ‖w⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hw
  rw [← key w hw0, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (disk_bound q hqS hwi) (by positivity)

theorem trig_bound {g : ℂ → ℂ} {l : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * l)
    (hpg : ∀ θ : ℂ, p.eval (exp (I * θ)) = exp (I * l * θ) * g θ) {S : ℝ}
    (hS : ∀ x : ℝ, ‖g x‖ ≤ S) (θ : ℂ) : ‖g θ‖ ≤ S * Real.exp (l * |θ.im|) := by
  have hnI : ∀ t : ℂ, ‖exp (I * t)‖ = Real.exp (-t.im) := fun t => by
    rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]
  have hnIl : ∀ t : ℂ, ‖exp (I * l * t)‖ = Real.exp (-(l * t.im)) := fun t => by
    rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
  -- |p| ≤ S on the unit circle
  have hcirc : ∀ w : ℂ, ‖w‖ = 1 → ‖p.eval w‖ ≤ S := by
    intro w hw
    have hw' : w = exp (I * (arg w : ℂ)) := by
      have := Complex.norm_mul_exp_arg_mul_I w
      rw [hw, Complex.ofReal_one, one_mul] at this
      rw [mul_comm I]; exact this.symm
    rw [hw', hpg, norm_mul, hnIl]
    simp only [Complex.ofReal_im, mul_zero, neg_zero, Real.exp_zero, one_mul]
    exact hS _
  have hSn : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  have hgθ : g θ = p.eval (exp (I * θ)) / exp (I * l * θ) := by
    rw [hpg, mul_div_cancel_left₀ _ (exp_ne_zero _)]
  rw [hgθ, norm_div, hnIl]
  rcases le_or_gt 0 θ.im with him | him
  · have hw : ‖exp (I * θ)‖ ≤ 1 := by
      rw [hnI]; exact Real.exp_le_one_iff.mpr (by linarith)
    have h := disk_bound p hcirc hw
    rw [abs_of_nonneg him, div_le_iff₀ (Real.exp_pos _), mul_assoc, ← Real.exp_add]
    simp only [add_neg_cancel, Real.exp_zero, mul_one]; exact h
  · have hw : 1 ≤ ‖exp (I * θ)‖ := by
      rw [hnI]; exact Real.one_le_exp (by linarith)
    have h := bw_poly p hp hcirc hw
    rw [hnI, ← Real.exp_nat_mul] at h
    rw [abs_of_neg him, div_le_iff₀ (Real.exp_pos _), mul_assoc, ← Real.exp_add]
    refine h.trans (le_of_eq ?_)
    congr 1; push_cast; ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.bw_poly
#print axioms PaperVerify.IM8.trig_bound
