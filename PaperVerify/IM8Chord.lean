import Mathlib

/-!
# th:phase, step 1: signed chord length

* `hadamard`: `g` differentiable with continuous derivative ⇒ `g(u) − g(0) = u ∫₀¹ g′(τu) dτ`
  (`x(u) − y = u D_{p,v}(u)` in the paper).
* `signed_chord`: `σ(u) = u‖D(u)‖` satisfies `|x(u) − y| = |σ(u)|`, and `σ` has the sign of `u` when `D ≠ 0`
  (as in the paper; `√(D·D) = ‖D‖` for real `u`).
* `cos_ge_half`: `|θ| ≤ π/3` ⇒ `cos θ ≥ 1/2` (so `cos(kσ(u)) ≥ 1/2` when `|kσ| ≤ π/3`).
-/

open intervalIntegral

namespace PaperVerify.IM8

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem hadamard {g g' : ℝ → E} (hg : ∀ t, HasDerivAt g (g' t) t) (hc : Continuous g') (u : ℝ) :
    g u - g 0 = u • ∫ τ in (0 : ℝ)..1, g' (τ * u) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rw [intervalIntegral.integral_comp_mul_right (fun x => g' x) hu, zero_mul, one_mul, smul_smul,
    mul_inv_cancel₀ hu, one_smul]
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hg t) (hc.intervalIntegrable _ _)]

theorem signed_chord (u : ℝ) (D : E) :
    ‖u • D‖ = |u * ‖D‖| ∧ (D ≠ 0 → (0 < u ↔ 0 < u * ‖D‖)) := by
  refine ⟨by rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_norm], fun hD => ?_⟩
  have h : 0 < ‖D‖ := norm_pos_iff.mpr hD
  constructor
  · intro hu; positivity
  · intro h'; exact pos_of_mul_pos_left h' h.le

theorem cos_ge_half {θ : ℝ} (h : |θ| ≤ Real.pi / 3) : 1 / 2 ≤ Real.cos θ := by
  rw [← Real.cos_abs]
  have h0 : 0 ≤ |θ| := abs_nonneg θ
  calc (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := by rw [Real.cos_pi_div_three]
    _ ≤ Real.cos |θ| := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h

end PaperVerify.IM8

#print axioms PaperVerify.IM8.hadamard
#print axioms PaperVerify.IM8.signed_chord
#print axioms PaperVerify.IM8.cos_ge_half
