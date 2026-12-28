import Mathlib

/-!
# Remainder of the exponential series (with the factorial)

`‖e^x - Σ_{m<K} x^m/m!‖ ≤ ‖x‖^K/K!·e^{‖x‖}`.
-/

open Finset

namespace PaperVerify.IM8

theorem exp_tail_real {y : ℝ} (hy : 0 ≤ y) (K : ℕ) : Real.exp y - ∑ m ∈ range K, y ^ m / m.factorial ≤ y ^ K / K.factorial * Real.exp y := by
  have h0 : HasSum (fun m : ℕ => y ^ m / (m.factorial : ℝ)) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp y
  have h1 := (hasSum_nat_add_iff' K).mpr h0
  refine hasSum_le (fun j => ?_) h1 (h0.mul_left (y ^ K / K.factorial))
  have h2 : (K.factorial : ℝ) * j.factorial ≤ (j + K).factorial := by
    have := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add K j)
    rw [add_comm K j] at this
    exact_mod_cast this
  have h3 : (0 : ℝ) < K.factorial := by exact_mod_cast K.factorial_pos
  have h4 : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  calc y ^ (j + K) / ((j + K).factorial : ℝ) ≤ y ^ (j + K) / ((K.factorial : ℝ) * j.factorial) := by gcongr
    _ = _ := by rw [pow_add]; field_simp

theorem exp_tail (x : ℂ) (K : ℕ) : ‖Complex.exp x - ∑ m ∈ range K, x ^ m / m.factorial‖ ≤ ‖x‖ ^ K / K.factorial * Real.exp ‖x‖ :=
  (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum x K).trans (exp_tail_real (norm_nonneg _) K)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.exp_tail
