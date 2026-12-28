import Mathlib

/-!
# End of Step 1 of lem:patch: the choice of `m`

In the paper `|f(0)| ≤ Cδ(8eD/a)^m + C3^{−m−1}`, and with `A = 8eD/a` one takes
`m = max{1, ⌊log(1/δ)/log(3A)⌋}` to get `sup_Q|H| ≤ Cδ^α`. Here we prove: for `A ≥ 1`, `M ≥ 0`, `0 < δ ≤ 1` and
this `m`, `δA^m + M·3^{−(m+1)} ≤ 3(A+M+1)·δ^α`, `α = log 3/log(3A)`.
-/

open Real

namespace PaperVerify.IM8

theorem optimize_m {A M δ : ℝ} (hA : 1 ≤ A) (hM : 0 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let L := log (3 * A)
    let m := max 1 ⌊log (1 / δ) / L⌋₊
    δ * A ^ m + M * (1 / 3 : ℝ) ^ (m + 1) ≤ 3 * (A + M + 1) * δ ^ (log 3 / L) := by
  intro L m
  have h3A : 3 ≤ 3 * A := by linarith
  have hL : 0 < L := log_pos (by linarith)
  have hlog3 : 0 < log 3 := log_pos (by norm_num)
  have hl3L : log 3 ≤ L := log_le_log (by norm_num) h3A
  set α := log 3 / L with hα
  have hα0 : 0 < α := div_pos hlog3 hL
  set ℓ := log (1 / δ) with hℓ
  have hℓ0 : 0 ≤ ℓ := by rw [hℓ]; exact log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hδα : δ ^ α = exp (-(α * ℓ)) := by
    rw [rpow_def_of_pos hδ0, hℓ, one_div, log_inv]; ring_nf
  have hpow3 : ∀ k : ℕ, (1 / 3 : ℝ) ^ k = exp (-(k * log 3)) := by
    intro k
    rw [one_div, inv_pow, ← exp_log (by positivity : (0:ℝ) < 3 ^ k), ← exp_neg, log_pow]
  have hpowA : ∀ k : ℕ, (3 * A) ^ k = exp (k * L) := by
    intro k
    rw [← exp_log (by positivity : (0:ℝ) < (3 * A) ^ k), log_pow]
  have hδexp : δ = exp (-ℓ) := by
    rw [hℓ, one_div, log_inv, neg_neg, exp_log hδ0]
  have hAm : ∀ k : ℕ, A ^ k = (3 * A) ^ k * (1 / 3 : ℝ) ^ k := by
    intro k; rw [← mul_pow]; congr 1; ring
  have hmdef : m = max 1 ⌊ℓ / L⌋₊ := rfl
  have hMpos : 0 ≤ M * (1 / 3 : ℝ) ^ (m + 1) := by positivity
  rcases Nat.eq_zero_or_pos ⌊ℓ / L⌋₊ with h0 | hpos
  · -- m = 1: δ^α ≥ 1/3
    have hm1 : m = 1 := by rw [hmdef, h0]; rfl
    have hlt : ℓ / L < 1 := by
      have := Nat.lt_floor_add_one (ℓ / L); rw [h0] at this; simpa using this
    have hℓL : ℓ < L := by rwa [div_lt_one hL] at hlt
    have hthird : 1 / 3 ≤ δ ^ α := by
      rw [hδα]
      have : -(α * ℓ) ≥ -log 3 := by
        have : α * ℓ ≤ α * L := mul_le_mul_of_nonneg_left hℓL.le hα0.le
        rw [hα, div_mul_cancel₀ _ hL.ne'] at this; linarith
      calc (1 / 3 : ℝ) = exp (-log 3) := by rw [exp_neg, exp_log (by norm_num)]; norm_num
        _ ≤ exp (-(α * ℓ)) := exp_le_exp.mpr this
    rw [hm1]
    have hb : δ * A ^ 1 + M * (1 / 3 : ℝ) ^ (1 + 1) ≤ A + M := by
      have : δ * A ≤ A := by nlinarith
      norm_num; nlinarith
    calc δ * A ^ 1 + M * (1 / 3 : ℝ) ^ (1 + 1) ≤ A + M := hb
      _ ≤ 3 * (A + M + 1) * (1 / 3) := by nlinarith
      _ ≤ 3 * (A + M + 1) * δ ^ α := by gcongr
  · have hm : m = ⌊ℓ / L⌋₊ := by rw [hmdef]; exact max_eq_right hpos
    have hfl : (m : ℝ) ≤ ℓ / L := by rw [hm]; exact Nat.floor_le (div_nonneg hℓ0 hL.le)
    have hfl2 : ℓ / L < (m : ℝ) + 1 := by rw [hm]; exact Nat.lt_floor_add_one _
    -- δ(3A)^m ≤ 1
    have h1 : δ * (3 * A) ^ m ≤ 1 := by
      rw [hδexp, hpowA, ← exp_add]
      have : (m : ℝ) * L ≤ ℓ := by rwa [le_div_iff₀ hL] at hfl
      calc exp (-ℓ + m * L) ≤ exp 0 := exp_le_exp.mpr (by linarith)
        _ = 1 := exp_zero
    have h2 : (1 / 3 : ℝ) ^ (m + 1) ≤ δ ^ α := by
      rw [hpow3, hδα]
      apply exp_le_exp.mpr
      have : α * ℓ ≤ ((m + 1 : ℕ) : ℝ) * log 3 := by
        rw [hα, div_mul_eq_mul_div, div_le_iff₀ hL]
        push_cast
        have := (div_lt_iff₀ hL).mp hfl2
        nlinarith
      linarith
    have h3 : δ * A ^ m ≤ 3 * (1 / 3 : ℝ) ^ (m + 1) := by
      rw [hAm, ← mul_assoc]
      calc δ * (3 * A) ^ m * (1 / 3 : ℝ) ^ m ≤ 1 * (1 / 3 : ℝ) ^ m := by gcongr
        _ = 3 * (1 / 3 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
    have hdα : 0 ≤ δ ^ α := rpow_nonneg hδ0.le _
    calc δ * A ^ m + M * (1 / 3 : ℝ) ^ (m + 1) ≤ 3 * δ ^ α + M * δ ^ α := by
          have := mul_le_mul_of_nonneg_left h2 hM
          linarith
      _ ≤ 3 * (A + M + 1) * δ ^ α := by nlinarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.optimize_m
