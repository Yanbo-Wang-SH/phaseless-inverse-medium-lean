import PaperVerify.IM8RadialNorm

/-!
# `Ω_{lm,lm} = k a_l(R)² = exp(−2l log(l+1) + O(l+1))`

* `fact_le_dfac`: `(l+1)! ≤ (2l+1)‼`; `dfac_le_pow`: `(2l+1)‼ ≤ (2l+1)^{l+1}`.
* `log_dfac_bounds`: `(l+1)log(l+1) − (l+1) ≤ log (2l+1)‼ ≤ (l+1)log(l+1) + (l+1)`.
* **`omega_decay`**: `0 < kR ≤ 1/2`, `K = 12 + 3|log k| + 3|log R|` ⇒
  `−2l log(l+1) − K(l+1) ≤ log(k·a_l(R)²) ≤ −2l log(l+1) + K(l+1)`.
-/

open Nat Real

namespace PaperVerify.IM8

theorem fact_le_dfac (l : ℕ) : ((l + 1).factorial : ℝ) ≤ ((2 * l + 1)‼ : ℝ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have e : 2 * (l + 1) + 1 = (2 * l + 1) + 2 := by ring
    rw [e, doubleFactorial_add_two, factorial_succ]
    push_cast
    have h0 : (0 : ℝ) ≤ ((l + 1).factorial : ℝ) := by positivity
    nlinarith

theorem dfac_le_pow (l : ℕ) : ((2 * l + 1)‼ : ℝ) ≤ ((2 * l + 1 : ℕ) : ℝ) ^ (l + 1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have e : 2 * (l + 1) + 1 = (2 * l + 1) + 2 := by ring
    rw [e, doubleFactorial_add_two]
    push_cast at ih ⊢
    have h1 : ((2 * (l : ℝ) + 1)) ^ (l + 1) ≤ (2 * (l : ℝ) + 1 + 2) ^ (l + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc (2 * (l : ℝ) + 1 + 2) * ((2 * l + 1)‼ : ℝ)
        ≤ (2 * (l : ℝ) + 1 + 2) * (2 * (l : ℝ) + 1 + 2) ^ (l + 1) :=
          mul_le_mul_of_nonneg_left (ih.trans h1) (by positivity)
      _ = (2 * (l : ℝ) + 1 + 2) ^ (l + 1 + 1) := by ring

theorem log_dfac_bounds (l : ℕ) :
    (l + 1 : ℝ) * Real.log (l + 1) - (l + 1) ≤ Real.log ((2 * l + 1)‼ : ℝ) ∧
      Real.log ((2 * l + 1)‼ : ℝ) ≤ (l + 1 : ℝ) * Real.log (l + 1) + (l + 1) := by
  have hd0 : (0 : ℝ) < ((2 * l + 1)‼ : ℝ) := by exact_mod_cast doubleFactorial_pos _
  have hl1 : (0 : ℝ) < l + 1 := by positivity
  constructor
  · -- (l+1)^{l+1} ≤ e^{l+1}(l+1)! ≤ e^{l+1}(2l+1)‼
    have h1 := Real.pow_div_factorial_le_exp ((l : ℝ) + 1) hl1.le (l + 1)
    have hf : (0 : ℝ) < ((l + 1).factorial : ℝ) := by positivity
    rw [div_le_iff₀ hf] at h1
    have h2 : ((l : ℝ) + 1) ^ (l + 1) ≤ Real.exp ((l : ℝ) + 1) * ((2 * l + 1)‼ : ℝ) :=
      h1.trans (mul_le_mul_of_nonneg_left (by push_cast at *; exact fact_le_dfac l) (by positivity))
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_mul (by positivity) hd0.ne', Real.log_exp] at h3
    push_cast at h3
    linarith
  · have h1 := Real.log_le_log hd0 (dfac_le_pow l)
    rw [Real.log_pow] at h1
    push_cast at h1
    have h2 : Real.log (2 * (l : ℝ) + 1) ≤ Real.log (l + 1) + 1 := by
      have : 2 * (l : ℝ) + 1 ≤ 2 * (l + 1) := by linarith
      calc Real.log (2 * (l : ℝ) + 1) ≤ Real.log (2 * (l + 1)) := Real.log_le_log (by positivity) this
        _ = Real.log 2 + Real.log (l + 1) := Real.log_mul (by norm_num) hl1.ne'
        _ ≤ Real.log (l + 1) + 1 := by
            have := Real.log_two_lt_d9; linarith
    have h3 : ((l : ℝ) + 1) * Real.log (2 * (l : ℝ) + 1) ≤ ((l : ℝ) + 1) * (Real.log (l + 1) + 1) :=
      mul_le_mul_of_nonneg_left h2 hl1.le
    push_cast
    nlinarith

theorem omega_decay (l : ℕ) {k R : ℝ} (hk : 0 < k) (hR : 0 < R) (hkR : k * R ≤ 1 / 2) :
    -2 * l * Real.log (l + 1) - (12 + 3 * |Real.log k| + 3 * |Real.log R|) * (l + 1) ≤
        Real.log (k * alSq l k R) ∧
      Real.log (k * alSq l k R) ≤
        -2 * l * Real.log (l + 1) + (12 + 3 * |Real.log k| + 3 * |Real.log R|) * (l + 1) := by
  obtain ⟨hA1, hA2⟩ := al_bounds l hk hR hkR
  set d := ((2 * l + 1)‼ : ℝ) with hd
  have hd0 : 0 < d := by rw [hd]; exact_mod_cast doubleFactorial_pos _
  have hl3 : (0 : ℝ) < 2 * l + 3 := by positivity
  have hl1 : (0 : ℝ) < l + 1 := by positivity
  set X := k ^ (2 * l) / d ^ 2 * (R ^ (2 * l + 3) / (2 * l + 3)) with hX
  have hX0 : 0 < X := by positivity
  have hA0 : 0 < alSq l k R := lt_of_lt_of_le (by positivity) hA1
  -- log X
  have hlogX : Real.log X = (2 * l) * Real.log k + (2 * l + 3) * Real.log R - 2 * Real.log d -
      Real.log (2 * l + 3) := by
    rw [hX, Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  obtain ⟨hd1, hd2⟩ := log_dfac_bounds l
  rw [← hd] at hd1 hd2
  have hL0 : 0 ≤ Real.log ((l : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hLl : Real.log ((l : ℝ) + 1) ≤ l + 1 := by
    have := Real.log_le_sub_one_of_pos hl1; linarith
  have hlog3 : 0 ≤ Real.log (2 * (l : ℝ) + 3) := Real.log_nonneg (by linarith)
  have hlog3' : Real.log (2 * (l : ℝ) + 3) ≤ 2 * l + 3 := by
    have := Real.log_le_sub_one_of_pos hl3; linarith
  have hak := abs_nonneg (Real.log k)
  have haR := abs_nonneg (Real.log R)
  have hk1 := neg_abs_le (Real.log k)
  have hk2 := le_abs_self (Real.log k)
  have hR1 := neg_abs_le (Real.log R)
  have hR2 := le_abs_self (Real.log R)
  have hlogA1 : Real.log (9 / 16 * X) ≤ Real.log (alSq l k R) := Real.log_le_log (by positivity) (by rw [hX, ← mul_assoc]; exact hA1)
  have hlogA2 : Real.log (alSq l k R) ≤ Real.log (25 / 16 * X) := Real.log_le_log hA0 (by rw [hX, ← mul_assoc]; exact hA2)
  rw [Real.log_mul (by norm_num) hX0.ne'] at hlogA1 hlogA2
  have c1 : Real.log (9 / 16 : ℝ) ≥ -1 := by
    have := Real.add_one_le_exp (-1 : ℝ)
    rw [ge_iff_le, Real.le_log_iff_exp_le (by norm_num)]
    have h := Real.exp_one_gt_d9
    have : Real.exp (-1) = (Real.exp 1)⁻¹ := by rw [Real.exp_neg]
    rw [this, inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  have c2 : Real.log (25 / 16 : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 25 / 16); linarith
  rw [Real.log_mul hk.ne' hA0.ne']
  -- upper bounds of the terms by multiples of (l+1)
  have t1 : |2 * (l : ℝ) * Real.log k| ≤ 2 * |Real.log k| * (l + 1) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * l)]; nlinarith
  have t2 : |(2 * (l : ℝ) + 3) * Real.log R| ≤ 3 * |Real.log R| * (l + 1) := by
    rw [abs_mul, abs_of_pos hl3]; nlinarith
  have t3 : |Real.log k| ≤ |Real.log k| * (l + 1) := by nlinarith
  have hmul : (l : ℝ) * Real.log (l + 1) ≥ 0 := by positivity
  constructor
  · have := abs_le.mp t1; have := abs_le.mp t2
    nlinarith
  · have := abs_le.mp t1; have := abs_le.mp t2
    nlinarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.log_dfac_bounds
#print axioms PaperVerify.IM8.omega_decay
