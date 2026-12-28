import PaperVerify.IM8Filter

/-!
# lem:inner, Step 3: termwise estimate for the suppressed part of `A_j` after filtering

Write `x = |u|`, `J = |j|`. With coefficients `|c_u| ≤ E e^{−2σ|u|}` and multiplier `1 − H_N(u/j)`, the terms of the
`a`-th Taylor coefficient are `(1−H_N(u/j))·c_u·(iu)^a/a!`. Termwise,
`|1 − H_N(u/j)|·x^a/a!·e^{−2σx} ≤ 2(225σ^{−5})^N[(N/J)^N + (N/J)^{2N}]·e^{−σx}` (`a ≤ 3N`, `0 < σ ≤ 1`),
and the sum over `u` is then a geometric series `∑e^{−σ|u|}`. This is the origin of the `A_j` part in the paper's
bound `|D_t^a(Ψ̃_j − A_j)(0)|/a! ≤ CE₁₃C₀^N(1+|j|/N)^a[(N/|j|)^N + (N/|j|)^{2N}]`
(this part does not need the factor `(1+|j|/N)^a`).
-/

open Real

namespace PaperVerify.IM8

/-- `y^b e^{−y} ≤ b!`. -/
theorem pow_mul_exp_neg_le {y : ℝ} (hy : 0 ≤ y) (b : ℕ) : y ^ b * exp (-y) ≤ b.factorial := by
  have h := Real.pow_div_factorial_le_exp y hy b
  have hf : (0 : ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  rw [div_le_iff₀ hf] at h
  calc y ^ b * exp (-y) ≤ exp y * b.factorial * exp (-y) :=
        mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = b.factorial := by rw [mul_comm (exp y), mul_assoc, ← exp_add, add_neg_cancel, exp_zero,
        mul_one]

/-- `(k+a)!/a! ≤ (k+a)^k`. -/
theorem factorial_ratio (k a : ℕ) :
    ((k + a).factorial : ℝ) / a.factorial ≤ ((k + a : ℕ) : ℝ) ^ k := by
  have h := Nat.factorial_mul_descFactorial (n := k + a) (k := k) (by omega)
  rw [show k + a - k = a by omega] at h
  have hf : (0 : ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
  rw [div_le_iff₀ hf, ← h]
  push_cast
  rw [mul_comm]
  gcongr
  exact_mod_cast Nat.descFactorial_le_pow (k + a) k

/-- Estimate for a single power `k ∈ {N, 2N}`: `x^{k+a}/a!·e^{−σx} ≤ (k+a)^k σ^{−(k+a)}`. -/
theorem pow_piece {x σ : ℝ} (hx : 0 ≤ x) (hσ : 0 < σ) (k a : ℕ) :
    x ^ (k + a) / a.factorial * exp (-(σ * x)) ≤
      ((k + a : ℕ) : ℝ) ^ k * σ⁻¹ ^ (k + a) := by
  have h1 := pow_mul_exp_neg_le (mul_nonneg hσ.le hx) (k + a)
  have hf : (0 : ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
  have e : x ^ (k + a) / a.factorial * exp (-(σ * x)) =
      σ⁻¹ ^ (k + a) * ((σ * x) ^ (k + a) * exp (-(σ * x))) / a.factorial := by
    rw [mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hσ.ne', one_pow, one_mul]
    ring
  rw [e]
  calc σ⁻¹ ^ (k + a) * ((σ * x) ^ (k + a) * exp (-(σ * x))) / a.factorial
      ≤ σ⁻¹ ^ (k + a) * ((k + a).factorial : ℝ) / a.factorial := by
        gcongr
    _ = ((k + a).factorial : ℝ) / a.factorial * σ⁻¹ ^ (k + a) := by ring
    _ ≤ ((k + a : ℕ) : ℝ) ^ k * σ⁻¹ ^ (k + a) := by
        gcongr; exact factorial_ratio k a

/-- Rearranged form of `(x/J)^k·x^a/a!·e^{−σx} ≤ ((k+a)/σ)^{…}`: for `k+a ≤ mN` and `k = cN` it is
`≤ (m^c σ^{−m})^N (N/J)^{cN}`. Only the two cases needed are stated here. -/
theorem piece_N {x σ J : ℝ} (hx : 0 ≤ x) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hJ : 0 < J) {N a : ℕ}
    (hN : 1 ≤ N) (ha : a ≤ 3 * N) :
    (x / J) ^ N * (x ^ a / a.factorial) * exp (-(σ * x)) ≤ (4 * σ⁻¹ ^ 4) ^ N * (N / J) ^ N := by
  have hp := pow_piece hx hσ N a
  have hσi : 1 ≤ σ⁻¹ := one_le_inv₀ hσ |>.mpr hσ1
  have hNa : ((N + a : ℕ) : ℝ) ≤ 4 * N := by push_cast; exact_mod_cast (by omega : N + a ≤ 4 * N)
  have e : (x / J) ^ N * (x ^ a / a.factorial) * exp (-(σ * x)) =
      J⁻¹ ^ N * (x ^ (N + a) / a.factorial * exp (-(σ * x))) := by
    rw [div_eq_mul_inv x J, mul_pow, pow_add]; ring
  rw [e]
  have hJ0 : J ≠ 0 := hJ.ne'
  calc J⁻¹ ^ N * (x ^ (N + a) / a.factorial * exp (-(σ * x)))
      ≤ J⁻¹ ^ N * (((N + a : ℕ) : ℝ) ^ N * σ⁻¹ ^ (N + a)) := by gcongr
    _ ≤ J⁻¹ ^ N * ((4 * N) ^ N * σ⁻¹ ^ (4 * N)) := by
        gcongr
        all_goals first | omega | exact hσi | exact hNa
    _ = (4 * σ⁻¹ ^ 4) ^ N * (N / J) ^ N := by
        rw [div_eq_mul_inv]; ring

theorem piece_2N {x σ J : ℝ} (hx : 0 ≤ x) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hJ : 0 < J) {N a : ℕ}
    (hN : 1 ≤ N) (ha : a ≤ 3 * N) :
    (x / J) ^ (2 * N) * (x ^ a / a.factorial) * exp (-(σ * x)) ≤
      (25 * σ⁻¹ ^ 5) ^ N * (N / J) ^ (2 * N) := by
  have hp := pow_piece hx hσ (2 * N) a
  have hσi : 1 ≤ σ⁻¹ := one_le_inv₀ hσ |>.mpr hσ1
  have hNa : ((2 * N + a : ℕ) : ℝ) ≤ 5 * N := by
    push_cast; exact_mod_cast (by omega : 2 * N + a ≤ 5 * N)
  have e : (x / J) ^ (2 * N) * (x ^ a / a.factorial) * exp (-(σ * x)) =
      J⁻¹ ^ (2 * N) * (x ^ (2 * N + a) / a.factorial * exp (-(σ * x))) := by
    rw [div_eq_mul_inv x J, mul_pow, pow_add]; ring
  rw [e]
  have hJ0 : J ≠ 0 := hJ.ne'
  calc J⁻¹ ^ (2 * N) * (x ^ (2 * N + a) / a.factorial * exp (-(σ * x)))
      ≤ J⁻¹ ^ (2 * N) * (((2 * N + a : ℕ) : ℝ) ^ (2 * N) * σ⁻¹ ^ (2 * N + a)) := by gcongr
    _ ≤ J⁻¹ ^ (2 * N) * ((5 * N) ^ (2 * N) * σ⁻¹ ^ (5 * N)) := by
        gcongr
        all_goals first | omega | exact hσi | exact hNa
    _ = (25 * σ⁻¹ ^ 5) ^ N * (N / J) ^ (2 * N) := by
        rw [div_eq_mul_inv]
        have h25 : (25 * σ⁻¹ ^ 5) ^ N = 5 ^ (2 * N) * σ⁻¹ ^ (5 * N) := by
          rw [mul_pow, pow_mul, pow_mul]; norm_num
        rw [h25]; ring

theorem filter_term {x σ J v : ℝ} (hx : 0 ≤ x) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hJ : 0 < J)
    (hv : |v| = x / J) {N a : ℕ} (hN : 1 ≤ N) (ha : a ≤ 3 * N) :
    |1 - (HN N).eval v| * (x ^ a / a.factorial) * exp (-(2 * σ * x)) ≤
      (225 * σ⁻¹ ^ 5) ^ N * ((N / J) ^ N + (N / J) ^ (2 * N)) * exp (-(σ * x)) := by
  have h1 := one_sub_HN_bound hN v
  rw [hv] at h1
  have hσi : 1 ≤ σ⁻¹ := one_le_inv₀ hσ |>.mpr hσ1
  have hA := piece_N hx hσ hσ1 hJ hN ha
  have hB := piece_2N hx hσ hσ1 hJ hN ha
  have hxa : 0 ≤ x ^ a / a.factorial := by positivity
  have hE : exp (-(2 * σ * x)) = exp (-(σ * x)) * exp (-(σ * x)) := by
    rw [← exp_add]; ring_nf
  have hE0 : 0 < exp (-(σ * x)) := exp_pos _
  have c1 : (9 : ℝ) ^ N * (4 * σ⁻¹ ^ 4) ^ N ≤ (225 * σ⁻¹ ^ 5) ^ N := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have : σ⁻¹ ^ 4 ≤ σ⁻¹ ^ 5 := pow_le_pow_right₀ hσi (by norm_num)
    nlinarith [pow_pos (inv_pos.mpr hσ) 4]
  have c2 : (9 : ℝ) ^ N * (25 * σ⁻¹ ^ 5) ^ N = (225 * σ⁻¹ ^ 5) ^ N := by
    rw [← mul_pow]; ring
  calc |1 - (HN N).eval v| * (x ^ a / a.factorial) * exp (-(2 * σ * x))
      ≤ 9 ^ N * ((x / J) ^ N + (x / J) ^ (2 * N)) * (x ^ a / a.factorial) *
          exp (-(2 * σ * x)) := by gcongr
    _ = 9 ^ N * ((x / J) ^ N * (x ^ a / a.factorial) * exp (-(σ * x)) +
          (x / J) ^ (2 * N) * (x ^ a / a.factorial) * exp (-(σ * x))) * exp (-(σ * x)) := by
        rw [hE]; ring
    _ ≤ 9 ^ N * ((4 * σ⁻¹ ^ 4) ^ N * (N / J) ^ N + (25 * σ⁻¹ ^ 5) ^ N * (N / J) ^ (2 * N)) *
          exp (-(σ * x)) := by gcongr
    _ ≤ (225 * σ⁻¹ ^ 5) ^ N * ((N / J) ^ N + (N / J) ^ (2 * N)) * exp (-(σ * x)) := by
        have hNJ1 : 0 ≤ ((N : ℝ) / J) ^ N := by positivity
        have hNJ2 : 0 ≤ ((N : ℝ) / J) ^ (2 * N) := by positivity
        rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, c2]
        gcongr

end PaperVerify.IM8

#print axioms PaperVerify.IM8.pow_piece
#print axioms PaperVerify.IM8.filter_term
