import PaperVerify.IM8FilterTerm
import PaperVerify.IM8Inner

/-!
# lem:inner, Step 3: termwise estimate for the remaining part of `B_j`

The multiplier of the coefficient of `B_j` at frequency `u = j + w` is `H_N(u/j) = H_N(1 + w/j)`, and
differentiation gives `|u|^a ≤ (|j| + |w|)^a`. Write `x = |w|`, `J = |j|`, `|v| = x/J`. Termwise,
`|H_N(1+v)|·(J+x)^a/a!·e^{−2σx} ≤ (3600eσ^{−5})^N (1+J/N)^a [(N/J)^N + (N/J)^{2N}] e^{−σx}`
(`a ≤ 3N`, `0 < σ ≤ 1`). This is the origin of the factor `(1+|j|/N)^a` in the paper: here differentiation also
produces powers of `|j|`.
-/

open Real

namespace PaperVerify.IM8

theorem HN_one_add_bound {N : ℕ} (hN : 1 ≤ N) (v : ℝ) :
    |(HN N).eval (1 + v)| ≤ 9 ^ N * (|v| ^ N + |v| ^ (2 * N)) := by
  have h3 := HN_add hN (-v)
  rw [show 1 - -v = 1 + v by ring] at h3
  have h4 : (HN N).eval (1 + v) = 1 - (HN N).eval (-v) := by linarith
  rw [h4]
  have := one_sub_HN_bound hN (-v)
  rwa [abs_neg] at this

/-- `(x/J)^k·J^a/a!·e^{−σx} ≤ e^N(1+J/N)^a k^k σ^{−k} J^{−k}`. -/
theorem piece_J {x σ J : ℝ} (hx : 0 ≤ x) (hσ : 0 < σ) (hJ : 0 < J) {N a : ℕ} (hN : 1 ≤ N)
    (k : ℕ) :
    (x / J) ^ k * (J ^ a / a.factorial) * exp (-(σ * x)) ≤
      exp N * (1 + J / N) ^ a * ((k : ℝ) ^ k * σ⁻¹ ^ k * J⁻¹ ^ k) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hf : (0 : ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
  -- J^a/a! ≤ e^N (1+J/N)^a
  have tJ : J ^ a / a.factorial ≤ exp N * (1 + J / N) ^ a := by
    have h1 := Real.pow_div_factorial_le_exp (N : ℝ) hNr.le a
    have e : J ^ a / a.factorial = (N : ℝ) ^ a / a.factorial * (J / N) ^ a := by
      rw [div_pow]; field_simp
    rw [e]
    exact mul_le_mul h1 (pow_le_pow_left₀ (by positivity) (by linarith [div_pos hJ hNr]) a)
      (by positivity) (exp_pos _).le
  -- (x/J)^k e^{−σx} ≤ k^k σ^{−k} J^{−k}
  have tx : (x / J) ^ k * exp (-(σ * x)) ≤ (k : ℝ) ^ k * σ⁻¹ ^ k * J⁻¹ ^ k := by
    have h1 := pow_mul_exp_neg_le (mul_nonneg hσ.le hx) k
    have hk : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    have e : (x / J) ^ k * exp (-(σ * x)) = J⁻¹ ^ k * σ⁻¹ ^ k * ((σ * x) ^ k * exp (-(σ * x))) := by
      rw [div_eq_mul_inv, mul_pow, mul_pow, ← mul_assoc, ← mul_assoc]
      rw [show J⁻¹ ^ k * σ⁻¹ ^ k * σ ^ k = J⁻¹ ^ k * (σ⁻¹ * σ) ^ k by ring,
        inv_mul_cancel₀ hσ.ne', one_pow, mul_one]; ring
    rw [e]
    calc J⁻¹ ^ k * σ⁻¹ ^ k * ((σ * x) ^ k * exp (-(σ * x))) ≤ J⁻¹ ^ k * σ⁻¹ ^ k * (k ^ k : ℝ) := by
          gcongr; exact h1.trans hk
      _ = (k : ℝ) ^ k * σ⁻¹ ^ k * J⁻¹ ^ k := by ring
  calc (x / J) ^ k * (J ^ a / a.factorial) * exp (-(σ * x))
      = (J ^ a / a.factorial) * ((x / J) ^ k * exp (-(σ * x))) := by ring
    _ ≤ (exp N * (1 + J / N) ^ a) * ((k : ℝ) ^ k * σ⁻¹ ^ k * J⁻¹ ^ k) :=
        mul_le_mul tJ tx (by positivity) (by positivity)
    _ = exp N * (1 + J / N) ^ a * ((k : ℝ) ^ k * σ⁻¹ ^ k * J⁻¹ ^ k) := by ring

theorem filter_term_B {x σ J v : ℝ} (hx : 0 ≤ x) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hJ : 0 < J)
    (hv : |v| = x / J) {N a : ℕ} (hN : 1 ≤ N) (ha : a ≤ 3 * N) :
    |(HN N).eval (1 + v)| * ((J + x) ^ a / a.factorial) * exp (-(2 * σ * x)) ≤
      (3600 * exp 1 * σ⁻¹ ^ 5) ^ N * (1 + J / N) ^ a * ((N / J) ^ N + (N / J) ^ (2 * N)) *
        exp (-(σ * x)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hf : (0 : ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
  have hσi : 1 ≤ σ⁻¹ := one_le_inv₀ hσ |>.mpr hσ1
  have he1 : 1 ≤ exp (1 : ℝ) := one_le_exp (by norm_num)
  set P := (1 + J / N) ^ a with hP
  have hP1 : 1 ≤ P := one_le_pow₀ (by linarith [div_pos hJ hNr])
  set c := 25 * exp 1 * σ⁻¹ ^ 5 with hc
  set r := x / J with hr
  set E := exp (-(σ * x)) with hEdef
  have hE0 : 0 < E := exp_pos _
  have hr0 : 0 ≤ r := div_nonneg hx hJ.le
  have hNJ : ∀ k : ℕ, (0 : ℝ) ≤ ((N : ℝ) / J) ^ k := fun k => by positivity
  have hσk : ∀ k, 1 ≤ σ⁻¹ ^ k := fun k => one_le_pow₀ hσi
  have heN : exp (N : ℝ) = exp 1 ^ N := by rw [← Real.exp_nat_mul, mul_one]
  -- four terms
  have T1 : r ^ N * (J ^ a / a.factorial) * E ≤ c ^ N * P * ((N : ℝ) / J) ^ N := by
    have h := piece_J hx hσ hJ (a := a) hN N
    have e : exp (N : ℝ) * P * ((N : ℝ) ^ N * σ⁻¹ ^ N * J⁻¹ ^ N)
        = (exp 1 * σ⁻¹) ^ N * P * ((N : ℝ) / J) ^ N := by
      rw [heN, div_eq_mul_inv, mul_pow, mul_pow]; ring
    refine h.trans (le_of_eq_of_le e ?_)
    gcongr
    calc exp 1 * σ⁻¹ ≤ exp 1 * σ⁻¹ ^ 5 := by
          gcongr; calc σ⁻¹ = σ⁻¹ ^ 1 := (pow_one _).symm
            _ ≤ σ⁻¹ ^ 5 := pow_le_pow_right₀ hσi (by norm_num)
      _ ≤ 25 * exp 1 * σ⁻¹ ^ 5 := by nlinarith [hσk 5, exp_pos (1:ℝ)]
  have T2 : r ^ N * (x ^ a / a.factorial) * E ≤ c ^ N * P * ((N : ℝ) / J) ^ N := by
    have h := piece_N hx hσ hσ1 hJ hN ha
    refine h.trans ?_
    have hc1 : (4 * σ⁻¹ ^ 4) ^ N ≤ c ^ N := by
      apply pow_le_pow_left₀ (by positivity)
      have : σ⁻¹ ^ 4 ≤ σ⁻¹ ^ 5 := pow_le_pow_right₀ hσi (by norm_num)
      nlinarith [pow_pos (inv_pos.mpr hσ) 4, hσk 5]
    calc (4 * σ⁻¹ ^ 4) ^ N * ((N : ℝ) / J) ^ N ≤ c ^ N * 1 * ((N : ℝ) / J) ^ N := by
          rw [mul_one]; gcongr
      _ ≤ c ^ N * P * ((N : ℝ) / J) ^ N := by gcongr
  have T3 : r ^ (2 * N) * (J ^ a / a.factorial) * E ≤ c ^ N * P * ((N : ℝ) / J) ^ (2 * N) := by
    have h := piece_J hx hσ hJ (a := a) hN (2 * N)
    have e : exp (N : ℝ) * P * (((2 * N : ℕ) : ℝ) ^ (2 * N) * σ⁻¹ ^ (2 * N) * J⁻¹ ^ (2 * N))
        = (4 * exp 1 * σ⁻¹ ^ 2) ^ N * P * ((N : ℝ) / J) ^ (2 * N) := by
      have h2 : ((2 : ℝ) * N) ^ (2 * N) = 4 ^ N * (N : ℝ) ^ (2 * N) := by
        rw [mul_pow, pow_mul (2 : ℝ) 2 N]; norm_num
      have h3 : σ⁻¹ ^ (2 * N) = (σ⁻¹ ^ 2) ^ N := pow_mul _ _ _
      rw [heN, div_eq_mul_inv]
      push_cast
      rw [h2, h3, mul_pow, mul_pow, mul_pow]
      ring
    refine h.trans (le_of_eq_of_le e ?_)
    gcongr
    have : σ⁻¹ ^ 2 ≤ σ⁻¹ ^ 5 := pow_le_pow_right₀ hσi (by norm_num)
    nlinarith [exp_pos (1:ℝ), pow_pos (inv_pos.mpr hσ) 2]
  have T4 : r ^ (2 * N) * (x ^ a / a.factorial) * E ≤ c ^ N * P * ((N : ℝ) / J) ^ (2 * N) := by
    have h := piece_2N hx hσ hσ1 hJ hN ha
    refine h.trans ?_
    have hc1 : (25 * σ⁻¹ ^ 5) ^ N ≤ c ^ N := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [hσk 5]
    calc (25 * σ⁻¹ ^ 5) ^ N * ((N : ℝ) / J) ^ (2 * N) ≤ c ^ N * 1 * ((N : ℝ) / J) ^ (2 * N) := by
          rw [mul_one]; gcongr
      _ ≤ c ^ N * P * ((N : ℝ) / J) ^ (2 * N) := by gcongr
  -- combination
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  clear_value c
  have hH := HN_one_add_bound hN v
  rw [hv] at hH
  have hsplit := add_pow_le_two_pow hJ.le hx a
  have h8 : (2 : ℝ) ^ a ≤ 8 ^ N := by
    calc (2 : ℝ) ^ a ≤ 2 ^ (3 * N) := pow_le_pow_right₀ (by norm_num) ha
      _ = 8 ^ N := by rw [pow_mul]; norm_num
  have hE2 : exp (-(2 * σ * x)) = E * E := by rw [hEdef, ← exp_add]; ring_nf
  have hJx : (J + x) ^ a / a.factorial ≤ 8 ^ N * (J ^ a / a.factorial + x ^ a / a.factorial) := by
    rw [div_le_iff₀ hf]
    calc (J + x) ^ a ≤ 2 ^ a * (J ^ a + x ^ a) := hsplit
      _ ≤ 8 ^ N * (J ^ a + x ^ a) := by gcongr
      _ = 8 ^ N * (J ^ a / a.factorial + x ^ a / a.factorial) * a.factorial := by field_simp
  calc |(HN N).eval (1 + v)| * ((J + x) ^ a / a.factorial) * exp (-(2 * σ * x))
      ≤ 9 ^ N * (r ^ N + r ^ (2 * N)) * (8 ^ N * (J ^ a / a.factorial + x ^ a / a.factorial)) *
          (E * E) := by rw [hE2]; gcongr
    _ = 72 ^ N * ((r ^ N * (J ^ a / a.factorial) * E + r ^ N * (x ^ a / a.factorial) * E) +
          (r ^ (2 * N) * (J ^ a / a.factorial) * E + r ^ (2 * N) * (x ^ a / a.factorial) * E)) *
          E := by
        rw [show (72 : ℝ) ^ N = 9 ^ N * 8 ^ N by rw [← mul_pow]; norm_num]; ring
    _ ≤ 72 ^ N * ((c ^ N * P * ((N : ℝ) / J) ^ N + c ^ N * P * ((N : ℝ) / J) ^ N) +
          (c ^ N * P * ((N : ℝ) / J) ^ (2 * N) + c ^ N * P * ((N : ℝ) / J) ^ (2 * N))) * E := by
        gcongr
    _ = 2 * (72 * c) ^ N * P * (((N : ℝ) / J) ^ N + ((N : ℝ) / J) ^ (2 * N)) * E := by
        rw [mul_pow]; ring
    _ ≤ (3600 * exp 1 * σ⁻¹ ^ 5) ^ N * P * (((N : ℝ) / J) ^ N + ((N : ℝ) / J) ^ (2 * N)) * E := by
        have h2N : (2 : ℝ) ≤ 2 ^ N := by
          calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hN
        have e : (3600 * exp 1 * σ⁻¹ ^ 5) ^ N = 2 ^ N * (72 * c) ^ N := by
          rw [← mul_pow, hc]; ring_nf
        rw [e]
        have hpos : 0 ≤ (72 * c) ^ N * P * (((N : ℝ) / J) ^ N + ((N : ℝ) / J) ^ (2 * N)) * E := by
          positivity
        nlinarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.HN_one_add_bound
#print axioms PaperVerify.IM8.piece_J
#print axioms PaperVerify.IM8.filter_term_B
