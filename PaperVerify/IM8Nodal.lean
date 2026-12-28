import Mathlib

/-!
# The interpolation node factor at the end of lem:poles

End of the proof of lem:poles: for `m+1` equally spaced nodes (total length `h₀`), at points within distance
≤ `A` of every node (in the paper `A = r' + a`), the sum of the absolute values of the Lagrange basis functions
is at most `(2e·A/h₀)^m`.
Hence the interpolation polynomial satisfies `‖P(x)‖ ≤ max_j ‖r_j‖ · (2e·A/h₀)^m`.

For the factor of the analytic remainder see `IM8Hermite.lean`.
-/

open Polynomial Finset

namespace PaperVerify.IM8

/-- Equally spaced nodes `x₀ + j·h₀/m`. -/
noncomputable def eqNode (x₀ h₀ : ℝ) (m : ℕ) (j : ℕ) : ℂ := ((x₀ + j * (h₀ / m) : ℝ) : ℂ)

lemma prod_sub_eq_factorial (j : ℕ) : ∏ i ∈ range j, ((j : ℝ) - i) = (j.factorial : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ', Nat.factorial_succ]
    push_cast
    have : ∏ k ∈ range j, ((j : ℝ) + 1 - ((k : ℝ) + 1)) = ∏ k ∈ range j, ((j : ℝ) - k) :=
      Finset.prod_congr rfl fun k _ => by ring
    rw [this, ih]; ring

lemma prod_add_one_eq_factorial (n : ℕ) : ∏ k ∈ range n, ((k : ℝ) + 1) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring

/-- `∏_{i ≠ j} |j − i| = j! (m−j)!`. -/
lemma prod_abs_sub {m j : ℕ} (hj : j ≤ m) :
    ∏ i ∈ (range (m + 1)).erase j, |(j : ℝ) - i| = (j.factorial : ℝ) * ((m - j).factorial : ℝ) := by
  have e0 : ∏ i ∈ (range (m + 1)).erase j, |(j : ℝ) - i| =
      ∏ i ∈ (range (m + 1)).erase j, (if i = j then (1 : ℝ) else |(j : ℝ) - i|) :=
    Finset.prod_congr rfl fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi)]
  rw [e0, Finset.prod_erase _ (by simp), show m + 1 = j + (m - j + 1) by omega,
    Finset.prod_range_add]
  congr 1
  · rw [← prod_sub_eq_factorial]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : i < j := Finset.mem_range.1 hi
    rw [if_neg (by omega), abs_of_pos]
    have : (i : ℝ) < j := by exact_mod_cast hij
    linarith
  · rw [Finset.prod_range_succ', ← prod_add_one_eq_factorial]
    simp only [add_zero, if_true, mul_one]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [if_neg (by omega)]
    push_cast
    rw [show (j : ℝ) - ((j : ℝ) + ((k : ℝ) + 1)) = -((k : ℝ) + 1) by ring, abs_neg,
      abs_of_pos (by positivity)]

lemma sum_inv_factorial (m : ℕ) :
    ∑ j ∈ range (m + 1), ((j.factorial : ℝ) * ((m - j).factorial : ℝ))⁻¹ =
      2 ^ m / (m.factorial : ℝ) := by
  have h := Nat.sum_range_choose m
  have h' : ∑ j ∈ range (m + 1), (m.choose j : ℝ) = 2 ^ m := by exact_mod_cast h
  rw [← h', Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [Nat.cast_choose ℝ hjm]
  have h1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have h2 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
  have h3 : ((m - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp

lemma pow_self_div_factorial_le (m : ℕ) : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp 1 ^ m := by
  have h := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (m + 1)
  have h1 : (m : ℝ) ^ m / (m.factorial : ℝ) ≤
      ∑ i ∈ range (m + 1), (m : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => (m : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.self_mem_range_succ m)
  have h2 : Real.exp (m : ℝ) = Real.exp 1 ^ m := by
    rw [← Real.exp_natCast_mul, mul_one]
  linarith

/-- **Node factor**: the sum of the Lagrange basis functions for equally spaced nodes is ≤ `(2e·A/h₀)^m`. -/
theorem nodal_factor {m : ℕ} (hm : 1 ≤ m) (x₀ : ℝ) {h₀ : ℝ} (hh : 0 < h₀) {x : ℂ} {A : ℝ}
    (hA : ∀ j ∈ range (m + 1), ‖x - eqNode x₀ h₀ m j‖ ≤ A) :
    ∑ j ∈ range (m + 1), ‖(Lagrange.basis (range (m + 1)) (eqNode x₀ h₀ m) j).eval x‖ ≤
      (2 * Real.exp 1 * A / h₀) ^ m := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by simp))
  have hstep : 0 < h₀ / m := by positivity
  have hdist : ∀ j i : ℕ, ‖eqNode x₀ h₀ m j - eqNode x₀ h₀ m i‖ = h₀ / m * |(j : ℝ) - i| := by
    intro j i
    unfold eqNode
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show x₀ + j * (h₀ / m) - (x₀ + i * (h₀ / m)) = h₀ / m * ((j : ℝ) - i) by ring, abs_mul,
      abs_of_pos hstep]
  have hterm : ∀ j ∈ range (m + 1),
      ‖(Lagrange.basis (range (m + 1)) (eqNode x₀ h₀ m) j).eval x‖ ≤
        (A * m / h₀) ^ m * ((j.factorial : ℝ) * ((m - j).factorial : ℝ))⁻¹ := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [Lagrange.basis, eval_prod, norm_prod]
    have hcard : #((range (m + 1)).erase j) = m := by
      rw [Finset.card_erase_of_mem hj, Finset.card_range]; rfl
    have hle : ∏ i ∈ (range (m + 1)).erase j,
        ‖(Lagrange.basisDivisor (eqNode x₀ h₀ m j) (eqNode x₀ h₀ m i)).eval x‖ ≤
        ∏ i ∈ (range (m + 1)).erase j, (A * m / h₀) * |(j : ℝ) - i|⁻¹ := by
      gcongr with i hi
      have hne : i ≠ j := Finset.ne_of_mem_erase hi
      have hi' : i ∈ range (m + 1) := Finset.mem_of_mem_erase hi
      have habs : 0 < |(j : ℝ) - i| := abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast hne.symm))
      rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, norm_mul, norm_inv,
        hdist]
      calc (h₀ / m * |(j : ℝ) - i|)⁻¹ * ‖x - eqNode x₀ h₀ m i‖
          ≤ (h₀ / m * |(j : ℝ) - i|)⁻¹ * A :=
            mul_le_mul_of_nonneg_left (hA i hi') (by positivity)
        _ = A * m / h₀ * |(j : ℝ) - i|⁻¹ := by field_simp
    refine hle.trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, Finset.prod_inv_distrib,
      prod_abs_sub hjm]
  calc ∑ j ∈ range (m + 1), ‖(Lagrange.basis (range (m + 1)) (eqNode x₀ h₀ m) j).eval x‖
      ≤ ∑ j ∈ range (m + 1),
          (A * m / h₀) ^ m * ((j.factorial : ℝ) * ((m - j).factorial : ℝ))⁻¹ :=
        Finset.sum_le_sum hterm
    _ = (A * m / h₀) ^ m * (2 ^ m / (m.factorial : ℝ)) := by
        rw [← Finset.mul_sum, sum_inv_factorial]
    _ = (2 * A / h₀) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) := by
        rw [div_pow, div_pow, mul_pow, mul_pow]; ring
    _ ≤ (2 * A / h₀) ^ m * Real.exp 1 ^ m :=
        mul_le_mul_of_nonneg_left (pow_self_div_factorial_le m) (by positivity)
    _ = (2 * Real.exp 1 * A / h₀) ^ m := by rw [← mul_pow]; congr 1; ring

/-- Bound for the interpolation polynomial. -/
theorem interpolate_bound {m : ℕ} (hm : 1 ≤ m) (x₀ : ℝ) {h₀ : ℝ} (hh : 0 < h₀) {x : ℂ} {A : ℝ}
    (hA : ∀ j ∈ range (m + 1), ‖x - eqNode x₀ h₀ m j‖ ≤ A) (r : ℕ → ℂ) {lam : ℝ}
    (hr : ∀ j ∈ range (m + 1), ‖r j‖ ≤ lam) :
    ‖(Lagrange.interpolate (range (m + 1)) (eqNode x₀ h₀ m) r).eval x‖ ≤
      lam * (2 * Real.exp 1 * A / h₀) ^ m := by
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∑ j ∈ range (m + 1),
      ‖(C (r j) * Lagrange.basis (range (m + 1)) (eqNode x₀ h₀ m) j).eval x‖ ≤
      ∑ j ∈ range (m + 1),
        lam * ‖(Lagrange.basis (range (m + 1)) (eqNode x₀ h₀ m) j).eval x‖ :=
    Finset.sum_le_sum fun j hj => by
      rw [eval_mul, eval_C, norm_mul]
      exact mul_le_mul_of_nonneg_right (hr j hj) (norm_nonneg _)
  rw [← Finset.mul_sum] at h1
  have hlam : 0 ≤ lam := (norm_nonneg _).trans (hr 0 (by simp))
  exact h1.trans (mul_le_mul_of_nonneg_left (nodal_factor hm x₀ hh hA) hlam)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.nodal_factor
#print axioms PaperVerify.IM8.interpolate_bound
