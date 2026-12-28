import Mathlib

/-!
# The filter polynomial `H_N`

As in the proof of lem:comp in the paper:
`H_N(x) = Σ_{a=0}^{N-1} C(2N−1, a) x^a (1−x)^{2N−1−a}`.

* `HN_add`: `H_N(x) + H_N(1−x) = 1`;
* `HN_coeff_sum`: the sum of the absolute values of the coefficients is ≤ `3^{2N−1}` (stated for an arbitrary
  truncation `M`);
* `HN_bound`: `|1 − H_N(x)| + |H_N(1+x)| ≤ 2·9^N (|x|^N + |x|^{2N})`.
-/

open Polynomial Finset

namespace PaperVerify.IM8

/-- The filter polynomial. -/
noncomputable def HN (N : ℕ) : ℝ[X] :=
  ∑ a ∈ range N, C (((2 * N - 1).choose a : ℕ) : ℝ) * X ^ a * (1 - X) ^ (2 * N - 1 - a)

lemma HN_eval (N : ℕ) (x : ℝ) : (HN N).eval x =
    ∑ a ∈ range N, ((2 * N - 1).choose a : ℝ) * x ^ a * (1 - x) ^ (2 * N - 1 - a) := by
  unfold HN
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]

/-- `H_N(x) + H_N(1−x) = 1`. -/
theorem HN_add {N : ℕ} (hN : 1 ≤ N) (x : ℝ) : (HN N).eval x + (HN N).eval (1 - x) = 1 := by
  have hbin := add_pow x (1 - x) (2 * N - 1)
  rw [show x + (1 - x) = 1 by ring, one_pow, show 2 * N - 1 + 1 = N + N by omega,
    Finset.sum_range_add] at hbin
  rw [HN_eval, HN_eval]
  refine Eq.trans ?_ hbin.symm
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by ring
  · rw [← Finset.sum_range_reflect (fun a => ((2 * N - 1).choose a : ℝ) * (1 - x) ^ a *
      (1 - (1 - x)) ^ (2 * N - 1 - a)) N]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < N := Finset.mem_range.1 hk
    have e1 : 2 * N - 1 - (N - 1 - k) = N + k := by omega
    have e2 : 2 * N - 1 - (N + k) = N - 1 - k := by omega
    have e3 : (2 * N - 1).choose (N - 1 - k) = (2 * N - 1).choose (N + k) := by
      rw [← Nat.choose_symm (by omega : N + k ≤ 2 * N - 1), e2]
    beta_reduce
    rw [e1, e2, e3, sub_sub_cancel]
    ring

/-! ### Sum of the coefficients -/

/-- `P` is a majorant polynomial of `p`: `|p_k| ≤ P_k`. -/
def Maj (p P : ℝ[X]) : Prop := ∀ k, |p.coeff k| ≤ P.coeff k

lemma Maj.mul {p q P Q : ℝ[X]} (h1 : Maj p P) (h2 : Maj q Q) : Maj (p * q) (P * Q) := by
  intro k
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ij _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (h1 _) (h2 _) (abs_nonneg _) ((abs_nonneg _).trans (h1 _))

lemma maj_one : Maj (1 : ℝ[X]) 1 := by
  intro k
  rw [coeff_one]; split_ifs <;> norm_num

lemma Maj.pow {p P : ℝ[X]} (h : Maj p P) (n : ℕ) : Maj (p ^ n) (P ^ n) := by
  induction n with
  | zero => simpa using maj_one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

lemma Maj.sum {ι : Type*} (s : Finset ι) {p P : ι → ℝ[X]} (h : ∀ i ∈ s, Maj (p i) (P i)) :
    Maj (∑ i ∈ s, p i) (∑ i ∈ s, P i) := by
  intro k
  have e : ∀ q : ι → ℝ[X], (∑ i ∈ s, q i).coeff k = ∑ i ∈ s, (q i).coeff k := fun q => by
    simpa using map_sum (lcoeff ℝ k) q s
  rw [e, e]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => h i hi k)

lemma maj_C {c : ℝ} (hc : 0 ≤ c) : Maj (C c) (C c) := by
  intro k
  rw [coeff_C]; split_ifs
  · rw [abs_of_nonneg hc]
  · simp

lemma maj_X : Maj (X : ℝ[X]) X := by
  intro k
  rw [coeff_X]; split_ifs <;> norm_num

lemma maj_one_sub_X : Maj (1 - X : ℝ[X]) (1 + X) := by
  intro k
  rw [coeff_sub, coeff_add, coeff_one, coeff_X]
  split_ifs <;> norm_num

/-- The sum of the absolute values of the coefficients is ≤ `3^{2N−1}`. -/
theorem HN_coeff_sum (N M : ℕ) : ∑ k ∈ range M, |(HN N).coeff k| ≤ 3 ^ (2 * N - 1) := by
  obtain ⟨Hh, hHh⟩ : ∃ Hh : ℝ[X], Hh = ∑ a ∈ range N,
      C (((2 * N - 1).choose a : ℕ) : ℝ) * X ^ a * (1 + X) ^ (2 * N - 1 - a) := ⟨_, rfl⟩
  have hmaj : Maj (HN N) Hh := by
    rw [hHh]; unfold HN
    exact Maj.sum _ fun a _ =>
      ((maj_C (Nat.cast_nonneg _)).mul (maj_X.pow a)).mul (maj_one_sub_X.pow _)
  have hnn : ∀ k, 0 ≤ Hh.coeff k := fun k => (abs_nonneg _).trans (hmaj k)
  have h1 : ∑ k ∈ range M, |(HN N).coeff k| ≤ ∑ k ∈ range M, Hh.coeff k :=
    Finset.sum_le_sum fun k _ => hmaj k
  have h2 : ∑ k ∈ range M, Hh.coeff k ≤ ∑ k ∈ range (max M (Hh.natDegree + 1)), Hh.coeff k :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 (le_max_left _ _)) fun k _ _ => hnn k
  have h3 : Hh.eval 1 = ∑ k ∈ range (max M (Hh.natDegree + 1)), Hh.coeff k := by
    rw [eval_eq_sum_range' (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right M _)) 1]
    exact Finset.sum_congr rfl fun k _ => by rw [one_pow, mul_one]
  have h4 : Hh.eval 1 = ∑ a ∈ range N, ((2 * N - 1).choose a : ℝ) * 2 ^ (2 * N - 1 - a) := by
    rw [hHh, eval_finsetSum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_one, one_pow, mul_one]
    norm_num
  have h5 : ∑ a ∈ range N, ((2 * N - 1).choose a : ℝ) * 2 ^ (2 * N - 1 - a) ≤
      (3 : ℝ) ^ (2 * N - 1) := by
    have hb := add_pow (1 : ℝ) 2 (2 * N - 1)
    rw [show (1 : ℝ) + 2 = 3 by norm_num] at hb
    rw [hb]
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 (by omega : N ≤ 2 * N - 1 + 1)) fun a _ _ => by positivity).trans
      (le_of_eq (Finset.sum_congr rfl fun a _ => by rw [one_pow, one_mul, mul_comm]))
  linarith

/-! ### Growth bound -/

lemma one_sub_HN_bound {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    |1 - (HN N).eval x| ≤ 9 ^ N * (|x| ^ N + |x| ^ (2 * N)) := by
  have h1 : 1 - (HN N).eval x = (HN N).eval (1 - x) := by linarith [HN_add hN x]
  rw [h1, HN_eval, sub_sub_cancel]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hx0 := abs_nonneg x
  have hS : 0 ≤ |x| ^ N + |x| ^ (2 * N) := by positivity
  have hterm : ∀ a ∈ range N,
      |((2 * N - 1).choose a : ℝ) * (1 - x) ^ a * x ^ (2 * N - 1 - a)| ≤
        ((2 * N - 1).choose a : ℝ) * 2 ^ a * (|x| ^ N + |x| ^ (2 * N)) := by
    intro a ha
    have haN : a < N := Finset.mem_range.1 ha
    rw [abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h1x : |1 - x| ≤ 1 + |x| := by
      have := abs_sub (1 : ℝ) x
      rwa [abs_one] at this
    by_cases hx1 : |x| ≤ 1
    · have ha1 : |1 - x| ^ a ≤ 2 ^ a := pow_le_pow_left₀ (abs_nonneg _) (by linarith) a
      have ha2 : |x| ^ (2 * N - 1 - a) ≤ |x| ^ N :=
        pow_le_pow_of_le_one hx0 hx1 (by omega)
      calc |1 - x| ^ a * |x| ^ (2 * N - 1 - a) ≤ 2 ^ a * |x| ^ N :=
            mul_le_mul ha1 ha2 (by positivity) (by positivity)
        _ ≤ 2 ^ a * (|x| ^ N + |x| ^ (2 * N)) :=
            mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hx0 (2 * N)]) (by positivity)
    · rw [not_le] at hx1
      have ha1 : |1 - x| ^ a ≤ (2 * |x|) ^ a :=
        pow_le_pow_left₀ (abs_nonneg _) (by linarith) a
      have ha3 : |x| ^ a * |x| ^ (2 * N - 1 - a) ≤ |x| ^ (2 * N) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hx1.le (by omega)
      calc |1 - x| ^ a * |x| ^ (2 * N - 1 - a)
          ≤ (2 * |x|) ^ a * |x| ^ (2 * N - 1 - a) :=
            mul_le_mul_of_nonneg_right ha1 (by positivity)
        _ = 2 ^ a * (|x| ^ a * |x| ^ (2 * N - 1 - a)) := by rw [mul_pow]; ring
        _ ≤ 2 ^ a * |x| ^ (2 * N) := mul_le_mul_of_nonneg_left ha3 (by positivity)
        _ ≤ 2 ^ a * (|x| ^ N + |x| ^ (2 * N)) :=
            mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hx0 N]) (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hS
  have hb := add_pow (2 : ℝ) 1 (2 * N - 1)
  rw [show (2 : ℝ) + 1 = 3 by norm_num] at hb
  have h3 : ∑ a ∈ range N, ((2 * N - 1).choose a : ℝ) * 2 ^ a ≤ (3 : ℝ) ^ (2 * N - 1) := by
    rw [hb]
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 (by omega : N ≤ 2 * N - 1 + 1)) fun a _ _ => by positivity).trans
      (le_of_eq (Finset.sum_congr rfl fun a _ => by rw [one_pow, mul_one, mul_comm]))
  have h4 : (3 : ℝ) ^ (2 * N - 1) ≤ 9 ^ N := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

/-- `|1 − H_N(x)| + |H_N(1+x)| ≤ 2·9^N (|x|^N + |x|^{2N})`. -/
theorem HN_bound {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    |1 - (HN N).eval x| + |(HN N).eval (1 + x)| ≤ 2 * 9 ^ N * (|x| ^ N + |x| ^ (2 * N)) := by
  have h1 := one_sub_HN_bound hN x
  have h2 := one_sub_HN_bound hN (-x)
  have h3 := HN_add hN (-x)
  rw [show 1 - -x = 1 + x by ring] at h3
  have h4 : (HN N).eval (1 + x) = 1 - (HN N).eval (-x) := by linarith
  rw [abs_neg] at h2
  rw [h4]
  linarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.HN_add
#print axioms PaperVerify.IM8.HN_coeff_sum
#print axioms PaperVerify.IM8.HN_bound
