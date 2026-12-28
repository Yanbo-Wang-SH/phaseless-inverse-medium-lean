import PaperVerify.IM8SphBesselODE

/-!
# Small argument: `j_l(x) = x^l/(2l+1)‼ · (1 + O(x²))`

* **`sbj_small`**: for `|x| ≤ 1`, `|j_l(x) − x^l/(2l+1)‼| ≤ x²·|x|^l/(2l+1)‼`
  (the small argument series in steerlem, Step 2).
Proof: `j_l = Σ_k sbjTerm`, the terms with `k ≥ 1` are `≤ |x|^l/(2l+1)‼ · (x²/2)^k`, and the geometric series sums
to `≤ x²·|x|^l/(2l+1)‼`.
-/

open Nat

namespace PaperVerify.IM8

theorem sbjTerm_zero' (l : ℕ) (x : ℝ) : sbjTerm l x 0 = x ^ l / ((2 * l + 1)‼ : ℝ) := by
  unfold sbjTerm; simp

theorem sbjTerm_succ_le (l k : ℕ) (x : ℝ) :
    |sbjTerm l x (k + 1)| ≤ |x| ^ l / ((2 * l + 1)‼ : ℝ) * (x ^ 2 / 2) * (x ^ 2 / 2) ^ k := by
  unfold sbjTerm
  have hd : ((2 * l + 1)‼ : ℝ) ≤ ((2 * l + 2 * (k + 1) + 1)‼ : ℝ) := by exact_mod_cast dfac_mono l (k + 1)
  have hd0 : (0 : ℝ) < ((2 * l + 1)‼ : ℝ) := by exact_mod_cast doubleFactorial_pos _
  have hf : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast factorial_pos _
  have hp : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k + 1) * ((k + 1).factorial : ℝ) *
      ((2 * l + 2 * (k + 1) + 1)‼ : ℝ))]
  rw [div_le_iff₀ (by positivity)]
  have e : |x| ^ (l + 2 * (k + 1)) = |x| ^ l * (x ^ 2) ^ (k + 1) := by
    rw [pow_add, pow_mul, sq_abs]
  rw [e]
  have hx0 : 0 ≤ |x| ^ l := by positivity
  have hx2 : 0 ≤ (x ^ 2) ^ (k + 1) := by positivity
  have key : |x| ^ l / ((2 * l + 1)‼ : ℝ) * (x ^ 2 / 2) * (x ^ 2 / 2) ^ k *
      (2 ^ (k + 1) * ((k + 1).factorial : ℝ) * ((2 * l + 2 * (k + 1) + 1)‼ : ℝ)) =
      |x| ^ l * (x ^ 2) ^ (k + 1) * (((k + 1).factorial : ℝ) *
        (((2 * l + 2 * (k + 1) + 1)‼ : ℝ) / ((2 * l + 1)‼ : ℝ))) := by
    have h2k : (2 : ℝ) ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    rw [div_pow, h2k]; field_simp; ring
  rw [key]
  have h1 : (1 : ℝ) ≤ ((2 * l + 2 * (k + 1) + 1)‼ : ℝ) / ((2 * l + 1)‼ : ℝ) := by
    rw [le_div_iff₀ hd0]; linarith
  have h2 : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) * (((2 * l + 2 * (k + 1) + 1)‼ : ℝ) / ((2 * l + 1)‼ : ℝ)) := by
    nlinarith
  calc |x| ^ l * (x ^ 2) ^ (k + 1) = |x| ^ l * (x ^ 2) ^ (k + 1) * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (mul_nonneg hx0 hx2)

theorem summable_sbjTerm (l : ℕ) (x : ℝ) : Summable (sbjTerm l x) := by
  have := (summable_g l x).1
  refine this.congr fun k => ?_
  rw [sbjTerm_eq]; rfl

theorem sbj_small (l : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |sbj l x - x ^ l / ((2 * l + 1)‼ : ℝ)| ≤ x ^ 2 * (|x| ^ l / ((2 * l + 1)‼ : ℝ)) := by
  have hs := summable_sbjTerm l x
  have hsplit : sbj l x = sbjTerm l x 0 + ∑' k, sbjTerm l x (k + 1) := by
    unfold sbj; exact hs.tsum_eq_zero_add
  rw [hsplit, sbjTerm_zero', add_sub_cancel_left]
  set c := |x| ^ l / ((2 * l + 1)‼ : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  have hq0 : 0 ≤ x ^ 2 / 2 := by positivity
  have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have hq1 : x ^ 2 / 2 < 1 := by linarith
  have hg : HasSum (fun k : ℕ => c * (x ^ 2 / 2) * (x ^ 2 / 2) ^ k) (c * (x ^ 2 / 2) / (1 - x ^ 2 / 2)) := by
    have := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (c * (x ^ 2 / 2))
    simpa [div_eq_mul_inv] using this
  have hb : ∀ k, ‖sbjTerm l x (k + 1)‖ ≤ c * (x ^ 2 / 2) * (x ^ 2 / 2) ^ k := fun k => by
    rw [Real.norm_eq_abs]; exact sbjTerm_succ_le l k x
  have hsum1 : Summable fun k => sbjTerm l x (k + 1) := (summable_nat_add_iff 1).mpr hs
  have h := hsum1.hasSum.norm_le_of_bounded hg hb
  rw [Real.norm_eq_abs] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hc0 (sq_nonneg x)]

end PaperVerify.IM8

#print axioms PaperVerify.IM8.sbj_small
