import Mathlib

/-!
# lem:poles, Step 2: the complex squared distance stays in the right half-plane

`a = w − w′` is real, `e` is a real unit vector, `t ∈ ℂ`. Put `Q = (a+te)·(a+te)` (bilinear, no conjugation).
Then `|Q − |a|²| ≤ 2|t||a| + |t|²`; for `|t| ≤ |a|/5` this is `≤ |a|²/2`, hence `Re Q ≥ |a|²/2 > 0`
(the paper takes `|t| ≤ c′n⁻¹⁰` and `|w − w′| ≥ n⁻¹⁰`; `c′ ≤ 1/5` suffices).
-/

open Complex Finset

namespace PaperVerify.IM8

variable {ι : Type*} [Fintype ι]

theorem sqdist_bound (a e : ι → ℝ) (he : ∑ i, e i ^ 2 = 1) (t : ℂ) :
    ‖∑ i, ((a i : ℂ) + t * e i) ^ 2 - ((∑ i, a i ^ 2 : ℝ) : ℂ)‖ ≤
      2 * ‖t‖ * Real.sqrt (∑ i, a i ^ 2) + ‖t‖ ^ 2 := by
  set A := Real.sqrt (∑ i, a i ^ 2)
  have hdiff : ∑ i, ((a i : ℂ) + t * e i) ^ 2 - ((∑ i, a i ^ 2 : ℝ) : ℂ) =
      2 * t * ((∑ i, a i * e i : ℝ) : ℂ) + t ^ 2 * ((∑ i, e i ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← sub_eq_zero]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    ring
  rw [hdiff, he]
  have hcs : |∑ i, a i * e i| ≤ A := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a e
    rw [he, mul_one] at h2
    exact h2
  calc ‖2 * t * ((∑ i, a i * e i : ℝ) : ℂ) + t ^ 2 * ((1 : ℝ) : ℂ)‖
      ≤ ‖2 * t * ((∑ i, a i * e i : ℝ) : ℂ)‖ + ‖t ^ 2 * ((1 : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = 2 * ‖t‖ * |∑ i, a i * e i| + ‖t‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_pow,
          Real.norm_eq_abs, Real.norm_eq_abs]
        norm_num
    _ ≤ 2 * ‖t‖ * A + ‖t‖ ^ 2 := by gcongr

theorem sqdist_re_pos (a e : ι → ℝ) (he : ∑ i, e i ^ 2 = 1) (t : ℂ)
    (ht : ‖t‖ ≤ Real.sqrt (∑ i, a i ^ 2) / 5) :
    ‖∑ i, ((a i : ℂ) + t * e i) ^ 2 - ((∑ i, a i ^ 2 : ℝ) : ℂ)‖ ≤ (∑ i, a i ^ 2) / 2 ∧
      (∑ i, a i ^ 2) / 2 ≤ (∑ i, ((a i : ℂ) + t * e i) ^ 2).re := by
  set S := ∑ i, a i ^ 2 with hS
  set A := Real.sqrt S
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hA2 : A ^ 2 = S := Real.sq_sqrt hS0
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have h1 := sqdist_bound a e he t
  have ht0 : 0 ≤ ‖t‖ := norm_nonneg _
  have hb : 2 * ‖t‖ * A + ‖t‖ ^ 2 ≤ S / 2 := by nlinarith
  refine ⟨h1.trans hb, ?_⟩
  set Q := ∑ i, ((a i : ℂ) + t * e i) ^ 2
  have hre : |(Q - (S : ℂ)).re| ≤ S / 2 := (abs_re_le_norm _).trans (h1.trans hb)
  rw [sub_re, ofReal_re] at hre
  linarith [neg_abs_le (Q.re - S)]

end PaperVerify.IM8

#print axioms PaperVerify.IM8.sqdist_bound
#print axioms PaperVerify.IM8.sqdist_re_pos
