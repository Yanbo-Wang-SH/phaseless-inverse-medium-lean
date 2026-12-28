import PaperVerify.IM8SphBesselY

/-!
# Small argument: `y_l(x) = −(2l−1)‼/x^{l+1} · (1 + O(x²))`

Put `Y_l(x) = −y_l(x)x^{l+1}/(2l−1)‼` (`(−1)‼ = 1`).
* `Yn_zero`, `Yn_one`: `Y₀ = cos x`, `Y₁ = cos x + x sin x`;
* `Yn_rec`: `Y_{l+2} = Y_{l+1} − x²Y_l/((2l+1)(2l+3))` (from the three-term recurrence for `y`);
* `Yn_band`: for `0 < |x| ≤ 1/2` and all `l`, `Y₁ − 2x²·l/(2l+1) ≤ Y_{l+1} ≤ Y₁` and `0 ≤ Y_l ≤ 2`
  (using `Σ_{i<l} 1/((2i+1)(2i+3)) = l/(2l+1)`);
* **`sby_small`**: `0 < |x| ≤ 1/2` ⇒ `5/8 ≤ Y_l(x) ≤ 5/4`, that is, `|y_l(x)| ≍ (2l−1)‼/|x|^{l+1}`
  (the small argument series in steerlem, Step 2).
-/

open Nat

namespace PaperVerify.IM8

noncomputable def Yn (l : ℕ) (x : ℝ) : ℝ := -(sby l x) * x ^ (l + 1) / ((2 * l - 1)‼ : ℝ)

theorem dfac_odd (l : ℕ) : ((2 * l + 1)‼ : ℝ) = (2 * l + 1) * ((2 * l - 1)‼ : ℝ) := by
  cases l with
  | zero => simp
  | succ l =>
    have e1 : 2 * (l + 1) + 1 = (2 * l + 1) + 2 := by ring
    have e2 : 2 * (l + 1) - 1 = 2 * l + 1 := by omega
    rw [e1, e2, doubleFactorial_add_two]; push_cast; ring

theorem Yn_zero {x : ℝ} (hx : x ≠ 0) : Yn 0 x = Real.cos x := by
  unfold Yn; simp only [sby]; simp; field_simp

theorem Yn_one {x : ℝ} (hx : x ≠ 0) : Yn 1 x = Real.cos x + x * Real.sin x := by
  unfold Yn; simp only [sby]; norm_num; field_simp; ring

theorem Yn_rec (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    Yn (l + 2) x = Yn (l + 1) x - x ^ 2 / ((2 * l + 1) * (2 * l + 3)) * Yn l x := by
  unfold Yn
  rw [sby_succ_succ]
  have e1 : 2 * (l + 2) - 1 = 2 * (l + 1) + 1 := by omega
  have e2 : 2 * (l + 1) - 1 = 2 * l + 1 := by omega
  rw [e1, e2, dfac_odd (l + 1), e2, dfac_odd l]
  have h0 : (0 : ℝ) < ((2 * l - 1)‼ : ℝ) := by exact_mod_cast doubleFactorial_pos _
  push_cast
  field_simp
  ring

theorem x_sin_bounds {x : ℝ} (hx : |x| ≤ 1) : 0 ≤ x * Real.sin x ∧ x * Real.sin x ≤ x ^ 2 := by
  have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  rcases le_or_gt 0 x with h | h
  · have hs : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi h (by
      have := le_abs_self x; linarith)
    have hs2 : Real.sin x ≤ x := Real.sin_le h
    constructor <;> nlinarith
  · have hs : Real.sin x ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -x) (by linarith) (by
        have := neg_abs_le x; linarith)
      rw [Real.sin_neg] at this; linarith
    have hs2 : x ≤ Real.sin x := by
      have := Real.sin_le (x := -x) (by linarith)
      rw [Real.sin_neg] at this; linarith
    constructor <;> nlinarith

theorem Yn_band {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ 1 / 2) (l : ℕ) :
    Yn 1 x - 2 * x ^ 2 * ((l : ℝ) / (2 * l + 1)) ≤ Yn (l + 1) x ∧ Yn (l + 1) x ≤ Yn 1 x ∧
      0 ≤ Yn l x ∧ Yn l x ≤ 2 := by
  have hx2 : x ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg x]
  have hcos : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have hcos1 : Real.cos x ≤ 1 := Real.cos_le_one x
  obtain ⟨hs0, hs1⟩ := x_sin_bounds (x := x) (by linarith)
  have hY1 : Yn 1 x = Real.cos x + x * Real.sin x := Yn_one hx0
  have hY1lo : 1 - 3 * x ^ 2 / 2 ≤ Yn 1 x := by rw [hY1]; linarith
  have hY1hi : Yn 1 x ≤ 1 + x ^ 2 := by rw [hY1]; linarith
  induction l with
  | zero =>
    refine ⟨by simp, le_rfl, ?_, ?_⟩ <;> rw [Yn_zero hx0] <;> linarith
  | succ l ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hden : (0 : ℝ) < (2 * l + 1) * (2 * l + 3) := by positivity
    have hε : 0 ≤ x ^ 2 / ((2 * l + 1) * (2 * l + 3)) := by positivity
    have hrec := Yn_rec l hx0
    have hfrac : (l : ℝ) / (2 * l + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hfrac0 : (0 : ℝ) ≤ (l : ℝ) / (2 * l + 1) := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show l + 1 + 1 = l + 2 by ring, hrec]
      have htel : ((l + 1 : ℕ) : ℝ) / (2 * ((l + 1 : ℕ) : ℝ) + 1) =
          (l : ℝ) / (2 * l + 1) + 1 / ((2 * l + 1) * (2 * l + 3)) := by
        push_cast; field_simp; ring
      rw [htel]
      have : x ^ 2 / ((2 * l + 1) * (2 * l + 3)) * Yn l x ≤
          x ^ 2 / ((2 * l + 1) * (2 * l + 3)) * 2 := mul_le_mul_of_nonneg_left h4 hε
      have e : x ^ 2 / ((2 * l + 1) * (2 * l + 3)) * 2 =
          2 * x ^ 2 * (1 / ((2 * l + 1) * (2 * l + 3))) := by ring
      nlinarith
    · rw [show l + 1 + 1 = l + 2 by ring, hrec]
      have : 0 ≤ x ^ 2 / ((2 * l + 1) * (2 * l + 3)) * Yn l x := mul_nonneg hε h3
      linarith
    · have : 2 * x ^ 2 * ((l : ℝ) / (2 * l + 1)) ≤ x ^ 2 := by nlinarith
      linarith
    · linarith

theorem sby_small {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ 1 / 2) (l : ℕ) :
    5 / 8 ≤ Yn l x ∧ Yn l x ≤ 5 / 4 := by
  have hx2 : x ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg x]
  have hcos : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have hcos1 : Real.cos x ≤ 1 := Real.cos_le_one x
  obtain ⟨hs0, hs1⟩ := x_sin_bounds (x := x) (by linarith)
  have hY1 : Yn 1 x = Real.cos x + x * Real.sin x := Yn_one hx0
  cases l with
  | zero => rw [Yn_zero hx0]; constructor <;> nlinarith
  | succ l =>
    obtain ⟨h1, h2, -, -⟩ := Yn_band hx0 hx l
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hfrac : (l : ℝ) / (2 * l + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have : 2 * x ^ 2 * ((l : ℝ) / (2 * l + 1)) ≤ x ^ 2 := by nlinarith [sq_nonneg x]
    constructor <;> nlinarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Yn_rec
#print axioms PaperVerify.IM8.sby_small
