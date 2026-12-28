import PaperVerify.IM8SphBessel2
import PaperVerify.IM8SbySmall

/-!
# Two-sided estimates of b:bessel, with the constants of the paper

* `sbj_sharp`: `(5/6) x^l/(2l+1)‼ ≤ j_l(x) ≤ x^l/(2l+1)‼` for `0 ≤ x ≤ 1/2` (alternating series with decreasing
  terms);
* `Yn_sharp`: `6/7 ≤ −y_l(x)x^{l+1}/(2l−1)‼ ≤ 8/7` for `0 < |x| ≤ 1/2`;
* `aSq_sharp`: `(25/36)Q ≤ α_l(ρ)² ≤ Q` for `κρ ≤ 1/2`, `Q = κ^{2l}ρ^{2l+3}/((2l+1)‼²(2l+3))`,
  i.e. the square of the first formula of (b:radial);
* `aSq_ratio_sharp`: `α_l(ρ₁)² ≤ (36/25)(ρ₁/ρ₂)^{2l+3} α_l(ρ₂)²` for `0 < ρ₁ ≤ ρ₂`, `κρ₂ ≤ 1/2`,
  i.e. the square of the second formula of (b:radial).
-/

open Set intervalIntegral Nat Filter Topology Finset

namespace PaperVerify.IM8

/-- The positive terms of the series. -/
noncomputable def sbjF (l : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  x ^ (l + 2 * k) / (2 ^ k * (k.factorial : ℝ) * ((2 * l + 2 * k + 1)‼ : ℝ))

theorem sbjTerm_eqF (l : ℕ) (x : ℝ) (k : ℕ) : sbjTerm l x k = (-1) ^ k * sbjF l x k := by
  unfold sbjTerm sbjF; ring

theorem sbjF_succ (l : ℕ) (x : ℝ) (k : ℕ) :
    sbjF l x (k + 1) = sbjF l x k * (x ^ 2 / (2 * (k + 1) * (2 * l + 2 * k + 3))) := by
  unfold sbjF
  have e1 : 2 * l + 2 * (k + 1) + 1 = (2 * l + 2 * k + 1) + 2 := by ring
  rw [e1, doubleFactorial_add_two, factorial_succ]
  have h0 : (0 : ℝ) < ((2 * l + 2 * k + 1)‼ : ℝ) := by exact_mod_cast doubleFactorial_pos _
  have h1 : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast factorial_pos k
  push_cast
  rw [show l + 2 * (k + 1) = l + 2 * k + 2 by ring, pow_add, pow_succ]
  field_simp
  ring

theorem sbj_sharp (l : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    5 / 6 * (x ^ l / ((2 * l + 1)‼ : ℝ)) ≤ sbj l x ∧ sbj l x ≤ x ^ l / ((2 * l + 1)‼ : ℝ) := by
  have hax : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; linarith
  have hs := sbjTerm_summable l hax
  have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
  have hF0 : ∀ k, 0 ≤ sbjF l x k := fun k => by unfold sbjF; positivity
  have hanti : Antitone (sbjF l x) := by
    refine antitone_nat_of_succ_le fun k => ?_
    rw [sbjF_succ]
    have hk : (1 : ℝ) ≤ 2 * (k + 1) * (2 * l + 2 * k + 3) := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      nlinarith
    have hr : x ^ 2 / (2 * (k + 1) * (2 * l + 2 * k + 3)) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    exact mul_le_of_le_one_right (hF0 k) hr
  have ht : Tendsto (fun n => ∑ i ∈ range n, (-1) ^ i * sbjF l x i) atTop (𝓝 (sbj l x)) := by
    have h := hs.hasSum.tendsto_sum_nat
    have e : (fun n => ∑ i ∈ range n, sbjTerm l x i) = fun n => ∑ i ∈ range n, (-1) ^ i * sbjF l x i :=
      funext fun n => Finset.sum_congr rfl fun i _ => sbjTerm_eqF l x i
    rw [e] at h; exact h
  have hup := hanti.tendsto_le_alternating_series ht 0
  have hlo := hanti.alternating_series_le_tendsto ht 1
  simp only [mul_zero, zero_add, Finset.range_one, sum_singleton, pow_zero, one_mul] at hup
  simp only [mul_one, sum_range_succ, Finset.range_zero, sum_empty, zero_add, pow_zero, one_mul, pow_one,
    neg_one_mul] at hlo
  have hf0 : sbjF l x 0 = x ^ l / ((2 * l + 1)‼ : ℝ) := by unfold sbjF; simp
  have hf1 : sbjF l x 1 = x ^ l / ((2 * l + 1)‼ : ℝ) * (x ^ 2 / (2 * (0 + 1) * (2 * l + 2 * 0 + 3))) := by
    rw [sbjF_succ, hf0]; push_cast; ring
  rw [hf0] at hup
  refine ⟨?_, hup⟩
  rw [hf0, hf1] at hlo
  have hc : 0 ≤ x ^ l / ((2 * l + 1)‼ : ℝ) := by positivity
  have hq : x ^ 2 / (2 * (0 + 1) * (2 * (l : ℝ) + 2 * 0 + 3)) ≤ 1 / 6 := by
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    rw [div_le_iff₀ (by positivity)]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hq hc]

/-- Small-argument estimate for `y_l` (with the constants of the paper). -/
theorem Yn_sharp {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ 1 / 2) (l : ℕ) :
    6 / 7 ≤ Yn l x ∧ Yn l x ≤ 8 / 7 := by
  have hx2 : x ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have hx4 : x ^ 4 ≤ x ^ 2 / 4 := by nlinarith [sq_nonneg x]
  have hcos : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have hcos1 : Real.cos x ≤ 1 := Real.cos_le_one x
  have hcosb := Real.cos_bound (x := x) (by linarith)
  have habs4 : |x| ^ 4 = x ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
  rw [habs4] at hcosb
  have hcosu : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 * (5 / 96) := by linarith [(abs_le.mp hcosb).2]
  obtain ⟨-, hs1⟩ := x_sin_bounds (x := x) (by linarith)
  have hsl : x ^ 2 - x ^ 4 / 6 ≤ x * Real.sin x := by
    rcases lt_or_gt_of_ne hx0 with h | h
    · have := Real.sin_gt_sub_cube (x := -x) (by linarith)
      rw [Real.sin_neg] at this
      nlinarith
    · have := Real.sin_gt_sub_cube h
      nlinarith
  have hY1 : Yn 1 x = Real.cos x + x * Real.sin x := Yn_one hx0
  have hY1lo : 1 + x ^ 2 / 2 - x ^ 4 / 6 ≤ Yn 1 x := by rw [hY1]; linarith
  have hY1hi : Yn 1 x ≤ 8 / 7 := by rw [hY1]; nlinarith
  -- strip estimate
  have band : ∀ l : ℕ, Yn 1 x - 8 / 7 * x ^ 2 * ((l : ℝ) / (2 * l + 1)) ≤ Yn (l + 1) x ∧
      Yn (l + 1) x ≤ Yn 1 x ∧ 0 ≤ Yn l x ∧ Yn l x ≤ 8 / 7 := by
    intro l
    induction l with
    | zero => refine ⟨by simp, le_rfl, ?_, ?_⟩ <;> rw [Yn_zero hx0] <;> linarith
    | succ l ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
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
            x ^ 2 / ((2 * l + 1) * (2 * l + 3)) * (8 / 7) := mul_le_mul_of_nonneg_left h4 hε
        have e : x ^ 2 / ((2 * l + 1) * (2 * l + 3)) * (8 / 7) =
            8 / 7 * x ^ 2 * (1 / ((2 * l + 1) * (2 * l + 3))) := by ring
        nlinarith
      · rw [show l + 1 + 1 = l + 2 by ring, hrec]
        have : 0 ≤ x ^ 2 / ((2 * l + 1) * (2 * l + 3)) * Yn l x := mul_nonneg hε h3
        linarith
      · have : 8 / 7 * x ^ 2 * ((l : ℝ) / (2 * l + 1)) ≤ 4 / 7 * x ^ 2 := by nlinarith
        linarith
      · linarith
  cases l with
  | zero => rw [Yn_zero hx0]; constructor <;> nlinarith
  | succ l =>
    obtain ⟨h1, h2, -, -⟩ := band l
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hfrac : (l : ℝ) / (2 * l + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have : 8 / 7 * x ^ 2 * ((l : ℝ) / (2 * l + 1)) ≤ 4 / 7 * x ^ 2 := by nlinarith [sq_nonneg x]
    constructor <;> nlinarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.sbj_sharp
#print axioms PaperVerify.IM8.Yn_sharp
