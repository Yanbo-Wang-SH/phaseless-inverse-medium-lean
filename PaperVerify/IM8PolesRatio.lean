import Mathlib

/-!
# lem:poles, end of Step 2: the bases of the two interpolation factors

Node interval `|t| ≤ a = 2n^{−20}` (length `h₀ = 4n^{−20}`), target radius `r′ = 10ρ = 10n^{−3}`, contour radius
`D = n^{−1}`.
* `nodal_base`: `2e(r′+a)/h₀ = e(5n^{17} + 1) ≤ 6e·n^{17}`, so the logarithm of the nodal factor
  `(2e(r′+a)/h₀)^m` is `≤ m(17 log n + log 6e)`; with `m = ⌈αp_j/ℓ⌉` this is `(17+o(1))αp_j`.
* `remainder_base`: for `n ≥ 2`, `(r′+a)/(D−a) ≤ 24n^{−2}`, with logarithm `≤ −2log n + log 24`, that is,
  `−(2−o(1))αp_j`.
This agrees with the paper, where the nodal loss is at most `exp((17+o(1))αp_j)` and the contour remainder at
most `exp(−(2−o(1))αp_j)`.
-/

namespace PaperVerify.IM8

theorem nodal_base {n : ℝ} (hn : 1 ≤ n) :
    2 * Real.exp 1 * (10 * n ^ (-3 : ℤ) + 2 * n ^ (-20 : ℤ)) / (4 * n ^ (-20 : ℤ)) ≤
      6 * Real.exp 1 * n ^ 17 := by
  have hn0 : 0 < n := by linarith
  have h20 : 0 < n ^ (-20 : ℤ) := zpow_pos hn0 _
  rw [div_le_iff₀ (by positivity)]
  have e1 : n ^ (-3 : ℤ) = n ^ 17 * n ^ (-20 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ hn0.ne']; norm_num
  rw [e1]
  have h17 : 1 ≤ n ^ 17 := one_le_pow₀ hn
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith [mul_pos he h20, mul_pos (mul_pos he h20) (by positivity : (0:ℝ) < n ^ 17)]

theorem remainder_base {n : ℝ} (hn : 2 ≤ n) :
    (10 * n ^ (-3 : ℤ) + 2 * n ^ (-20 : ℤ)) / (n ^ (-1 : ℤ) - 2 * n ^ (-20 : ℤ)) ≤
      24 * n ^ (-2 : ℤ) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 1 ≤ n := by linarith
  set x := n ^ (-1 : ℤ) with hx
  have hx0 : 0 < x := zpow_pos hn0 _
  have hxhalf : x ≤ 1 / 2 := by
    rw [hx, zpow_neg_one]; rw [inv_le_comm₀ hn0 (by norm_num)]; linarith
  have p2 : n ^ (-2 : ℤ) = x ^ 2 := by rw [hx, ← zpow_natCast, ← zpow_mul]; norm_num
  have p3 : n ^ (-3 : ℤ) = x ^ 3 := by rw [hx, ← zpow_natCast, ← zpow_mul]; norm_num
  have p20 : n ^ (-20 : ℤ) = x ^ 20 := by rw [hx, ← zpow_natCast, ← zpow_mul]; norm_num
  rw [p2, p3, p20]
  have hx19 : x ^ 19 ≤ 1 / 4 := by
    calc x ^ 19 ≤ x ^ 2 := pow_le_pow_of_le_one hx0.le (by linarith) (by norm_num)
      _ ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hx0.le hxhalf 2
      _ ≤ 1 / 4 := by norm_num
  have hden : x / 2 ≤ x - 2 * x ^ 20 := by
    have : x ^ 20 = x * x ^ 19 := by ring
    nlinarith
  have hdpos : 0 < x - 2 * x ^ 20 := lt_of_lt_of_le (by positivity) hden
  rw [div_le_iff₀ hdpos]
  have h17 : x ^ 17 ≤ 1 := pow_le_one₀ hx0.le (by linarith)
  have hnum : 10 * x ^ 3 + 2 * x ^ 20 ≤ 12 * x ^ 3 := by
    have : x ^ 20 = x ^ 3 * x ^ 17 := by ring
    nlinarith [pow_pos hx0 3]
  calc 10 * x ^ 3 + 2 * x ^ 20 ≤ 12 * x ^ 3 := hnum
    _ = 24 * x ^ 2 * (x / 2) := by ring
    _ ≤ 24 * x ^ 2 * (x - 2 * x ^ 20) := by gcongr

end PaperVerify.IM8

#print axioms PaperVerify.IM8.nodal_base
#print axioms PaperVerify.IM8.remainder_base
