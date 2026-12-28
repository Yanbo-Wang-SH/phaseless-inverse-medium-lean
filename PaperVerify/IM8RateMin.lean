import Mathlib

/-!
# th:sample, end of Step 1: the rate after taking `T ≍ min{L_ε, n}`

* `min_rpow_neg`: `(min L n)^{−p} = max(L^{−p}, n^{−p})` (`L, n > 0`, `p ≥ 0`).
* `n_rpow_le`: `n ≥ c m^{1/4}` ⇒ `n^{−p} ≤ c^{−p} m^{−p/4}`.
Together: `C[min(L_ε,n)]^{−(s−t)} ≤ C′max{m^{−(s−t)/4}, L_ε^{−(s−t)}}`, the form of the upper bound in th:sample.
-/

namespace PaperVerify.IM8

theorem min_rpow_neg {L n p : ℝ} (hL : 0 < L) (hn : 0 < n) (hp : 0 ≤ p) :
    (min L n) ^ (-p) = max (L ^ (-p)) (n ^ (-p)) := by
  rcases le_total L n with h | h
  · rw [min_eq_left h, max_eq_left]
    exact Real.rpow_le_rpow_of_nonpos hL h (by linarith)
  · rw [min_eq_right h, max_eq_right]
    exact Real.rpow_le_rpow_of_nonpos hn h (by linarith)

theorem n_rpow_le {n m c p : ℝ} (hc : 0 < c) (hm : 0 < m) (hp : 0 ≤ p)
    (hn : c * m ^ (1 / 4 : ℝ) ≤ n) :
    n ^ (-p) ≤ c ^ (-p) * m ^ (-p / 4) := by
  have hcm : 0 < c * m ^ (1 / 4 : ℝ) := mul_pos hc (Real.rpow_pos_of_pos hm _)
  calc n ^ (-p) ≤ (c * m ^ (1 / 4 : ℝ)) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos hcm hn (by linarith)
    _ = c ^ (-p) * m ^ (-p / 4) := by
        rw [Real.mul_rpow hc.le (Real.rpow_nonneg hm.le _), ← Real.rpow_mul hm.le]
        congr 2; ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.min_rpow_neg
#print axioms PaperVerify.IM8.n_rpow_le
