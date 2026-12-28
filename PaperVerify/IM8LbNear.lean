import Mathlib

/-!
# (Y): `𝖫_b = H_bᵗU_b = I + o(1)`

`U_b = (I − VK_b)^{−1}H_b`, `H_bᵗH_b = I` (orthonormal regular waves). In a normed ring `R` (`‖1‖ = 1`):
`W(1 − X) = 1` (`W = (I − VK_b)^{−1}`, `X = VK_b`), `‖X‖ < 1`, `H′H = 1`.
* `inv_norm_le`: `‖W‖ ≤ 1/(1 − ‖X‖)`;
* **`Lb_near_one`**: `‖H′WH − 1‖ ≤ ‖H′‖‖H‖·‖X‖/(1 − ‖X‖)`. In the paper `‖VK_b‖ = O(J^{−s})` is `o(1)`,
  hence `𝖫_b = I + o(1)`.
-/

namespace PaperVerify.IM8

variable {R : Type*} [NormedRing R] [NormOneClass R]

theorem inv_norm_le {W X : R} (hW : W * (1 - X) = 1) (hX : ‖X‖ < 1) :
    ‖W‖ ≤ 1 / (1 - ‖X‖) := by
  have e : W = 1 + W * X := by
    have := hW; rw [mul_sub, mul_one] at this; rw [← this]; abel
  have h1 : ‖W‖ ≤ 1 + ‖W‖ * ‖X‖ := by
    calc ‖W‖ = ‖1 + W * X‖ := by rw [← e]
      _ ≤ ‖(1 : R)‖ + ‖W * X‖ := norm_add_le _ _
      _ ≤ 1 + ‖W‖ * ‖X‖ := by rw [norm_one]; linarith [norm_mul_le W X]
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem Lb_near_one {W X H H' : R} (hW : W * (1 - X) = 1) (hX : ‖X‖ < 1) (hH : H' * H = 1) :
    ‖H' * W * H - 1‖ ≤ ‖H'‖ * ‖H‖ * (‖X‖ / (1 - ‖X‖)) := by
  have e1 : W - 1 = W * X := by
    have := hW; rw [mul_sub, mul_one] at this; rw [← this]; abel
  have e2 : H' * W * H - 1 = H' * (W * X) * H := by
    rw [← e1, mul_sub, sub_mul, mul_one, hH]
  rw [e2]
  have hWX : ‖W * X‖ ≤ ‖X‖ / (1 - ‖X‖) := by
    calc ‖W * X‖ ≤ ‖W‖ * ‖X‖ := norm_mul_le _ _
      _ ≤ 1 / (1 - ‖X‖) * ‖X‖ := mul_le_mul_of_nonneg_right (inv_norm_le hW hX) (norm_nonneg _)
      _ = ‖X‖ / (1 - ‖X‖) := by ring
  calc ‖H' * (W * X) * H‖ ≤ ‖H'‖ * ‖W * X‖ * ‖H‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ‖H'‖ * (‖X‖ / (1 - ‖X‖)) * ‖H‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWX (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Lb_near_one
