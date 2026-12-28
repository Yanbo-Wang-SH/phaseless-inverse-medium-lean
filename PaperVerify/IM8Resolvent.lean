import Mathlib

/-!
# T(K,G) = K(I−GK)⁻¹: algebra and Neumann bounds

* `push_through`: `(1−KG)` and `(1−GK)` both invertible ⇒ `K(1−GK)⁻¹ = (1−KG)⁻¹K`
  (in the paper, `T(K,G) = (I−KG)⁻¹K`).
* `T_diff`: `T(K,G₁) − T(K,G₂) = T(K,G₁)(G₁−G₂)T(K,G₂)` (the identity preceding physical-end in the paper).
* `T_diff_norm`: the corresponding norm bound.
-/

namespace PaperVerify.IM8

section Ring
variable {R : Type*} [Ring R]

theorem push_through (K G : R) (u v : Rˣ) (hu : (u : R) = 1 - K * G) (hv : (v : R) = 1 - G * K) :
    K * ↑v⁻¹ = ↑u⁻¹ * K := by
  have h : (u : R) * K = K * v := by rw [hu, hv]; noncomm_ring
  calc K * ↑v⁻¹ = ↑u⁻¹ * ((u : R) * K) * ↑v⁻¹ := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = ↑u⁻¹ * K := by rw [h, mul_assoc, mul_assoc, Units.mul_inv, mul_one]

/-- Difference for two Green operators: `T₁ − T₂ = T₁(G₁−G₂)T₂`, where `T₁ = (1−KG₁)⁻¹K`, `T₂ = K(1−G₂K)⁻¹`. -/
theorem T_diff (K G1 G2 : R) (u1 u2 : Rˣ) (h1 : (u1 : R) = 1 - K * G1)
    (h2 : (u2 : R) = 1 - G2 * K) :
    ↑u1⁻¹ * K - K * ↑u2⁻¹ = (↑u1⁻¹ * K) * (G1 - G2) * (K * ↑u2⁻¹) := by
  have lhs : ↑u1⁻¹ * K - K * ↑u2⁻¹ = ↑u1⁻¹ * (K * (u2 : R) - (u1 : R) * K) * ↑u2⁻¹ := by
    rw [mul_sub, sub_mul]
    congr 1
    · simp only [mul_assoc, Units.mul_inv, mul_one]
    · simp only [← mul_assoc, Units.inv_mul, one_mul]
  rw [lhs, h1, h2]
  noncomm_ring

end Ring

section Normed
variable {R : Type*} [NormedRing R]

theorem T_diff_norm (K G1 G2 : R) (u1 u2 : Rˣ) (h1 : (u1 : R) = 1 - K * G1)
    (h2 : (u2 : R) = 1 - G2 * K) :
    ‖↑u1⁻¹ * K - K * ↑u2⁻¹‖ ≤ ‖(↑u1⁻¹ : R) * K‖ * ‖G1 - G2‖ * ‖K * (↑u2⁻¹ : R)‖ := by
  rw [T_diff K G1 G2 u1 u2 h1 h2]
  calc ‖↑u1⁻¹ * K * (G1 - G2) * (K * ↑u2⁻¹)‖
      ≤ ‖↑u1⁻¹ * K * (G1 - G2)‖ * ‖K * (↑u2⁻¹ : R)‖ := norm_mul_le _ _
    _ ≤ ‖(↑u1⁻¹ : R) * K‖ * ‖G1 - G2‖ * ‖K * (↑u2⁻¹ : R)‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)

end Normed

end PaperVerify.IM8

#print axioms PaperVerify.IM8.push_through
#print axioms PaperVerify.IM8.T_diff
#print axioms PaperVerify.IM8.T_diff_norm
