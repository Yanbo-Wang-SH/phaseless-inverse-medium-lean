import Mathlib

/-!
# lem:trace, end of Step 2: a skew matrix cancels the tensor

In the paper, one global skew matrix makes the tensor `o(E₁^{−2})` uniformly. By `trace_split`,
`T(z)NT(w)ᵗ = A(z)·B(w) + B(z)·A(w)`. If `A(z) = KᵗB(z) + e(z)` and `Kᵗ = −K`, then
* **`skew_kills`**: `A(z)·B(w) + B(z)·A(w) = e(z)·B(w) + B(z)·e(w)`;
* **`skew_kills_bound`**: `(A(z)·B(w) + B(z)·A(w))² ≤ 2(|e(z)|²|B(w)|² + |B(z)|²|e(w)|²)`.
-/

open Matrix

namespace PaperVerify.IM8

variable {p : Type*} [Fintype p]

theorem skew_kills (K : Matrix p p ℝ) (hK : Kᵀ = -K) (Bz Bw ez ew : p → ℝ) :
    (Kᵀ *ᵥ Bz + ez) ⬝ᵥ Bw + Bz ⬝ᵥ (Kᵀ *ᵥ Bw + ew) = ez ⬝ᵥ Bw + Bz ⬝ᵥ ew := by
  have h1 : (Kᵀ *ᵥ Bz) ⬝ᵥ Bw = Bz ⬝ᵥ (K *ᵥ Bw) := by
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have h2 : Bz ⬝ᵥ (Kᵀ *ᵥ Bw) = -(Bz ⬝ᵥ (K *ᵥ Bw)) := by
    rw [hK, neg_mulVec, dotProduct_neg]
  rw [add_dotProduct, dotProduct_add, h1, h2]; ring

theorem skew_kills_bound (K : Matrix p p ℝ) (hK : Kᵀ = -K) (Bz Bw ez ew : p → ℝ) :
    ((Kᵀ *ᵥ Bz + ez) ⬝ᵥ Bw + Bz ⬝ᵥ (Kᵀ *ᵥ Bw + ew)) ^ 2 ≤
      2 * ((ez ⬝ᵥ ez) * (Bw ⬝ᵥ Bw) + (Bz ⬝ᵥ Bz) * (ew ⬝ᵥ ew)) := by
  rw [skew_kills K hK]
  have cs : ∀ x y : p → ℝ, (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := fun x y => by
    simp only [dotProduct]
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
    simpa [sq] using this
  have h1 := cs ez Bw
  have h2 := cs Bz ew
  nlinarith [sq_nonneg (ez ⬝ᵥ Bw - Bz ⬝ᵥ ew)]

end PaperVerify.IM8

#print axioms PaperVerify.IM8.skew_kills
#print axioms PaperVerify.IM8.skew_kills_bound
