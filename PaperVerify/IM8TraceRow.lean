import Mathlib

/-!
# lem:trace, Step 2: testing the row at any `z` against `Dᵗ`

Write `a = A(z)`, `b = B(z)` (the values of the selected columns at `z`), let `A₀, B₀` be the matrices of the rows
at the nodes, `D B₀ = I`, `S = D A₀`, `K = (S − Sᵗ)/2` (the skew-symmetric part of `S`). The tensor values at the nodes
`e_w = A(z)ᵗB(w) + B(z)ᵗA(w)` are `e = B₀a + A₀b`. Then exactly
`a = Kᵗb + (De − sym(S) b)`,
so `‖a − Kᵗb‖ ≤ ‖D‖‖e‖ + ‖sym S‖‖b‖`: when the tensor is small and `sym S` is small (by `skew_norm_le`),
`A(z)ᵗ = B(z)ᵗK` up to the corresponding error, as in the paper.
-/

open Matrix

namespace PaperVerify.IM8

variable {p r : Type*} [Fintype p] [Fintype r] [DecidableEq p]

theorem trace_row (A0 B0 : Matrix r p ℝ) (D : Matrix p r ℝ) (hDB : D * B0 = 1) (a b : p → ℝ) :
    a = ((1 / 2 : ℝ) • (D * A0 - (D * A0)ᵀ))ᵀ *ᵥ b +
      (D *ᵥ (B0 *ᵥ a + A0 *ᵥ b) - ((1 / 2 : ℝ) • (D * A0 + (D * A0)ᵀ)) *ᵥ b) := by
  rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, hDB, one_mulVec]
  simp only [transpose_smul, transpose_sub, transpose_transpose, smul_mulVec, sub_mulVec,
    add_mulVec]
  module

end PaperVerify.IM8

#print axioms PaperVerify.IM8.trace_row
