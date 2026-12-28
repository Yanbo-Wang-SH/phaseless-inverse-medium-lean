import Mathlib

/-!
# Some linear algebra identities for lem:trace and lem:cyl

* `trace_split` (lem:trace, Step 2): `N` symmetric, `N₂₂ = 0`, `T(z) = (b(z), c(z))`, `A = N₁₁ b/2 + N₁₂ c`;
  then `T(z) N T(w)ᵗ = A(z)·b(w) + b(z)·A(w)`.
* `skew_of_left_inverse` (lem:trace, Step 2): `D B₀ = I` ⇒ `D (A₀B₀ᵗ + B₀A₀ᵗ) Dᵗ = DA₀ + (DA₀)ᵗ`;
  hence `‖DA₀ + (DA₀)ᵗ‖ ≤ ‖D‖² ‖A₀B₀ᵗ + B₀A₀ᵗ‖` (Frobenius).
* `min_norm_preimage` (lem:cyl): if `DDᵗ` is invertible and `(c·b′)² ≤ B²‖Dᵗc‖²` for all `c`, then
  `y = Dᵗ(DDᵗ)^{-1}b′` satisfies `Dy = b′` and `‖y‖² ≤ B²`.
-/

open Matrix

namespace PaperVerify.IM8

section Split
variable {p q : Type*} [Fintype p] [Fintype q]

/-- The decomposition in Step 2 of lem:trace. -/
theorem trace_split (N11 : Matrix p p ℝ) (N12 : Matrix p q ℝ) (hN11 : N11ᵀ = N11)
    (bz bw : p → ℝ) (cz cw : q → ℝ) :
    let A : (p → ℝ) → (q → ℝ) → (p → ℝ) := fun b c => (1 / 2 : ℝ) • (N11 *ᵥ b) + N12 *ᵥ c
    bz ⬝ᵥ (N11 *ᵥ bw) + bz ⬝ᵥ (N12 *ᵥ cw) + cz ⬝ᵥ (N12ᵀ *ᵥ bw) =
      A bz cz ⬝ᵥ bw + bz ⬝ᵥ A bw cw := by
  intro A
  simp only [A, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have h1 : (N11 *ᵥ bz) ⬝ᵥ bw = bz ⬝ᵥ (N11 *ᵥ bw) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hN11, dotProduct_comm]
  have h2 : cz ⬝ᵥ (N12ᵀ *ᵥ bw) = (N12 *ᵥ cz) ⬝ᵥ bw := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [h1, h2]
  ring

end Split

section Skew
variable {k r : Type*} [Fintype k] [Fintype r] [DecidableEq k]

/-- `D B₀ = I` ⇒ `D (A₀B₀ᵗ + B₀A₀ᵗ) Dᵗ = DA₀ + (DA₀)ᵗ`. -/
theorem skew_of_left_inverse (D : Matrix k r ℝ) (A0 B0 : Matrix r k ℝ) (hDB : D * B0 = 1) :
    D * (A0 * B0ᵀ + B0 * A0ᵀ) * Dᵀ = D * A0 + (D * A0)ᵀ := by
  have hBt : B0ᵀ * Dᵀ = 1 := by rw [← transpose_mul, hDB, transpose_one]
  rw [Matrix.mul_add, Matrix.add_mul, transpose_mul]
  congr 1
  · rw [show D * (A0 * B0ᵀ) * Dᵀ = D * A0 * (B0ᵀ * Dᵀ) by simp only [Matrix.mul_assoc], hBt,
      Matrix.mul_one]
  · rw [show D * (B0 * A0ᵀ) * Dᵀ = (D * B0) * (A0ᵀ * Dᵀ) by simp only [Matrix.mul_assoc], hDB,
      Matrix.one_mul]

open scoped Matrix.Norms.Frobenius in
theorem skew_norm_le (D : Matrix k r ℝ) (A0 B0 : Matrix r k ℝ) (hDB : D * B0 = 1) :
    ‖D * A0 + (D * A0)ᵀ‖ ≤ ‖D‖ * ‖A0 * B0ᵀ + B0 * A0ᵀ‖ * ‖D‖ := by
  rw [← skew_of_left_inverse D A0 B0 hDB]
  calc ‖D * (A0 * B0ᵀ + B0 * A0ᵀ) * Dᵀ‖ ≤ ‖D * (A0 * B0ᵀ + B0 * A0ᵀ)‖ * ‖Dᵀ‖ :=
        frobenius_norm_mul _ _
    _ ≤ ‖D‖ * ‖A0 * B0ᵀ + B0 * A0ᵀ‖ * ‖Dᵀ‖ :=
        mul_le_mul_of_nonneg_right (frobenius_norm_mul _ _) (norm_nonneg _)
    _ = ‖D‖ * ‖A0 * B0ᵀ + B0 * A0ᵀ‖ * ‖D‖ := by rw [frobenius_norm_transpose]

end Skew

section MinNorm
variable {k n : Type*} [Fintype k] [Fintype n] [DecidableEq k]

/-- lem:cyl: preimage of minimal norm. -/
theorem min_norm_preimage (D : Matrix k n ℝ) (b' : k → ℝ) {B : ℝ}
    (hinv : IsUnit (D * Dᵀ).det)
    (h : ∀ c : k → ℝ, (c ⬝ᵥ b') ^ 2 ≤ B ^ 2 * ((Dᵀ *ᵥ c) ⬝ᵥ (Dᵀ *ᵥ c))) :
    ∃ y : n → ℝ, D *ᵥ y = b' ∧ y ⬝ᵥ y ≤ B ^ 2 := by
  set c := (D * Dᵀ)⁻¹ *ᵥ b' with hc
  refine ⟨Dᵀ *ᵥ c, ?_, ?_⟩
  · rw [hc, mulVec_mulVec, mulVec_mulVec, Matrix.mul_nonsing_inv _ hinv, one_mulVec]
  · have hDD : (D * Dᵀ) *ᵥ c = b' := by
      rw [hc, mulVec_mulVec, Matrix.mul_nonsing_inv _ hinv, one_mulVec]
    have hQ : (Dᵀ *ᵥ c) ⬝ᵥ (Dᵀ *ᵥ c) = c ⬝ᵥ b' := by
      rw [← hDD, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
        dotProduct_comm]
    have hq0 : 0 ≤ (Dᵀ *ᵥ c) ⬝ᵥ (Dᵀ *ᵥ c) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h1 := h c
    rw [← hQ] at h1
    set Q := (Dᵀ *ᵥ c) ⬝ᵥ (Dᵀ *ᵥ c)
    rcases hq0.eq_or_lt with h0 | hpos
    · rw [← h0]; exact sq_nonneg B
    · have : Q * Q ≤ B ^ 2 * Q := by nlinarith
      exact le_of_mul_le_mul_right (by linarith) hpos

end MinNorm

end PaperVerify.IM8

#print axioms PaperVerify.IM8.trace_split
#print axioms PaperVerify.IM8.skew_norm_le
#print axioms PaperVerify.IM8.min_norm_preimage
