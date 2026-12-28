import PaperVerify.IM8Inner

/-!
# Two steps in the control of the imaginary part in lem:decay

* `sym_congr`: `sym(R M Rᵗ) = R sym(M) Rᵗ` (the congruence in (two): for `D = R₁D₀`, `B = R₁B_old`,
  `sym(DΛBᵗ) = R₁ sym(D₀ΛB_oldᵗ) R₁ᵗ`).
* `fs_mul_le_cols`: if every column `v` of `Λ` satisfies `‖Dv‖² ≤ τ²‖v‖²` (the columns lie in `V_low`), then
  `‖DΛ‖_F² ≤ τ²‖Λ‖_F²` (this gives the bound for `‖D₀Λ‖` in the paper).
-/

open Matrix

namespace PaperVerify.IM8

variable {m k : Type*} [Fintype m] [Fintype k]

theorem sym_congr (R : Matrix m k ℝ) (M : Matrix k k ℝ) :
    (1 / 2 : ℝ) • (R * M * Rᵀ + (R * M * Rᵀ)ᵀ) = R * ((1 / 2 : ℝ) • (M + Mᵀ)) * Rᵀ := by
  rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul]
  simp only [Matrix.mul_assoc]

theorem fs_mul_le_cols {q : Type*} [Fintype q] (D : Matrix m k ℝ) (Λ : Matrix k q ℝ) {τ : ℝ}
    (hcol : ∀ j, (D *ᵥ fun l => Λ l j) ⬝ᵥ (D *ᵥ fun l => Λ l j) ≤
      τ ^ 2 * ((fun l => Λ l j) ⬝ᵥ (fun l => Λ l j))) :
    fs (D * Λ) ≤ τ ^ 2 * fs Λ := by
  simp only [fs]
  rw [Finset.sum_comm (f := fun i j => (D * Λ) i j ^ 2), Finset.sum_comm (f := fun i j => Λ i j ^ 2),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := hcol j
  have e1 : ∀ i, (D * Λ) i j = (D *ᵥ fun l => Λ l j) i := fun i => by
    simp [Matrix.mul_apply, mulVec, dotProduct]
  simp only [dotProduct] at h
  simp only [e1]
  simp only [sq] at h ⊢
  exact h

end PaperVerify.IM8

#print axioms PaperVerify.IM8.sym_congr
#print axioms PaperVerify.IM8.fs_mul_le_cols
