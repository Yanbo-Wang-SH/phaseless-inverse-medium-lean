import Mathlib

/-!
# lem:decay: finite-dimensional algebra

`X` is real (`r × d`); `C = A + iQ`, the real part `C₁` of `Ċ` and the real part `C₂` of `C̈` are real symmetric
`d × d`; `Ẋ = W` is real, `Ẍ = X₂ + iY₂`, `J = C₁Xᵗ + AWᵗ` (`J_*` in the paper).
* `trace_sym_swap`: `tr(ΛXARᵗ) = tr(ΛRAXᵗ)`;
* `second_variation`: `tr(ΛP̈) = 2tr(Λ Re(ẌC)Xᵗ) + 4tr(ΛWJ) − 2tr(ΛWAWᵗ)`, provided `tr(ΛXC₂Xᵗ) = 0`;
* `rank_one_term`: `W = v₀yᵗ` ⇒ `tr(ΛWAWᵗ) = (v₀ᵗΛv₀)(yᵗAy)`;
* `exists_ne_zero_mem_inf`: two subspaces whose dimensions add up to more than the total dimension have a nonzero
  common vector.
-/

open Matrix

namespace PaperVerify.IM8

section
variable {r d : Type*} [Fintype r] [Fintype d]

theorem trace_sym_swap (Λ : Matrix r r ℝ) (A : Matrix d d ℝ) (X R : Matrix r d ℝ) (hΛ : Λᵀ = Λ) (hA : Aᵀ = A) :
    trace (Λ * (X * A * Rᵀ)) = trace (Λ * (R * A * Xᵀ)) := by
  calc trace (Λ * (X * A * Rᵀ)) = trace ((Λ * (X * A * Rᵀ))ᵀ) := (trace_transpose _).symm
    _ = trace (R * A * Xᵀ * Λ) := by
        simp only [transpose_mul, transpose_transpose, hΛ, hA, Matrix.mul_assoc]
    _ = trace (Λ * (R * A * Xᵀ)) := trace_mul_comm _ _

/-- The second derivative of `P = Re(XCXᵗ)` contracted with `Λ`. -/
theorem second_variation (Λ : Matrix r r ℝ) (A Q C1 C2 : Matrix d d ℝ) (X W X2 Y2 : Matrix r d ℝ)
    (hΛ : Λᵀ = Λ) (hA : Aᵀ = A) (hQ : Qᵀ = Q) (hC1 : C1ᵀ = C1) (hN : trace (Λ * (X * C2 * Xᵀ)) = 0) :
    trace (Λ * ((X2 * A - Y2 * Q) * Xᵀ + X * (A * X2ᵀ - Q * Y2ᵀ) + (2 : ℝ) • (W * C1 * Xᵀ) +
        (2 : ℝ) • (X * C1 * Wᵀ) + (2 : ℝ) • (W * A * Wᵀ) + X * C2 * Xᵀ)) =
      2 * trace (Λ * ((X2 * A - Y2 * Q) * Xᵀ)) + 4 * trace (Λ * (W * (C1 * Xᵀ + A * Wᵀ))) -
        2 * trace (Λ * (W * A * Wᵀ)) := by
  have h1 : trace (Λ * (X * A * X2ᵀ)) = trace (Λ * (X2 * A * Xᵀ)) := trace_sym_swap Λ A X X2 hΛ hA
  have h2 : trace (Λ * (X * Q * Y2ᵀ)) = trace (Λ * (Y2 * Q * Xᵀ)) := trace_sym_swap Λ Q X Y2 hΛ hQ
  have h3 : trace (Λ * (X * C1 * Wᵀ)) = trace (Λ * (W * C1 * Xᵀ)) := trace_sym_swap Λ C1 X W hΛ hC1
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, trace_add, trace_sub, trace_smul,
    smul_eq_mul, ← Matrix.mul_assoc] at h1 h2 h3 hN ⊢
  linarith

theorem rank_one_term (Λ : Matrix r r ℝ) (A : Matrix d d ℝ) (v0 : r → ℝ) (y : d → ℝ) :
    trace (Λ * (vecMulVec v0 y * A * (vecMulVec v0 y)ᵀ)) = (v0 ⬝ᵥ (Λ *ᵥ v0)) * (y ⬝ᵥ (A *ᵥ y)) := by
  have e1 : vecMulVec v0 y * A * (vecMulVec v0 y)ᵀ = (y ⬝ᵥ (A *ᵥ y)) • vecMulVec v0 v0 := by
    ext i j
    simp only [Matrix.mul_apply, vecMulVec_apply, transpose_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
      mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have e2 : trace (Λ * vecMulVec v0 v0) = v0 ⬝ᵥ (Λ *ᵥ v0) := by
    simp only [trace, diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e1, Matrix.mul_smul, trace_smul, e2, smul_eq_mul]; ring
end

theorem exists_ne_zero_mem_inf {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {U N : Submodule ℝ E} (h : Module.finrank ℝ E < Module.finrank ℝ U + Module.finrank ℝ N) :
    ∃ x ∈ U, x ∈ N ∧ x ≠ 0 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U N
  have h2 := Submodule.finrank_le (U ⊔ N)
  have h3 : 0 < Module.finrank ℝ (U ⊓ N : Submodule ℝ E) := by omega
  have h4 : (U ⊓ N : Submodule ℝ E) ≠ ⊥ := fun h => by rw [h, finrank_bot] at h3; exact lt_irrefl _ h3
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h4
  exact ⟨x, hx.1, hx.2, hx0⟩

end PaperVerify.IM8

#print axioms PaperVerify.IM8.second_variation
#print axioms PaperVerify.IM8.rank_one_term
#print axioms PaperVerify.IM8.exists_ne_zero_mem_inf
