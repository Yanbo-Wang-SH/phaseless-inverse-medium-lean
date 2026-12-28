import PaperVerify.IM8Decay

/-!
# lem:decay: the contracted derivative equals `2tr(R_f A Xᵗ Λ) − 2tr(W_f sym(QXᵗΛBᵗ))`

The base point `X` is real, `C = A + iQ` (`A, Q` real symmetric), the outer variation is `Ẋ = R_f + iBᵗW_f`
(`R_f = ∫fΘᵗU`, `W_f = ∫fUᵗU` symmetric), and `Λ` is real symmetric. The derivative of `P_lo,lo = Re(XCXᵗ)`,
without the term from the derivative of the coefficients, is
`Re(ẊCXᵗ) + Re(XCẊᵗ) = (RAXᵗ − BᵗWQXᵗ) + (XARᵗ − XQWB)`; the identity after contraction with `Λ` is verified
here and agrees with the paper.
-/

open Matrix

namespace PaperVerify.IM8

variable {r d : Type*} [Fintype r] [Fintype d]

theorem contracted_derivative (Λ : Matrix r r ℝ) (A Q W : Matrix d d ℝ) (X R : Matrix r d ℝ)
    (B : Matrix d r ℝ) (hΛ : Λᵀ = Λ) (hA : Aᵀ = A) (hQ : Qᵀ = Q) (hW : Wᵀ = W) :
    trace (Λ * ((R * A * Xᵀ - Bᵀ * W * Q * Xᵀ) + (X * A * Rᵀ - X * Q * W * B))) =
      2 * trace (R * A * Xᵀ * Λ) -
        2 * trace (W * ((1 / 2 : ℝ) • (Q * Xᵀ * Λ * Bᵀ + (Q * Xᵀ * Λ * Bᵀ)ᵀ))) := by
  have t3 : trace (Λ * (X * A * Rᵀ)) = trace (Λ * (R * A * Xᵀ)) := by
    simpa only [Matrix.mul_assoc] using trace_sym_swap Λ A X R hΛ hA
  have t4 : trace (Λ * (X * Q * W * B)) = trace (Λ * (Bᵀ * W * Q * Xᵀ)) := by
    calc trace (Λ * (X * Q * W * B)) = trace ((Λ * (X * Q * W * B))ᵀ) := (trace_transpose _).symm
      _ = trace (Bᵀ * W * Q * Xᵀ * Λ) := by
          simp only [transpose_mul, hΛ, hQ, hW, Matrix.mul_assoc]
      _ = trace (Λ * (Bᵀ * W * Q * Xᵀ)) := trace_mul_comm _ _
  have r1 : trace (R * A * Xᵀ * Λ) = trace (Λ * (R * A * Xᵀ)) := trace_mul_comm _ _
  have r2 : trace (W * (Q * Xᵀ * Λ * Bᵀ)) = trace (Λ * (Bᵀ * W * Q * Xᵀ)) := by
    calc trace (W * (Q * Xᵀ * Λ * Bᵀ)) = trace ((Q * Xᵀ * Λ * Bᵀ) * W) := trace_mul_comm _ _
      _ = trace ((Q * Xᵀ) * (Λ * (Bᵀ * W))) := by simp only [Matrix.mul_assoc]
      _ = trace ((Λ * (Bᵀ * W)) * (Q * Xᵀ)) := trace_mul_comm _ _
      _ = trace (Λ * (Bᵀ * W * Q * Xᵀ)) := by simp only [Matrix.mul_assoc]
  have r3 : trace (W * (Q * Xᵀ * Λ * Bᵀ)ᵀ) = trace (Λ * (Bᵀ * W * Q * Xᵀ)) := by
    calc trace (W * (Q * Xᵀ * Λ * Bᵀ)ᵀ) = trace (W * (B * Λ * X * Q)) := by
          simp only [transpose_mul, transpose_transpose, hΛ, hQ, Matrix.mul_assoc]
      _ = trace ((B * Λ * X * Q) * W) := trace_mul_comm _ _
      _ = trace (B * (Λ * (X * Q * W))) := by simp only [Matrix.mul_assoc]
      _ = trace ((Λ * (X * Q * W)) * B) := trace_mul_comm _ _
      _ = trace (Λ * (X * Q * W * B)) := by simp only [Matrix.mul_assoc]
      _ = trace (Λ * (Bᵀ * W * Q * Xᵀ)) := t4
  rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub, trace_add, trace_sub, trace_sub, t3, t4,
    Matrix.mul_smul, trace_smul, Matrix.mul_add, trace_add, r1, r2, r3, smul_eq_mul]
  ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.contracted_derivative
