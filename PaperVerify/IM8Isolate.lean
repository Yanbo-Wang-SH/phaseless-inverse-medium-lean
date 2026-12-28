import Mathlib

/-!
# End of the second variation argument in lem:decay

* `isolate_quadratic`: from `tr(ΛP̈) = 2E₁ + 4E₂ − 2(v₀ᵗΛv₀)yᵗAy` (`second_variation`, `rank_one_term`)
  and `|v₀ᵗΛv₀| ≥ q₀ > 0` (`exists_unit_quad_ge`) we get `|yᵗAy| ≤ (|tr ΛP̈| + 2|E₁| + 4|E₂|)/(2q₀)`.
* `quad_transmitted`: `y = Sᵗa` ⇒ `yᵗAy = aᵗ(SASᵗ)a`, i.e. `aᵗPa` (`P = S Re(ZC₀Zᵗ) Sᵗ`).
* `rank_one_pair`: `tr(Λ v₀ yᵗ J) = aᵗ S J Λ v₀` (in the paper, `tr(Λv₀yᵗJ_*) = aᵗSJ_*Λv₀`).
-/

open Matrix

namespace PaperVerify.IM8

theorem isolate_quadratic {T E1 E2 q Y q0 : ℝ} (hq0 : 0 < q0) (hq : q0 ≤ |q|)
    (h : T = 2 * E1 + 4 * E2 - 2 * q * Y) :
    |Y| ≤ (|T| + 2 * |E1| + 4 * |E2|) / (2 * q0) := by
  rw [le_div_iff₀ (by positivity)]
  have h1 : 2 * q * Y = 2 * E1 + 4 * E2 - T := by linarith
  have h2 : |2 * q * Y| ≤ |T| + 2 * |E1| + 4 * |E2| := by
    rw [h1]
    calc |2 * E1 + 4 * E2 - T| ≤ |2 * E1 + 4 * E2| + |T| := abs_sub _ _
      _ ≤ |2 * E1| + |4 * E2| + |T| := by gcongr; exact abs_add_le _ _
      _ = |T| + 2 * |E1| + 4 * |E2| := by rw [abs_mul, abs_mul]; norm_num; ring
  rw [abs_mul, abs_mul, abs_two] at h2
  have : 2 * q0 * |Y| ≤ 2 * |q| * |Y| := by gcongr
  linarith

variable {r d : Type*} [Fintype r] [Fintype d]

theorem quad_transmitted (S : Matrix d r ℝ) (A : Matrix r r ℝ) (a : d → ℝ) :
    (a ᵥ* S) ⬝ᵥ (A *ᵥ (a ᵥ* S)) = a ⬝ᵥ ((S * A * Sᵀ) *ᵥ a) := by
  conv_rhs => rw [dotProduct_mulVec, ← vecMul_vecMul, vecMul_transpose, dotProduct_comm,
    dotProduct_mulVec]
  conv_lhs => rw [dotProduct_mulVec, vecMul_vecMul, dotProduct_comm]

theorem rank_one_pair (Λ : Matrix r r ℝ) (J : Matrix d r ℝ) (S : Matrix d d ℝ) (v0 : r → ℝ)
    (a : d → ℝ) :
    trace (Λ * vecMulVec v0 (a ᵥ* S) * J) = a ⬝ᵥ ((S * J * Λ) *ᵥ v0) := by
  rw [mul_vecMulVec, vecMulVec_mul, trace_vecMulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_comm, dotProduct_mulVec, dotProduct_mulVec, vecMul_vecMul]
  simp only [dotProduct_mulVec, vecMul_vecMul, Matrix.mul_assoc]

end PaperVerify.IM8

#print axioms PaperVerify.IM8.isolate_quadratic
#print axioms PaperVerify.IM8.quad_transmitted
#print axioms PaperVerify.IM8.rank_one_pair
