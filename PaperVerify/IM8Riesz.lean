import Mathlib

/-!
# cor:preset: Riesz representation of real-linear functionals on complex symmetric matrices

In the paper, on the real Hilbert space of complex symmetric matrices with inner product `Re tr(Ξ̄₁ᵗΞ₂)`, the
conjugate of the Riesz representative of `ρ_j ∘ 𝖯_n` is a complex symmetric matrix `M_j` with
`ρ_j(𝖯_nΞ) = Re tr(M_jΞ)` and `‖M_j‖ ≤ ‖𝖯_n‖_op`.
* `riesz0`: for any real-linear `ρ : Mat_n(ℂ) → ℝ`, `M₀_{ab} = ρ(E_{ba}) − iρ(iE_{ba})` satisfies
  `ρ(Ξ) = Re tr(M₀Ξ)`;
* **`riesz_sym`**: `M = (M₀ + M₀ᵗ)/2` is complex symmetric, and `ρ(Ξ) = Re tr(MΞ)` for complex symmetric `Ξ`;
* **`riesz_norm`**: if `|ρ(Ξ)| ≤ B‖Ξ‖_F` for complex symmetric `Ξ` (`B ≥ 0`), then `‖M‖_F² ≤ B²`
  (take `Ξ = M̄`).
-/

open Matrix Complex

namespace PaperVerify.IM8

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def M0 (ρ : Matrix n n ℂ →ₗ[ℝ] ℝ) : Matrix n n ℂ :=
  Matrix.of fun a b => (ρ (single b a 1) : ℂ) - I * (ρ (single b a I) : ℂ)

theorem single_decomp (a b : n) (z : ℂ) :
    single a b z = z.re • single a b (1 : ℂ) + z.im • single a b I := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, single_apply]
  split_ifs <;> apply Complex.ext <;> simp

theorem riesz0 (ρ : Matrix n n ℂ →ₗ[ℝ] ℝ) (Ξ : Matrix n n ℂ) :
    ρ Ξ = (trace (M0 ρ * Ξ)).re := by
  conv_lhs => rw [matrix_eq_sum_single Ξ]
  rw [map_sum]
  simp only [map_sum]
  simp only [trace, diag, Matrix.mul_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [single_decomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [M0, of_apply, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

noncomputable def Mrep (ρ : Matrix n n ℂ →ₗ[ℝ] ℝ) : Matrix n n ℂ := (1 / 2 : ℂ) • (M0 ρ + (M0 ρ)ᵀ)

theorem Mrep_symm (ρ : Matrix n n ℂ →ₗ[ℝ] ℝ) : (Mrep ρ)ᵀ = Mrep ρ := by
  unfold Mrep; rw [transpose_smul, transpose_add, transpose_transpose, add_comm]

theorem riesz_sym (ρ : Matrix n n ℂ →ₗ[ℝ] ℝ) {Ξ : Matrix n n ℂ} (hΞ : Ξᵀ = Ξ) :
    ρ Ξ = (trace (Mrep ρ * Ξ)).re := by
  have h1 : trace ((M0 ρ)ᵀ * Ξ) = trace (M0 ρ * Ξ) := by
    rw [← trace_transpose, transpose_mul, transpose_transpose, hΞ, trace_mul_comm]
  unfold Mrep
  rw [smul_mul_assoc, trace_smul, Matrix.add_mul, trace_add, h1, riesz0 ρ Ξ]
  simp only [smul_eq_mul]
  rw [show (1 / 2 : ℂ) * (trace (M0 ρ * Ξ) + trace (M0 ρ * Ξ)) = trace (M0 ρ * Ξ) by ring]

theorem riesz_norm (ρ : Matrix n n ℂ →ₗ[ℝ] ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hρ : ∀ Ξ : Matrix n n ℂ, Ξᵀ = Ξ →
      |ρ Ξ| ≤ B * Real.sqrt (∑ a, ∑ b, ‖Ξ a b‖ ^ 2)) :
    ∑ a, ∑ b, ‖Mrep ρ a b‖ ^ 2 ≤ B ^ 2 := by
  set M := Mrep ρ with hM
  have hsym : ∀ a b, M b a = M a b := fun a b => by
    have := congrArg (fun X => X a b) (Mrep_symm ρ); simpa [hM] using this
  set Mc := M.map (starRingEnd ℂ) with hMc
  have hMcs : Mcᵀ = Mc := by
    ext a b; simp only [transpose_apply, hMc, map_apply, hsym]
  have hval : ρ Mc = ∑ a, ∑ b, ‖M a b‖ ^ 2 := by
    rw [riesz_sym ρ hMcs]
    simp only [trace, diag, Matrix.mul_apply, Complex.re_sum, hMc, map_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    show (M a b * (starRingEnd ℂ) (M b a)).re = ‖M a b‖ ^ 2
    rw [hsym b a, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hnorm : ∑ a, ∑ b, ‖Mc a b‖ ^ 2 = ∑ a, ∑ b, ‖M a b‖ ^ 2 := by
    simp [hMc, map_apply]
  set S := ∑ a, ∑ b, ‖M a b‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by positivity
  have h := hρ Mc hMcs
  rw [hval, hnorm, abs_of_nonneg hS0] at h
  have hsq : Real.sqrt S ≤ B := by
    rcases hS0.lt_or_eq with hpos | hzero
    · have hs : 0 < Real.sqrt S := Real.sqrt_pos.mpr hpos
      have : Real.sqrt S * Real.sqrt S ≤ B * Real.sqrt S := by
        rw [Real.mul_self_sqrt hS0]; exact h
      exact le_of_mul_le_mul_right this hs
    · rw [← hzero, Real.sqrt_zero]; exact hB
  calc S = Real.sqrt S ^ 2 := (Real.sq_sqrt hS0).symm
    _ ≤ B ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2

end PaperVerify.IM8

#print axioms PaperVerify.IM8.riesz_sym
#print axioms PaperVerify.IM8.riesz_norm
