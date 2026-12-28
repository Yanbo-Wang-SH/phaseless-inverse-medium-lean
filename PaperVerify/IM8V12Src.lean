import PaperVerify.IM8V11Src

/-!
# Source structure in prop:matrix (sums)

In prop:matrix each `Ξ_j = ∑_{i ≤ 𝔰} sym(h_i w_iᵀ)` (`w_i` depends on `j`). `src_rank` treats a single term
`sym(h_i wᵀ)`; here `src_rank_sum` gives the same rank bound `2𝔰·#r` for the sums.
-/

open Matrix

namespace PaperVerify.IM8

/-- **Rank under the source structure (sums)**: when all measurement matrices have the form
`∑_{i<𝔰} sym(u_i w_iᵀ)`, the functionals `Λ ↦ tr(Λ X Re(Z C₀(c) Zᵀ) Xᵀ)` (for all `c`) vanish on the kernel of a
linear map into a space of dimension `2𝔰·#r`. -/
theorem src_rank_sum {r d : Type*} [Fintype r] [Fintype d] {𝔰 k : ℕ} (u : Fin 𝔰 → d → ℂ) (X : Matrix r d ℝ)
    (Z : Matrix d d ℂ) (M : Fin k → Matrix d d ℂ) (hM : ∀ j, ∃ w : Fin 𝔰 → d → ℂ, M j = ∑ i, symOut (u i) (w i)) :
    ∃ Φ : Matrix r r ℝ →ₗ[ℝ] (Fin (2 * 𝔰 * Fintype.card r) → ℝ), ∀ Λ, Φ Λ = 0 → ∀ c : Fin k → ℝ,
      trace (Λ * (X * reM (Z * (∑ j, (c j : ℂ) • M j) * Zᵀ) * Xᵀ)) = 0 := by
  classical
  set Xc := X.map (fun x : ℝ => (x : ℂ)) with hXc
  set Y := Xc * Z with hY
  let Ψ : Matrix r r ℝ →ₗ[ℝ] (Fin 𝔰 → r → ℂ) :=
    { toFun := fun Λ i => (Λ + Λᵀ).map (fun x : ℝ => (x : ℂ)) *ᵥ (Y *ᵥ u i)
      map_add' := fun Λ Λ' => by
        funext i
        simp only [Matrix.transpose_add, Pi.add_apply]
        rw [show Λ + Λ' + (Λᵀ + Λ'ᵀ) = (Λ + Λᵀ) + (Λ' + Λ'ᵀ) by abel, Matrix.map_add _ (by simp), Matrix.add_mulVec]
      map_smul' := fun x Λ => by
        funext i
        simp only [Matrix.transpose_smul, RingHom.id_apply, Pi.smul_apply]
        rw [← smul_add]
        have : (x • (Λ + Λᵀ)).map (fun x : ℝ => (x : ℂ)) = (x : ℂ) • (Λ + Λᵀ).map (fun x : ℝ => (x : ℂ)) := by
          ext a b; simp; ring
        rw [this, Matrix.smul_mulVec, ← Complex.coe_smul] }
  have hfr : Module.finrank ℝ (Fin 𝔰 → r → ℂ) = 2 * 𝔰 * Fintype.card r := by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const]; ring
  let b := Module.finBasisOfFinrankEq ℝ (Fin 𝔰 → r → ℂ) hfr
  refine ⟨b.equivFun.toLinearMap.comp Ψ, fun Λ hΛ c => ?_⟩
  have hΨ : Ψ Λ = 0 := by
    have : b.equivFun (Ψ Λ) = b.equivFun 0 := by rw [map_zero]; exact hΛ
    exact b.equivFun.injective this
  rw [reM_conj_real, trace_reM]
  have e1 : Xc * (Z * (∑ j, (c j : ℂ) • M j) * Zᵀ) * Xcᵀ = Y * (∑ j, (c j : ℂ) • M j) * Yᵀ := by
    rw [hY, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [e1, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨w, hw⟩ := hM j
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, hw, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum,
    trace_sum, Finset.sum_eq_zero, smul_zero, Complex.zero_re]
  intro i _
  rw [trace_symOut]
  have h1 : (Λ.map (fun x : ℝ => (x : ℂ)) + (Λ.map (fun x : ℝ => (x : ℂ)))ᵀ) *ᵥ (Y *ᵥ u i) = 0 := by
    have := congrFun hΨ i
    rw [← Matrix.transpose_map, ← Matrix.map_add _ (by simp)]
    exact this
  rw [h1, dotProduct_zero, mul_zero]

end PaperVerify.IM8

#print axioms PaperVerify.IM8.src_rank_sum
