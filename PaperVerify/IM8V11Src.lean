import PaperVerify.IM8DcP

/-!
# Source structure: rank of the linear constraints (needed for the lower bound in cor:sources)

prop:matrix allows measurement matrices of the form `M_j = sym(h_i wᵀ)` (`h_i` from a set of `𝔰` vectors). The dimension
count in the proof of lem:decay needs the dimension of the span of the functionals
`Λ ↦ tr(Λ X Re(Z C₀(c) Zᵀ) Xᵀ)`, not the number `k` of measurements;
under the source structure it is at most `2𝔰·d₀` (the second term of `min{2m, 2𝔰d₀}` in the paper).
-/

open Matrix

namespace PaperVerify.IM8

/-- `sym(h wᵀ) = ½(h wᵀ + w hᵀ)`. -/
noncomputable def symOut {d : Type*} (h w : d → ℂ) : Matrix d d ℂ :=
  (1 / 2 : ℂ) • (vecMulVec h w + vecMulVec w h)

section
variable {r d : Type*} [Fintype r] [Fintype d]

theorem reM_conj_real (X : Matrix r d ℝ) (N : Matrix d d ℂ) :
    X * reM N * Xᵀ = reM (X.map (fun x : ℝ => (x : ℂ)) * N * (X.map (fun x : ℝ => (x : ℂ)))ᵀ) := by
  ext a b
  simp only [reM, Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Complex.re_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  simp [Complex.mul_re]

theorem trace_reM (Λ : Matrix r r ℝ) (P : Matrix r r ℂ) :
    trace (Λ * reM P) = (trace (Λ.map (fun x : ℝ => (x : ℂ)) * P)).re := by
  simp only [trace, diag, Matrix.mul_apply, reM, Matrix.map_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp [Complex.mul_re]

theorem mul_vmv (Y : Matrix r d ℂ) (a b : d → ℂ) : Y * vecMulVec a b = vecMulVec (Y *ᵥ a) b := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => by ring

theorem vmv_mul (Y : Matrix r d ℂ) (x : r → ℂ) (b : d → ℂ) : vecMulVec x b * Yᵀ = vecMulVec x (Y *ᵥ b) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.mul_sum, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun q _ => by ring

theorem trace_vmv (L : Matrix r r ℂ) (x y : r → ℂ) : trace (L * vecMulVec x y) = y ⬝ᵥ (L *ᵥ x) := by
  simp only [trace, diag, Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem trace_symOut (L : Matrix r r ℂ) (Y : Matrix r d ℂ) (a w : d → ℂ) :
    trace (L * (Y * symOut a w * Yᵀ)) = (1 / 2 : ℂ) * ((Y *ᵥ w) ⬝ᵥ ((L + Lᵀ) *ᵥ (Y *ᵥ a))) := by
  rw [symOut, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add,
    trace_add, mul_vmv, mul_vmv, vmv_mul, vmv_mul, trace_vmv, trace_vmv, smul_eq_mul, Matrix.add_mulVec, dotProduct_add]
  congr 2
  rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

end

/-- **Rank under the source structure**: when all measurement matrices have the form `sym(u_i wᵀ)` (`i < 𝔰`), the
functionals `Λ ↦ tr(Λ X Re(Z C₀(c) Zᵀ) Xᵀ)` (for all `c`) vanish on the kernel of a linear map into a space of
dimension `2𝔰·#r`. -/
theorem src_rank {r d : Type*} [Fintype r] [Fintype d] {𝔰 k : ℕ} (u : Fin 𝔰 → d → ℂ) (X : Matrix r d ℝ)
    (Z : Matrix d d ℂ) (M : Fin k → Matrix d d ℂ) (hM : ∀ j, ∃ i w, M j = symOut (u i) w) :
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
  obtain ⟨i, w, hw⟩ := hM j
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, hw, trace_symOut]
  have h1 : (Λ.map (fun x : ℝ => (x : ℂ)) + (Λ.map (fun x : ℝ => (x : ℂ)))ᵀ) *ᵥ (Y *ᵥ u i) = 0 := by
    have := congrFun hΨ i
    rw [← Matrix.transpose_map, ← Matrix.map_add _ (by simp)]
    exact this
  rw [h1, dotProduct_zero]; simp

end PaperVerify.IM8

#print axioms PaperVerify.IM8.src_rank
