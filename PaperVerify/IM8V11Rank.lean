import PaperVerify.IM8DcRank

/-!
# lem:rank

`rank_core` gives `τ²‖Λ‖² ≤ 4‖sym(DΛBᵀ)‖²`, that is, the constant `θ/2`. The lemma is stated here with this
constant, as in the paper (the proof is that of `lem_rank` except for the last step).
-/

open Matrix Finset

namespace PaperVerify.IM8

open RkB

open scoped Matrix.Norms.Frobenius in
theorem lem_rank_v11 {d r : ℕ} (_hr : 1 ≤ r) (_hrd : r ≤ d) (B D : Matrix (Fin d) (Fin r) ℝ)
    (hB : Bᵀ * B = 1) {τ : ℝ} (hτ : 0 < τ)
    (hN : (r : ℝ) / 2 ≤ Fintype.card
      {i : Fin r // τ < Real.sqrt ((gram_isHermitian D).eigenvalues i)}) :
    ∃ S : Submodule ℝ (Matrix (Fin r) (Fin r) ℝ),
      (∀ Λ ∈ S, Λ.IsSymm) ∧
      ((1 / 24 : ℝ) * (r : ℝ) ^ 2 ≤ (Module.finrank ℝ S : ℝ)) ∧
      ∀ Λ ∈ S, (1 / 2 : ℝ) * τ * ‖Λ‖ ≤ ‖(1 / 2 : ℝ) • (D * Λ * Bᵀ + (D * Λ * Bᵀ)ᵀ)‖ := by
  classical
  set hH := gram_isHermitian D with hHdef
  let U : Matrix (Fin r) (Fin r) ℝ := (hH.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  have hU1 : Uᵀ * U = 1 := by
    have h := Matrix.UnitaryGroup.star_mul_self hH.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  have hHU : (Dᵀ * D) * U = U * diagonal hH.eigenvalues := by
    ext i j
    have h := congrFun (hH.mulVec_eigenvectorBasis j) i
    rw [mul_diagonal]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm, U] using h
  have hU2 : Uᵀ * (Dᵀ * D) * U = diagonal hH.eigenvalues := by
    rw [Matrix.mul_assoc, hHU, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
  let I := {i : Fin r // τ < Real.sqrt (hH.eigenvalues i)}
  let V : Matrix (Fin r) I ℝ := U.submatrix id Subtype.val
  have hV : Vᵀ * V = 1 := by
    ext a b
    have h := congrFun (congrFun hU1 a.1) b.1
    rw [Matrix.one_apply] at h ⊢
    by_cases hab : a = b
    · subst hab; simpa [Matrix.mul_apply, V] using h
    · have hab' : a.1 ≠ b.1 := fun h' => hab (Subtype.ext h')
      simpa [Matrix.mul_apply, V, hab, hab'] using h
  have hD : Vᵀ * (Dᵀ * D) * V = diagonal (fun i : I => hH.eigenvalues i.1) := by
    ext a b
    have h := congrFun (congrFun hU2 a.1) b.1
    rw [Matrix.diagonal_apply] at h ⊢
    by_cases hab : a = b
    · subst hab; simpa [Matrix.mul_apply, V, Finset.sum_mul] using h
    · have hab' : a.1 ≠ b.1 := fun h' => hab (Subtype.ext h')
      simpa [Matrix.mul_apply, V, hab, hab', Finset.sum_mul] using h
  have hlam : ∀ i : I, τ ^ 2 < hH.eigenvalues i.1 := fun i => (Real.lt_sqrt hτ.le).1 i.2
  obtain ⟨S, hsym, hdim, hbd⟩ := rank_core B D hB V _ hV hD hlam
  refine ⟨S, hsym, ?_, ?_⟩
  · have hN' : (r : ℝ) / 2 ≤ (Fintype.card I : ℝ) := hN
    have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith
  · intro Λ hΛ
    have h := hbd Λ hΛ
    rw [← frob_norm_sq, ← frob_norm_sq] at h
    have ha : 0 ≤ τ * ‖Λ‖ := by positivity
    have hb : 0 ≤ 2 * ‖(1 / 2 : ℝ) • (D * Λ * Bᵀ + (D * Λ * Bᵀ)ᵀ)‖ := by positivity
    have hle : τ * ‖Λ‖ ≤ 2 * ‖(1 / 2 : ℝ) • (D * Λ * Bᵀ + (D * Λ * Bᵀ)ᵀ)‖ := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    linarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.lem_rank_v11
