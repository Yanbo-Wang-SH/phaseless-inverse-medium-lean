import Mathlib

/-!
# lem:decay (both): a unit symmetric matrix supported on `V_low` that lies in `𝒩`

The symmetric matrices supported on `V_low` form a space of dimension at least `r²/8`.

`V_low = range Q`, `Q : k × d`, `QᵀQ = I` (orthonormal basis). `𝒩 = ker Φ`, `Φ : Sym → ℝ^{k₀}` linear
(`𝒩` is the orthogonal complement of `k₀` matrices).
* `symL`: the injection from the `d(d+1)/2` upper triangular coordinates to symmetric `d × d` matrices;
  `card_pr`: `d² ≤ 2·#{a ≤ b}`.
* `conjL`: `M ↦ QMQᵀ`, injective when `QᵀQ = I`; the columns of matrices in the image lie in `range Q`.
* **`exists_sym_low`**: `2k₀ < d²` ⇒ there is a symmetric `M` with `Λ = QMQᵀ ≠ 0`, `Λᵀ = Λ`, `Φ(Λ) = 0`.
* `count_ok`: `r ≤ 2d` (`dim V_low ≥ r/2`) and `8k₀ < r²` (in the paper `k₀ = o(r²)`, (count)) ⇒ `2k₀ < d²`.
Together with `IM8Congr.fs_mul_le_cols` this gives `‖D₀Λ‖ ≤ E₃E₁₀E₄₆`.
-/

open Matrix

namespace PaperVerify.IM8

noncomputable section

/-- Upper triangular coordinates → symmetric matrix. -/
def symOf {d : ℕ} (c : {p : Fin d × Fin d // p.1 ≤ p.2} → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b => if h : a ≤ b then c ⟨(a, b), h⟩ else c ⟨(b, a), le_of_lt (not_le.mp h)⟩

def symL (d : ℕ) : ({p : Fin d × Fin d // p.1 ≤ p.2} → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun := symOf
  map_add' c c' := by
    ext a b; by_cases h : a ≤ b <;> simp [symOf, h]
  map_smul' r c := by
    ext a b; by_cases h : a ≤ b <;> simp [symOf, h]

theorem symOf_transpose {d : ℕ} (c : {p : Fin d × Fin d // p.1 ≤ p.2} → ℝ) :
    (symOf c)ᵀ = symOf c := by
  ext a b
  simp only [transpose_apply, symOf, of_apply]
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ a
  · have : a = b := le_antisymm h1 h2
    subst this; rfl
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (le_total a b) (by tauto)

theorem symL_injective (d : ℕ) : Function.Injective (symL d) := by
  intro c c' h
  funext p
  have := congrArg (fun M => M p.1.1 p.1.2) h
  simpa [symL, symOf, p.2] using this

theorem card_pr (d : ℕ) : d ^ 2 ≤ 2 * Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} := by
  have h1 : Fintype.card {p : Fin d × Fin d // ¬ p.1 ≤ p.2} ≤
      Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} :=
    Fintype.card_le_of_injective (fun p => ⟨(p.1.2, p.1.1), le_of_lt (not_le.mp p.2)⟩)
      (by
        intro p q h
        apply Subtype.ext
        simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1)
  have h2 := Fintype.card_subtype_compl (fun p : Fin d × Fin d => p.1 ≤ p.2)
  have h3 : Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} ≤ Fintype.card (Fin d × Fin d) :=
    Fintype.card_subtype_le _
  simp only [Fintype.card_prod, Fintype.card_fin] at h2 h3
  rw [sq]
  omega

variable {k : Type*} [Fintype k] [DecidableEq k] {d : ℕ}

def conjL (Q : Matrix k (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix k k ℝ where
  toFun M := Q * M * Qᵀ
  map_add' M M' := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r M := by simp [Matrix.mul_smul, Matrix.smul_mul]

theorem conjL_injective {Q : Matrix k (Fin d) ℝ} (hQ : Qᵀ * Q = 1) : Function.Injective (conjL Q) := by
  have e : ∀ X : Matrix (Fin d) (Fin d) ℝ, Qᵀ * (Q * X * Qᵀ) * Q = X := by
    intro X
    rw [show Qᵀ * (Q * X * Qᵀ) * Q = (Qᵀ * Q) * X * (Qᵀ * Q) by simp only [Matrix.mul_assoc],
      hQ, Matrix.one_mul, Matrix.mul_one]
  intro M M' h
  have := congrArg (fun X => Qᵀ * X * Q) h
  simp only [conjL, LinearMap.coe_mk, AddHom.coe_mk] at this
  rwa [e, e] at this

/-- **The dimension argument for (both)**. -/
theorem exists_sym_low {k0 : ℕ} (Q : Matrix k (Fin d) ℝ) (hQ : Qᵀ * Q = 1)
    (Φ : Matrix k k ℝ →ₗ[ℝ] (Fin k0 → ℝ)) (hk : 2 * k0 < d ^ 2) :
    ∃ M : Matrix (Fin d) (Fin d) ℝ, Mᵀ = M ∧ Q * M * Qᵀ ≠ 0 ∧ (Q * M * Qᵀ)ᵀ = Q * M * Qᵀ ∧
      Φ (Q * M * Qᵀ) = 0 := by
  let Ψ := Φ ∘ₗ conjL Q ∘ₗ symL d
  have hlt : Module.finrank ℝ (Fin k0 → ℝ) <
      Module.finrank ℝ ({p : Fin d × Fin d // p.1 ≤ p.2} → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have := card_pr d
    omega
  obtain ⟨c, hc, hc0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := Ψ) hlt)
  have hsym := symOf_transpose c
  refine ⟨symOf c, hsym, ?_, ?_, ?_⟩
  · intro h0
    apply hc0
    apply symL_injective d
    apply conjL_injective hQ
    rw [map_zero (symL d), map_zero (conjL Q)]
    simpa [conjL, symL] using h0
  · rw [transpose_mul, transpose_mul, transpose_transpose, hsym, Matrix.mul_assoc]
  · simpa [Ψ, conjL, symL] using LinearMap.mem_ker.mp hc

theorem count_ok {r d k0 : ℕ} (hd : r ≤ 2 * d) (hk : 8 * k0 < r ^ 2) : 2 * k0 < d ^ 2 := by
  have : r ^ 2 ≤ (2 * d) ^ 2 := Nat.pow_le_pow_left hd 2
  nlinarith

end

end PaperVerify.IM8

#print axioms PaperVerify.IM8.exists_sym_low
#print axioms PaperVerify.IM8.count_ok
