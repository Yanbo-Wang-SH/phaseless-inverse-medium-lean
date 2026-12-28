import PaperVerify.IM8Orthonorm

/-!
# lem:trace, Step 1 → Step 2: smallest singular value and left inverse

`B₀ : nodes × columns`.
* **`left_inverse_of_lower`**: `σ > 0` and `σ²|g|² ≤ |B₀g|²` for all `g` ⇒ `D = (B₀ᵀB₀)^{−1}B₀ᵀ` satisfies
  `DB₀ = I` and `σ²|Dy|² ≤ |y|²`, i.e. Step 1 gives a left inverse `D` of `B₀` of norm at most `E_{2.3}`
  (`σ = E_{2.3}^{−1}`).
* **`small_combination`**: conversely, if the lower bound fails, there is `g` with `|g| = 1` and `|B₀g|² < σ²`,
  hence `|(B₀g)_i| < σ` at every node, i.e. the same unit combination `g` is at most `E_{2.3}^{−1}` at every
  node.
-/

open Matrix

namespace PaperVerify.IM8

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem left_inverse_of_lower (B : Matrix n m ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hlo : ∀ g, σ ^ 2 * (g ⬝ᵥ g) ≤ (B *ᵥ g) ⬝ᵥ (B *ᵥ g)) :
    ((Bᵀ * B)⁻¹ * Bᵀ) * B = 1 ∧
      ∀ y, σ ^ 2 * ((((Bᵀ * B)⁻¹ * Bᵀ) *ᵥ y) ⬝ᵥ (((Bᵀ * B)⁻¹ * Bᵀ) *ᵥ y)) ≤ y ⬝ᵥ y := by
  set G := Bᵀ * B with hG
  have hGd : G.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hGx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hz : (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, ← hG, hGx, zero_dotProduct]
    have h1 := hlo x
    rw [hz] at h1
    have hσ2 : 0 < σ ^ 2 := by positivity
    have h2 : x ⬝ᵥ x = 0 := le_antisymm (by nlinarith [dot_self_nonneg' x]) (dot_self_nonneg' x)
    exact hx (dotProduct_self_eq_zero.mp h2)
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.mpr hGd
  have hGiG : G⁻¹ * G = 1 := nonsing_inv_mul _ hGu
  have hGGi : G * G⁻¹ = 1 := mul_nonsing_inv _ hGu
  refine ⟨by rw [Matrix.mul_assoc, ← hG, hGiG], fun y => ?_⟩
  set x := (G⁻¹ * Bᵀ) *ᵥ y with hx
  set w := y - B *ᵥ x with hw
  have hBtw : Bᵀ *ᵥ w = 0 := by
    rw [hw, mulVec_sub, mulVec_mulVec, ← hG, hx, mulVec_mulVec, ← Matrix.mul_assoc, hGGi,
      Matrix.one_mul, sub_self]
  have horth : (B *ᵥ x) ⬝ᵥ w = 0 := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hBtw, zero_dotProduct]
  have hy : y = B *ᵥ x + w := by rw [hw]; abel
  have hyy : y ⬝ᵥ y = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) + w ⬝ᵥ w := by
    conv_lhs => rw [hy]
    exact dot_add_self _ _ horth
  have h1 := hlo x
  have h2 := dot_self_nonneg' w
  linarith

theorem small_combination (B : Matrix n m ℝ) {σ : ℝ}
    (hno : ¬ ∀ g, σ ^ 2 * (g ⬝ᵥ g) ≤ (B *ᵥ g) ⬝ᵥ (B *ᵥ g)) :
    ∃ g : m → ℝ, g ⬝ᵥ g = 1 ∧ (B *ᵥ g) ⬝ᵥ (B *ᵥ g) < σ ^ 2 ∧ ∀ i, (B *ᵥ g) i ^ 2 < σ ^ 2 := by
  push_neg at hno
  obtain ⟨g, hg⟩ := hno
  have hg0 : g ⬝ᵥ g ≠ 0 := by
    intro h; rw [h, mul_zero] at hg; linarith [dot_self_nonneg' (B *ᵥ g)]
  have hpos : 0 < g ⬝ᵥ g := lt_of_le_of_ne (dot_self_nonneg' g) (Ne.symm hg0)
  set c := (Real.sqrt (g ⬝ᵥ g))⁻¹ with hc
  have hs : 0 < Real.sqrt (g ⬝ᵥ g) := Real.sqrt_pos.mpr hpos
  have hc2 : c ^ 2 * (g ⬝ᵥ g) = 1 := by
    rw [hc, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hBg : (B *ᵥ (c • g)) ⬝ᵥ (B *ᵥ (c • g)) < σ ^ 2 := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← sq]
    have : c ^ 2 * ((B *ᵥ g) ⬝ᵥ (B *ᵥ g)) < c ^ 2 * (σ ^ 2 * (g ⬝ᵥ g)) :=
      mul_lt_mul_of_pos_left hg (by positivity)
    calc c ^ 2 * ((B *ᵥ g) ⬝ᵥ (B *ᵥ g)) < c ^ 2 * (σ ^ 2 * (g ⬝ᵥ g)) := this
      _ = σ ^ 2 * (c ^ 2 * (g ⬝ᵥ g)) := by ring
      _ = σ ^ 2 := by rw [hc2, mul_one]
  refine ⟨c • g, ?_, hBg, fun i => ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, hc2]
  · refine lt_of_le_of_lt ?_ hBg
    simp only [dotProduct]
    rw [sq]
    exact Finset.single_le_sum (f := fun j => (B *ᵥ (c • g)) j * (B *ᵥ (c • g)) j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.left_inverse_of_lower
#print axioms PaperVerify.IM8.small_combination
