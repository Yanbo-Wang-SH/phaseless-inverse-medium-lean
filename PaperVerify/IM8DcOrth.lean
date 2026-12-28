import PaperVerify.IM8FrameDet

/-!
(Same content as `IM8Orthonorm.lean`, placed in the sub-namespace `OrthB` only to avoid name clashes.)

# lem:decay (both): construction of `R₁`

By steerlem the paper chooses an invertible real matrix `R₁` with `‖R₁‖, ‖R₁⁻¹‖ ≤ E₃` such that `B = R₁B_old` has
orthonormal columns: it rescales the left singular directions of `B_old` by the reciprocal singular values and is
the identity on their orthogonal complement.

Assume that the singular values of `B_old` lie in `[E⁻¹, E]` (as quadratic forms, `E⁻²|x|² ≤ |Bx|² ≤ E²|x|²`).
Take `G = BᵀB`, `RᵀGR = I` (`exists_normalizer`), `P = BG⁻¹Bᵀ`, `R₁ = BRG⁻¹Bᵀ + (I − P)`:
* `R₁B = BR`, hence `(R₁B)ᵀ(R₁B) = I`;
* `|R₁v|² = |G⁻¹Bᵀv|² + |(I−P)v|²`, so `E⁻²|v|² ≤ |R₁v|² ≤ E²|v|²` (that is, `‖R₁‖ ≤ E`, `‖R₁⁻¹‖ ≤ E`).
On range B the paper's `R₁` is `BG^{−1/2}·(…)`; the one here differs from it by an orthogonal transformation of
range B, which does not affect the conclusion.
-/

open Matrix

namespace PaperVerify.IM8.OrthB

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem dot_self_nonneg' {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem dot_add_self {ι : Type*} [Fintype ι] (a b : ι → ℝ) (h : a ⬝ᵥ b = 0) :
    (a + b) ⬝ᵥ (a + b) = a ⬝ᵥ a + b ⬝ᵥ b := by
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm b a, h]; ring

theorem orthonormalize (B : Matrix n m ℝ) {E : ℝ} (hE : 1 ≤ E)
    (hlo : ∀ x, (E ^ 2)⁻¹ * (x ⬝ᵥ x) ≤ (B *ᵥ x) ⬝ᵥ (B *ᵥ x))
    (hhi : ∀ x, (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ E ^ 2 * (x ⬝ᵥ x)) :
    ∃ R₁ : Matrix n n ℝ, (R₁ * B)ᵀ * (R₁ * B) = 1 ∧
      ∀ v, (E ^ 2)⁻¹ * (v ⬝ᵥ v) ≤ (R₁ *ᵥ v) ⬝ᵥ (R₁ *ᵥ v) ∧
        (R₁ *ᵥ v) ⬝ᵥ (R₁ *ᵥ v) ≤ E ^ 2 * (v ⬝ᵥ v) := by
  have hE2 : 0 < (E ^ 2)⁻¹ := by positivity
  set G := Bᵀ * B with hG
  have hGd : G.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hGx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hz : (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, ← hG, hGx, zero_dotProduct]
    have h1 := hlo x
    rw [hz] at h1
    have h2 : x ⬝ᵥ x = 0 := le_antisymm (by nlinarith [dot_self_nonneg' x]) (dot_self_nonneg' x)
    exact hx (dotProduct_self_eq_zero.mp h2)
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.mpr hGd
  obtain ⟨R, hR⟩ := exists_normalizer (psd_gram B) hGd
  rw [← hG] at hR
  set Gi := G⁻¹ with hGi
  have hGiG : Gi * G = 1 := nonsing_inv_mul _ hGu
  have hGGi : G * Gi = 1 := mul_nonsing_inv _ hGu
  refine ⟨B * R * Gi * Bᵀ + (1 - B * Gi * Bᵀ), ?_, ?_⟩
  · have hRB : (B * R * Gi * Bᵀ + (1 - B * Gi * Bᵀ)) * B = B * R := by
      have e1 : B * R * Gi * Bᵀ * B = B * R * (Gi * G) := by rw [hG]; simp only [Matrix.mul_assoc]
      have e2 : B * Gi * Bᵀ * B = B * (Gi * G) := by rw [hG]; simp only [Matrix.mul_assoc]
      rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, e1, e2, hGiG, Matrix.mul_one,
        Matrix.mul_one]
      abel
    rw [hRB, transpose_mul, show Rᵀ * Bᵀ * (B * R) = Rᵀ * (Bᵀ * B) * R by
      simp only [Matrix.mul_assoc], ← hG, hR]
  · intro v
    set u := Gi *ᵥ (Bᵀ *ᵥ v) with hu
    set w := v - B *ᵥ u with hw
    have hBtw : Bᵀ *ᵥ w = 0 := by
      rw [hw, mulVec_sub, mulVec_mulVec, ← hG, hu, mulVec_mulVec, hGGi, one_mulVec, sub_self]
    have horth : ∀ y, (B *ᵥ y) ⬝ᵥ w = 0 := by
      intro y
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hBtw, zero_dotProduct]
    have hv : v = B *ᵥ u + w := by rw [hw]; abel
    have hR1v : (B * R * Gi * Bᵀ + (1 - B * Gi * Bᵀ)) *ᵥ v = B *ᵥ (R *ᵥ u) + w := by
      rw [add_mulVec, sub_mulVec, one_mulVec, hw, hu]
      simp only [← mulVec_mulVec]
    have hBR : (B *ᵥ (R *ᵥ u)) ⬝ᵥ (B *ᵥ (R *ᵥ u)) = u ⬝ᵥ u := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, ← hG, dotProduct_mulVec,
        ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec, hR, one_mulVec]
    have hnorm : (B * R * Gi * Bᵀ + (1 - B * Gi * Bᵀ)) *ᵥ v ⬝ᵥ
        ((B * R * Gi * Bᵀ + (1 - B * Gi * Bᵀ)) *ᵥ v) = u ⬝ᵥ u + w ⬝ᵥ w := by
      rw [hR1v, dot_add_self _ _ (horth _), hBR]
    have hvv : v ⬝ᵥ v = (B *ᵥ u) ⬝ᵥ (B *ᵥ u) + w ⬝ᵥ w := by
      conv_lhs => rw [hv]
      exact dot_add_self _ _ (horth _)
    rw [hnorm, hvv]
    have h1 := hlo u
    have h2 := hhi u
    have hw0 := dot_self_nonneg' w
    have hu0 := dot_self_nonneg' u
    have hE1 : 1 ≤ E ^ 2 := by nlinarith
    have hEi : (E ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hE1
    have hEE : E ^ 2 * (E ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    constructor
    · -- (E²)⁻¹(|Bu|² + |w|²) ≤ |u|² + |w|²
      have : (E ^ 2)⁻¹ * ((B *ᵥ u) ⬝ᵥ (B *ᵥ u)) ≤ u ⬝ᵥ u := by
        calc (E ^ 2)⁻¹ * ((B *ᵥ u) ⬝ᵥ (B *ᵥ u)) ≤ (E ^ 2)⁻¹ * (E ^ 2 * (u ⬝ᵥ u)) :=
              mul_le_mul_of_nonneg_left h2 hE2.le
          _ = u ⬝ᵥ u := by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      nlinarith
    · -- |u|² ≤ E²|Bu|²
      have : u ⬝ᵥ u ≤ E ^ 2 * ((B *ᵥ u) ⬝ᵥ (B *ᵥ u)) := by
        calc u ⬝ᵥ u = E ^ 2 * ((E ^ 2)⁻¹ * (u ⬝ᵥ u)) := by rw [← mul_assoc, hEE, one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
      nlinarith

end PaperVerify.IM8.OrthB

#print axioms PaperVerify.IM8.OrthB.orthonormalize
