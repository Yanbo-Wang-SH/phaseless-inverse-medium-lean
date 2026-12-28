import Mathlib
import PaperVerify.IM8Transmission

/-!
# The core path and the final flow (proof of prop:matrix)

* `core_endpoint`: `D = p(I−Vp)⁻¹` ⇒ `D(I+VD)⁻¹ = p` (in the paper, `K_c(0)`, `K_c(1)` are multiplication by
  `−h` and `h`).
* `inv_one_add_eq`: `(I+VD)⁻¹ = I − V·D(I+VD)⁻¹ = I − VK_c` (used in the proof of lem:comp).
* `Kc_hasFDerivAt`: the derivative of `D ↦ D(I+VD)⁻¹` is `Ḋ ↦ (I+DV)⁻¹Ḋ(I+VD)⁻¹` (the formula for `K̇_c` in
  lem:comp).
* `exists_w`, `ode_speed_bound`: `AAᵗ+λ²I` is invertible for `λ ≠ 0`; if for all `c`
  `(c·b′)² ≤ B²(‖Aᵗc‖² + λ²‖c‖²)`, then `w = (AAᵗ+λ²I)⁻¹b′` satisfies `‖Aᵗw‖² + λ²‖w‖² ≤ B²`,
  hence `‖x′‖ = ‖Aᵗw‖ ≤ B` and the data derivative satisfies `‖λ²w‖ ≤ λB` (the speed bound in the proof of
  prop:matrix, B = 2e^{−c′J}).
-/

open Matrix

namespace PaperVerify.IM8

section Ring
variable {R : Type*} [Ring R]

theorem core_endpoint (V p : R) (u w : Rˣ) (hu : (u : R) = 1 - V * p)
    (hw : (w : R) = 1 + V * (p * ↑u⁻¹)) : p * ↑u⁻¹ * ↑w⁻¹ = p := by
  have hw' : (w : R) = ↑u⁻¹ := by
    rw [hw]
    calc 1 + V * (p * ↑u⁻¹) = ((u : R) + V * p) * ↑u⁻¹ := by
          rw [add_mul, Units.mul_inv, mul_assoc]
      _ = ↑u⁻¹ := by rw [hu, sub_add_cancel, one_mul]
  have : w = u⁻¹ := Units.ext hw'
  rw [this, inv_inv, mul_assoc, Units.inv_mul, mul_one]

theorem inv_one_add_eq (V D : R) (w : Rˣ) (hw : (w : R) = 1 + V * D) :
    (↑w⁻¹ : R) = 1 - V * (D * ↑w⁻¹) := by
  have : (1 + V * D) * (↑w⁻¹ : R) = 1 := by rw [← hw, Units.mul_inv]
  calc (↑w⁻¹ : R) = (1 + V * D) * ↑w⁻¹ - V * (D * ↑w⁻¹) := by noncomm_ring
    _ = 1 - V * (D * ↑w⁻¹) := by rw [this]

end Ring

section Deriv
variable {𝕜 R : Type*} [NontriviallyNormedField 𝕜] [NormedRing R] [HasSummableGeomSeries R]
  [NormedAlgebra 𝕜 R]

theorem Kc_hasFDerivAt (V D : R) (u v : Rˣ) (hu : (u : R) = 1 + D * V) (hv : (v : R) = 1 + V * D) :
    ∃ Der : R →L[𝕜] R, HasFDerivAt (fun D' => D' * Ring.inverse (1 + V * D')) Der D ∧
      ∀ f, Der f = ↑u⁻¹ * f * ↑v⁻¹ := by
  obtain ⟨Der, h1, h2⟩ := T_hasFDerivAt (𝕜 := 𝕜) (-V) D u v (by rw [hu]; noncomm_ring)
    (by rw [hv]; noncomm_ring)
  have hfun : (fun D' => D' * Ring.inverse (1 - -V * D')) =
      fun D' => D' * Ring.inverse (1 + V * D') := by
    funext D'; rw [neg_mul, sub_neg_eq_add]
  rw [hfun] at h1
  exact ⟨Der, h1, h2⟩

end Deriv

section Flow
variable {k n : Type*} [Fintype k] [Fintype n] [DecidableEq k]

theorem exists_w (A : Matrix k n ℝ) {l : ℝ} (hl : l ≠ 0) (b' : k → ℝ) :
    ∃ w, (A * Aᵀ + l ^ 2 • (1 : Matrix k k ℝ)) *ᵥ w = b' := by
  set G := A * Aᵀ + l ^ 2 • (1 : Matrix k k ℝ)
  have hdet : G.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hc⟩ := exists_mulVec_eq_zero_iff.mpr h0
    have hq : c ⬝ᵥ (G *ᵥ c) = (Aᵀ *ᵥ c) ⬝ᵥ (Aᵀ *ᵥ c) + l ^ 2 * (c ⬝ᵥ c) := by
      simp only [G, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, ← mulVec_mulVec]
      rw [dotProduct_mulVec, ← mulVec_transpose]
    rw [hc, dotProduct_zero] at hq
    have h1 : 0 ≤ (Aᵀ *ᵥ c) ⬝ᵥ (Aᵀ *ᵥ c) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h2 : 0 ≤ c ⬝ᵥ c := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hl2 : 0 < l ^ 2 := by positivity
    have : c ⬝ᵥ c = 0 := by nlinarith
    exact hc0 (dotProduct_self_eq_zero.mp this)
  refine ⟨G⁻¹ *ᵥ b', ?_⟩
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]

theorem ode_speed_bound (A : Matrix k n ℝ) (l B : ℝ) (b' w : k → ℝ)
    (hw : (A * Aᵀ + l ^ 2 • (1 : Matrix k k ℝ)) *ᵥ w = b')
    (hdual : ∀ c : k → ℝ, (c ⬝ᵥ b') ^ 2 ≤ B ^ 2 * ((Aᵀ *ᵥ c) ⬝ᵥ (Aᵀ *ᵥ c) + l ^ 2 * (c ⬝ᵥ c))) :
    (Aᵀ *ᵥ w) ⬝ᵥ (Aᵀ *ᵥ w) + l ^ 2 * (w ⬝ᵥ w) ≤ B ^ 2 := by
  have hq : w ⬝ᵥ b' = (Aᵀ *ᵥ w) ⬝ᵥ (Aᵀ *ᵥ w) + l ^ 2 * (w ⬝ᵥ w) := by
    rw [← hw]
    simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, ← mulVec_mulVec]
    rw [dotProduct_mulVec, ← mulVec_transpose]
  set Q := (Aᵀ *ᵥ w) ⬝ᵥ (Aᵀ *ᵥ w) + l ^ 2 * (w ⬝ᵥ w)
  have hQ0 : 0 ≤ Q := add_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => mul_self_nonneg _))
  have h := hdual w
  rw [hq] at h
  rcases hQ0.eq_or_lt with h0 | hpos
  · rw [← h0]; exact sq_nonneg B
  · have : Q * Q ≤ B ^ 2 * Q := by nlinarith
    exact le_of_mul_le_mul_right (by linarith) hpos

end Flow

end PaperVerify.IM8

#print axioms PaperVerify.IM8.core_endpoint
#print axioms PaperVerify.IM8.inv_one_add_eq
#print axioms PaperVerify.IM8.Kc_hasFDerivAt
#print axioms PaperVerify.IM8.exists_w
#print axioms PaperVerify.IM8.ode_speed_bound
