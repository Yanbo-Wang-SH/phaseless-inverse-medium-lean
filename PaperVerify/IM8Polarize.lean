import Mathlib

/-!
# lem:decay: polarization of boundary directions

At `v` the paper takes `b_± = −v ± R_v f/2` and `b₀ = −v`. The difference of the first derivatives gives
`R_v∂_f`; adding the second derivatives and subtracting twice the middle one gives `(R_v²/2)∂_f²`.
* `seg_in_ball`: `‖v‖ ≤ R`, `‖f‖ = 1`, `τ ∈ [0,1]` ⇒ `‖v + τb_±‖ ≤ R`, `‖v + τb₀‖ ≤ R`;
* `polar_first`: for a linear map `L`, `L b₊ − L b₋ = R · L f`;
* `polar_second`: for a bilinear map `B`, `B(b₊,b₊) + B(b₋,b₋) − 2B(b₀,b₀) = (R²/2) B(f,f)`
  (`B` need not be symmetric);
* **`polar_bounds`**: first and second derivatives along the three lines ≤ `K₁` and `K₂` respectively ⇒
  `R‖Lf‖ ≤ 2K₁`, `(R²/2)‖B(f,f)‖ ≤ 4K₂`.
-/

namespace PaperVerify.IM8

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem seg_in_ball {v f : E} {R τ : ℝ} (hv : ‖v‖ ≤ R) (hf : ‖f‖ = 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (σ : ℝ) (hσ : |σ| ≤ 1) : ‖v + τ • (-v + (σ * R / 2) • f)‖ ≤ R := by
  have hR : 0 ≤ R := (norm_nonneg v).trans hv
  have e : v + τ • (-v + (σ * R / 2) • f) = (1 - τ) • v + (τ * σ * R / 2) • f := by
    rw [smul_add, smul_neg, smul_smul, sub_smul, one_smul]; module
  rw [e]
  calc ‖(1 - τ) • v + (τ * σ * R / 2) • f‖ ≤ ‖(1 - τ) • v‖ + ‖(τ * σ * R / 2) • f‖ := norm_add_le _ _
    _ = (1 - τ) * ‖v‖ + |τ * σ * R / 2| := by
        rw [norm_smul, norm_smul, hf, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
    _ ≤ (1 - τ) * R + τ * R / 2 := by
        have h1 : (1 - τ) * ‖v‖ ≤ (1 - τ) * R := mul_le_mul_of_nonneg_left hv (by linarith)
        have h2 : |τ * σ * R / 2| ≤ τ * R / 2 := by
          rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hτ0, abs_of_nonneg hR, abs_two]
          have : τ * |σ| * R ≤ τ * 1 * R :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ hτ0) hR
          linarith
        linarith
    _ ≤ R := by nlinarith

theorem polar_first (L : E →L[ℝ] F) (v f : E) (R : ℝ) :
    L (-v + (R / 2) • f) - L (-v - (R / 2) • f) = R • L f := by
  simp only [map_add, map_sub, map_neg, map_smul]; module

theorem polar_second (B : E →L[ℝ] E →L[ℝ] F) (v f : E) (R : ℝ) :
    B (-v + (R / 2) • f) (-v + (R / 2) • f) + B (-v - (R / 2) • f) (-v - (R / 2) • f)
      - (2 : ℝ) • B (-v) (-v) = (R ^ 2 / 2) • B f f := by
  simp only [map_add, map_sub, map_neg, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply]
  module

theorem polar_bounds (L : E →L[ℝ] F) (B : E →L[ℝ] E →L[ℝ] F) (v f : E) {R K₁ K₂ : ℝ}
    (h1 : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ‖L (-v + (σ * R / 2) • f)‖ ≤ K₁)
    (h2 : ∀ σ : ℝ, σ = 1 ∨ σ = -1 ∨ σ = 0 →
      ‖B (-v + (σ * R / 2) • f) (-v + (σ * R / 2) • f)‖ ≤ K₂) :
    ‖R • L f‖ ≤ 2 * K₁ ∧ ‖(R ^ 2 / 2) • B f f‖ ≤ 4 * K₂ := by
  have ep : (1 * R / 2) = R / 2 := by ring
  have em : -v + (-1 * R / 2) • f = -v - (R / 2) • f := by
    rw [show (-1 * R / 2) = -(R / 2) by ring, neg_smul]; abel
  have e0 : -v + (0 * R / 2) • f = -v := by simp
  have a1 := h1 1 (Or.inl rfl); have a2 := h1 (-1) (Or.inr rfl)
  have b1 := h2 1 (Or.inl rfl); have b2 := h2 (-1) (Or.inr (Or.inl rfl))
  have b0 := h2 0 (Or.inr (Or.inr rfl))
  rw [ep] at a1 b1; rw [em] at a2 b2; rw [e0] at b0
  constructor
  · rw [← polar_first]
    exact (norm_sub_le _ _).trans (by linarith)
  · rw [← polar_second]
    calc _ ≤ ‖B (-v + (R / 2) • f) (-v + (R / 2) • f) + B (-v - (R / 2) • f) (-v - (R / 2) • f)‖
          + ‖(2 : ℝ) • B (-v) (-v)‖ := norm_sub_le _ _
      _ ≤ (K₂ + K₂) + 2 * K₂ := by
          gcongr
          · exact (norm_add_le _ _).trans (add_le_add b1 b2)
          · rw [norm_smul, Real.norm_two]; linarith
      _ = 4 * K₂ := by ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.seg_in_ball
#print axioms PaperVerify.IM8.polar_second
#print axioms PaperVerify.IM8.polar_bounds
