import PaperVerify.IM8InvChartQ

/-!
# steerlem, step 3: bounds for the columns in a complex neighbourhood of the real sphere (assembly)

**`col_near`**: `u, v, w` orthonormal, the coordinates of `z` and `r₀u` differ by `≤ δ ≤ r₀/100`, `0 < kR ≤ 1/2`,
`k(r₀ + 7δ) ≤ 1`, `Yⱼ = P|_{S²}` a member of an orthonormal basis of `Hl l` ⇒ the column `g_l(z·z)P(z)` (the
extension of `j_l(k|z|)Yⱼ(ẑ)`) satisfies
`|column(z)|²/a_l(R)² ≤ (64/9)(2l+3)((r₀+7δ)/R)^{2l}R^{−3} · ((l+1)³/(4π)) · e^{128 l δ/r₀}`.
This is the bound `|j_l(kr_z)|/a_l(R) ≤ C√(2l+3)(|r_z|/R)^l` of the paper times the angular factor, a polynomial
times `e^{Cld′}`, with `C = 64` and polynomial `(l+1)³`, without unproved hypotheses.
-/

open Complex MvPolynomial
open scoped Real

namespace PaperVerify.IM8

theorem col_near (u v w : Fin 3 → ℝ)
    (hu : ∑ i, u i * u i = 1) (hv : ∑ i, v i * v i = 1) (hw : ∑ i, w i * w i = 1)
    (huv : ∑ i, u i * v i = 0) (huw : ∑ i, u i * w i = 0) (hvw : ∑ i, v i * w i = 0)
    (l : ℕ) {n : ℕ} (Y : Fin n → S2 → ℝ) (hON : ON sigma2 Y)
    (hspan : Submodule.span ℝ (Set.range Y) = Hl l) (j : Fin n)
    (P : MvPolynomial (Fin 3) ℝ) (hP : P.IsHomogeneous l) (hPY : polyFun P = Y j)
    {k R r₀ δ : ℝ} (hk : 0 < k) (hR : 0 < R) (hkR : k * R ≤ 1 / 2) (hr : 0 < r₀) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ r₀ / 100) (hkr : k * (r₀ + 7 * δ) ≤ 1)
    (z : Fin 3 → ℂ) (hz : ∀ i, ‖z i - r₀ * u i‖ ≤ δ) :
    ‖gRad l k (∑ i, z i * z i) * eval z (map Complex.ofRealHom P)‖ ^ 2 / alSq l k R ≤
      64 / 9 * (2 * l + 3) * ((r₀ + 7 * δ) / R) ^ (2 * l) / R ^ 3 *
        ((((l : ℝ) + 1) ^ 3 / (4 * π)) * Real.exp (128 * l * (δ / r₀))) := by
  obtain ⟨ρ, α, β, hzρ, hρ, ha, hb⟩ := inv_chart_quant u v w hu hv hw huv huw hvw hr hδ0 hδ z hz
  have hρn : ‖ρ‖ ≤ r₀ + 7 * δ := by
    have := norm_le_norm_add_norm_sub' ρ (r₀ : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at this; linarith
  have hkρ : ‖(k : ℂ) * ρ‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
    calc k * ‖ρ‖ ≤ k * (r₀ + 7 * δ) := mul_le_mul_of_nonneg_left hρn hk.le
      _ ≤ 1 := hkr
  have h := col_bound u v w hu hv hw huv huw hvw l Y hON hspan j P hP hPY hk hR hkR hkρ (α, β)
  rw [← hzρ] at h
  refine h.trans ?_
  have hA : 0 ≤ 64 / 9 * (2 * (l : ℝ) + 3) := by positivity
  apply mul_le_mul
  · apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hA
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_right hρn hR.le
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have : |α.im| + |β.im| ≤ 64 * (δ / r₀) := by linarith
    have hl : (0 : ℝ) ≤ 2 * l := by positivity
    calc 2 * (l : ℝ) * (|(α, β).1.im| + |(α, β).2.im|) ≤ 2 * l * (64 * (δ / r₀)) :=
          mul_le_mul_of_nonneg_left this hl
      _ = 128 * l * (δ / r₀) := by ring
  · positivity
  · positivity

end PaperVerify.IM8

#print axioms PaperVerify.IM8.col_near
