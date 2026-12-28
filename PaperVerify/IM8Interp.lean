import Mathlib

/-!
# Interpolation on the Fourier side (Hölder)

Hölder's inequality on the Fourier side is used in the paper at the end of th:upper
(`‖p‖_{H^t} ≤ ‖p‖_{L²}^{1−t/s} ‖p‖_{H^s}^{t/s}`), in lem:size, and in Step 3 of th:sample
(interpolating `H^s` between `H^t` and `H^{2s}`).

The square of the `H^α` norm is `∫ w^α g`, `w = 1 + |ξ|²`, `g = |q̂|²`. Here, for a general measure and
`ℝ≥0∞`-valued functions, we prove
`∫⁻ w^{θa + (1−θ)b} g ≤ (∫⁻ w^a g)^θ (∫⁻ w^b g)^{1−θ}` (`a, b ≥ 0`, `0 < θ < 1`),
using Hölder in lintegral form (`ENNReal.lintegral_mul_le_Lp_mul_Lq`); no integrability condition is needed.
-/

open MeasureTheory
open scoped ENNReal

namespace PaperVerify.IM8

/-- **Weighted interpolation inequality**. -/
theorem interp_lintegral {α : Type*} [MeasurableSpace α] (μ : Measure α) {w g : α → ℝ≥0∞}
    (hw : AEMeasurable w μ) (hg : AEMeasurable g μ) {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∫⁻ x, w x ^ (θ * a + (1 - θ) * b) * g x ∂μ ≤
      (∫⁻ x, w x ^ a * g x ∂μ) ^ θ * (∫⁻ x, w x ^ b * g x ∂μ) ^ (1 - θ) := by
  have hθ1' : 0 < 1 - θ := by linarith
  have hpq : (1 / θ).HolderConjugate (1 / (1 - θ)) :=
    Real.holderConjugate_one_div hθ0 hθ1' (by ring)
  set F : α → ℝ≥0∞ := fun x => (w x ^ a * g x) ^ θ with hF
  set G : α → ℝ≥0∞ := fun x => (w x ^ b * g x) ^ (1 - θ) with hG
  have hFm : AEMeasurable F μ := ((hw.pow_const a).mul hg).pow_const θ
  have hGm : AEMeasurable G μ := ((hw.pow_const b).mul hg).pow_const (1 - θ)
  have hprod : ∀ x, w x ^ (θ * a + (1 - θ) * b) * g x = (F * G) x := by
    intro x
    simp only [hF, hG, Pi.mul_apply]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0.le, ENNReal.mul_rpow_of_nonneg _ _ hθ1'.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
    have hg1 : g x = g x ^ θ * g x ^ (1 - θ) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ hθ0.le hθ1'.le]; simp
    conv_lhs => rw [hg1]
    rw [mul_comm a θ, mul_comm b (1 - θ)]
    ring
  have hFp : ∀ x, F x ^ (1 / θ) = w x ^ a * g x := by
    intro x
    simp only [hF]
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hθ0.ne', ENNReal.rpow_one]
  have hGq : ∀ x, G x ^ (1 / (1 - θ)) = w x ^ b * g x := by
    intro x
    simp only [hG]
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hθ1'.ne', ENNReal.rpow_one]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hFm hGm
  simp only [hFp, hGq, one_div_one_div] at h
  calc ∫⁻ x, w x ^ (θ * a + (1 - θ) * b) * g x ∂μ = ∫⁻ x, (F * G) x ∂μ := by
        congr 1; funext x; exact hprod x
    _ ≤ _ := h

/-- First use (end of th:upper): `‖·‖²_{H^t} ≤ (‖·‖²_{L²})^{1−t/s} (‖·‖²_{H^s})^{t/s}`. -/
theorem interp_Ht {α : Type*} [MeasurableSpace α] (μ : Measure α) {w g : α → ℝ≥0∞}
    (hw : AEMeasurable w μ) (hg : AEMeasurable g μ) {t s : ℝ} (ht : 0 < t) (hts : t < s) :
    ∫⁻ x, w x ^ t * g x ∂μ ≤
      (∫⁻ x, g x ∂μ) ^ (1 - t / s) * (∫⁻ x, w x ^ s * g x ∂μ) ^ (t / s) := by
  have hs : 0 < s := ht.trans hts
  have h := interp_lintegral μ hw hg (a := 0) (b := s) (θ := 1 - t / s) le_rfl hs.le
    (by rw [sub_pos, div_lt_one hs]; exact hts) (by have : 0 < t / s := div_pos ht hs; linarith)
  have e : (1 - t / s) * 0 + (1 - (1 - t / s)) * s = t := by field_simp; ring
  rw [e, sub_sub_cancel] at h
  simpa using h

/-- Second use (lem:size, Step 3 of th:sample):
`‖·‖²_{H^s} ≤ (‖·‖²_{H^t})^{s/(2s−t)} (‖·‖²_{H^{2s}})^{(s−t)/(2s−t)}`. -/
theorem interp_Hs_mid {α : Type*} [MeasurableSpace α] (μ : Measure α) {w g : α → ℝ≥0∞}
    (hw : AEMeasurable w μ) (hg : AEMeasurable g μ) {t s : ℝ} (ht : 0 ≤ t) (hts : t < s) :
    ∫⁻ x, w x ^ s * g x ∂μ ≤
      (∫⁻ x, w x ^ t * g x ∂μ) ^ (s / (2 * s - t)) *
        (∫⁻ x, w x ^ (2 * s) * g x ∂μ) ^ ((s - t) / (2 * s - t)) := by
  have hs : 0 < s := lt_of_le_of_lt ht hts
  have hd : 0 < 2 * s - t := by linarith
  have h := interp_lintegral μ hw hg (a := t) (b := 2 * s) (θ := s / (2 * s - t)) ht
    (by positivity) (div_pos hs hd) (by rw [div_lt_one hd]; linarith)
  have hd' : 2 * s - t ≠ 0 := hd.ne'
  have e1 : s / (2 * s - t) * t + (1 - s / (2 * s - t)) * (2 * s) = s := by
    rw [div_mul_eq_mul_div, one_sub_div hd', div_mul_eq_mul_div, ← add_div, div_eq_iff hd']
    ring
  have e2 : 1 - s / (2 * s - t) = (s - t) / (2 * s - t) := by
    rw [one_sub_div hd']; ring_nf
  rw [e1, e2] at h
  exact h

end PaperVerify.IM8

#print axioms PaperVerify.IM8.interp_lintegral
#print axioms PaperVerify.IM8.interp_Ht
#print axioms PaperVerify.IM8.interp_Hs_mid
