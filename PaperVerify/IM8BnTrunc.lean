import PaperVerify.IM8BnFour
import PaperVerify.IM8Main

/-!
# Conclusion of step 2 of lem:born-stab: (eq:trunc) for `Ẇ`

`‖v‖_{L²} ≤ Ce^{C₁T} sup_{Γ²}|Ẇ[v]| + C T^{-s}` (`T ≥ T₁`, `v = q₁ − q₂`, `q_j ∈ 𝒦`).
Low frequencies use `bn_mode`, high frequencies the `H^s` bound. The form is the same as in `trunc_Γ`, so
`th_upper_cond` applies directly.
-/

open MeasureTheory Metric Set Filter FourierTransform
open scoped Real ENNReal BoundedContinuousFunction

namespace PaperVerify.IM8

namespace Setup
variable {S : Setup}

theorem KK_sub_apply (q1 q2 : S.KK) (x : E3) : (q1.1 - q2.1) x = q1.1 x - q2.1 x :=
  BoundedContinuousFunction.sub_apply _ _ _

/-- **(eq:trunc) for `Ẇ`**. -/
theorem bn_trunc (X : S.ExtR) : ∃ C C1 T1 : ℝ, 0 ≤ C ∧ 0 < C1 ∧ 0 < T1 ∧ ∀ q1 q2 : S.KK, ∀ F : ℝ, 0 ≤ F →
    (∀ x ∈ S.Γ, ∀ y ∈ S.Γ, ‖S.Wd (q1.1 - q2.1) (embC x) (embC y)‖ ≤ F) → ∀ T, T1 ≤ T →
      hsN 0 (fun x => q1.1 x - q2.1 x) ≤ C * Real.exp (C1 * T) * F + C * T ^ (-S.s) := by
  obtain ⟨R', Ct, hR', hCt, hD', htr⟩ := transfer_d X
  obtain ⟨A, C1, hA, hC1, hmode⟩ := bn_mode (S := S) hR' hD'
  obtain ⟨Bs, hBs, hBd⟩ := hs_bd S
  set V1 := (volume (ball (0 : E3) 1)).toReal
  have hV1 : 0 ≤ V1 := ENNReal.toReal_nonneg
  set a := A * Ct * (Real.sqrt V1 + 1)
  have ha : 0 ≤ a := by positivity
  refine ⟨a + Bs, C1 + 2, 1, by positivity, by positivity, one_pos,
    fun q1 q2 F hF hb T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  set p : E3 → ℂ := fun x => q1.1 x - q2.1 x with hp
  have hpK : ∀ x, x ∉ S.K → (q1.1 - q2.1) x = 0 := fun x hx => by
    rw [KK_sub_apply, q1.2.1.1 x hx, q2.2.1.1 x hx, sub_zero]
  have hFp : (fun x => (q1.1 - q2.1) x) = p := funext fun x => KK_sub_apply q1 q2 x
  set G := A * Real.exp (C1 * T) * (Ct * F) with hG
  have hG0 : 0 ≤ G := by positivity
  have hlow : ∀ ξ : E3, ‖(2 * π) • ξ‖ ≤ T → ‖𝓕 p ξ‖ ≤ G := fun ξ hξ => by
    have h := hmode (q1.1 - q2.1) hpK (Ct * F) T hT (htr _ F hF hb) ξ hξ
    rwa [hFp] at h
  set B : Set E3 := {ξ | ‖(2 * π) • ξ‖ ≤ T}
  have hBm : MeasurableSet B := (isClosed_le (continuous_const_smul _).norm continuous_const).measurableSet
  have hBsub : B ⊆ closedBall 0 T := fun ξ hξ => by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖(2 * π) • ξ‖ = 2 * π * ‖ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h2 : ‖(2 * π) • ξ‖ ≤ T := hξ
    nlinarith [Real.pi_gt_three, norm_nonneg ξ]
  have hvolB : volume B ≤ ENNReal.ofReal (T ^ 3) * volume (ball (0 : E3) 1) := by
    refine (measure_mono hBsub).trans (le_of_eq ?_)
    rw [Measure.addHaar_closedBall _ _ hT0.le, fr3]
  -- bound for `nW s`
  have hns : nW S.s p ≤ ENNReal.ofReal (Bs ^ 2) := by
    obtain ⟨hne, hle⟩ := hBd q1 q2
    rw [← ENNReal.ofReal_toReal hne]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 : 0 ≤ (nW S.s p).toReal := ENNReal.toReal_nonneg
    have := Real.sq_sqrt h0
    have h1 : Real.sqrt (nW S.s p).toReal ≤ Bs := hle
    nlinarith [Real.sqrt_nonneg (nW S.s p).toReal]
  -- split into low and high frequencies
  set f : E3 → ℝ≥0∞ := fun ξ => ENNReal.ofReal (wt ξ ^ (0 : ℝ)) * ‖𝓕 p ξ‖ₑ ^ (2 : ℝ)
  have hf1 : ∫⁻ ξ in B, f ξ ≤ ENNReal.ofReal (G ^ 2) * (ENNReal.ofReal (T ^ 3) * volume (ball (0 : E3) 1)) := by
    calc ∫⁻ ξ in B, f ξ ≤ ∫⁻ _ in B, ENNReal.ofReal (G ^ 2) := setLIntegral_mono' hBm fun ξ hξ => by
          simp only [f, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
          have h1 : ‖𝓕 p ξ‖ₑ ≤ ENNReal.ofReal G := by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hlow ξ hξ)
          calc ‖𝓕 p ξ‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal G ^ (2 : ℝ) := ENNReal.rpow_le_rpow h1 (by norm_num)
            _ = ENNReal.ofReal (G ^ 2) := by
                rw [ENNReal.ofReal_rpow_of_nonneg hG0 (by norm_num), Real.rpow_two]
      _ = ENNReal.ofReal (G ^ 2) * volume B := setLIntegral_const _ _
      _ ≤ _ := by gcongr
  have hf2 : ∫⁻ ξ in Bᶜ, f ξ ≤ ENNReal.ofReal (T ^ (-(2 * S.s))) * nW S.s p := by
    have hs0 : 0 ≤ S.s := by linarith [S.hs]
    calc ∫⁻ ξ in Bᶜ, f ξ ≤ ∫⁻ ξ in Bᶜ, ENNReal.ofReal (T ^ (-(2 * S.s))) *
          (ENNReal.ofReal (wt ξ ^ S.s) * ‖𝓕 p ξ‖ₑ ^ (2 : ℝ)) := setLIntegral_mono' hBm.compl fun ξ hξ => by
          simp only [f, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
          rw [← mul_assoc, ← ENNReal.ofReal_mul (show (0:ℝ) ≤ T ^ (-(2 * S.s)) by positivity)]
          refine le_mul_of_one_le_left zero_le ?_
          rw [ENNReal.one_le_ofReal]
          have hξ' : T < ‖(2 * π) • ξ‖ := lt_of_not_ge hξ
          have hw : T ^ 2 ≤ wt ξ := by unfold wt; nlinarith
          have h3 : (T ^ 2) ^ S.s ≤ wt ξ ^ S.s := Real.rpow_le_rpow (by positivity) hw hs0
          have h4 : (T ^ 2) ^ S.s = T ^ (2 * S.s) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
          rw [h4] at h3
          have h5 : T ^ (-(2 * S.s)) * T ^ (2 * S.s) = 1 := by
            rw [← Real.rpow_add hT0]; simp
          have h6 : 0 ≤ T ^ (-(2 * S.s)) := by positivity
          nlinarith
      _ ≤ ∫⁻ ξ, ENNReal.ofReal (T ^ (-(2 * S.s))) *
          (ENNReal.ofReal (wt ξ ^ S.s) * ‖𝓕 p ξ‖ₑ ^ (2 : ℝ)) := setLIntegral_le_lintegral _ _
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; rfl
  have hn0 : nW 0 p ≤ ENNReal.ofReal (G ^ 2 * (T ^ 3 * V1)) + ENNReal.ofReal (T ^ (-(2 * S.s)) * Bs ^ 2) := by
    have e0 : nW 0 p = ∫⁻ ξ, f ξ := rfl
    rw [e0, ← lintegral_add_compl f hBm]
    refine add_le_add (hf1.trans (le_of_eq ?_)) (hf2.trans ?_)
    · rw [← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := (0 : E3)) (r := 1)).ne,
        ← ENNReal.ofReal_mul (show (0:ℝ) ≤ T ^ 3 by positivity),
        ← ENNReal.ofReal_mul (show (0:ℝ) ≤ G ^ 2 by positivity)]
    · rw [ENNReal.ofReal_mul (show (0:ℝ) ≤ T ^ (-(2 * S.s)) by positivity)]
      gcongr
  have hn0' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hn0
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (show (0:ℝ) ≤ G ^ 2 * (T ^ 3 * V1) by positivity),
    ENNReal.toReal_ofReal (show (0:ℝ) ≤ T ^ (-(2 * S.s)) * Bs ^ 2 by positivity)] at hn0'
  -- take square roots
  have hTs : T ^ (-(2 * S.s)) = (T ^ (-S.s)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; congr 1; push_cast; ring
  have hTp : 0 ≤ T ^ (-S.s) := by positivity
  have hT3 : Real.sqrt (T ^ 3) ≤ Real.exp (2 * T) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, ?_⟩
    have h1 : T ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
    have h2 : T ^ 3 ≤ Real.exp T ^ 3 := pow_le_pow_left₀ hT0.le h1 3
    have h3 : Real.exp T ^ 3 ≤ Real.exp (2 * T) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_; push_cast; nlinarith
    linarith
  set sq := Real.sqrt (T ^ 3 * V1)
  have hsq : sq ≤ Real.exp (2 * T) * Real.sqrt V1 := by
    simp only [sq]; rw [Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right hT3 (Real.sqrt_nonneg _)
  have hsq2 : sq ^ 2 = T ^ 3 * V1 := Real.sq_sqrt (by positivity)
  have hmain : hsN 0 p ≤ G * sq + Bs * T ^ (-S.s) := by
    unfold hsN
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [hTs] at hn0'
    have h7 : 0 ≤ G * sq * (Bs * T ^ (-S.s)) := by positivity
    nlinarith [Real.sqrt_nonneg (T ^ 3 * V1)]
  refine hmain.trans ?_
  have hE1 : Real.exp (C1 * T) * Real.exp (2 * T) = Real.exp ((C1 + 2) * T) := by
    rw [← Real.exp_add]; ring_nf
  have hGs : G * sq ≤ a * Real.exp ((C1 + 2) * T) * F := by
    calc G * sq ≤ G * (Real.exp (2 * T) * Real.sqrt V1) := mul_le_mul_of_nonneg_left hsq hG0
      _ = A * Ct * Real.sqrt V1 * (Real.exp (C1 * T) * Real.exp (2 * T)) * F := by rw [hG]; ring
      _ ≤ a * (Real.exp (C1 * T) * Real.exp (2 * T)) * F := by
          have hle : A * Ct * Real.sqrt V1 ≤ a := by
            show A * Ct * Real.sqrt V1 ≤ A * Ct * (Real.sqrt V1 + 1)
            nlinarith [mul_nonneg hA hCt]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) hF
      _ = _ := by rw [hE1]
  have hE0 : 0 ≤ Real.exp ((C1 + 2) * T) * F := by positivity
  nlinarith [mul_nonneg hBs hE0, mul_nonneg ha hTp]

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.bn_trunc
