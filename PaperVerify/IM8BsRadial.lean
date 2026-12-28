import PaperVerify.IM8BsSharp

/-!
# (b:radial): two-sided estimates and ratios for `α_l(ρ)²` (with the constants of the paper)

`α_l(ρ)² = ∫₀^ρ j_l(kr)² r² dr` (in Lean: `aSq l k ρ`).
* `aSq_sharp`: `κρ ≤ 1/2` ⇒ `(25/36)Q ≤ α_l(ρ)² ≤ Q`, `Q = κ^{2l}ρ^{2l+3}/((2l+1)‼²(2l+3))`
  (the first formula of (b:radial), squared);
* `aSq_ratio_sharp`: `0 ≤ ρ₁ ≤ ρ₂`, `κρ₂ ≤ 1/2` ⇒ `α_l(ρ₁)² ≤ (36/25)(ρ₁/ρ₂)^{2l+3} α_l(ρ₂)²`
  (the second formula of (b:radial), squared).
-/

open Set intervalIntegral Nat

namespace PaperVerify.IM8

theorem aSq_sharp (l : ℕ) {κ D : ℝ} (hκ : 0 ≤ κ) (hD : 0 ≤ D) (hκD : κ * D ≤ 1 / 2) :
    25 / 36 * (κ ^ (2 * l) * D ^ (2 * l + 3) / (((2 * l + 1)‼ : ℝ) ^ 2 * (2 * l + 3))) ≤ aSq l κ D ∧
      aSq l κ D ≤ κ ^ (2 * l) * D ^ (2 * l + 3) / (((2 * l + 1)‼ : ℝ) ^ 2 * (2 * l + 3)) := by
  set c := ((2 * l + 1)‼ : ℝ) with hcdef
  have hc : 0 < c := by rw [hcdef]; exact_mod_cast Nat.doubleFactorial_pos _
  have hmain : ∫ t in (0 : ℝ)..D, (κ * t) ^ (2 * l) / c ^ 2 * t ^ 2 =
      κ ^ (2 * l) * D ^ (2 * l + 3) / (c ^ 2 * (2 * l + 3)) := by
    have e : (fun t : ℝ => (κ * t) ^ (2 * l) / c ^ 2 * t ^ 2) =
        fun t => κ ^ (2 * l) / c ^ 2 * t ^ (2 * l + 2) := by
      funext t; rw [mul_pow, pow_add]; ring
    rw [e, intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    field_simp
    ring
  have hpt : ∀ t ∈ Icc (0 : ℝ) D,
      25 / 36 * ((κ * t) ^ (2 * l) / c ^ 2 * t ^ 2) ≤ sbj l (κ * t) ^ 2 * t ^ 2 ∧
      sbj l (κ * t) ^ 2 * t ^ 2 ≤ 1 * ((κ * t) ^ (2 * l) / c ^ 2 * t ^ 2) := by
    intro t ht
    have hx0 : 0 ≤ κ * t := mul_nonneg hκ ht.1
    have hx : κ * t ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left ht.2 hκ) hκD
    obtain ⟨h1, h2⟩ := sbj_sharp l hx0 hx
    rw [← hcdef] at h1 h2
    have hb : 0 ≤ (κ * t) ^ l / c := by positivity
    have hsq1 : (5 / 6 * ((κ * t) ^ l / c)) ^ 2 ≤ sbj l (κ * t) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hsq2 : sbj l (κ * t) ^ 2 ≤ ((κ * t) ^ l / c) ^ 2 := by
      have : 0 ≤ sbj l (κ * t) := le_trans (by positivity) h1
      exact pow_le_pow_left₀ this h2 2
    have e1 : (5 / 6 * ((κ * t) ^ l / c)) ^ 2 = 25 / 36 * ((κ * t) ^ (2 * l) / c ^ 2) := by ring
    have e2 : ((κ * t) ^ l / c) ^ 2 = 1 * ((κ * t) ^ (2 * l) / c ^ 2) := by ring
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    constructor
    · rw [e1] at hsq1
      calc 25 / 36 * ((κ * t) ^ (2 * l) / c ^ 2 * t ^ 2) = 25 / 36 * ((κ * t) ^ (2 * l) / c ^ 2) * t ^ 2 := by
            ring
        _ ≤ sbj l (κ * t) ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right hsq1 ht2
    · rw [e2] at hsq2
      calc sbj l (κ * t) ^ 2 * t ^ 2 ≤ 1 * ((κ * t) ^ (2 * l) / c ^ 2) * t ^ 2 :=
            mul_le_mul_of_nonneg_right hsq2 ht2
        _ = 1 * ((κ * t) ^ (2 * l) / c ^ 2 * t ^ 2) := by ring
  have hcont : ContinuousOn (fun t => sbj l (κ * t) ^ 2 * t ^ 2) (uIcc 0 D) := by
    rw [uIcc_of_le hD]
    have : ContinuousOn (fun t => sbj l (κ * t)) (Icc 0 D) := by
      refine (sbj_continuousOn l).comp (continuous_const.mul continuous_id).continuousOn ?_
      intro t ht
      have hx0 : 0 ≤ κ * t := mul_nonneg hκ ht.1
      have hx : κ * t ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left ht.2 hκ) hκD
      exact ⟨by linarith, by linarith⟩
    exact (this.pow 2).mul (continuous_pow 2).continuousOn
  have hI : IntervalIntegrable (fun t => sbj l (κ * t) ^ 2 * t ^ 2) MeasureTheory.volume 0 D :=
    hcont.intervalIntegrable
  have hM : ∀ a : ℝ, IntervalIntegrable (fun t => a * ((κ * t) ^ (2 * l) / c ^ 2 * t ^ 2))
      MeasureTheory.volume 0 D := fun a => (by fun_prop : Continuous fun t : ℝ =>
        a * ((κ * t) ^ (2 * l) / c ^ 2 * t ^ 2)).intervalIntegrable _ _
  constructor
  · have := integral_mono_on hD (hM (25 / 36)) hI fun t ht => (hpt t ht).1
    rw [intervalIntegral.integral_const_mul, hmain] at this
    exact this
  · have := integral_mono_on hD hI (hM 1) fun t ht => (hpt t ht).2
    rw [intervalIntegral.integral_const_mul, hmain, one_mul] at this
    exact this

theorem aSq_ratio_sharp (l : ℕ) {κ ρ1 ρ2 : ℝ} (hκ : 0 ≤ κ) (h1 : 0 ≤ ρ1) (h12 : ρ1 ≤ ρ2)
    (hκ2 : κ * ρ2 ≤ 1 / 2) (hρ2 : 0 < ρ2) :
    aSq l κ ρ1 ≤ 36 / 25 * (ρ1 / ρ2) ^ (2 * l + 3) * aSq l κ ρ2 := by
  have hκ1 : κ * ρ1 ≤ 1 / 2 := (mul_le_mul_of_nonneg_left h12 hκ).trans hκ2
  have u1 := (aSq_sharp l hκ h1 hκ1).2
  have u2 := (aSq_sharp l hκ hρ2.le hκ2).1
  have hc : (0 : ℝ) < ((2 * l + 1)‼ : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  set c := ((2 * l + 1)‼ : ℝ)
  set Q2 := κ ^ (2 * l) * ρ2 ^ (2 * l + 3) / (c ^ 2 * (2 * l + 3))
  have hQ : κ ^ (2 * l) * ρ1 ^ (2 * l + 3) / (c ^ 2 * (2 * l + 3)) = (ρ1 / ρ2) ^ (2 * l + 3) * Q2 := by
    simp only [Q2]; rw [div_pow]; field_simp
  rw [hQ] at u1
  have hr : 0 ≤ (ρ1 / ρ2) ^ (2 * l + 3) := by positivity
  calc aSq l κ ρ1 ≤ (ρ1 / ρ2) ^ (2 * l + 3) * Q2 := u1
    _ = 36 / 25 * (ρ1 / ρ2) ^ (2 * l + 3) * (25 / 36 * Q2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left u2 (by positivity)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.aSq_sharp
#print axioms PaperVerify.IM8.aSq_ratio_sharp
