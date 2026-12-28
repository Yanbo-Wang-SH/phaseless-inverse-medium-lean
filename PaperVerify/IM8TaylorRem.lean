import Mathlib

/-!
# Cauchy coefficient bounds and Taylor remainder (used in lem:inner, Step 3, lem:trace and elsewhere)

`f` is holomorphic on `B(0,R)` and continuous on the closure, `|f| ≤ M` on the circle `|z| = R`.
Write `p = cauchyPowerSeries f 0 R`.
* `cauchy_coeff_le`: `‖p n‖ ≤ M R^{−n}` (Cauchy estimate).
* **`taylor_rem`**: for `|t| ≤ r < R`, `|f(t) − Σ_{n<K} p n (t,…,t)| ≤ M(r/R)^K/(1 − r/R)`,
  which is the remainder bound `CE₁₃(r′/σ)^{⌊N/2⌋+1}` of the paper, obtained from the bound `CE₁₃` for the
  supremum on `|t| = σ` (with an additional factor `1/(1−r′/σ) ≤ 2`).
-/

open Complex Metric
open scoped NNReal Real

namespace PaperVerify.IM8

theorem cauchy_coeff_le {f : ℂ → ℂ} {R : ℝ≥0} {M : ℝ} (hR : 0 < R)
    (hfc : ContinuousOn f (sphere (0 : ℂ) R)) (hM : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ M) (n : ℕ) :
    ‖cauchyPowerSeries f 0 R n‖ ≤ M * (R : ℝ)⁻¹ ^ n := by
  refine (norm_cauchyPowerSeries_le f 0 R n).trans ?_
  have hRr : (0 : ℝ) < R := hR
  have hcont : Continuous fun θ : ℝ => ‖f (circleMap 0 R θ)‖ :=
    (hfc.comp_continuous (continuous_circleMap 0 R)
      (fun θ => circleMap_mem_sphere 0 hRr.le θ)).norm
  have hint : ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap 0 R θ)‖ ≤ ∫ θ in (0 : ℝ)..2 * π, M :=
    intervalIntegral.integral_mono_on (by positivity) (hcont.intervalIntegrable _ _)
      intervalIntegrable_const (fun θ _ => hM _ (circleMap_mem_sphere 0 hRr.le θ))
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
  have h2 : (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap 0 R θ)‖ ≤ M := by
    calc (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap 0 R θ)‖ ≤ (2 * π)⁻¹ * (2 * π * M) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = M := by field_simp
  rw [abs_of_pos hRr]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

theorem taylor_rem {f : ℂ → ℂ} {R : ℝ≥0} {M r : ℝ} (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (ball 0 R)) (hM : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ M)
    (hr0 : 0 ≤ r) (hrR : r < R) (K : ℕ) {t : ℂ} (ht : ‖t‖ ≤ r) :
    ‖f t - ∑ n ∈ Finset.range K, cauchyPowerSeries f 0 R n (fun _ => t)‖ ≤
      M * (r / R) ^ K / (1 - r / R) := by
  have hRr : (0 : ℝ) < R := hR
  have hps := hf.hasFPowerSeriesOnBall hR
  have hfc : ContinuousOn f (sphere (0 : ℂ) R) :=
    hf.continuousOn.mono (sphere_subset_closedBall.trans (closure_ball (0 : ℂ) hRr.ne').ge)
  have hM0 : 0 ≤ M := by
    have hz : ((R : ℝ) : ℂ) ∈ sphere (0 : ℂ) R := by
      simp [abs_of_pos hRr]
    exact (norm_nonneg _).trans (hM _ hz)
  have htb : t ∈ Metric.eball (0 : ℂ) R := by
    rw [Metric.eball_coe, mem_ball_zero_iff]
    exact lt_of_le_of_lt ht hrR
  have hsum := hps.hasSum htb
  rw [zero_add] at hsum
  have htail := (hasSum_nat_add_iff' K).mpr hsum
  set ρ := r / R with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg hr0 hRr.le
  have hρ1 : ρ < 1 := (div_lt_one hRr).mpr hrR
  have hg : HasSum (fun n : ℕ => M * ρ ^ K * ρ ^ n) (M * ρ ^ K / (1 - ρ)) := by
    have := (hasSum_geometric_of_lt_one hρ0 hρ1).mul_left (M * ρ ^ K)
    simpa [div_eq_mul_inv] using this
  refine htail.norm_le_of_bounded hg (fun n => ?_)
  have h1 := ContinuousMultilinearMap.le_opNorm (cauchyPowerSeries f 0 R (n + K)) (fun _ => t)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  have h2 := cauchy_coeff_le hR hfc hM (n + K)
  have h3 : ‖t‖ ^ (n + K) ≤ r ^ (n + K) := pow_le_pow_left₀ (norm_nonneg _) ht _
  calc ‖cauchyPowerSeries f 0 R (n + K) (fun _ => t)‖
      ≤ ‖cauchyPowerSeries f 0 R (n + K)‖ * ‖t‖ ^ (n + K) := h1
    _ ≤ (M * (R : ℝ)⁻¹ ^ (n + K)) * r ^ (n + K) :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
    _ = M * ρ ^ K * ρ ^ n := by
        rw [hρ, div_eq_mul_inv, pow_add, pow_add]; simp only [mul_pow]; ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.cauchy_coeff_le
#print axioms PaperVerify.IM8.taylor_rem
