import PaperVerify.IM8FmHarm
import PaperVerify.IM8RadialNorm
import PaperVerify.IM8E3

/-!
# Finite model 2: the orthonormal columns `H`, `H_b` of regular waves

`wav k l p x = j_l(k|x|)p(x/|x|)`; `hfun k D (l,i) = 1_{B_D}·a_l(D)^{-1}·wav k l p_{l,i}`, `a_l(D)² = alSq l k D`.
* `wav_int`: `∫_{B_D} wav·wav = ∫₀^D j_lj_m t²dt · ∫_{S²} pq`;
* **`hv_orthonormal`**: `hfun k D` is orthonormal in `L²(B_R)` (`0 < D ≤ R`, `kD ≤ 1/2`). `D = R` gives `H`, and
  `D = b` gives `H_b` extended by zero.
-/

open MeasureTheory Metric Set
open PaperVerify.IM3 PaperVerify.PDE

namespace PaperVerify.IM8

noncomputable def wav (k : ℝ) (l : ℕ) (p : E3 → ℝ) (x : E3) : ℝ := sbj l (k * ‖x‖) * p (‖x‖⁻¹ • x)

theorem wav_meas (k : ℝ) (l : ℕ) {p : E3 → ℝ} (hp : Continuous p) : Measurable (wav k l p) := by
  have h1 : Measurable fun x : E3 => sbj l (k * ‖x‖) :=
    ((sbj_continuous l).comp (continuous_const.mul continuous_norm)).measurable
  have h2 : Measurable fun x : E3 => ‖x‖⁻¹ • x := measurable_norm.inv.smul measurable_id
  exact h1.mul (hp.measurable.comp h2)

theorem wav_polar (k : ℝ) (l : ℕ) (p : E3 → ℝ) {r : ℝ} (hr : 0 < r) (η : S2) :
    wav k l p (r • (η : E3)) = sbj l (k * r) * res p η := by
  have h1 : ‖r • (η : E3)‖ = r := by rw [norm_smul, norm_S2, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  rw [wav, h1, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]; rfl

theorem wav_bd (k : ℝ) (l : ℕ) {p : E3 → ℝ} (hp : Continuous p) (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ ball (0 : E3) D, |wav k l p x| ≤ C := by
  have c1 : Continuous fun x : E3 => sbj l (k * ‖x‖) :=
    (sbj_continuous l).comp (continuous_const.mul continuous_norm)
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : E3) D).exists_bound_of_continuousOn c1.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E3) 1).exists_bound_of_continuousOn hp.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  refine ⟨|A| * B, by positivity, fun x hx => ?_⟩
  rw [wav, abs_mul]
  have h1 := hA x (ball_subset_closedBall hx)
  have h2 : ‖x‖⁻¹ • x ∈ closedBall (0 : E3) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have h3 := hB _ h2
  rw [Real.norm_eq_abs] at h1 h3
  exact mul_le_mul (h1.trans (le_abs_self A)) h3 (abs_nonneg _) (abs_nonneg _)

theorem wav_int {k D : ℝ} (hD : 0 < D) {l m : ℕ} {p q : E3 → ℝ} (hp : Continuous p) (hq : Continuous q) :
    ∫ x in ball (0 : E3) D, wav k l p x * wav k m q x =
      (∫ t in (0 : ℝ)..D, sbj l (k * t) * sbj m (k * t) * t ^ 2) * ∫ η, res p η * res q η ∂sigma2 := by
  set f : E3 → ℝ := (ball (0 : E3) D).indicator fun x => wav k l p x * wav k m q x with hf
  have hfi : Integrable f := by
    rw [hf, integrable_indicator_iff measurableSet_ball]
    obtain ⟨A, hA0, hA⟩ := wav_bd k l hp D
    obtain ⟨B, hB0, hB⟩ := wav_bd k m hq D
    refine Measure.integrableOn_of_bounded (M := A * B) measure_ball_lt_top.ne
      ((wav_meas k l hp).mul (wav_meas k m hq)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hA x hx) (hB x hx) (abs_nonneg _) hA0
  obtain ⟨-, h2⟩ := polar_integral (μ := (volume : Measure E3)) hfi
  have h3 : ∀ η : S2, radInt f (η : E3) =
      (∫ t in (0 : ℝ)..D, sbj l (k * t) * sbj m (k * t) * t ^ 2) * (res p η * res q η) := by
    intro η
    rw [radInt, intervalIntegral.integral_of_le hD.le, ← integral_mul_const, integral_Ioc_eq_integral_Ioo]
    have h4 : ∀ r ∈ Ioi (0 : ℝ), r ^ (Module.finrank ℝ E3 - 1) * f (r • (η : E3)) =
        (Iio D).indicator (fun t => sbj l (k * t) * sbj m (k * t) * t ^ 2 * (res p η * res q η)) r := by
      intro r hr
      have hr' : (0 : ℝ) < r := hr
      have h1 : ‖r • (η : E3)‖ = r := by rw [norm_smul, norm_S2, mul_one, Real.norm_eq_abs, abs_of_pos hr']
      have hfr : Module.finrank ℝ E3 - 1 = 2 := by simp
      rw [hfr, hf]
      by_cases hrD : r < D
      · rw [indicator_of_mem (by rw [mem_ball_zero_iff, h1]; exact hrD), indicator_of_mem (show r ∈ Iio D from hrD),
          wav_polar k l p hr', wav_polar k m q hr']
        ring
      · rw [indicator_of_notMem (by rw [mem_ball_zero_iff, h1]; exact hrD),
          indicator_of_notMem (show r ∉ Iio D from hrD), mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi h4, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
  rw [← integral_indicator measurableSet_ball, ← hf, h2]
  change ∫ η : S2, radInt f (η : E3) ∂sigma2 = _
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall h3)

theorem alSq_pos (l : ℕ) {k D : ℝ} (hk : 0 < k) (hD : 0 < D) (hkD : k * D ≤ 1 / 2) : 0 < alSq l k D := by
  refine lt_of_lt_of_le ?_ (al_bounds l hk hD hkD).1
  have : (0 : ℝ) < (Nat.doubleFactorial (2 * l + 1) : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  positivity

variable {n : ℕ}

/-- The columns of `H` (`D = R`) and `H_b` (`D = b`). -/
noncomputable def hfun (k D : ℝ) (a : WI n) : E3 → ℝ :=
  (ball (0 : E3) D).indicator fun x => (Real.sqrt (alSq a.1 k D))⁻¹ * wav k a.1 (ph a.1 a.2) x

theorem ph_cont (l : ℕ) (i : Fin (dl l)) : Continuous (ph l i) := (ph_SH l i).1.1.continuous

theorem hfun_meas (k D : ℝ) (a : WI n) : Measurable (hfun k D a) :=
  ((wav_meas k a.1 (ph_cont _ _)).const_mul _).indicator measurableSet_ball

theorem hfun_bd (k D : ℝ) (a : WI n) : ∃ C : ℝ, ∀ x, |hfun k D a x| ≤ C := by
  obtain ⟨A, hA0, hA⟩ := wav_bd k a.1 (ph_cont a.1 a.2) D
  refine ⟨|(Real.sqrt (alSq a.1 k D))⁻¹| * A, fun x => ?_⟩
  rw [hfun]
  by_cases hx : x ∈ ball (0 : E3) D
  · rw [indicator_of_mem hx, abs_mul]; gcongr; exact hA x hx
  · rw [indicator_of_notMem hx, abs_zero]; positivity

theorem hfun_int {k D : ℝ} (hk : 0 < k) (hD : 0 < D) (hkD : k * D ≤ 1 / 2) (a b : WI n) :
    ∫ x in ball (0 : E3) D, hfun k D a x * hfun k D b x = if a = b then 1 else 0 := by
  have h1 : ∫ x in ball (0 : E3) D, hfun k D a x * hfun k D b x =
      (Real.sqrt (alSq a.1 k D))⁻¹ * (Real.sqrt (alSq b.1 k D))⁻¹ *
        ∫ x in ball (0 : E3) D, wav k a.1 (ph a.1 a.2) x * wav k b.1 (ph b.1 b.2) x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    simp only [hfun, indicator_of_mem hx]; ring
  rw [h1, wav_int hD (ph_cont _ _) (ph_cont _ _), ph_ON']
  by_cases hab : a = b
  · subst hab
    have h2 : ∫ t in (0 : ℝ)..D, sbj a.1 (k * t) * sbj a.1 (k * t) * t ^ 2 = alSq a.1 k D := by
      rw [alSq]; congr 1; funext t; ring
    have h3 := alSq_pos a.1 hk hD hkD
    have h4 := Real.mul_self_sqrt h3.le
    have h5 : Real.sqrt (alSq a.1 k D) ≠ 0 := (Real.sqrt_pos.mpr h3).ne'
    rw [h2, ite_eq_left rfl, mul_one]
    nth_rewrite 3 [← h4]
    field_simp
  · rw [ite_eq_right hab, mul_zero, mul_zero]

/-- The space `L²(B_R)` of the paper. -/
noncomputable abbrev XR (R : ℝ) := Lp ℂ 2 ((volume : Measure E3).restrict (ball 0 R))

theorem bd_memLp (R : ℝ) {f : E3 → ℝ} (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    MemLp (fun x => (f x : ℂ)) 2 ((volume : Measure E3).restrict (ball 0 R)) := by
  obtain ⟨C, hC⟩ := hb
  haveI : IsFiniteMeasure ((volume : Measure E3).restrict (ball 0 R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact MemLp.of_bound (Complex.measurable_ofReal.comp hf).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by rw [Complex.norm_real]; exact hC x)

noncomputable def hv (k D R : ℝ) (a : WI n) : XR R := (bd_memLp R (hfun_meas k D a) (hfun_bd k D a)).toLp _

theorem hv_ae (k D R : ℝ) (a : WI n) :
    (hv k D R a : E3 → ℂ) =ᵐ[(volume : Measure E3).restrict (ball 0 R)] fun x => (hfun k D a x : ℂ) :=
  MemLp.coeFn_toLp _

theorem hv_orthonormal {k D R : ℝ} (hk : 0 < k) (hD : 0 < D) (hDR : D ≤ R) (hkD : k * D ≤ 1 / 2) :
    Orthonormal ℂ (hv (n := n) k D R) := by
  rw [orthonormal_iff_ite]
  intro a b
  rw [L2.inner_def]
  have h1 : ∫ x, inner ℂ ((hv k D R a : E3 → ℂ) x) ((hv k D R b : E3 → ℂ) x) ∂((volume : Measure E3).restrict (ball 0 R)) =
      ∫ x in ball (0 : E3) R, ((hfun k D a x * hfun k D b x : ℝ) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [hv_ae k D R a, hv_ae k D R b] with x ha hb
    rw [ha, hb, RCLike.inner_apply, Complex.conj_ofReal]; push_cast; ring
  have h2 : ∫ x in ball (0 : E3) R, hfun k D a x * hfun k D b x = ∫ x in ball (0 : E3) D, hfun k D a x * hfun k D b x := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_ball (ball_subset_ball hDR) fun x hx => ?_
    rw [hfun, indicator_of_notMem hx.2, zero_mul]
  rw [h1, integral_complex_ofReal, h2, hfun_int hk hD hkD]
  split_ifs <;> simp

end PaperVerify.IM8

#print axioms PaperVerify.IM8.wav_int
#print axioms PaperVerify.IM8.hv_orthonormal
