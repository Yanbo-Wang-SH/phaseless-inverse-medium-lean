import PaperVerify.IM8DcTail
import PaperVerify.IM8TrFinal

/-!
# The transmission tail (conclusion): **`tail_dual`**
-/

open MeasureTheory Metric Set
open PaperVerify.IM3 PaperVerify.PDE

namespace PaperVerify.IM8

/-- The `L²` norm of a function on the ball is controlled by bounds on spheres. -/
theorem ball_L2 {b R A : ℝ} (hb : 0 < b) (hbR : b ≤ R) (hA : 0 ≤ A) {e : E3 → ℝ} (hem : Measurable e) (heb : ∃ C : ℝ, ∀ z ∈ ball (0 : E3) b, |e z| ≤ C)
    (hS : ∀ r : ℝ, 0 < r → r < b → ∫ η : S2, e (r • (η : E3)) ^ 2 ∂sigma2 ≤ A) :
    ∃ E : XR R, (E : E3 → ℂ) =ᵐ[muR R] (fun z => (((ball (0 : E3) b).indicator e z : ℝ) : ℂ)) ∧ ‖E‖ ^ 2 ≤ b ^ 3 * A := by
  obtain ⟨C, hC⟩ := heb
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 (mem_ball_self hb))
  have hiM : Measurable ((ball (0 : E3) b).indicator e) := hem.indicator measurableSet_ball
  have hib : ∀ z, |(ball (0 : E3) b).indicator e z| ≤ C := fun z => by
    by_cases hz : z ∈ ball (0 : E3) b
    · rw [indicator_of_mem hz]; exact hC z hz
    · rw [indicator_of_notMem hz, abs_zero]; exact hC0
  have hm := bd_memLp R hiM ⟨C, hib⟩
  refine ⟨hm.toLp _, MemLp.coeFn_toLp hm, ?_⟩
  obtain ⟨E, hE⟩ : ∃ E : XR R, E = hm.toLp _ := ⟨_, rfl⟩
  have hEae : (E : E3 → ℂ) =ᵐ[muR R] (fun z => (((ball (0 : E3) b).indicator e z : ℝ) : ℂ)) := by rw [hE]; exact MemLp.coeFn_toLp hm
  rw [← hE]
  obtain ⟨g, hg⟩ : ∃ g : E3 → ℂ, g = fun z => (((ball (0 : E3) b).indicator (fun z => e z ^ 2) z : ℝ) : ℂ) := ⟨_, rfl⟩
  have hgi : Integrable g := by
    rw [hg]
    have hI : Integrable ((ball (0 : E3) b).indicator (fun z => e z ^ 2)) := by
      rw [integrable_indicator_iff measurableSet_ball]
      refine Measure.integrableOn_of_bounded (M := C ^ 2) measure_ball_lt_top.ne (hem.pow_const 2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      rw [Real.norm_eq_abs, abs_pow]; have := hC z hz; gcongr
    exact hI.ofReal
  have h1 : (‖E‖ ^ 2 : ℝ) = ‖∫ z, g z‖ := by
    have h2 : inner ℂ E E = ∫ z, g z := by
      rw [L2.inner_def]
      have h3 : ∫ z, g z = ∫ z, g z ∂(muR R) := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
        have : z ∉ ball (0 : E3) b := fun h => hz (ball_subset_ball hbR h)
        rw [hg]; (try simp only []); rw [indicator_of_notMem this]; simp
      rw [h3]
      refine integral_congr_ae ?_
      filter_upwards [hEae] with z hz
      rw [hz, RCLike.inner_apply, Complex.conj_ofReal, hg]
      by_cases h : z ∈ ball (0 : E3) b
      · simp only [indicator_of_mem h]; push_cast; ring
      · simp only [indicator_of_notMem h]; simp
    rw [← h2, inner_self_eq_norm_sq_to_K]
    rw [norm_pow]; congr 1
    exact ((RCLike.norm_ofReal (K := ℂ) ‖E‖).trans (abs_of_nonneg (norm_nonneg _))).symm
  rw [h1, (polar_c hgi).2, nu_int (fun r => ∫ η : S2, g (r • (η : E3)) ∂sigma2)]
  have hb3 : ∫ r in Ioi (0 : ℝ), (Iio b).indicator (fun _ => b ^ 2 * A) r = b ^ 3 * A := by
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hb.le]; ring
  rw [← hb3]
  refine norm_integral_le_of_norm_le ?_ ?_
  · rw [← IntegrableOn, IntegrableOn, integrable_indicator_iff measurableSet_Iio]
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]
    exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : (0 : ℝ) < r := hr
    have hn : ∀ η : S2, ‖r • (η : E3)‖ = r := fun η => by rw [norm_smul, norm_S2, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
    by_cases hrb : r < b
    · rw [indicator_of_mem (show r ∈ Iio b from hrb)]
      have h2 : ∫ η : S2, g (r • (η : E3)) ∂sigma2 = ((∫ η : S2, e (r • (η : E3)) ^ 2 ∂sigma2 : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
        simp only [hg]; rw [indicator_of_mem (by rw [mem_ball_zero_iff, hn]; exact hrb)]
      rw [h2, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ r ^ 2),
        abs_of_nonneg (integral_nonneg fun η => sq_nonneg _)]
      have := hS r hr0 hrb
      have h0 : 0 ≤ ∫ η : S2, e (r • (η : E3)) ^ 2 ∂sigma2 := integral_nonneg fun η => sq_nonneg _
      gcongr
    · rw [indicator_of_notMem (show r ∉ Iio b from hrb)]
      have h2 : ∫ η : S2, g (r • (η : E3)) ∂sigma2 = 0 := by
        rw [← integral_zero S2 ℂ (μ := sigma2)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
        simp only [hg]; rw [indicator_of_notMem (by rw [mem_ball_zero_iff, hn]; exact hrb)]; simp
      rw [h2, mul_zero, norm_zero]

theorem kk_meas (k : ℝ) (w : E3) : Measurable fun z => kk k w z := by
  unfold kk
  exact (Real.continuous_cos.measurable.comp ((continuous_const.dist continuous_id).measurable.const_mul k)).div
    ((continuous_const.dist continuous_id).measurable.const_mul _)

namespace FM

/-- **The tail (dual form)**. -/
theorem tail_dual (F : FM) (hbR : F.b ≤ F.R / 100) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (ψ : XR F.R), SupB F.b F.R ψ → (∀ a : WI n, pair (muR F.R) (F.hb' n a) ψ = 0) →
    ∀ w : E3, F.R / 2 ≤ ‖w‖ → ‖w‖ ≤ F.R → ‖pair (muR F.R) (Vz F.k F.R w) ψ‖ ≤ C * (1 / 4) ^ n * ‖ψ‖ := by
  have hR := F.hR
  have hb := F.hb
  have hk := F.hk
  obtain ⟨C, hC, H⟩ := kk_poly (k := F.k) (R := F.R) hk.le hR
  have hpi := Real.pi_pos
  refine ⟨Real.sqrt (F.b ^ 3 * (4 * Real.pi * C ^ 2)), Real.sqrt_nonneg _, fun n ψ hψ h0 w h1 h2 => ?_⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : WI n → ℝ, ∀ a, κ a = -(F.k * sby a.1 (F.k * ‖w‖)) * ph a.1 a.2 (‖w‖⁻¹ • w) := ⟨_, fun _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : E3 → ℝ, ∀ z, e z = kk F.k w z - ∑ a, κ a * wav F.k a.1 (ph a.1 a.2) z := ⟨_, fun _ => rfl⟩
  have hem : Measurable e := by
    have : e = fun z => kk F.k w z - ∑ a, κ a * wav F.k a.1 (ph a.1 a.2) z := funext he
    rw [this]
    exact (kk_meas F.k w).sub (Finset.measurable_sum _ fun a _ => (wav_meas F.k a.1 (ph_cont _ _)).const_mul _)
  have heb : ∃ C : ℝ, ∀ z ∈ ball (0 : E3) F.b, |e z| ≤ C := by
    choose B hB0 hB using fun a : WI n => wav_bd F.k a.1 (ph_cont a.1 a.2) F.b
    refine ⟨(F.R / 4)⁻¹ + ∑ a, |κ a| * B a, fun z hz => ?_⟩
    rw [he]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · have h3 := Kre_bd (k := F.k) (d := F.R / 4) (z := w) (w := z) (by positivity) (by
        have a1 := norm_sub_norm_le w z
        rw [mem_ball_zero_iff] at hz; linarith)
      have h4 : Kre F.k (w, z) = (kk F.k w z : ℂ) := by
        rw [Kre, kk, dist_eq_norm]; congr 1; simp only [PhiK]; rw [Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]
      rw [h4, Complex.norm_real] at h3; exact h3
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [abs_mul]; have := hB a z hz; gcongr
  obtain ⟨E, hE, hEn⟩ := ball_L2 (A := 4 * Real.pi * (C * (1 / 4) ^ (n + 1)) ^ 2) hb F.hbR (by positivity) hem heb (by
    intro r hr hrb
    obtain ⟨P, hP, hPe⟩ := H w h1 h2 r hr.le (hrb.le.trans hbR) n
    have hrw : r < ‖w‖ := by linarith
    have hcf : Continuous fun η : S2 => kk F.k w (r • (η : E3)) := by
      unfold kk
      have hne : ∀ η : S2, 4 * Real.pi * dist w (r • (η : E3)) ≠ 0 := by
        intro η
        have : 0 < dist w (r • (η : E3)) := by
          rw [dist_pos]; intro h
          have h3 : ‖r • (η : E3)‖ = r := by rw [norm_smul, norm_S2, mul_one, Real.norm_eq_abs, abs_of_pos hr]
          rw [← h] at h3; linarith
        positivity
      have hd : Continuous fun η : S2 => dist w (r • (η : E3)) := continuous_const.dist (continuous_subtype_val.const_smul r)
      exact (Real.continuous_cos.comp (continuous_const.mul hd)).div (continuous_const.mul hd) hne
    have h3 := proj_min (n := n) hcf (poly_span P hP)
    have h4 : ∀ η : S2, e (r • (η : E3)) = kk F.k w (r • (η : E3)) - ∑ a : WI n, (∫ ω : S2, kk F.k w (r • (ω : E3)) * res (ph a.1 a.2) ω ∂sigma2) * res (ph a.1 a.2) η := by
      intro η
      rw [he]; congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Kre_swap hk a.1 (ph_SH _ _) hr hrw, wav_polar F.k a.1 _ hr, hκ]; ring
    simp_rw [h4]
    refine h3.trans (int_le (fun η => ?_) fun η => sq_nonneg _)
    rw [← sq_abs]; have := hPe η; gcongr)
  have hzero : ∀ a : WI n, ∫ z, (wav F.k a.1 (ph a.1 a.2) z : ℂ) * (ψ : E3 → ℂ) z ∂(muR F.R) = 0 := fun a => by rw [wav_hb hψ a, h0 a, mul_zero]
  have hψi : Integrable (ψ : E3 → ℂ) (muR F.R) := (Lp.memLp ψ).integrable (by norm_num)
  have hwi : ∀ a : WI n, Integrable (fun z => (κ a : ℂ) * ((wav F.k a.1 (ph a.1 a.2) z : ℂ) * (ψ : E3 → ℂ) z)) (muR F.R) := by
    intro a
    refine Integrable.const_mul ?_ _
    obtain ⟨B, hB0, hB⟩ := wav_bd F.k a.1 (ph_cont a.1 a.2) F.R
    refine (hψi.norm.const_mul B).mono' ((Complex.measurable_ofReal.comp (wav_meas F.k a.1 (ph_cont _ _))).aestronglyMeasurable.mul hψi.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [norm_mul, Complex.norm_real]; have := hB z hz; exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have hkey : pair (muR F.R) (Vz F.k F.R w) ψ = pair (muR F.R) E ψ := by
    rw [pair_apply, pair_apply]
    have a1 : ∫ z, (Vz F.k F.R w : E3 → ℂ) z * (ψ : E3 → ℂ) z ∂(muR F.R) =
        ∫ z, ((E : E3 → ℂ) z * (ψ : E3 → ℂ) z + ∑ a, (κ a : ℂ) * ((wav F.k a.1 (ph a.1 a.2) z : ℂ) * (ψ : E3 → ℂ) z)) ∂(muR F.R) := by
      refine integral_congr_ae ?_
      filter_upwards [Vz_ae F.k F.R w, hE, hψ] with z b1 b2 b3
      by_cases hz : z ∈ ball (0 : E3) F.b
      · have h4 : Kre F.k (w, z) = (kk F.k w z : ℂ) := by
          rw [Kre, kk, dist_eq_norm]; congr 1; simp only [PhiK]; rw [Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]
        rw [b1, b2, h4]
        simp only [indicator_of_mem hz]
        rw [he]; push_cast
        rw [sub_mul, Finset.sum_mul]
        have : ∑ a, (κ a : ℂ) * (wav F.k a.1 (ph a.1 a.2) z : ℂ) * (ψ : E3 → ℂ) z = ∑ a, (κ a : ℂ) * ((wav F.k a.1 (ph a.1 a.2) z : ℂ) * (ψ : E3 → ℂ) z) :=
          Finset.sum_congr rfl fun a _ => by ring
        rw [this]; ring
      · rw [b3 hz]; simp
    rw [a1, integral_add (integrable_mul_L2 _ E ψ) (integrable_finsetSum _ fun a _ => hwi a), integral_finsetSum _ fun a _ => hwi a]
    simp_rw [integral_const_mul, hzero]; simp
  rw [hkey]
  refine (pair_le _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine le_of_sq_le_sq ?_ (by positivity)
  refine hEn.trans ?_
  have hs : √(F.b ^ 3 * (4 * Real.pi * C ^ 2)) ^ 2 = F.b ^ 3 * (4 * Real.pi * C ^ 2) := Real.sq_sqrt (by positivity)
  have : 0 ≤ F.b ^ 3 * (4 * Real.pi * C ^ 2) * ((1 / 4) ^ n) ^ 2 := by positivity
  calc _ = F.b ^ 3 * (4 * Real.pi * C ^ 2) * ((1 / 4) ^ n) ^ 2 * (1 / 16) := by ring
    _ ≤ F.b ^ 3 * (4 * Real.pi * C ^ 2) * ((1 / 4) ^ n) ^ 2 := by linarith
    _ = √(F.b ^ 3 * (4 * Real.pi * C ^ 2)) ^ 2 * ((1 / 4) ^ n) ^ 2 := by rw [hs]
    _ = _ := by ring

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.tail_dual
