import PaperVerify.IM8PhKer
import PaperVerify.IM8CyEuler
import PaperVerify.IM8Field
import PaperVerify.IM8Scattered
import PaperVerify.IM8StMain
import PaperVerify.IM8CoRot

/-!
# (eq:physical-end)

`W_q(x,y) = ⟨φ_x, T(q,G_free)φ_y⟩` (on the ball `B_R`) differs from `f(x)ᵗ T_n(q) f(y)`, `f(y)_a = ∫h_aφ_y`, by
`≤ C4^{-n}`.
* `im_h`: `∫ Im Φ(x-z) h_a(z)dz = Ω_a h_a(x)`; `free_G`: `‖G_free - G‖ ≤ C4^{-n}`;
* `inc_tail`: (eq:incident); **`phys_end`**.
Difference from the paper: the error is written as `4^{-n}` (in the paper `e^{-c_*n}`), and polynomial approximation
is used instead of the series from the addition formula.
-/

open MeasureTheory Metric Set Filter Topology
open PaperVerify.IM3 PaperVerify.PDE
open scoped BoundedContinuousFunction

local notation "R3" => EuclideanSpace ℝ (Fin 3)

namespace PaperVerify.IM8

/-- The free volume operator on `B_R`. -/
noncomputable def VB (k R : ℝ) : XR R →L[ℂ] XR R := Vop (muR R) (PhiK_measurable k) (PhiK_L2_fin k measurableSet_ball subset_rfl)

theorem VB_ae (k R : ℝ) (g : XR R) : (VB k R g : E3 → ℂ) =ᵐ[muR R] fun x => ∫ z, PhiK k (x, z) * (g : E3 → ℂ) z ∂(muR R) := Vop_apply_ae _ (PhiK_measurable k) _ g

open Classical in
/-- The incident field. -/
noncomputable def inc (k R : ℝ) (y : E3) : XR R :=
  if h : MemLp (fun z => PhiK k (y, z)) 2 (muR R) then h.toLp _ else 0

theorem inc_mem {k R d₀ : ℝ} (hd : 0 < d₀) (hR : R ≤ d₀ / 2) {y : E3} (hy : d₀ ≤ ‖y‖) : MemLp (fun z => PhiK k (y, z)) 2 (muR R) := by
  refine MemLp.of_bound ((PhiK_measurable k).comp_measurable measurable_prodMk_left).aestronglyMeasurable ((d₀ / 2)⁻¹) ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E3)) (measurableSet_ball (x := (0 : E3)) (ε := R))] with z hz
  rw [mem_ball_zero_iff] at hz
  refine (norm_PhiK_le k (y, z)).trans ?_
  rw [Real.rpow_neg_one]
  apply inv_anti₀ (by positivity)
  have := norm_sub_norm_le y z
  change d₀ / 2 ≤ ‖y - z‖
  linarith

theorem inc_ae {k R d₀ : ℝ} (hd : 0 < d₀) (hR : R ≤ d₀ / 2) {y : E3} (hy : d₀ ≤ ‖y‖) : (inc k R y : E3 → ℂ) =ᵐ[muR R] fun z => PhiK k (y, z) := by
  rw [inc, dif_pos (inc_mem hd hR hy)]; exact MemLp.coeFn_toLp _

theorem inc_norm {k R d₀ : ℝ} (hd : 0 < d₀) (hR : R ≤ d₀ / 2) {y : E3} (hy : d₀ ≤ ‖y‖) :
    ‖inc k R y‖ ≤ (measureUnivNNReal (muR R) : ℝ) ^ ((2 : ENNReal).toReal)⁻¹ * (d₀ / 2)⁻¹ := by
  refine Lp.norm_le_of_ae_bound (by positivity) ?_
  filter_upwards [inc_ae (k := k) hd hR hy, ae_restrict_mem (μ := (volume : Measure E3)) (measurableSet_ball (x := (0 : E3)) (ε := R))] with z h hz
  rw [mem_ball_zero_iff] at hz
  rw [h]
  refine (norm_PhiK_le k (y, z)).trans ?_
  rw [Real.rpow_neg_one]
  apply inv_anti₀ (by positivity)
  have := norm_sub_norm_le y z
  change d₀ / 2 ≤ ‖y - z‖
  linarith

namespace FM
variable {F : FM} {n : ℕ}

theorem h_star (a : WI n) : star (F.h n a) = F.h n a := hv_star _ _ _ _

theorem h_pair (a c : WI n) : pair (muR F.R) (F.h n a) (F.h n c) = if a = c then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (F.h_on n)) a c
  rw [← h, ← hp_inner]; rfl

/-- Projection onto `H`. -/
noncomputable def PH (F : FM) (n : ℕ) (g : XR F.R) : XR F.R := ∑ a : WI n, F.hp n a g • F.h n a

theorem PH_perp (g : XR F.R) (a : WI n) : pair (muR F.R) (F.h n a) (g - F.PH n g) = 0 := by
  rw [map_sub, PH, map_sum]
  simp_rw [map_smul, h_pair, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp [hp]

theorem PH_norm (g : XR F.R) : ‖F.PH n g‖ ≤ ‖g‖ := by
  have e1 := (F.h_on n).inner_sum (fun c => F.hp n c g) (fun c => F.hp n c g) Finset.univ
  have h := (F.h_on n).sum_inner_products_le (x := g) (s := Finset.univ)
  have e2 : ‖F.PH n g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    refine le_trans (le_of_eq ?_) h
    rw [PH, @norm_sq_eq_re_inner ℂ, e1, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hp_inner, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_re _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e2

theorem perp_norm (g : XR F.R) : ‖g - F.PH n g‖ ≤ 2 * ‖g‖ := by
  refine (norm_sub_le _ _).trans ?_
  have := F.PH_norm (n := n) g; linarith

/-- `∫ Im Φ(x-z) h_a(z)dz = Ω_a h_a(x)` (expressed with `wav`). -/
theorem im_wav (F : FM) (a : WI n) (x : E3) : ∫ z in ball (0 : E3) F.R, ks F.k x z * wav F.k a.1 (ph a.1 a.2) z = F.Om a.1 * wav F.k a.1 (ph a.1 a.2) x := by
  have hD := F.hR
  obtain ⟨f, hf⟩ : ∃ f : E3 → ℝ, f = (ball (0 : E3) F.R).indicator fun z => ks F.k x z * wav F.k a.1 (ph a.1 a.2) z := ⟨_, rfl⟩
  have hfi : Integrable f := by
    rw [hf, integrable_indicator_iff measurableSet_ball]
    obtain ⟨A, hA0, hA⟩ := wav_bd F.k a.1 (ph_cont a.1 a.2) F.R
    refine Measure.integrableOn_of_bounded (M := F.k / (4 * Real.pi) * A) measure_ball_lt_top.ne
      ((ks_cont F.k x).measurable.mul (wav_meas F.k a.1 (ph_cont _ _))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    have := Real.pi_pos; have := F.hk
    exact mul_le_mul (ks_bd F.hk.le x z) (hA z hz) (abs_nonneg _) (by positivity)
  have hfc : Integrable fun z => (f z : ℂ) := hfi.ofReal
  have h1 : ((∫ z, f z : ℝ) : ℂ) = ((F.Om a.1 * wav F.k a.1 (ph a.1 a.2) x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, (polar_c hfc).2, nu_int (fun r => ∫ η : S2, (f (r • (η : E3)) : ℂ) ∂sigma2)]
    have h2 : ∀ r ∈ Ioi (0 : ℝ), ((r ^ 2 : ℝ) : ℂ) * ∫ η : S2, (f (r • (η : E3)) : ℂ) ∂sigma2 =
        (((Iio F.R).indicator (fun t => sbj a.1 (F.k * t) ^ 2 * t ^ 2 * (F.k * wav F.k a.1 (ph a.1 a.2) x)) r : ℝ) : ℂ) := by
      intro r hr
      have hr0 : (0 : ℝ) < r := hr
      have hn : ∀ η : S2, ‖r • (η : E3)‖ = r := fun η => by rw [norm_smul, norm_S2, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
      rw [integral_complex_ofReal, ← Complex.ofReal_mul]
      congr 1
      by_cases hrR : r < F.R
      · rw [indicator_of_mem (show r ∈ Iio F.R from hrR)]
        have h3 : ∀ η : S2, f (r • (η : E3)) = sbj a.1 (F.k * r) * (ks F.k x (r • (η : E3)) * res (ph a.1 a.2) η) := by
          intro η
          rw [hf, indicator_of_mem (by rw [mem_ball_zero_iff, hn]; exact hrR), wav_polar F.k a.1 _ hr0]; ring
        simp_rw [h3]
        rw [integral_const_mul, ks_swap F.hk a.1 (ph_SH _ _) x hr0]; ring
      · rw [indicator_of_notMem (show r ∉ Iio F.R from hrR)]
        have h3 : ∀ η : S2, f (r • (η : E3)) = 0 := by
          intro η
          rw [hf, indicator_of_notMem (by rw [mem_ball_zero_iff, hn]; exact hrR)]
        simp_rw [h3]; simp
    rw [setIntegral_congr_fun measurableSet_Ioi h2, integral_complex_ofReal, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_mul_const]
    congr 1
    rw [Om, alSq, intervalIntegral.integral_of_le hD.le, integral_Ioc_eq_integral_Ioo]; ring
  have h3 := Complex.ofReal_injective h1
  rw [hf, integral_indicator measurableSet_ball] at h3
  exact h3

theorem im_h (F : FM) (a : WI n) : ∀ᵐ x ∂(muR F.R), ∫ z, (ks F.k x z : ℂ) * (F.h n a : E3 → ℂ) z ∂(muR F.R) = (F.Om a.1 : ℂ) * (F.h n a : E3 → ℂ) x := by
  filter_upwards [hv_ae F.k F.R F.R a, ae_restrict_mem (μ := (volume : Measure E3)) (measurableSet_ball (x := (0 : E3)) (ε := F.R))] with x h1 hx
  have h1' : (F.h n a : E3 → ℂ) x = (hfun F.k F.R a x : ℂ) := h1
  have h2 : ∫ z, (ks F.k x z : ℂ) * (F.h n a : E3 → ℂ) z ∂(muR F.R) = ∫ z in ball (0 : E3) F.R, (((Real.sqrt (alSq a.1 F.k F.R))⁻¹ * (ks F.k x z * wav F.k a.1 (ph a.1 a.2) z) : ℝ) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [hv_ae F.k F.R F.R a, ae_restrict_mem (μ := (volume : Measure E3)) (measurableSet_ball (x := (0 : E3)) (ε := F.R))] with z b1 hz
    have b1' : (F.h n a : E3 → ℂ) z = (hfun F.k F.R a z : ℂ) := b1
    rw [b1', hfun, indicator_of_mem hz]; push_cast; ring
  rw [h2, integral_complex_ofReal, integral_const_mul, im_wav, h1', hfun, indicator_of_mem hx]
  push_cast; ring

/-- **`G_free ≈ G`**. -/
theorem free_G (F : FM) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖VB F.k F.R - F.Gn n‖ ≤ C * (1 / 4) ^ n := by
  obtain ⟨C, hC, H⟩ := F.tail_im (B := F.R) le_rfl
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (measureUnivNNReal (muR F.R) : ℝ) ^ ((2 : ENNReal).toReal)⁻¹ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  refine ⟨m * (C * 2), by positivity, fun n => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_⟩
  obtain ⟨g1, hg1⟩ : ∃ g1, g1 = g - F.PH n g := ⟨_, rfl⟩
  have hb : ∀ᵐ x ∂(muR F.R), ‖((VB F.k F.R - F.Gn n) g : E3 → ℂ) x‖ ≤ C * (1 / 4) ^ n * (2 * ‖g‖) := by
    have e0 : (VB F.k F.R - F.Gn n) g = VB F.k F.R g - (Vre F.k F.R g + ∑ c, (F.iO n c * F.hp n c g) • F.h n c) := by
      rw [ContinuousLinearMap.sub_apply, F.Gn_eq n, Gw_apply]; rfl
    have hall : ∀ᵐ x ∂(muR F.R), ∀ a : WI n, ∫ z, (ks F.k x z : ℂ) * (F.h n a : E3 → ℂ) z ∂(muR F.R) = (F.Om a.1 : ℂ) * (F.h n a : E3 → ℂ) x := ae_all_iff.mpr fun a => im_h F a
    have hsm : ∀ᵐ x ∂(muR F.R), ∀ a : WI n, (((F.iO n a * F.hp n a g) • F.h n a : XR F.R) : E3 → ℂ) x = (F.iO n a * F.hp n a g) * (F.h n a : E3 → ℂ) x := ae_all_iff.mpr fun a => by
      filter_upwards [Lp.coeFn_smul (F.iO n a * F.hp n a g) (F.h n a)] with x hx
      rw [hx]; rfl
    rw [e0]
    filter_upwards [Lp.coeFn_sub (VB F.k F.R g) (Vre F.k F.R g + ∑ c, (F.iO n c * F.hp n c g) • F.h n c), Lp.coeFn_add (Vre F.k F.R g) (∑ c, (F.iO n c * F.hp n c g) • F.h n c),
      VB_ae F.k F.R g, Vre_ae F.k F.R g, Lp.coeFn_finsetSum Finset.univ (fun c => (F.iO n c * F.hp n c g) • F.h n c), hall, hsm,
      ae_restrict_mem (μ := (volume : Measure E3)) (measurableSet_ball (x := (0 : E3)) (ε := F.R))] with x a1 a2 a3 a4 a5 a6 a7 hx
    have hxn : ‖x‖ ≤ F.R := by rw [mem_ball_zero_iff] at hx; exact hx.le
    have hgi : Integrable (g : E3 → ℂ) (muR F.R) := (Lp.memLp g).integrable (by norm_num)
    have ki : ∀ f : XR F.R, Integrable (fun z => (ks F.k x z : ℂ) * (f : E3 → ℂ) z) (muR F.R) := fun f => by
      have hfi : Integrable (f : E3 → ℂ) (muR F.R) := (Lp.memLp f).integrable (by norm_num)
      refine (hfi.norm.const_mul (F.k / (4 * Real.pi))).mono' ((Complex.continuous_ofReal.comp (ks_cont F.k x)).aestronglyMeasurable.mul hfi.aestronglyMeasurable) ?_
      filter_upwards with z
      rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_right (ks_bd F.hk.le x z) (norm_nonneg _)
    -- the real parts cancel
    have b1 : ∫ z, PhiK F.k (x, z) * (g : E3 → ℂ) z ∂(muR F.R) - pair (muR F.R) (Vz F.k F.R x) g = Complex.I * ∫ z, (ks F.k x z : ℂ) * (g : E3 → ℂ) z ∂(muR F.R) := by
      have i1 := integrable_mul_L2 (muR F.R) (Vz F.k F.R x) g
      have e1 : ∫ z, PhiK F.k (x, z) * (g : E3 → ℂ) z ∂(muR F.R) = ∫ z, ((Vz F.k F.R x : E3 → ℂ) z * (g : E3 → ℂ) z + Complex.I * ((ks F.k x z : ℂ) * (g : E3 → ℂ) z)) ∂(muR F.R) := by
        refine integral_congr_ae ?_
        have hne : ∀ᵐ z ∂(muR F.R), z ≠ x := ae_restrict_of_ae (Measure.ae_ne volume x)
        filter_upwards [Vz_ae F.k F.R x, hne] with z c1 c2
        have c3 : Kre F.k (x, z) = (kk F.k x z : ℂ) := by
          rw [Kre, kk, dist_eq_norm]; congr 1; simp only [PhiK]; rw [Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]
        rw [c1, c3, PhiK_split F.hk (Ne.symm c2)]; ring
      rw [e1, integral_add i1 ((ki g).const_mul _), integral_const_mul, pair_apply]; ring
    have b2 : ∫ z, (ks F.k x z : ℂ) * (g : E3 → ℂ) z ∂(muR F.R) = ∫ z, (ks F.k x z : ℂ) * (g1 : E3 → ℂ) z ∂(muR F.R) + ∑ a, F.hp n a g * ((F.Om a.1 : ℂ) * (F.h n a : E3 → ℂ) x) := by
      have e1 : ∫ z, (ks F.k x z : ℂ) * (g : E3 → ℂ) z ∂(muR F.R) = ∫ z, ((ks F.k x z : ℂ) * (g1 : E3 → ℂ) z + ∑ a, F.hp n a g * ((ks F.k x z : ℂ) * (F.h n a : E3 → ℂ) z)) ∂(muR F.R) := by
        refine integral_congr_ae ?_
        have hall2 : ∀ᵐ z ∂(muR F.R), ∀ a : WI n, ((F.hp n a g • F.h n a : XR F.R) : E3 → ℂ) z = F.hp n a g * (F.h n a : E3 → ℂ) z := ae_all_iff.mpr fun a => by
          filter_upwards [Lp.coeFn_smul (F.hp n a g) (F.h n a)] with x hx
          rw [hx]; rfl
        have hdec : g = g1 + ∑ a, F.hp n a g • F.h n a := by rw [hg1, PH]; abel
        have hg' : (g : E3 → ℂ) =ᵐ[muR F.R] ((g1 + ∑ a, F.hp n a g • F.h n a : XR F.R) : E3 → ℂ) := by rw [← hdec]
        filter_upwards [hg', Lp.coeFn_add g1 (∑ a, F.hp n a g • F.h n a), Lp.coeFn_finsetSum Finset.univ (fun a => F.hp n a g • F.h n a), hall2] with z c1 c2 c3 c4
        rw [c1, c2, Pi.add_apply, c3, Finset.sum_apply, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [c4 a]; ring
      rw [e1, integral_add (ki g1) (integrable_finsetSum _ fun a _ => (ki _).const_mul _), integral_finsetSum _ fun a _ => (ki _).const_mul _]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by rw [integral_const_mul, a6 a]
    have b3 : ((VB F.k F.R g - (Vre F.k F.R g + ∑ c, (F.iO n c * F.hp n c g) • F.h n c) : XR F.R) : E3 → ℂ) x = Complex.I * ∫ z, (ks F.k x z : ℂ) * (g1 : E3 → ℂ) z ∂(muR F.R) := by
      rw [a1, Pi.sub_apply, a2, Pi.add_apply, a3, a4, a5, Finset.sum_apply]
      have e3 : ∑ c, (((F.iO n c * F.hp n c g) • F.h n c : XR F.R) : E3 → ℂ) x = Complex.I * ∑ a, F.hp n a g * ((F.Om a.1 : ℂ) * (F.h n a : E3 → ℂ) x) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [a7 c, iO]; ring
      rw [e3]
      linear_combination b1 + Complex.I * b2
    rw [b3, norm_mul, Complex.norm_I, one_mul]
    refine (H n g1 (fun a => by rw [hg1]; exact PH_perp g a) x hxn).trans ?_
    have := F.perp_norm (n := n) g
    rw [← hg1] at this
    gcongr
  have h1 := Lp.norm_le_of_ae_bound (by positivity) hb
  rw [← hm] at h1
  calc _ ≤ _ := h1
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **(eq:incident)**. -/
theorem inc_tail (F : FM) {d₀ B : ℝ} (hd₀ : 0 < d₀) (hRd : F.R ≤ d₀ / 100) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (y : E3), d₀ ≤ ‖y‖ → ‖y‖ ≤ B → ‖inc F.k F.R y - F.PH n (inc F.k F.R y)‖ ≤ C * (1 / 4) ^ n := by
  obtain ⟨C1, hC1, H1⟩ := F.tail_re (B := B) hd₀ hRd
  obtain ⟨C2, hC2, H2⟩ := F.tail_im (B := max B F.R) (le_max_right _ _)
  refine ⟨C1 + C2, by positivity, fun n y hy1 hy2 => ?_⟩
  have hR := F.hR
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = inc F.k F.R y := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = φ - F.PH n φ := ⟨_, rfl⟩
  rw [← hφ, ← hr]
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = star r := ⟨_, rfl⟩
  have hψn : ‖ψ‖ = ‖r‖ := by
    have hae : ∀ᵐ x ∂(muR F.R), ‖((star r : XR F.R) : E3 → ℂ) x‖ = ‖(r : E3 → ℂ) x‖ := by
      filter_upwards [star_ae r] with x hx
      rw [hx, Complex.norm_conj]
    rw [hψ, Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) hae]
  have h0 : ∀ a : WI n, pair (muR F.R) (F.h n a) ψ = 0 := fun a => by
    have h1 := pair_star (F.h n a) r
    rw [h_star, ← hψ] at h1
    rw [h1, hr, PH_perp, map_zero]
  have e1 : ((‖r‖ ^ 2 : ℝ) : ℂ) = pair (muR F.R) ψ φ := by
    have h2 : pair (muR F.R) ψ r = ((‖r‖ ^ 2 : ℝ) : ℂ) := by
      have : pair (muR F.R) ψ r = inner ℂ r r := by
        rw [hψ, pair_apply, L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [star_ae r] with x hx
        rw [hx, RCLike.inner_apply, mul_comm]
      rw [this, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [← h2]
    have h3 : φ = r + F.PH n φ := by rw [hr]; abel
    conv_rhs => rw [h3]
    rw [map_add, PH, map_sum]
    have h4 : ∑ a, pair (muR F.R) ψ (F.hp n a φ • F.h n a) = 0 := Finset.sum_eq_zero fun a _ => by
      have e : pair (muR F.R) ψ (F.hp n a φ • F.h n a) = F.hp n a φ • pair (muR F.R) ψ (F.h n a) := map_smul _ _ _
      rw [e, pair_symm, h0, smul_zero]
    rw [h4, add_zero]
  have hψi : Integrable (ψ : E3 → ℂ) (muR F.R) := (Lp.memLp ψ).integrable (by norm_num)
  have hd : ∀ z ∈ ball (0 : E3) F.R, d₀ / 2 ≤ dist y z := fun z hz => by
    rw [mem_ball_zero_iff] at hz
    have := norm_sub_norm_le y z
    rw [dist_eq_norm]; linarith
  have hpi := Real.pi_pos
  have i1 : Integrable (fun z => (kk F.k y z : ℂ) * (ψ : E3 → ℂ) z) (muR F.R) := by
    have hm1 : AEStronglyMeasurable (fun z => (kk F.k y z : ℂ)) (muR F.R) := (Complex.measurable_ofReal.comp (kk_meas F.k y)).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun z => (kk F.k y z : ℂ) * (ψ : E3 → ℂ) z) (muR F.R) := hm1.mul hψi.aestronglyMeasurable
    refine (hψi.norm.const_mul ((4 * Real.pi * (d₀ / 2))⁻¹)).mono' hm2 ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E3)) (measurableSet_ball (x := (0 : E3)) (ε := F.R))] with z hz
    have a1 := hd z hz
    have a2 : 0 < dist y z := lt_of_lt_of_le (by positivity) a1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, kk, abs_div, abs_of_pos (by positivity : 0 < 4 * Real.pi * dist y z), ← one_div (4 * Real.pi * (d₀ / 2))]
    exact mul_le_mul_of_nonneg_right (div_le_div₀ zero_le_one (Real.abs_cos_le_one _) (by positivity) (by gcongr)) (norm_nonneg _)
  have i2 : Integrable (fun z => (ks F.k y z : ℂ) * (ψ : E3 → ℂ) z) (muR F.R) := by
    refine (hψi.norm.const_mul (F.k / (4 * Real.pi))).mono' ((Complex.continuous_ofReal.comp (ks_cont F.k y)).aestronglyMeasurable.mul hψi.aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_right (ks_bd F.hk.le y z) (norm_nonneg _)
  have e2 : pair (muR F.R) ψ φ = ∫ z, (kk F.k y z : ℂ) * (ψ : E3 → ℂ) z ∂(muR F.R) + Complex.I * ∫ z, (ks F.k y z : ℂ) * (ψ : E3 → ℂ) z ∂(muR F.R) := by
    rw [pair_apply, ← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [inc_ae (k := F.k) hd₀ (by linarith : F.R ≤ d₀ / 2) hy1, ae_restrict_mem (μ := (volume : Measure E3)) (measurableSet_ball (x := (0 : E3)) (ε := F.R))] with z c1 hz
    have a2 : 0 < dist y z := lt_of_lt_of_le (by positivity) (hd z hz)
    rw [hφ, c1, PhiK_split F.hk (dist_pos.mp a2)]; ring
  have h5 : ‖r‖ ^ 2 ≤ (C1 + C2) * (1 / 4) ^ n * ‖r‖ := by
    have h6 : ‖r‖ ^ 2 = ‖pair (muR F.R) ψ φ‖ := by rw [← e1, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rw [h6, e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    have a1 := H1 n ψ h0 y hy1 hy2
    have a2 := H2 n ψ h0 y (hy2.trans (le_max_left _ _))
    rw [hψn] at a1 a2
    linarith
  rcases eq_or_lt_of_le (norm_nonneg r) with h | h
  · rw [← h]; positivity
  · rw [pow_two] at h5; exact le_of_mul_le_mul_right h5 h

/-- The test value `f(x)ᵗ T f(y)` of a pair of points. -/
noncomputable def pt (F : FM) (n : ℕ) (T : XR F.R →L[ℂ] XR F.R) (x y : E3) : ℂ := pair (muR F.R) (F.PH n (inc F.k F.R x)) (T (F.PH n (inc F.k F.R y)))

set_option maxHeartbeats 1000000 in
/-- **(eq:physical-end)**. -/
theorem phys_end (F : FM) {D : Set R3} (hDm : MeasurableSet D) {RD : ℝ} (hD : D ⊆ ball 0 RD) (hBD : ball (0 : E3) F.R ⊆ D) {d₀ B : ℝ} (hd₀ : 0 < d₀) (hRd : F.R ≤ d₀ / 100)
    {Γ : Set E3} (hΓ : ∀ y ∈ Γ, d₀ ≤ ‖y‖ ∧ ‖y‖ ≤ B) {d₁ : ℝ} (hd₁ : 0 < d₁) (hsep : ∀ y ∈ Γ, ∀ x ∈ D, d₁ ≤ ‖y - x‖) :
    ∃ (C ε : ℝ), 0 ≤ C ∧ 0 < ε ∧ ∀ (n : ℕ) (q : R3 →ᵇ ℂ) (K : XR F.R →L[ℂ] XR F.R), ‖q‖ ≤ ε → (∀ z, (q z).im = 0) → (∀ z ∉ ball (0 : E3) F.R, q z = 0) → MulBy K (fun z => (q z).re) →
      ∀ x ∈ Γ, ∀ y ∈ Γ, ‖Wq F.k hDm hD q (embC x) (embC y) - F.pt n (TK (F.Gn n) K) x y‖ ≤ C * (1 / 4) ^ n := by
  haveI := F.XR_nontrivial
  obtain ⟨C1, hC1, H1⟩ := F.inc_tail (B := B) hd₀ hRd
  obtain ⟨C2, hC2, H2⟩ := F.free_G
  have hCG := F.CG_nonneg
  have hRd2 : F.R ≤ d₀ / 2 := by linarith
  obtain ⟨Φ0, hΦ0⟩ : ∃ Φ0 : ℝ, Φ0 = (measureUnivNNReal (muR F.R) : ℝ) ^ ((2 : ENNReal).toReal)⁻¹ * (d₀ / 2)⁻¹ := ⟨_, rfl⟩
  have hΦ00 : 0 ≤ Φ0 := by rw [hΦ0]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ‖Vc F.k hDm hD‖ + ‖VB F.k F.R‖ + F.CG + 1 := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by rw [hQ]; have := norm_nonneg (Vc F.k hDm hD); have := norm_nonneg (VB F.k F.R); linarith
  refine ⟨Φ0 * (4 * C2) * Φ0 + 2 * (Φ0 * C1 + C1 * Φ0), 1 / (2 * Q), by positivity, by positivity, fun n q K hq hqr hqs hK x hx y hy => ?_⟩
  have hqQ : Q * ‖q‖ ≤ 1 / 2 := by
    calc Q * ‖q‖ ≤ Q * (1 / (2 * Q)) := by gcongr
      _ = 1 / 2 := by field_simp
  have hq1 : ‖q‖ ≤ 1 / 2 := le_trans (le_mul_of_one_le_left (norm_nonneg _) hQ1) hqQ
  have hQle : ∀ a : ℝ, a ≤ Q → a * ‖q‖ ≤ 1 / 2 := fun a ha => le_trans (by gcongr) hqQ
  have a1 : ‖Vc F.k hDm hD‖ * ‖q‖ ≤ 1 / 2 := hQle _ (by rw [hQ]; have := norm_nonneg (VB F.k F.R); linarith)
  have a2 : ‖VB F.k F.R‖ * ‖q‖ ≤ 1 / 2 := hQle _ (by rw [hQ]; have := norm_nonneg (Vc F.k hDm hD); linarith)
  have a3 : F.CG * ‖q‖ ≤ 1 / 2 := hQle _ (by rw [hQ]; have := norm_nonneg (Vc F.k hDm hD); have := norm_nonneg (VB F.k F.R); linarith)
  have hKn : ‖K‖ ≤ ‖q‖ := mul_norm (norm_nonneg _) hK fun z => (Complex.abs_re_le_norm _).trans (q.norm_coe_le_norm z)
  have hqe : ∀ z, q z = ((q z).re : ℂ) := fun z => Complex.ext rfl (by rw [Complex.ofReal_im]; exact hqr z)
  obtain ⟨V', hV'⟩ : ∃ V', V' = VB F.k F.R := ⟨_, rfl⟩
  have hVK : ‖V'.comp K‖ ≤ 1 / 2 := (comp_small le_rfl hKn (norm_nonneg _)).trans (by rw [hV']; exact a2)
  have hGK : ‖(F.Gn n).comp K‖ ≤ 1 / 2 := (comp_small (F.Gn_norm n) hKn hCG).trans a3
  -- restrict to `B_R`
  have hmono : muR F.R ≤ volume.restrict D := Measure.restrict_mono hBD le_rfl
  have hdown : ∀ {p : E3 → Prop}, (∀ᵐ z ∂(volume.restrict D), p z) → ∀ᵐ z ∂(muR F.R), p z := fun hp => (Measure.absolutelyContinuous_of_le hmono).ae_le hp
  have hInt : ∀ f : E3 → ℂ, (∀ z ∉ ball (0 : E3) F.R, f z = 0) → ∫ z, f z ∂(volume.restrict D) = ∫ z, f z ∂(muR F.R) := fun f hf =>
    setIntegral_eq_of_subset_of_forall_diff_eq_zero hDm hBD fun z hz => hf z hz.2
  obtain ⟨u, hu⟩ : ∃ u, u = Ring.inverse (1 - Vc F.k hDm hD * Qmul D q) (L2lift (volume.restrict D) (PhiD F.k D) (embC y)) := ⟨_, rfl⟩
  have hQn : ‖Qmul D q‖ ≤ ‖q‖ := by
    unfold Qmul mulOp
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
  have hunit : IsUnit (1 - Vc F.k hDm hD * Qmul D q) := isUnit_one_sub_of_norm_lt_one (by
    refine lt_of_le_of_lt ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hQn (norm_nonneg _))) ?_; linarith)
  have hueq : u - Vc F.k hDm hD (Qmul D q u) = L2lift (volume.restrict D) (PhiD F.k D) (embC y) := by
    have h1 := congrArg (fun T => T (L2lift (volume.restrict D) (PhiD F.k D) (embC y))) (Ring.mul_inverse_cancel _ hunit)
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] at h1
    rw [← hu] at h1; exact h1
  obtain ⟨uh, huhd⟩ : ∃ uh : XR F.R, (uh : E3 → ℂ) =ᵐ[muR F.R] u := ⟨((Lp.memLp u).mono_measure hmono).toLp u, MemLp.coeFn_toLp _⟩
  -- the incident field on `D`
  have hincD : ∀ w ∈ Γ, ∀ᵐ z ∂(muR F.R), (L2lift (volume.restrict D) (PhiD F.k D) (embC w) : E3 → ℂ) z = (inc F.k F.R w : E3 → ℂ) z := by
    intro w hw
    have hDf : volume D ≠ ⊤ := ((measure_mono hD).trans_lt measure_ball_lt_top).ne
    filter_upwards [hdown (phi_ae (k := F.k) hDm hDf hd₁ (hsep w hw)), inc_ae (k := F.k) hd₀ hRd2 (hΓ w hw).1] with z b1 b2
    rw [b1, b2, PhiK_symm]
  have hQu := mulOp_ae (volume.restrict D) q.continuous.stronglyMeasurable (fun x => q.norm_coe_le_norm x) u
  have hQu' : ∀ᵐ z ∂(volume.restrict D), (Qmul D q u : E3 → ℂ) z = q z * (u : E3 → ℂ) z := hQu
  have hKu : ∀ᵐ z ∂(muR F.R), (K uh : E3 → ℂ) z = q z * (u : E3 → ℂ) z := by
    filter_upwards [hK uh, huhd] with z b1 b2
    rw [b1, b2, ← hqe]
  have huheq : uh = inc F.k F.R y + (V'.comp K) uh := by
    apply Lp.ext
    have hu2 : (u : E3 → ℂ) =ᵐ[volume.restrict D] fun z => (L2lift (volume.restrict D) (PhiD F.k D) (embC y) : E3 → ℂ) z + (Vc F.k hDm hD (Qmul D q u) : E3 → ℂ) z := by
      have h1 : u = L2lift (volume.restrict D) (PhiD F.k D) (embC y) + Vc F.k hDm hD (Qmul D q u) := by rw [← hueq]; abel
      conv_lhs => rw [h1]
      exact Lp.coeFn_add _ _
    filter_upwards [huhd, hdown hu2, hincD y hy, Lp.coeFn_add (inc F.k F.R y) ((V'.comp K) uh), hdown (Vop_apply_ae (volume.restrict D) (PhiK_measurable F.k) (PhiK_L2_fin F.k hDm hD) (Qmul D q u)), VB_ae F.k F.R (K uh)] with z b1 b2 b3 b4 b5 b6
    rw [b1, b2, b3, b4, Pi.add_apply]
    congr 1
    have e1 : ((V'.comp K) uh : E3 → ℂ) z = (VB F.k F.R (K uh) : E3 → ℂ) z := by rw [hV']; rfl
    rw [e1, b6]
    refine Eq.trans b5 ?_
    rw [Vfun]
    have e2 : ∫ w, PhiK F.k (z, w) * (Qmul D q u : E3 → ℂ) w ∂(volume.restrict D) = ∫ w, PhiK F.k (z, w) * (q w * (u : E3 → ℂ) w) ∂(volume.restrict D) := by
      refine integral_congr_ae ?_
      filter_upwards [hQu'] with w hw
      rw [hw]
    rw [e2, hInt _ (fun w hw => by rw [hqs w hw]; ring)]
    refine integral_congr_ae ?_
    filter_upwards [hKu] with w hw
    rw [hw]
  have huhi : uh = ivO (V'.comp K) (inc F.k F.R y) := ivO_uniq hVK huheq
  have hW : Wq F.k hDm hD q (embC x) (embC y) = pair (muR F.R) (inc F.k F.R x) (K (ivO (V'.comp K) (inc F.k F.R y))) := by
    rw [Wq, ← hu, ← huhi, pair_apply, pair_apply]
    have hDf : volume D ≠ ⊤ := ((measure_mono hD).trans_lt measure_ball_lt_top).ne
    have e2 : ∫ z, (L2lift (volume.restrict D) (PhiD F.k D) (embC x) : E3 → ℂ) z * (Qmul D q u : E3 → ℂ) z ∂(volume.restrict D) =
        ∫ z, PhiK F.k (z, x) * (q z * (u : E3 → ℂ) z) ∂(volume.restrict D) := by
      refine integral_congr_ae ?_
      filter_upwards [hQu', phi_ae (k := F.k) hDm hDf hd₁ (hsep x hx)] with w hw hw2
      rw [hw, hw2]
    rw [e2, hInt _ (fun w hw => by rw [hqs w hw]; ring)]
    refine integral_congr_ae ?_
    filter_upwards [hKu, inc_ae (k := F.k) hd₀ hRd2 (hΓ x hx).1] with w hw hw2
    rw [hw, hw2, PhiK_symm]
  -- comparison
  obtain ⟨φx, hφx⟩ : ∃ φx, φx = inc F.k F.R x := ⟨_, rfl⟩
  obtain ⟨φy, hφy⟩ : ∃ φy, φy = inc F.k F.R y := ⟨_, rfl⟩
  have nx : ‖φx‖ ≤ Φ0 := by rw [hφx, hΦ0]; exact inc_norm hd₀ hRd2 (hΓ x hx).1
  have ny : ‖φy‖ ≤ Φ0 := by rw [hφy, hΦ0]; exact inc_norm hd₀ hRd2 (hΓ y hy).1
  have tx : ‖φx - F.PH n φx‖ ≤ C1 * (1 / 4) ^ n := by rw [hφx]; exact H1 n x (hΓ x hx).1 (hΓ x hx).2
  have ty : ‖φy - F.PH n φy‖ ≤ C1 * (1 / 4) ^ n := by rw [hφy]; exact H1 n y (hΓ y hy).1 (hΓ y hy).2
  obtain ⟨T1, hT1⟩ : ∃ T1, T1 = TK (F.Gn n) K := ⟨_, rfl⟩
  have hT1e : ∀ f, T1 f = K (ivO ((F.Gn n).comp K) f) := fun f => by rw [hT1]; rfl
  have hKn1 : ‖K‖ ≤ 1 := hKn.trans (by linarith)
  have hT1n : ∀ f, ‖T1 f‖ ≤ 2 * ‖f‖ := fun f => by
    rw [hT1e]
    calc _ ≤ ‖K‖ * ‖ivO ((F.Gn n).comp K) f‖ := K.le_opNorm _
      _ ≤ 1 * (2 * ‖f‖) := mul_le_mul hKn1 ((ivO_spec hGK).2.2 f) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hdiff : ‖K (ivO (V'.comp K) φy) - T1 φy‖ ≤ 4 * C2 * (1 / 4) ^ n * ‖φy‖ := by
    rw [hT1e, ← map_sub]
    obtain ⟨u1, hu1⟩ : ∃ u1, u1 = ivO (V'.comp K) φy := ⟨_, rfl⟩
    obtain ⟨u2, hu2⟩ : ∃ u2, u2 = ivO ((F.Gn n).comp K) φy := ⟨_, rfl⟩
    rw [← hu1, ← hu2]
    have s1 : u1 = φy + (V'.comp K) u1 := by have := (ivO_spec hVK).1 φy; rw [← hu1, sub_eq_iff_eq_add] at this; exact this
    have s2 : u2 = φy + ((F.Gn n).comp K) u2 := by have := (ivO_spec hGK).1 φy; rw [← hu2, sub_eq_iff_eq_add] at this; exact this
    have s3 : u1 - u2 = (V' - F.Gn n) (K u2) + (V'.comp K) (u1 - u2) := by
      have e : u1 - u2 = (V'.comp K) u1 - ((F.Gn n).comp K) u2 := by conv_lhs => rw [s1, s2]
                                                                     abel
      have e' := e
      simp only [ContinuousLinearMap.comp_apply] at e'
      rw [ContinuousLinearMap.sub_apply, map_sub]
      simp only [ContinuousLinearMap.comp_apply]
      rw [e']; abel
    have s4 := ivO_uniq hVK s3
    have n2 : ‖u2‖ ≤ 2 * ‖φy‖ := by rw [hu2]; exact (ivO_spec hGK).2.2 _
    have n3 : ‖(V' - F.Gn n) (K u2)‖ ≤ (C2 * (1 / 4) ^ n) * (1 * (2 * ‖φy‖)) := by
      refine ((V' - F.Gn n).le_opNorm _).trans (mul_le_mul (by rw [hV']; exact H2 n) ?_ (norm_nonneg _) (by positivity))
      exact (K.le_opNorm _).trans (mul_le_mul hKn1 n2 (norm_nonneg _) zero_le_one)
    calc _ ≤ ‖K‖ * ‖u1 - u2‖ := K.le_opNorm _
      _ ≤ 1 * (2 * ((C2 * (1 / 4) ^ n) * (1 * (2 * ‖φy‖)))) := by
          refine mul_le_mul hKn1 ?_ (norm_nonneg _) zero_le_one
          rw [s4]; exact ((ivO_spec hVK).2.2 _).trans (by gcongr)
      _ = _ := by ring
  rw [hW, pt, ← hφx, ← hφy, ← hT1]
  have e3 : pair (muR F.R) φx (K (ivO (V'.comp K) φy)) - pair (muR F.R) (F.PH n φx) (T1 (F.PH n φy)) =
      pair (muR F.R) φx (K (ivO (V'.comp K) φy) - T1 φy) + (pair (muR F.R) φx (T1 (φy - F.PH n φy)) + pair (muR F.R) (φx - F.PH n φx) (T1 (F.PH n φy))) := by
    simp only [map_sub, ContinuousLinearMap.sub_apply]; ring
  rw [e3]
  have hq4 : (0 : ℝ) ≤ (1 / 4) ^ n := by positivity
  have k1 : ‖pair (muR F.R) φx (K (ivO (V'.comp K) φy) - T1 φy)‖ ≤ Φ0 * (4 * C2 * (1 / 4) ^ n * Φ0) :=
    (pair_le _ _ _).trans (mul_le_mul nx (hdiff.trans (by gcongr)) (norm_nonneg _) hΦ00)
  have k2 : ‖pair (muR F.R) φx (T1 (φy - F.PH n φy))‖ ≤ Φ0 * (2 * (C1 * (1 / 4) ^ n)) :=
    (pair_le _ _ _).trans (mul_le_mul nx ((hT1n _).trans (by gcongr)) (norm_nonneg _) hΦ00)
  have k3 : ‖pair (muR F.R) (φx - F.PH n φx) (T1 (F.PH n φy))‖ ≤ (C1 * (1 / 4) ^ n) * (2 * Φ0) :=
    (pair_le _ _ _).trans (mul_le_mul tx ((hT1n _).trans (by gcongr; exact (F.PH_norm φy).trans ny)) (norm_nonneg _) (by positivity))
  calc _ ≤ Φ0 * (4 * C2 * (1 / 4) ^ n * Φ0) + (Φ0 * (2 * (C1 * (1 / 4) ^ n)) + (C1 * (1 / 4) ^ n) * (2 * Φ0)) :=
        (norm_add_le _ _).trans (add_le_add k1 ((norm_add_le _ _).trans (add_le_add k2 k3)))
    _ = _ := by ring

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.free_G
#print axioms PaperVerify.IM8.FM.inc_tail
#print axioms PaperVerify.IM8.FM.phys_end
