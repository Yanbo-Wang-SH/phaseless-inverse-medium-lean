import PaperVerify.IM8StBase
import PaperVerify.IM8StLowA
import PaperVerify.IM8FarZero

/-!
# steerlem, Step 2: projection on spheres

* `proj_V`: a source `g` supported in `B_b` and `ρ > b` ⇒
  `∫(Vg)(ρη)Y(η)dσ = -k y_l(kρ) ∫ j_l(k|w|)Y(ŵ)g(w)dw`;
* `src0`: at zero exterior potential `K_by_j + D_j = h^b_j + Σ_c t_{cj} K_bU_c`,
  `t_{cj} = iΩ_c⟨h_c, K_by_j + D_j⟩`;
* **`proj_fld`**: projection of the fields on `Y_a`.
-/

open MeasureTheory Metric Set
open PaperVerify.IM3 PaperVerify.PDE

namespace PaperVerify.IM8

theorem Kre_layer {k : ℝ} (hk : 0 < k) (l : ℕ) {p : E3 → ℝ} (hp : SH l p) {w : E3} {ρ : ℝ} (hw : ‖w‖ < ρ) :
    ∫ η : S2, Kre k (ρ • (η : E3), w) * (res p η : ℂ) ∂sigma2 = ((-(k * sby l (k * ρ)) * wav k l p w : ℝ) : ℂ) := by
  have h1 := add_formula hk l hp hw
  have hρ : 0 < ρ := (norm_nonneg w).trans_lt hw
  have hc : Continuous fun η : S2 => Phi k (ρ • (η : E3) - w) * (res p η : ℂ) := by
    refine Continuous.mul ?_ (Complex.continuous_ofReal.comp (res_cont hp))
    rw [continuous_iff_continuousAt]
    intro η
    have hne : ρ • (η : E3) - w ≠ 0 := by
      intro h
      have h2 : ‖ρ • (η : E3)‖ = ‖w‖ := by rw [sub_eq_zero.mp h]
      rw [norm_smul, norm_S2, mul_one, Real.norm_eq_abs, abs_of_pos hρ] at h2
      linarith
    exact ((Phi_contDiffAt k hne).continuousAt).comp (f := fun η : S2 => ρ • (η : E3) - w) (by fun_prop)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hi : Integrable (fun η : S2 => Phi k (ρ • (η : E3) - w) * (res p η : ℂ)) sigma2 :=
    Integrable.of_bound hc.aestronglyMeasurable C (Filter.Eventually.of_forall fun η => hC η (mem_univ _))
  have h2 : ∀ η : S2, Kre k (ρ • (η : E3), w) * (res p η : ℂ) = (((Phi k (ρ • (η : E3) - w) * (res p η : ℂ)).re : ℝ) : ℂ) := by
    intro η
    rw [Kre, PhiK_eq_Phi, Complex.re_mul_ofReal]; push_cast; ring
  simp_rw [h2]
  rw [integral_complex_ofReal]
  congr 1
  have h3 := (Complex.reCLM.integral_comp_comm hi)
  simp only [Complex.reCLM_apply] at h3
  rw [h3, h1]
  simp only [hl]
  simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]

theorem Kre_bd {k d : ℝ} (hd : 0 < d) {z w : E3} (h : d ≤ ‖z - w‖) : ‖Kre k (z, w)‖ ≤ d⁻¹ := by
  rw [Kre, Complex.norm_real]
  refine (Complex.abs_re_le_norm _).trans ((norm_PhiK_le k (z, w)).trans ?_)
  rw [Real.rpow_neg_one]
  exact inv_anti₀ hd h

theorem proj_V {k R b ρ : ℝ} (hk : 0 < k) (l : ℕ) {p : E3 → ℝ} (hp : SH l p) {g : XR R} (hg : SupB b R g) (hbρ : b < ρ) (hρ : 0 < ρ) :
    Integrable (fun η : S2 => pair (muR R) (Vz k R (ρ • (η : E3))) g * (res p η : ℂ)) sigma2 ∧
    ∫ η : S2, pair (muR R) (Vz k R (ρ • (η : E3))) g * (res p η : ℂ) ∂sigma2 =
      ((-(k * sby l (k * ρ)) : ℝ) : ℂ) * ∫ w, (wav k l p w : ℂ) * (g : E3 → ℂ) w ∂(muR R) := by
  set F : S2 → E3 → ℂ := fun η w => (ball (0 : E3) b).indicator (fun w => Kre k (ρ • (η : E3), w)) w * (g : E3 → ℂ) w * (res p η : ℂ) with hF
  have hgi : Integrable (g : E3 → ℂ) (muR R) := (Lp.memLp g).integrable (by norm_num)
  obtain ⟨Cy, hCy⟩ := isCompact_univ.exists_bound_of_continuousOn (res_cont hp).continuousOn
  have hρη : ∀ η : S2, ‖ρ • (η : E3)‖ = ρ := fun η => by rw [norm_smul, norm_S2, mul_one, Real.norm_eq_abs, abs_of_pos hρ]
  have hind : ∀ (η : S2) (w : E3), ‖(ball (0 : E3) b).indicator (fun w => Kre k (ρ • (η : E3), w)) w‖ ≤ (ρ - b)⁻¹ := by
    intro η w
    by_cases hw : w ∈ ball (0 : E3) b
    · rw [indicator_of_mem hw]
      refine Kre_bd (by linarith) ?_
      have h1 := norm_sub_norm_le (ρ • (η : E3)) w
      rw [hρη] at h1
      rw [mem_ball_zero_iff] at hw; linarith
    · rw [indicator_of_notMem hw, norm_zero]; exact inv_nonneg.mpr (by linarith)
  have hsm : StronglyMeasurable fun p : S2 × E3 => (ball (0 : E3) b).indicator (fun w => Kre k (ρ • (p.1 : E3), w)) p.2 := by
    have h1 : StronglyMeasurable fun p : S2 × E3 => Kre k (ρ • (p.1 : E3), p.2) :=
      (Kre_meas k).comp_measurable (g := fun p : S2 × E3 => (ρ • (p.1 : E3), p.2)) (by fun_prop)
    have h2 := h1.indicator (measurable_snd (α := S2) (β := E3) (measurableSet_ball (x := (0 : E3)) (ε := b)))
    convert h2 using 1
    funext p
    by_cases hp : p.2 ∈ ball (0 : E3) b
    · rw [indicator_of_mem (show p ∈ Prod.snd ⁻¹' ball (0 : E3) b from hp), indicator_of_mem hp]
    · rw [indicator_of_notMem (show p ∉ Prod.snd ⁻¹' ball (0 : E3) b from hp), indicator_of_notMem hp]
  have hFi : Integrable (Function.uncurry F) (sigma2.prod (muR R)) := by
    refine Integrable.mono' ((hgi.norm.const_mul ((ρ - b)⁻¹ * Cy)).comp_snd sigma2) ?_ (Filter.Eventually.of_forall ?_)
    · exact (hsm.aestronglyMeasurable.mul (hgi.aestronglyMeasurable.comp_snd)).mul
        ((Complex.continuous_ofReal.comp (res_cont hp)).stronglyMeasurable.comp_measurable measurable_fst).aestronglyMeasurable
    · rintro ⟨η, w⟩
      simp only [Function.uncurry, hF, norm_mul, Complex.norm_real]
      have h1 := hind η w
      have h2 := hCy η (mem_univ _)
      have : 0 ≤ (ρ - b)⁻¹ := inv_nonneg.mpr (by linarith)
      calc _ ≤ (ρ - b)⁻¹ * ‖(g : E3 → ℂ) w‖ * Cy := by gcongr
        _ = _ := by ring
  have h1 : ∀ η : S2, pair (muR R) (Vz k R (ρ • (η : E3))) g * (res p η : ℂ) = ∫ w, F η w ∂(muR R) := by
    intro η
    rw [pair_apply, ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [Vz_ae k R (ρ • (η : E3)), hg] with w h1 h2
    simp only [hF]
    by_cases hw : w ∈ ball (0 : E3) b
    · rw [indicator_of_mem hw, h1]
    · rw [h2 hw]; simp
  simp_rw [h1]
  refine ⟨hFi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hFi, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hg] with w h2
  simp only [hF]
  by_cases hw : w ∈ ball (0 : E3) b
  · simp only [indicator_of_mem hw]
    have e : ∀ η : S2, Kre k (ρ • (η : E3), w) * (g : E3 → ℂ) w * (res p η : ℂ) = (g : E3 → ℂ) w * (Kre k (ρ • (η : E3), w) * (res p η : ℂ)) :=
      fun η => by ring
    simp_rw [e]
    rw [integral_const_mul, Kre_layer hk l hp (by rw [mem_ball_zero_iff] at hw; linarith)]
    push_cast; ring
  · rw [h2 hw]; simp

namespace FM
variable {F : FM} {n : ℕ} {Kb : XR F.R →L[ℂ] XR F.R}

theorem wav_hb {g : XR F.R} (hg : SupB F.b F.R g) (a : WI n) :
    ∫ w, (wav F.k a.1 (ph a.1 a.2) w : ℂ) * (g : E3 → ℂ) w ∂(muR F.R) = (Real.sqrt (alSq a.1 F.k F.b) : ℂ) * pair (muR F.R) (F.hb' n a) g := by
  rw [pair_apply, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hs : Real.sqrt (alSq a.1 F.k F.b) ≠ 0 := (Real.sqrt_pos.mpr (alSq_pos a.1 F.hk F.hb F.hkb)).ne'
  filter_upwards [hg, hv_ae F.k F.b F.R a] with w h1 h2
  have h2' : (F.hb' n a : E3 → ℂ) w = (hfun F.k F.b a w : ℂ) := h2
  by_cases hw : w ∈ ball (0 : E3) F.b
  · rw [h2', hfun, indicator_of_mem hw]
    push_cast
    have : (Real.sqrt (alSq a.1 F.k F.b) : ℂ) ≠ 0 := by exact_mod_cast hs
    field_simp
  · rw [h1 hw]; simp

theorem hx_sphere (a : WI n) {ρ : ℝ} (hρ : 0 < ρ) (η : S2) :
    hx F.k F.R a (ρ • (η : E3)) = (Real.sqrt (alSq a.1 F.k F.R))⁻¹ * sbj a.1 (F.k * ρ) * res (ph a.1 a.2) η := by
  rw [hx, wav_polar F.k a.1 _ hρ, mul_assoc]

/-- Projection of the fields on `Y_a`. -/
theorem proj_fld {g : XR F.R} (hg : SupB F.b F.R g) (s : WI n → ℂ) (a : WI n) {ρ : ℝ} (hbρ : F.b < ρ) :
    Integrable (fun η : S2 => (∑ c, s c * (hx F.k F.R c (ρ • (η : E3)) : ℂ) + pair (muR F.R) (Vz F.k F.R (ρ • (η : E3))) g) * (res (ph a.1 a.2) η : ℂ)) sigma2 ∧
    ∫ η : S2, (∑ c, s c * (hx F.k F.R c (ρ • (η : E3)) : ℂ) + pair (muR F.R) (Vz F.k F.R (ρ • (η : E3))) g) * (res (ph a.1 a.2) η : ℂ) ∂sigma2 =
      s a * (((Real.sqrt (alSq a.1 F.k F.R))⁻¹ * sbj a.1 (F.k * ρ) : ℝ) : ℂ) +
        ((-(F.k * sby a.1 (F.k * ρ) * Real.sqrt (alSq a.1 F.k F.b)) : ℝ) : ℂ) * pair (muR F.R) (F.hb' n a) g := by
  have hρ : 0 < ρ := F.hb.trans hbρ
  obtain ⟨h1, h2⟩ := proj_V F.hk a.1 (ph_SH a.1 a.2) hg hbρ hρ
  have hY : ∀ c : WI n, Continuous (res (ph c.1 c.2)) := fun c => res_cont (ph_SH _ _)
  have h3 : ∀ c : WI n, Integrable (fun η : S2 => s c * (hx F.k F.R c (ρ • (η : E3)) : ℂ) * (res (ph a.1 a.2) η : ℂ)) sigma2 ∧
      ∫ η : S2, s c * (hx F.k F.R c (ρ • (η : E3)) : ℂ) * (res (ph a.1 a.2) η : ℂ) ∂sigma2 =
        s c * (((Real.sqrt (alSq c.1 F.k F.R))⁻¹ * sbj c.1 (F.k * ρ) : ℝ) : ℂ) * (if c = a then 1 else 0) := by
    intro c
    have e : ∀ η : S2, s c * (hx F.k F.R c (ρ • (η : E3)) : ℂ) * (res (ph a.1 a.2) η : ℂ) =
        s c * (((Real.sqrt (alSq c.1 F.k F.R))⁻¹ * sbj c.1 (F.k * ρ) : ℝ) : ℂ) * ((res (ph c.1 c.2) η * res (ph a.1 a.2) η : ℝ) : ℂ) := by
      intro η; rw [hx_sphere c hρ]; push_cast; ring
    simp_rw [e]
    refine ⟨((integrable_S2 ((hY c).mul (hY a))).ofReal).const_mul _, ?_⟩
    rw [integral_const_mul, integral_complex_ofReal, ph_ON']
    split_ifs <;> simp
  have e : ∀ η : S2, (∑ c, s c * (hx F.k F.R c (ρ • (η : E3)) : ℂ) + pair (muR F.R) (Vz F.k F.R (ρ • (η : E3))) g) * (res (ph a.1 a.2) η : ℂ) =
      ∑ c, s c * (hx F.k F.R c (ρ • (η : E3)) : ℂ) * (res (ph a.1 a.2) η : ℂ) +
        pair (muR F.R) (Vz F.k F.R (ρ • (η : E3))) g * (res (ph a.1 a.2) η : ℂ) := fun η => by rw [add_mul, Finset.sum_mul]
  simp_rw [e]
  have hs : Integrable (fun η : S2 => ∑ c, s c * (hx F.k F.R c (ρ • (η : E3)) : ℂ) * (res (ph a.1 a.2) η : ℂ)) sigma2 :=
    integrable_finsetSum _ fun c _ => (h3 c).1
  refine ⟨hs.add h1, ?_⟩
  rw [integral_add hs h1, h2, wav_hb hg, integral_finsetSum _ fun c _ => (h3 c).1]
  simp_rw [(h3 _).2]
  rw [Finset.sum_eq_single a (fun c _ hc => by rw [ite_eq_right hc, mul_zero]) (by simp), ite_eq_left rfl, mul_one]
  push_cast; ring

/-- `t_{cj} = iΩ_c⟨h_c, K_by_j + D_j⟩`. -/
noncomputable def tc {l0 : ℕ} (K Kb : XR F.R →L[ℂ] XR F.R) (j : JJ n l0) (c : WI n) : ℂ := F.iO n c * F.hp n c (K (F.yc n K Kb j) + F.Dj n Kb j)

theorem src0 (hKb : KB F Kb) {l0 : ℕ} (j : JJ n l0) :
    Kb (F.yc n Kb Kb j) + F.Dj n Kb j = F.hb' n j.1 + ∑ c, tc Kb Kb j c • Kb (F.Uc n Kb c) := by
  obtain ⟨y', hy'⟩ : ∃ y', y' = Vre F.k F.R (F.hb' n j.1) + ∑ c, tc Kb Kb j c • F.Uc n Kb c := ⟨_, rfl⟩
  have h1 : Kb y' + F.Dj n Kb j = F.hb' n j.1 + ∑ c, tc Kb Kb j c • Kb (F.Uc n Kb c) := by
    rw [hy', map_add, map_sum, Dj]
    simp only [map_smul]; abel
  obtain ⟨f, hf⟩ : ∃ f, f = Vre F.k F.R (F.Dj n Kb j) + ∑ c, tc Kb Kb j c • F.h n c := ⟨_, rfl⟩
  have h2 : y' = f + ((Vre F.k F.R).comp Kb) y' := by
    have h3 : Vre F.k F.R (Kb y' + F.Dj n Kb j) = Vre F.k F.R (F.hb' n j.1) + ∑ c, tc Kb Kb j c • Vre F.k F.R (Kb (F.Uc n Kb c)) := by
      rw [h1, map_add, map_sum]; simp only [map_smul]
    have h4 : ∑ c, tc Kb Kb j c • F.Uc n Kb c = ∑ c, tc Kb Kb j c • F.h n c + ∑ c, tc Kb Kb j c • Vre F.k F.R (Kb (F.Uc n Kb c)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      erw [← smul_add, ← Uc_eq hKb.half c]
    rw [ContinuousLinearMap.comp_apply, hf]
    rw [map_add] at h3
    calc y' = Vre F.k F.R (F.hb' n j.1) + (∑ c, tc Kb Kb j c • F.h n c + ∑ c, tc Kb Kb j c • Vre F.k F.R (Kb (F.Uc n Kb c))) := by rw [← h4]; exact hy'
      _ = (Vre F.k F.R (F.hb' n j.1) + ∑ c, tc Kb Kb j c • Vre F.k F.R (Kb (F.Uc n Kb c))) + ∑ c, tc Kb Kb j c • F.h n c := by abel
      _ = _ := by rw [← h3]; abel
  have h5 : F.yc n Kb Kb j = f + ((Vre F.k F.R).comp Kb) (F.yc n Kb Kb j) := by
    have h6 := yc_eq (n := n) (Kb := Kb) hKb.half j
    rw [F.Gn_eq n, Gw_apply] at h6
    have h7 : ∑ a, (Complex.I * (F.Om a.1 : ℂ) * F.hp n a (Kb (F.yc n Kb Kb j) + F.Dj n Kb j)) • F.h n a = ∑ c, tc Kb Kb j c • F.h n c := rfl
    rw [h7, map_add] at h6
    rw [ContinuousLinearMap.comp_apply, hf]
    conv_lhs => rw [h6]
    abel
  have h8 : F.yc n Kb Kb j = y' := (ivO_uniq (VK_half hKb.half) h5).trans (ivO_uniq (VK_half hKb.half) h2).symm
  rw [h8, h1]

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.proj_fld
#print axioms PaperVerify.IM8.FM.src0
