import PaperVerify.IM8PmPath
import PaperVerify.IM8SmpLower

/-!
# Sobolev norms of the endpoint potentials

* `four_iF`: `G ∈ ℋ^s` (Fourier side) with `iF G` supported in a compact set ⇒ `𝓕(iF G) = G` a.e.;
* **`hs_comb`**: `g = f + iF G` (`f` Schwartz) ⇒ `g` is admissible and
  `|‖g‖_{H^t} - ‖f‖_{H^t}| ≤ ‖G‖_{H^s}` (`0 ≤ t ≤ s`);
* `us_shell`: the sum of bumps is in the image of `iF`, with a norm bound; `prof_ex`: a bump profile exists.
-/

open MeasureTheory Metric Set Filter Topology FourierTransform
open scoped Real ENNReal ContDiff SchwartzMap

namespace PaperVerify.IM8

variable {s : ℝ}

theorem vol_ac (s : ℝ) : (volume : Measure E3) ≪ nuT s := by
  unfold nuT
  refine withDensity_absolutelyContinuous' (wtT_meas s).aemeasurable (Eventually.of_forall fun ξ => ?_)
  have := wt_pos ξ
  simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity

theorem G_int (hs : 3 / 2 < s) (G : HsSp s) : Integrable (G : E3 → ℂ) := by
  have h1 : Integrable (fun ξ => ‖(G : E3 → ℂ) ξ‖ ^ 2) (nuT s) := (Lp.memLp G).integrable_norm_pow (p := 2) (by norm_num)
  have h2 : Integrable (fun ξ => wt ξ ^ s * ‖(G : E3 → ℂ) ξ‖ ^ 2) := by
    unfold nuT at h1
    rw [integrable_withDensity_iff_integrable_smul' (wtT_meas s) (Eventually.of_forall fun ξ => ENNReal.ofReal_lt_top)] at h1
    refine h1.congr (Eventually.of_forall fun ξ => ?_)
    have := wt_pos ξ
    simp only [smul_eq_mul]; rw [ENNReal.toReal_ofReal (by positivity)] <;> rfl
  have hm : AEStronglyMeasurable (G : E3 → ℂ) volume := (Lp.aestronglyMeasurable G).mono_ac (vol_ac s)
  refine ((h2.add (wt_int hs)).div_const 2).mono' hm (Eventually.of_forall fun ξ => ?_)
  have hw := wt_pos ξ
  obtain ⟨a, ha⟩ : ∃ a, a = wt ξ ^ (s / 2) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have e1 : wt ξ ^ s = a ^ 2 := by rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hw.le]; norm_num
  have e2 : wt ξ ^ (-s) = a⁻¹ ^ 2 := by rw [Real.rpow_neg hw.le, e1, inv_pow]
  simp only [Pi.add_apply]
  rw [e1, e2]
  have h3 := two_mul_le_add_sq (a * ‖(G : E3 → ℂ) ξ‖) a⁻¹
  have e3 : 2 * (a * ‖(G : E3 → ℂ) ξ‖) * a⁻¹ = 2 * ‖(G : E3 → ℂ) ξ‖ := by field_simp
  rw [e3, mul_pow] at h3; linarith

theorem iF_inv (hs : 3 / 2 < s) (G : HsSp s) (x : E3) : iF G x = 𝓕⁻ (G : E3 → ℂ) x := by
  rw [iF_eq hs, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [smul_eq_mul]

theorem inv_sa {φ G : E3 → ℂ} (hφ : Integrable φ) (hG : Integrable G) : ∫ x, 𝓕⁻ φ x • G x = ∫ ξ, φ ξ • 𝓕⁻ G ξ := by
  let L : E3 →ₗ[ℝ] E3 →ₗ[ℝ] ℝ := -innerₗ E3
  have hL : Continuous fun p : E3 × E3 => L p.1 p.2 := (continuous_inner (𝕜 := ℝ) (E := E3)).neg
  have hflip : L.flip = L := LinearMap.ext fun a => LinearMap.ext fun b => by
    simp only [L, LinearMap.flip_apply, LinearMap.neg_apply, innerₗ_apply_apply]; rw [real_inner_comm]
  have key := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := L) (μ := (volume : Measure E3)) (ν := (volume : Measure E3)) (e := 𝐞) (f := φ) (g := G)
    Real.continuous_fourierChar hL hφ hG
  rw [hflip] at key
  exact key

theorem iF_cont (hs : 3 / 2 < s) (G : HsSp s) : Continuous (iF G) := by
  have hL : Continuous fun p : E3 × E3 => (-innerₗ E3) p.1 p.2 := (continuous_inner (𝕜 := ℝ) (E := E3)).neg
  have h : Continuous (𝓕⁻ (G : E3 → ℂ)) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hL (G_int hs G)
  have e : iF G = 𝓕⁻ (G : E3 → ℂ) := funext (iF_inv hs G)
  rw [e]; exact h

theorem four_iF (hs : 3 / 2 < s) (G : HsSp s) {K : Set E3} (hK : IsCompact K) (hG : ∀ x ∉ K, iF G x = 0) : 𝓕 (iF G) =ᵐ[volume] (G : E3 → ℂ) := by
  have hgi : Integrable (iF G) := (iF_cont hs G).integrable_of_hasCompactSupport (HasCompactSupport.intro hK hG)
  have hcont : Continuous (𝓕 (iF G)) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ) (E := E3)) hgi
  refine ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable (G_int hs G).locallyIntegrable fun φ0 hφ0 hφc => ?_
  let φ : 𝓢(E3, ℂ) := HasCompactSupport.toSchwartzMap (f := fun x => (φ0 x : ℂ)) (hφc.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero) (Complex.ofRealCLM.contDiff.comp hφ0)
  have hφv : ∀ x, φ x = (φ0 x : ℂ) := fun x => rfl
  -- `φ = 𝓕⁻ ψ`, `ψ = 𝓕 φ`
  let ψ : 𝓢(E3, ℂ) := 𝓕 φ
  have h1 : ∀ x, 𝓕⁻ (ψ : E3 → ℂ) x = φ x := fun x => by
    show 𝓕⁻ ((𝓕 φ : 𝓢(E3, ℂ)) : E3 → ℂ) x = φ x
    rw [← SchwartzMap.fourierInv_coe, FourierPair.fourierInv_fourier_eq (E := 𝓢(E3, ℂ)) (F := 𝓢(E3, ℂ)) φ]
  have e1 := inv_sa ψ.integrable (G_int hs G)
  have e2 : ∫ x, (φ x) • 𝓕 (iF G) x = ∫ x, 𝓕 (φ : E3 → ℂ) x • iF G x := by
    have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E3) (μ := (volume : Measure E3)) (ν := (volume : Measure E3)) (e := 𝐞) (f := (φ : E3 → ℂ)) (g := iF G)
      Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ) (E := E3)) φ.integrable hgi
    have hfl : (innerₗ E3).flip = innerₗ E3 := LinearMap.ext fun a => LinearMap.ext fun b => by simp only [LinearMap.flip_apply, innerₗ_apply_apply]; rw [real_inner_comm]
    rw [hfl] at this
    exact this.symm
  have e3 : ∀ x, 𝓕 (φ : E3 → ℂ) x = ψ x := fun x => by simp [ψ, SchwartzMap.fourier_coe]
  calc ∫ x, φ0 x • 𝓕 (iF G) x = ∫ x, (φ x) • 𝓕 (iF G) x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hφv, Complex.real_smul, smul_eq_mul]
    _ = ∫ x, ψ x • 𝓕⁻ (G : E3 → ℂ) x := by
        rw [e2]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [e3, iF_inv hs]
    _ = ∫ x, 𝓕⁻ (ψ : E3 → ℂ) x • (G : E3 → ℂ) x := e1.symm
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [h1, hφv, Complex.real_smul, smul_eq_mul]

/-- **Comparison of norms**. -/
theorem hs_comb (hs : 3 / 2 < s) (f : 𝓢(E3, ℂ)) (G : HsSp s) {K : Set E3} (hK : IsCompact K) (hf : ∀ x ∉ K, f x = 0) (hG : ∀ x ∉ K, iF G x = 0) :
    Adm K (fun x => f x + iF G x) ∧ ∀ t : ℝ, t ≤ s → nW t (fun x => f x + iF G x) ≠ ⊤ ∧
      hsN t (fun x => f x + iF G x) ≤ Real.sqrt (hsr t f) + ‖G‖ ∧ Real.sqrt (hsr t f) ≤ hsN t (fun x => f x + iF G x) + ‖G‖ := by
  have hGi := G_int hs G
  have hgi : Integrable (iF G) := (iF_cont hs G).integrable_of_hasCompactSupport (HasCompactSupport.intro hK hG)
  have hfour : 𝓕 (fun x => f x + iF G x) =ᵐ[volume] fun ξ => 𝓕 (f : E3 → ℂ) ξ + (G : E3 → ℂ) ξ := by
    filter_upwards [four_iF hs G hK hG] with ξ h1
    rw [← h1]
    have h2 := fourier_sub_eq f.integrable (hgi.neg) ξ
    have h3 : 𝓕 (-(iF G)) ξ = -𝓕 (iF G) ξ := by
      have h4 := fourier_sub_eq (f := fun _ : E3 => (0 : ℂ)) (integrable_zero _ _ _) hgi ξ
      have h5 : 𝓕 (fun _ : E3 => (0 : ℂ)) ξ = 0 := by rw [Real.fourier_eq']; simp
      rw [h5, zero_sub] at h4
      rw [h4]; exact congrArg (fun g : E3 → ℂ => 𝓕 g ξ) (by funext x; simp)
    rw [h3, sub_neg_eq_add] at h2
    rw [h2]; exact congrArg (fun g : E3 → ℂ => 𝓕 g ξ) (by funext x; simp)
  have hfsi : Integrable (𝓕 (f : E3 → ℂ)) := by rw [← SchwartzMap.fourier_coe]; exact (𝓕 f : 𝓢(E3, ℂ)).integrable
  have hAdm : Adm K (fun x => f x + iF G x) := ⟨f.continuous.add (iF_cont hs G), fun x hx => by simp only [hf x hx, hG x hx, add_zero], (hfsi.add hGi).congr hfour.symm⟩
  have hAf : Adm K (f : E3 → ℂ) := ⟨f.continuous, hf, hfsi⟩
  refine ⟨hAdm, fun t hts => ?_⟩
  have hac : nuT t ≪ volume := by unfold nuT; exact withDensity_absolutelyContinuous _ _
  have hmono : nuT t ≤ nuT s := by
    unfold nuT
    refine withDensity_mono (Eventually.of_forall fun ξ => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (wt_ge ξ) hts))
  have hGm : MemLp (G : E3 → ℂ) 2 (nuT t) := (Lp.memLp G).mono_measure hmono
  have hff : nW t (f : E3 → ℂ) ≠ ⊤ := by rw [nW_schwartz]; exact ENNReal.ofReal_ne_top
  have hfm := memT hK hAf hff
  have hfourt : 𝓕 (fun x => f x + iF G x) =ᵐ[nuT t] fun ξ => 𝓕 (f : E3 → ℂ) ξ + (G : E3 → ℂ) ξ := hac.ae_le hfour
  have hsm : MemLp (𝓕 (fun x => f x + iF G x)) 2 (nuT t) := (memLp_congr_ae hfourt).mpr (hfm.add hGm)
  have hfin : nW t (fun x => f x + iF G x) ≠ ⊤ := by
    rw [← lint_nuT hK hAdm t]
    have h1 := hsm.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hsm.aestronglyMeasurable] at h1
    have e : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [e] at h1
    intro h2
    rw [h2, ENNReal.top_rpow_of_pos (by norm_num)] at h1
    exact lt_irrefl _ h1
  have hg := memT hK hAdm hfin
  have n1 : ‖hg.toLp _‖ = hsN t (fun x => f x + iF G x) := normT hK hAdm hfin
  have n2 : ‖hfm.toLp _‖ = Real.sqrt (hsr t f) := by rw [normT hK hAf hff, hsN_schwartz]
  have n3 : ‖hGm.toLp _‖ ≤ ‖G‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp G).eLpNorm_ne_top (eLpNorm_mono_measure _ hmono)
  have e4 : hg.toLp _ = hfm.toLp _ + hGm.toLp _ := by
    rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ hfourt
  refine ⟨hfin, ?_, ?_⟩
  · rw [← n1, ← n2, e4]; exact (norm_add_le _ _).trans (by linarith)
  · rw [← n1, ← n2]
    have : hfm.toLp _ = hg.toLp _ - hGm.toLp _ := by rw [e4]; abel
    rw [this]; exact (norm_sub_le _ _).trans (by linarith)

theorem iF_sum (hs : 3 / 2 < s) {ι : Type*} (T : Finset ι) (F : ι → HsSp s) (x : E3) : iF (∑ i ∈ T, F i) x = ∑ i ∈ T, iF (F i) x := by
  simp only [iF]; exact inner_sum _ _ _

/-- The sum of bumps. -/
theorem us_shell (Φ : Prof) (hs : 3 / 2 < s) (N : Finset E3) {μ r : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ G : HsSp s, (∀ x, iF G x = (Φ.us N μ r x : ℂ)) ∧ ‖G‖ ≤ N.card * (μ * (Φ.Cp s * r ^ (-(s + 3 / 2)))) := by
  choose F hF hFn using fun w : E3 => Φ.shell_bump hs (A := Set.univ) hr hr1 (y := w) (subset_univ _)
  refine ⟨∑ w ∈ N, μ • (F w : HsSp s), fun x => ?_, ?_⟩
  · rw [iF_sum hs, Prof.us, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun w _ => by rw [iF_smulR, hF]; push_cast; rfl
  · refine (norm_sum_le_of_le _ fun w _ => (?_ : ‖μ • (F w : HsSp s)‖ ≤ μ * (Φ.Cp s * r ^ (-(s + 3 / 2))))).trans (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
    rw [norm_smul, Real.norm_of_nonneg hμ]; gcongr; exact hFn w

theorem prof_ex : Nonempty Prof := by
  let b : ContDiffBump (0 : E3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨⟨b.normed volume, b.contDiff_normed, fun x hx => ?_, fun x => b.nonneg_normed x, b.integral_normed⟩⟩
  have h1 : x ∉ tsupport (b.normed volume) := by rw [b.tsupport_normed_eq, mem_closedBall_zero_iff]; exact not_le.mpr hx
  exact image_eq_zero_of_notMem_tsupport h1

end PaperVerify.IM8

#print axioms PaperVerify.IM8.hs_comb
#print axioms PaperVerify.IM8.us_shell
#print axioms PaperVerify.IM8.prof_ex
