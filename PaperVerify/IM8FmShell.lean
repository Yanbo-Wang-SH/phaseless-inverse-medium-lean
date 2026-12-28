import PaperVerify.IM8ModFull
import PaperVerify.IM8Pairing
import PaperVerify.IM8FmWave

/-!
# Finite model 4: the shell space `ℋ_D`

`HsSp s = L²((1+|2πξ|²)^s dξ)` (`H^s` on the Fourier side, as in `IM8ModFull`). For `s > 3/2`:
* `ex x ∈ HsSp s`, `iF F x = ⟪ex x, F⟫ = ∫ e^{2πi x·ξ}F(ξ)dξ` (`iF_eq`), the inverse Fourier transform of `F`;
* **`iF_bd`**: `|iF F x| ≤ C_s‖F‖` (Sobolev embedding); `iF_meas`;
* **`shell A`**: the closed real subspace of those `F` for which `iF F` is real-valued and zero outside the closed
  set `A`; `A = {||z|-D(1-2/n)| ≤ D/n}` gives `ℋ_D`;
* **`mulS`**: `shell A →L[ℝ] (L²(B_R) →L L²(B_R))`, the operator of multiplication by `iF F`, `‖mulS‖ ≤ C_s`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace PaperVerify.IM8

variable {s : ℝ}

theorem wt_int (hs : 3 / 2 < s) : Integrable fun ξ : E3 => wt ξ ^ (-s) := by
  have h1 := integrable_rpow_neg_one_add_norm_sq (E := E3) (μ := volume) (r := 2 * s) (by simp; linarith)
  refine h1.mono' ((wt_cont.measurable.pow_const _).aestronglyMeasurable) (Eventually.of_forall fun ξ => ?_)
  have hw := wt_pos ξ
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hw _)]
  have h2 : 1 + ‖ξ‖ ^ 2 ≤ wt ξ := by
    unfold wt
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith [sq_nonneg ‖ξ‖]
  have h3 : (-(2 * s) / 2 : ℝ) = -s := by ring
  rw [h3]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)

noncomputable def exf (s : ℝ) (x ξ : E3) : ℂ :=
  ((wt ξ ^ (-s) : ℝ) : ℂ) * Complex.exp (-(((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I))

theorem exf_norm (x ξ : E3) : ‖exf s x ξ‖ = wt ξ ^ (-s) := by
  rw [exf, norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (wt_pos ξ) _)]

theorem exf_meas : Measurable fun p : E3 × E3 => exf s p.1 p.2 := by
  have h1 : Measurable fun p : E3 × E3 => ((wt p.2 ^ (-s) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp ((wt_cont.measurable.comp measurable_snd).pow_const _)
  have h2 : Continuous fun p : E3 × E3 => Complex.exp (-(((2 * Real.pi * inner ℝ p.2 p.1 : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  exact h1.mul h2.measurable

theorem exf_meas1 (x : E3) : Measurable (exf s x) := by
  have h1 : Measurable fun ξ : E3 => ((wt ξ ^ (-s) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (wt_cont.measurable.pow_const _)
  have h2 : Continuous fun ξ : E3 => Complex.exp (-(((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I)) := by fun_prop
  exact h1.mul h2.measurable

/-- `C_s² = ∫(1+|2πξ|²)^{-s}`. -/
noncomputable def CsE (s : ℝ) : ℝ≥0∞ := ∫⁻ ξ : E3, ENNReal.ofReal (wt ξ ^ (-s))

theorem CsE_fin (hs : 3 / 2 < s) : CsE s ≠ ∞ := by
  have h := (wt_int hs).lintegral_lt_top
  exact h.ne

theorem exf_lint (x : E3) : ∫⁻ ξ, ‖exf s x ξ‖ₑ ^ (2 : ℝ) ∂(nuT s) = CsE s := by
  unfold nuT CsE
  have hm : Measurable fun ξ : E3 => ‖exf s x ξ‖ₑ ^ (2 : ℝ) :=
    (exf_meas1 x).enorm.pow_const _
  rw [lintegral_withDensity_eq_lintegral_mul _ (wtT_meas s) hm]
  refine lintegral_congr fun ξ => ?_
  have hw := wt_pos ξ
  rw [Pi.mul_apply, ← ofReal_norm_eq_enorm, exf_norm, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← Real.rpow_mul hw.le, ← Real.rpow_add hw]
  congr 1; ring

theorem exf_memLp (hs : 3 / 2 < s) (x : E3) : MemLp (exf s x) 2 (nuT s) := by
  have hm : Measurable (exf s x) := exf_meas1 x
  rw [memLp_iff_eLpNorm_of_pos (by norm_num)]
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm.aestronglyMeasurable]
    have e : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [e, exf_lint]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (CsE_fin hs)

open Classical in
noncomputable def ex (s : ℝ) (x : E3) : HsSp s := if h : 3 / 2 < s then (exf_memLp h x).toLp _ else 0

noncomputable def Cs (s : ℝ) : ℝ := Real.sqrt (CsE s).toReal

theorem ex_norm (hs : 3 / 2 < s) (x : E3) : ‖ex s x‖ ≤ Cs s := by
  have hm : Measurable (exf s x) := exf_meas1 x
  rw [ex, dif_pos hs, Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm.aestronglyMeasurable]
  have e : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [e, exf_lint, Cs, Real.sqrt_eq_rpow, ENNReal.toReal_rpow]

/-- The inverse Fourier transform `∫ e^{2πi x·ξ}F(ξ)dξ`. -/
noncomputable def iF (F : HsSp s) (x : E3) : ℂ := inner ℂ (ex s x) F

theorem iF_bd (hs : 3 / 2 < s) (F : HsSp s) (x : E3) : ‖iF F x‖ ≤ Cs s * ‖F‖ :=
  (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (ex_norm hs x) (norm_nonneg _))

theorem iF_nu (hs : 3 / 2 < s) (F : HsSp s) (x : E3) :
    iF F x = ∫ ξ, (starRingEnd ℂ) (exf s x ξ) * F ξ ∂(nuT s) := by
  rw [iF, L2.inner_def]
  refine integral_congr_ae ?_
  have h1 : (ex s x : E3 → ℂ) =ᵐ[nuT s] exf s x := by
    rw [ex, dif_pos hs]; exact MemLp.coeFn_toLp _
  filter_upwards [h1] with ξ hξ
  rw [hξ, RCLike.inner_apply]; ring

theorem iF_eq (hs : 3 / 2 < s) (F : HsSp s) (x : E3) :
    iF F x = ∫ ξ, Complex.exp (((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) * F ξ := by
  have key : ∀ g : E3 → ℂ, ∫ ξ, g ξ ∂(nuT s) = ∫ ξ, (ENNReal.ofReal (wt ξ ^ s)).toReal • g ξ := by
    intro g
    unfold nuT
    exact integral_withDensity_eq_integral_toReal_smul (wtT_meas s) (Eventually.of_forall fun ξ => ENNReal.ofReal_lt_top) g
  rw [iF_nu hs, key]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have hw := wt_pos ξ
  have h1 : ((wt ξ ^ s : ℝ) : ℂ) * ((wt ξ ^ (-s) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hw]; simp
  simp only []
  rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, exf, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  have h2 : (starRingEnd ℂ) (-(((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I)) =
      ((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I := by
    rw [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [h2]
  calc _ = (((wt ξ ^ s : ℝ) : ℂ) * ((wt ξ ^ (-s) : ℝ) : ℂ)) *
        (Complex.exp (((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) * F ξ) := by ring
    _ = _ := by rw [h1, one_mul]

theorem iF_meas (hs : 3 / 2 < s) (F : HsSp s) : StronglyMeasurable (iF F) := by
  have e : iF F = fun x => ∫ ξ, Complex.exp (((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) * F ξ :=
    funext (iF_eq hs F)
  rw [e]
  have h1 : StronglyMeasurable fun p : E3 × E3 =>
      Complex.exp (((2 * Real.pi * inner ℝ p.2 p.1 : ℝ) : ℂ) * Complex.I) * F p.2 := by
    have c : Continuous fun p : E3 × E3 => Complex.exp (((2 * Real.pi * inner ℝ p.2 p.1 : ℝ) : ℂ) * Complex.I) := by
      fun_prop
    exact c.stronglyMeasurable.mul ((Lp.stronglyMeasurable F).comp_measurable measurable_snd)
  exact h1.integral_prod_right

theorem iF_add (F G : HsSp s) (x : E3) : iF (F + G) x = iF F x + iF G x := inner_add_right _ _ _
theorem iF_smulR (c : ℝ) (F : HsSp s) (x : E3) : iF (c • F) x = c * iF F x := by
  have e : c • F = (c : ℂ) • F := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c F, Lp.coeFn_smul (c : ℂ) F] with ξ h1 h2
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [iF, e, inner_smul_right]; rfl

/-- The closed real subspace of functions that are real-valued and zero outside `A`. -/
noncomputable def shell (s : ℝ) (A : Set E3) : Submodule ℝ (HsSp s) where
  carrier := {F | (∀ x, (iF F x).im = 0) ∧ ∀ x ∉ A, iF F x = 0}
  zero_mem' := by
    have h : ∀ x, iF (0 : HsSp s) x = 0 := fun x => inner_zero_right _
    exact ⟨fun x => by rw [h]; rfl, fun x _ => h x⟩
  add_mem' := fun {F G} hF hG => ⟨fun x => by rw [iF_add, Complex.add_im, hF.1, hG.1, add_zero],
    fun x hx => by rw [iF_add, hF.2 x hx, hG.2 x hx, add_zero]⟩
  smul_mem' := fun c F hF => ⟨fun x => by rw [iF_smulR, Complex.im_ofReal_mul, hF.1, mul_zero],
    fun x hx => by rw [iF_smulR, hF.2 x hx, mul_zero]⟩

theorem shell_closed (s : ℝ) (A : Set E3) : IsClosed (shell s A : Set (HsSp s)) := by
  have hc : ∀ x : E3, Continuous fun F : HsSp s => iF F x := fun x => (innerSL ℂ (ex s x)).continuous
  have e : (shell s A : Set (HsSp s)) = (⋂ x, {F | (iF F x).im = 0}) ∩ ⋂ x ∈ Aᶜ, {F | iF F x = 0} := by
    ext F; simp [shell]
  rw [e]
  exact (isClosed_iInter fun x => isClosed_eq (Complex.continuous_im.comp (hc x)) continuous_const).inter
    (isClosed_biInter fun x _ => isClosed_eq (hc x) continuous_const)

instance (s : ℝ) (A : Set E3) : CompleteSpace (shell s A) := (shell_closed s A).completeSpace_coe

/-- The multiplication operator of `x ∈ ℋ_D`. -/
noncomputable def mulF (hs : 3 / 2 < s) (R : ℝ) (F : HsSp s) : XR R →L[ℂ] XR R :=
  mulOp _ (iF_meas hs F) (iF_bd hs F)

theorem mulF_norm (hs : 3 / 2 < s) (R : ℝ) (F : HsSp s) : ‖mulF hs R F‖ ≤ Cs s * ‖F‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (mulOpL_norm_le _ (iF_meas hs F) (iF_bd hs F))

noncomputable def mulS (hs : 3 / 2 < s) (R : ℝ) (A : Set E3) : shell s A →L[ℝ] (XR R →L[ℂ] XR R) :=
  LinearMap.mkContinuous
    { toFun := fun F => mulF hs R F.1
      map_add' := fun F G => by
        ext1 u
        rw [ContinuousLinearMap.add_apply]
        apply Lp.ext
        filter_upwards [mulOp_ae _ (iF_meas hs (F + G).1) (iF_bd hs (F + G).1) u, mulOp_ae _ (iF_meas hs F.1) (iF_bd hs F.1) u,
          mulOp_ae _ (iF_meas hs G.1) (iF_bd hs G.1) u, Lp.coeFn_add (mulF hs R F.1 u) (mulF hs R G.1 u)] with x h1 h2 h3 h4
        rw [h4, Pi.add_apply]
        change (mulOp _ _ _ u : E3 → ℂ) x = (mulOp _ _ _ u : E3 → ℂ) x + (mulOp _ _ _ u : E3 → ℂ) x
        rw [h1, h2, h3]
        have : iF (F + G).1 x = iF F.1 x + iF G.1 x := iF_add _ _ _
        rw [this]; ring
      map_smul' := fun c F => by
        ext1 u
        rw [ContinuousLinearMap.smul_apply, RingHom.id_apply]
        apply Lp.ext
        filter_upwards [mulOp_ae _ (iF_meas hs (c • F).1) (iF_bd hs (c • F).1) u, mulOp_ae _ (iF_meas hs F.1) (iF_bd hs F.1) u,
          Lp.coeFn_smul c (mulF hs R F.1 u)] with x h1 h2 h4
        rw [h4, Pi.smul_apply]
        change (mulOp _ _ _ u : E3 → ℂ) x = c • (mulOp _ _ _ u : E3 → ℂ) x
        rw [h1, h2]
        have : iF (c • F).1 x = c * iF F.1 x := iF_smulR _ _ _
        rw [this, Complex.real_smul]; ring } (Cs s) (fun F => mulF_norm hs R F.1)

theorem mulS_norm (hs : 3 / 2 < s) (R : ℝ) (A : Set E3) : ‖mulS hs R A‖ ≤ Cs s :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

end PaperVerify.IM8

#print axioms PaperVerify.IM8.iF_eq
#print axioms PaperVerify.IM8.mulS_norm
