import PaperVerify.IM8FmShell

/-!
# lem:poles, Step 1: unit-mass bumps in the shell space

`φ` is a smooth real function supported in `B̄(0,1)`. `bmp φ ε y x = ε⁻³φ(ε⁻¹(x-y))`.
**`shell_bump`**: `B̄(y,ε) ⊆ A` ⇒ there is `F ∈ shell s A` with `iF F = bmp φ ε y` and `‖F‖ ≤ C_φ ε^{-(s+3/2)}`,
which is the bound `C E_{j+1}^{s+3/2}`, by dilation, for the `H^s` norm of the averaging function in the paper.
-/

open MeasureTheory Metric Set Filter SchwartzMap FourierTransform
open scoped ENNReal ContDiff

namespace PaperVerify.IM8

variable {s : ℝ}

/-- `ε⁻³φ(ε⁻¹(x-y))`. -/
noncomputable def bmp (φ : E3 → ℝ) (ε : ℝ) (y x : E3) : ℝ := (ε ^ 3)⁻¹ * φ (ε⁻¹ • (x - y))

/-- A fixed bump function. -/
structure Prof where
  φ : E3 → ℝ
  smooth : ContDiff ℝ ∞ φ
  supp : ∀ x, 1 < ‖x‖ → φ x = 0
  nonneg : ∀ x, 0 ≤ φ x
  one : ∫ x, φ x = 1

namespace Prof
variable (Φ : Prof)

theorem cs : HasCompactSupport Φ.φ :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E3) 1) fun x hx => Φ.supp x (by simpa using hx)

noncomputable def S : 𝓢(E3, ℂ) :=
  (Φ.cs.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp Φ.smooth)

theorem S_apply (x : E3) : Φ.S x = (Φ.φ x : ℂ) := rfl

/-- The Fourier-side function `e^{-2πi y·ξ} φ̂(εξ)`. -/
noncomputable def ff (ε : ℝ) (y ξ : E3) : ℂ :=
  Complex.exp (-(((2 * Real.pi * inner ℝ ξ y : ℝ) : ℂ) * Complex.I)) * 𝓕 Φ.S (ε • ξ)

theorem ff_cont (ε : ℝ) (y : E3) : Continuous (Φ.ff ε y) := by
  have h1 : Continuous fun ξ : E3 => 𝓕 Φ.S (ε • ξ) := (𝓕 Φ.S).continuous.comp (continuous_const_smul ε)
  have h2 : Continuous fun ξ : E3 => Complex.exp (-(((2 * Real.pi * inner ℝ ξ y : ℝ) : ℂ) * Complex.I)) := by fun_prop
  exact h2.mul h1

theorem ff_norm (ε : ℝ) (y ξ : E3) : ‖Φ.ff ε y ξ‖ = ‖𝓕 Φ.S (ε • ξ)‖ := by
  rw [ff, norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- `I_φ = ∫(1+|2πη|²)^s|φ̂(η)|²dη`. -/
noncomputable def I (s : ℝ) : ℝ := hsr s Φ.S

theorem wt_scale (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (ξ : E3) :
    wt ξ ^ s ≤ ε ^ (-(2 * s)) * wt (ε • ξ) ^ s := by
  have h1 : wt ξ ≤ (ε ^ 2)⁻¹ * wt (ε • ξ) := by
    unfold wt
    have e : ‖(2 * Real.pi) • ε • ξ‖ ^ 2 = ε ^ 2 * ‖(2 * Real.pi) • ξ‖ ^ 2 := by
      rw [smul_comm, norm_smul ε, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [e, mul_add, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul, mul_one]
    gcongr
    exact (one_le_inv₀ (by positivity)).mpr (pow_le_one₀ hε.le hε1)
  calc wt ξ ^ s ≤ ((ε ^ 2)⁻¹ * wt (ε • ξ)) ^ s := Real.rpow_le_rpow (wt_pos ξ).le h1 hs
    _ = ((ε ^ 2)⁻¹) ^ s * wt (ε • ξ) ^ s := Real.mul_rpow (by positivity) (wt_pos _).le
    _ = _ := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_neg hε.le, ← Real.rpow_mul hε.le]
        congr 1; push_cast; ring

theorem ff_lint (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (y : E3) :
    ∫⁻ ξ, ‖Φ.ff ε y ξ‖ₑ ^ (2 : ℝ) ∂(nuT s) ≤ ENNReal.ofReal (ε ^ (-(2 * s + 3)) * Φ.I s) := by
  have hm : Measurable fun ξ : E3 => ‖Φ.ff ε y ξ‖ₑ ^ (2 : ℝ) := (Φ.ff_cont ε y).measurable.enorm.pow_const _
  have hint : Integrable fun η : E3 => wt η ^ s * ‖𝓕 Φ.S η‖ ^ 2 := hsr_integrable s Φ.S
  have hint2 : Integrable fun ξ : E3 => ε ^ (-(2 * s)) * (wt (ε • ξ) ^ s * ‖𝓕 Φ.S (ε • ξ)‖ ^ 2) :=
    (hint.comp_smul hε.ne').const_mul _
  unfold nuT
  rw [lintegral_withDensity_eq_lintegral_mul _ (wtT_meas s) hm]
  calc ∫⁻ ξ, _ ≤ ∫⁻ ξ : E3, ENNReal.ofReal (ε ^ (-(2 * s)) * (wt (ε • ξ) ^ s * ‖𝓕 Φ.S (ε • ξ)‖ ^ 2)) := by
        refine lintegral_mono fun ξ => ?_
        have hw := wt_pos ξ
        rw [Pi.mul_apply, ← ofReal_norm_eq_enorm, ff_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [Real.rpow_two, ← mul_assoc]
        gcongr
        exact wt_scale hs hε hε1 ξ
    _ = ENNReal.ofReal (∫ ξ : E3, ε ^ (-(2 * s)) * (wt (ε • ξ) ^ s * ‖𝓕 Φ.S (ε • ξ)‖ ^ 2)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint2]
        refine Eventually.of_forall fun ξ => ?_
        have := wt_pos (ε • ξ)
        positivity
    _ = _ := by
        congr 1
        rw [integral_const_mul, Measure.integral_comp_smul volume (fun η : E3 => wt η ^ s * ‖𝓕 Φ.S η‖ ^ 2) ε]
        have h3 : |(ε ^ Module.finrank ℝ E3)⁻¹| = ε ^ (-(3 : ℝ)) := by
          rw [abs_of_pos (by positivity), Real.rpow_neg hε.le]
          norm_num
        rw [h3, smul_eq_mul, ← mul_assoc, ← Real.rpow_add hε, I, hsr]
        congr 2; ring

theorem ff_memLp (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (y : E3) : MemLp (Φ.ff ε y) 2 (nuT s) := by
  have hm := (Φ.ff_cont ε y).measurable
  rw [memLp_iff_eLpNorm_of_pos (by norm_num)]
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm.aestronglyMeasurable]
    have e : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [e]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Φ.ff_lint hs hε hε1 y))

theorem ff_inv {ε : ℝ} (hε : 0 < ε) (y x : E3) :
    ∫ ξ, Complex.exp (((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) * Φ.ff ε y ξ = (bmp Φ.φ ε y x : ℂ) := by
  have h1 : ∀ ξ : E3, Complex.exp (((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) * Φ.ff ε y ξ =
      (fun η : E3 => Complex.exp (((2 * Real.pi * inner ℝ η (ε⁻¹ • (x - y)) : ℝ) : ℂ) * Complex.I) * 𝓕 Φ.S η) (ε • ξ) := by
    intro ξ
    simp only [ff]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc ε, mul_inv_cancel₀ hε.ne', one_mul, inner_sub_right]
    push_cast; ring
  have h0 := Measure.integral_comp_smul volume (fun η : E3 =>
    Complex.exp (((2 * Real.pi * inner ℝ η (ε⁻¹ • (x - y)) : ℝ) : ℂ) * Complex.I) * 𝓕 Φ.S η) ε
  refine ((integral_congr_ae (Eventually.of_forall h1)).trans h0).trans ?_
  have h2 : ∫ η : E3, Complex.exp (((2 * Real.pi * inner ℝ η (ε⁻¹ • (x - y)) : ℝ) : ℂ) * Complex.I) * 𝓕 Φ.S η =
      Φ.S (ε⁻¹ • (x - y)) := by
    have h3 : (𝓕⁻ (𝓕 Φ.S)) (ε⁻¹ • (x - y)) = Φ.S (ε⁻¹ • (x - y)) := by rw [fourierInv_fourier_eq]
    rw [← h3, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    simp only [smul_eq_mul]
  rw [h2, S_apply, bmp]
  have h4 : |(ε ^ Module.finrank ℝ E3)⁻¹| = (ε ^ 3)⁻¹ := by rw [abs_of_pos (by positivity)]; norm_num
  rw [h4, Complex.real_smul]; push_cast; ring

/-- `C_φ`. -/
noncomputable def Cp (s : ℝ) : ℝ := Real.sqrt (Φ.I s)

theorem shell_bump (hs : 3 / 2 < s) {A : Set E3} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {y : E3} (hy : closedBall y ε ⊆ A) :
    ∃ F : shell s A, (∀ x, iF F.1 x = (bmp Φ.φ ε y x : ℂ)) ∧ ‖F‖ ≤ Φ.Cp s * ε ^ (-(s + 3 / 2)) := by
  have hs0 : 0 ≤ s := by linarith
  set F : HsSp s := (Φ.ff_memLp hs0 hε hε1 y).toLp _ with hF
  have hv : ∀ x, iF F x = (bmp Φ.φ ε y x : ℂ) := by
    intro x
    rw [iF_eq hs, ← Φ.ff_inv hε y x]
    have hae : (F : E3 → ℂ) =ᵐ[nuT s] Φ.ff ε y := MemLp.coeFn_toLp _
    have hac : (volume : Measure E3) ≪ nuT s := by
      unfold nuT
      refine withDensity_absolutelyContinuous' (wtT_meas s).aemeasurable (Eventually.of_forall fun ξ => ?_)
      have := wt_pos ξ
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    refine integral_congr_ae ?_
    filter_upwards [hac.ae_le hae] with ξ hξ
    rw [hξ]
  refine ⟨⟨F, fun x => by rw [hv]; exact Complex.ofReal_im _, fun x hx => ?_⟩, hv, ?_⟩
  · rw [hv, bmp, Φ.supp, mul_zero, Complex.ofReal_zero]
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hε, lt_inv_mul_iff₀ hε, mul_one]
    by_contra h
    exact hx (hy (by rw [mem_closedBall, dist_eq_norm]; linarith))
  · change ‖F‖ ≤ _
    have hm := (Φ.ff_cont ε y).measurable
    have hI : 0 ≤ Φ.I s := integral_nonneg fun ξ => by have := wt_pos ξ; positivity
    rw [hF, Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm.aestronglyMeasurable]
    have e : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [e]
    have h1 := ENNReal.rpow_le_rpow (Φ.ff_lint hs0 hε hε1 y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h0 : 0 ≤ ε ^ (-(2 * s + 3)) * Φ.I s := by positivity
    rw [ENNReal.ofReal_rpow_of_nonneg h0 (by norm_num)] at h1
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans ?_
    rw [ENNReal.toReal_ofReal (by positivity), Real.mul_rpow (by positivity) hI, ← Real.rpow_mul hε.le, Cp, Real.sqrt_eq_rpow,
      mul_comm]
    apply le_of_eq; congr 2; ring

end Prof

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Prof.shell_bump
