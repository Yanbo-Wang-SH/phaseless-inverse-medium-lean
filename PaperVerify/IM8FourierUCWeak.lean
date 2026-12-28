import PaperVerify.IM8FourierUC

/-!
# The Fourier argument for (b), weak `L²` form

**`fourier_uc_weak`**: `U, G ∈ L²(ℝ³)` zero outside the cube `(−a,a]³`, `|G| ≤ Q|U|` a.e., and for all
`μ ∈ ℂ³`, `(k² − Σμ_j²)∫U E_μ = −∫G E_μ` (`E_μ = e^{−iμ·x}`) ⇒ `U = 0` a.e.
For `G = qU` the relation between the coefficients is the weak form of `(Δ+k²+q)U = 0`; no differentiability of `U`
is needed, which covers the case `v ∈ H²_loc` of the paper.
-/

open MeasureTheory Set Complex

namespace PaperVerify.IM8

noncomputable section

variable {a : ℝ} [Fact (0 < a)]

theorem wfun_memLp {f : (Fin 3 → ℝ) → ℂ} (hf : MemLp f 2) (τ : ℝ) :
    MemLp (wfun f a τ) 2 (muA (Fin 3) a) := by
  have ha : 0 < a := Fact.out
  rw [muA_eq]
  refine MemLp.smul_measure ?_ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hw : Continuous fun x : Fin 3 → ℝ => ((Real.exp (-τ * (x 0 + a)) : ℝ) : ℂ) := by fun_prop
  refine (hf.restrict _).of_le_mul (c := Real.exp (|τ| * (2 * a)))
    (hw.aestronglyMeasurable.mul (hf.aestronglyMeasurable.mono_measure Measure.restrict_le_self)) ?_
  rw [ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)]
  refine ae_of_all _ fun x hx => ?_
  have h0 := hx 0 (mem_univ _)
  rw [wfun, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  have h1 : 0 ≤ x 0 + a := by linarith [h0.1]
  have h2 : x 0 + a ≤ 2 * a := by linarith [h0.2]
  calc -τ * (x 0 + a) ≤ |τ| * (x 0 + a) := mul_le_mul_of_nonneg_right (neg_le_abs τ) h1
    _ ≤ |τ| * (2 * a) := mul_le_mul_of_nonneg_left h2 (abs_nonneg τ)

theorem inner_twist {F : (Fin 3 → ℝ) → ℂ} (hF : MemLp F 2 (muA (Fin 3) a)) (m : Fin 3 → ℤ) :
    inner ℂ (twistBasis (Fin 3) (a := a) 0 m) (hF.toLp F) =
      ∫ x, (starRingEnd ℂ) (Complex.exp (I * (thetaM a m x : ℂ))) * F x ∂(muA (Fin 3) a) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [twistBasis_ae (Fin 3) (a := a) 0 m, MemLp.coeFn_toLp hF] with x e1 e2
  rw [RCLike.inner_apply', e1, e2]
  rfl

theorem coef_w {f : (Fin 3 → ℝ) → ℂ} (hf : MemLp f 2)
    (h0 : ∀ x ∉ univ.pi (fun _ : Fin 3 => Ioc (-a) a), f x = 0) (τ : ℝ) (m : Fin 3 → ℤ) :
    inner ℂ (twistBasis (Fin 3) (a := a) 0 m) ((wfun_memLp (a := a) hf τ).toLp _) =
      (ENNReal.ofReal (1 / (2 * a)) ^ 3).toReal • (kappaM a τ m * ∫ x, f x * expC (muT a τ m) x) := by
  have ha : 0 < a := Fact.out
  rw [inner_twist, integral_muA]
  · simp_rw [integrand_eq f a ha.ne' τ m]; rw [integral_const_mul]
  · intro x hx; simp [wfun, h0 x hx]

theorem fourier_uc_weak {k Qn : ℝ} {U G : (Fin 3 → ℝ) → ℂ} (hU : MemLp U 2) (hG : MemLp G 2)
    (hU0 : ∀ x ∉ univ.pi (fun _ : Fin 3 => Ioc (-a) a), U x = 0)
    (hG0 : ∀ x ∉ univ.pi (fun _ : Fin 3 => Ioc (-a) a), G x = 0)
    (hQ : 0 ≤ Qn) (hGU : ∀ᵐ x, ‖G x‖ ≤ Qn * ‖U x‖)
    (hco : ∀ μ : Fin 3 → ℂ, ((k : ℂ) ^ 2 - ∑ j, μ j ^ 2) * ∫ x, U x * expC μ x =
      -∫ x, G x * expC μ x) : U =ᵐ[volume] 0 := by
  have ha : 0 < a := Fact.out
  have hc : ENNReal.ofReal (1 / (2 * a)) ^ 3 ≠ 0 :=
    (ENNReal.pow_pos (by rw [ENNReal.ofReal_pos]; positivity) 3).ne'
  have hac : muA (Fin 3) a ≪ volume := by
    rw [muA_eq]
    exact (Measure.smul_absolutelyContinuous).trans Measure.restrict_le_self.absolutelyContinuous
  set wL : ℝ → Lp ℂ 2 (muA (Fin 3) a) := fun τ => (wfun_memLp (a := a) hU τ).toLp _
  set gL : ℝ → Lp ℂ 2 (muA (Fin 3) a) := fun τ => -(wfun_memLp (a := a) hG τ).toLp _
  have heq : ∀ τ, 0 ≤ τ → ∀ m, sigmaM a k τ (xiSq a) m *
      inner ℂ (twistBasis (Fin 3) (a := a) 0 m) (wL τ) =
      inner ℂ (twistBasis (Fin 3) (a := a) 0 m) (gL τ) := by
    intro τ _ m
    simp only [wL, gL]
    rw [inner_neg_right, coef_w hU hU0, coef_w hG hG0, sigma_eq]
    have h := hco (muT a τ m)
    simp only [Complex.real_smul]
    linear_combination (((ENNReal.ofReal (1 / (2 * a)) ^ 3).toReal : ℂ) * kappaM a τ m) * h
  have hg : ∀ τ, ‖gL τ‖ ≤ Qn * ‖wL τ‖ := by
    intro τ
    simp only [gL]; rw [norm_neg]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [MemLp.coeFn_toLp (wfun_memLp (a := a) hG τ),
      MemLp.coeFn_toLp (wfun_memLp (a := a) hU τ), hac.ae_le hGU] with x e1 e2 e3
    rw [e1, e2, wfun, wfun, norm_mul, norm_mul]
    calc _ ≤ ‖((Real.exp (-τ * (x 0 + a)) : ℝ) : ℂ)‖ * (Qn * ‖U x‖) :=
          mul_le_mul_of_nonneg_left e3 (norm_nonneg _)
      _ = _ := by ring
  obtain ⟨τ, _, hτ⟩ := fourier_step (twistBasis (Fin 3) (a := a) 0) ha hQ (xiSq a) wL gL heq hg
  have h1 : wfun U a τ =ᵐ[muA (Fin 3) a] 0 := by
    have h := MemLp.coeFn_toLp (wfun_memLp (a := a) hU τ)
    have h0 : (wL τ : (Fin 3 → ℝ) → ℂ) =ᵐ[muA (Fin 3) a] 0 := by
      rw [hτ]; exact Lp.coeFn_zero ℂ 2 (muA (Fin 3) a)
    exact h.symm.trans h0
  have h2 : ∀ᵐ x ∂(volume.restrict (univ.pi fun _ : Fin 3 => Ioc (-a) a)), U x = 0 := by
    rw [muA_eq, Fintype.card_fin] at h1
    filter_upwards [(Measure.absolutelyContinuous_smul hc).ae_le h1] with x hx
    simp only [wfun, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero] at hx
    exact hx.resolve_left (Real.exp_pos _).ne'
  rw [ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)] at h2
  filter_upwards [h2] with x hx
  by_cases hxc : x ∈ univ.pi fun _ : Fin 3 => Ioc (-a) a
  · exact hx hxc
  · exact hU0 x hxc

end

end PaperVerify.IM8

#print axioms PaperVerify.IM8.fourier_uc_weak
