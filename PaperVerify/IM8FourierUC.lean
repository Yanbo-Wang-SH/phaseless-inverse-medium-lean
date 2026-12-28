import PaperVerify.IM8PdeCoeff
import PaperVerify.IM8CubeBasis2
import PaperVerify.IM8FourierStep

/-!
# The Fourier argument for lem:analytic (b) (`C²` version, complete)

The argument of the paper: in a cube `(−a,a)³` containing `supp v`, the function `w = e^{−τx₁}v` satisfies
`[Δ+2τ∂₁+τ²+k²]w = −qw`. It is expanded in the orthogonal basis of exponentials with frequencies `(π/a)(m+e₁/2)`,
without boundary terms, and Parseval's identity gives `(πτ/a)‖w‖ ≤ ‖q‖_∞‖w‖`, hence `v = 0` for `τ` large.

**`fourier_uc`**: if `v` is `C²`, `tsupport v ⊆ (−a,a]³` and `(Δ + k² + q)v = 0` (`q` continuous, `|q| ≤ Q`), then
`v ≡ 0`.
Uses: `pde_coeff` (no boundary terms at the complex frequency `μ = λ − iτe₁`), `twistBasis` (the Hilbert basis of
antiperiodic exponentials), `fourier_step` (Parseval and the lower bound for the multipliers).
Differences from the paper: the statement is for `C²` functions (the paper has `v ∈ H²_loc`, which requires the
density of `C_c^∞`, an external input); the compact support given by Rellich's lemma is the hypothesis `hsupp`.
-/

open MeasureTheory Set Complex

namespace PaperVerify.IM8

noncomputable section

variable {a : ℝ} [Fact (0 < a)]

/-- The frequency `λ_m = (π/a)(m + e₁/2)`. -/
def lamM (a : ℝ) (m : Fin 3 → ℤ) (i : Fin 3) : ℝ := Real.pi * ((m i : ℝ) + if i = 0 then 1 / 2 else 0) / a

def xiSq (a : ℝ) (m : Fin 3 → ℤ) : ℝ := ∑ i, lamM a m i ^ 2

/-- The complex frequency `μ = λ − iτe₁`. -/
def muT (a τ : ℝ) (m : Fin 3 → ℤ) (i : Fin 3) : ℂ := (lamM a m i : ℂ) - (if i = 0 then I * τ else 0)

theorem sigma_eq (a k τ : ℝ) (m : Fin 3 → ℤ) :
    sigmaM a k τ (xiSq a) m = (k : ℂ) ^ 2 - ∑ j, muT a τ m j ^ 2 := by
  simp only [sigmaM, xiSq, muT, lamM, Fin.sum_univ_three]
  simp
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- The phase `θ_m(x)` (the exponent in `twistBasis_ae`). -/
def thetaM (a : ℝ) (m : Fin 3 → ℤ) (x : Fin 3 → ℝ) : ℝ :=
  Real.pi * ((x 0 + a) / (2 * a)) + ∑ i, Real.pi * (m i : ℝ) * (x i + a) / a

/-- The constant `κ`. -/
def kappaM (a τ : ℝ) (m : Fin 3 → ℤ) : ℂ :=
  Complex.exp (-I * ((a * ∑ i, lamM a m i : ℝ) : ℂ) - ((τ * a : ℝ) : ℂ))

/-- `w_τ = e^{−τ(x₁+a)} v`. -/
def wfun (v : (Fin 3 → ℝ) → ℂ) (a τ : ℝ) (x : Fin 3 → ℝ) : ℂ :=
  (Real.exp (-τ * (x 0 + a)) : ℂ) * v x

theorem integrand_eq (v : (Fin 3 → ℝ) → ℂ) (a : ℝ) (ha : a ≠ 0) (τ : ℝ) (m : Fin 3 → ℤ) (x : Fin 3 → ℝ) :
    (starRingEnd ℂ) (Complex.exp (I * (thetaM a m x : ℂ))) * wfun v a τ x =
      kappaM a τ m * (v x * expC (muT a τ m) x) := by
  have hc : (starRingEnd ℂ) (Complex.exp (I * (thetaM a m x : ℂ))) =
      Complex.exp (-(I * (thetaM a m x : ℂ))) := by
    rw [← Complex.exp_conj]; simp [Complex.conj_ofReal]
  rw [hc, wfun, kappaM, expC, Complex.ofReal_exp]
  rw [show ∀ A B C D : ℂ, Complex.exp A * (Complex.exp B * C) = Complex.exp D * (C * Complex.exp (A + B - D)) from
    fun A B C D => by rw [Complex.exp_sub, Complex.exp_add]; field_simp]
  congr 3
  simp only [thetaM, muT, lamM, phaseC_apply, Fin.sum_univ_three]
  simp
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

theorem cube_compact {v : (Fin 3 → ℝ) → ℂ} (hsupp : tsupport v ⊆ univ.pi fun _ : Fin 3 => Ioc (-a) a) :
    HasCompactSupport v :=
  IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc) (isClosed_tsupport v)
    (hsupp.trans (pi_mono fun _ _ => Ioc_subset_Icc_self))

theorem memLp_cs {f : (Fin 3 → ℝ) → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    MemLp f 2 (muA (Fin 3) a) := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
  exact MemLp.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

/-- For functions vanishing outside the cube: `∫ ∂muA = c ∫ ∂vol`. -/
theorem integral_muA {F : (Fin 3 → ℝ) → ℂ} (hF : ∀ x ∉ univ.pi (fun _ : Fin 3 => Ioc (-a) a), F x = 0) :
    ∫ x, F x ∂(muA (Fin 3) a) = (ENNReal.ofReal (1 / (2 * a)) ^ 3).toReal • ∫ x, F x := by
  rw [muA_eq, Fintype.card_fin, integral_smul_measure,
    setIntegral_eq_integral_of_forall_compl_eq_zero hF]

/-- **The Fourier argument for (b) (`C²`)**. -/
theorem fourier_uc {k Qn : ℝ} {v q : (Fin 3 → ℝ) → ℂ} (hv : ContDiff ℝ 2 v)
    (hsupp : tsupport v ⊆ univ.pi fun _ : Fin 3 => Ioc (-a) a) (hq : Continuous q)
    (hQ : 0 ≤ Qn) (hqb : ∀ x, ‖q x‖ ≤ Qn)
    (hpde : ∀ x, ∑ j, d2 v j x + (k : ℂ) ^ 2 * v x + q x * v x = 0) : v = 0 := by
  have ha : 0 < a := Fact.out
  have hvc := cube_compact (a := a) hsupp
  have hwc : ∀ τ, Continuous (wfun v a τ) := fun τ => by unfold wfun; fun_prop
  have hws : ∀ τ, HasCompactSupport (wfun v a τ) := fun τ => hvc.mul_left
  have hgc : ∀ τ, Continuous fun x => -q x * wfun v a τ x := fun τ => (hq.neg).mul (hwc τ)
  have hgs : ∀ τ, HasCompactSupport fun x => -q x * wfun v a τ x := fun τ => (hws τ).mul_left
  set wL : ℝ → Lp ℂ 2 (muA (Fin 3) a) := fun τ => (memLp_cs (hwc τ) (hws τ)).toLp _
  set gL : ℝ → Lp ℂ 2 (muA (Fin 3) a) := fun τ => (memLp_cs (hgc τ) (hgs τ)).toLp _
  set b := twistBasis (Fin 3) (a := a) 0
  have hout : ∀ x ∉ univ.pi (fun _ : Fin 3 => Ioc (-a) a), v x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h)
  -- inner product = integral
  have hinner : ∀ (F : (Fin 3 → ℝ) → ℂ) (hFc : Continuous F) (hFs : HasCompactSupport F) (m : Fin 3 → ℤ),
      inner ℂ (b m) ((memLp_cs hFc hFs).toLp F) =
        ∫ x, (starRingEnd ℂ) (Complex.exp (I * (thetaM a m x : ℂ))) * F x ∂(muA (Fin 3) a) := by
    intro F hFc hFs m
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [twistBasis_ae (Fin 3) (a := a) 0 m, MemLp.coeFn_toLp (memLp_cs hFc hFs)]
      with x e1 e2
    rw [RCLike.inner_apply', e1, e2]
    rfl
  have hcoef : ∀ τ m, inner ℂ (b m) (wL τ) =
      (ENNReal.ofReal (1 / (2 * a)) ^ 3).toReal • (kappaM a τ m * ∫ x, v x * expC (muT a τ m) x) := by
    intro τ m
    rw [hinner _ (hwc τ) (hws τ), integral_muA]
    · simp_rw [integrand_eq v a ha.ne' τ m]; rw [integral_const_mul]
    · intro x hx; simp [wfun, hout x hx]
  have hcoefg : ∀ τ m, inner ℂ (b m) (gL τ) =
      (ENNReal.ofReal (1 / (2 * a)) ^ 3).toReal • (kappaM a τ m * -∫ x, q x * v x * expC (muT a τ m) x) := by
    intro τ m
    rw [hinner _ (hgc τ) (hgs τ), integral_muA]
    · have e : ∀ x, (starRingEnd ℂ) (Complex.exp (I * (thetaM a m x : ℂ))) * (-q x * wfun v a τ x) =
          kappaM a τ m * -(q x * v x * expC (muT a τ m) x) := by
        intro x
        rw [show ∀ c w : ℂ, c * (-q x * w) = -q x * (c * w) from fun c w => by ring, integrand_eq v a ha.ne']
        ring
      simp_rw [e]; rw [integral_const_mul, integral_neg]
    · intro x hx; simp [wfun, hout x hx]
  have heq : ∀ τ, 0 ≤ τ → ∀ m, sigmaM a k τ (xiSq a) m * inner ℂ (b m) (wL τ) =
      inner ℂ (b m) (gL τ) := by
    intro τ _ m
    rw [hcoef, hcoefg, sigma_eq, ← pde_coeff hv hvc hq hpde (muT a τ m)]
    simp only [Complex.real_smul]
    ring
  have hg : ∀ τ, ‖gL τ‖ ≤ Qn * ‖wL τ‖ := by
    intro τ
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_cs (a := a) (hgc τ) (hgs τ)),
      MemLp.coeFn_toLp (memLp_cs (a := a) (hwc τ) (hws τ))] with x e1 e2
    rw [e1, e2, norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_right (hqb x) (norm_nonneg _)
  obtain ⟨τ, _, hτ⟩ := fourier_step b ha hQ (xiSq a) wL gL heq hg
  -- `w_τ = 0` ⇒ `v = 0`
  have h1 : wfun v a τ =ᵐ[muA (Fin 3) a] 0 := by
    have := MemLp.coeFn_toLp (memLp_cs (a := a) (hwc τ) (hws τ))
    have h0 : (wL τ : (Fin 3 → ℝ) → ℂ) =ᵐ[muA (Fin 3) a] 0 := by
      rw [hτ]; exact Lp.coeFn_zero ℂ 2 (muA (Fin 3) a)
    exact this.symm.trans h0
  have h2 : ∀ᵐ x ∂(volume.restrict (univ.pi fun _ : Fin 3 => Ioc (-a) a)), v x = 0 := by
    have hc : ENNReal.ofReal (1 / (2 * a)) ^ 3 ≠ 0 := by
      exact (ENNReal.pow_pos (by rw [ENNReal.ofReal_pos]; positivity) 3).ne'
    rw [muA_eq, Fintype.card_fin] at h1
    filter_upwards [(Measure.absolutelyContinuous_smul hc).ae_le h1] with x hx
    simp only [wfun, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero] at hx
    exact hx.resolve_left (Real.exp_pos _).ne'
  have h3 : v =ᵐ[volume] 0 := by
    rw [ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)] at h2
    filter_upwards [h2] with x hx
    by_cases hxc : x ∈ univ.pi fun _ : Fin 3 => Ioc (-a) a
    · exact hx hxc
    · exact hout x hxc
  exact (Continuous.ae_eq_iff_eq volume hv.continuous continuous_const).mp h3

end

end PaperVerify.IM8

#print axioms PaperVerify.IM8.fourier_uc
