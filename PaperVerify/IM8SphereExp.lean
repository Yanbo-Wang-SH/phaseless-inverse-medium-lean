import PaperVerify.IM8SphArea
import PaperVerify.PDE.BallDiv
import PaperVerify.PDE.Carleman
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# `∫_{S²} e^{−itη·e}dσ(η) = 4π sinc t`

* `moment_rec`: `(n+3)∫(η·e)^{n+2} = (n+1)∫(η·e)^n` (divergence theorem on the ball; the vector field
  `(n+3)s^{n+1}e − (n+1)s^n x`, `s = x·e`, is divergence-free); `moment_odd`, `moment_even`;
* **`sphere_exp`**: the formula for `|e| = 1` (termwise integration); `sphere_exp'`: `∫e^{−iη·w} = 4π sinc|w|`.
-/

open MeasureTheory Metric Set Module Filter
open PaperVerify.PDE
open scoped Real RealInnerProductSpace

namespace PaperVerify.IM8

noncomputable def mom (e : E3) (n : ℕ) : ℝ := ∫ η : S2, ⟪(η : E3), e⟫ ^ n ∂sigma2

theorem divg_smul_const {φ : E3 → ℝ} {x : E3} (hφ : DifferentiableAt ℝ φ x) (c : E3) :
    divg (fun y => φ y • c) x = fderiv ℝ φ x c := by
  have h : fderiv ℝ (fun y => φ y • c) x = (fderiv ℝ φ x).smulRight c :=
    (hφ.hasFDerivAt.smul_const c).fderiv
  unfold divg; rw [h]
  conv_rhs => rw [← (bas E3).sum_repr c, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.smulRight_apply, real_inner_smul_left, map_smul, smul_eq_mul,
    (bas E3).repr_apply_apply, real_inner_comm]
  ring

theorem divg_smul_id {φ : E3 → ℝ} {x : E3} (hφ : DifferentiableAt ℝ φ x) :
    divg (fun y => φ y • y) x = fderiv ℝ φ x x + 3 * φ x := by
  have h : fderiv ℝ (fun y => φ y • y) x =
      φ x • ContinuousLinearMap.id ℝ E3 + (fderiv ℝ φ x).smulRight x :=
    (hφ.hasFDerivAt.smul (hasFDerivAt_id x)).fderiv
  unfold divg; rw [h]
  have e : ∀ i, ⟪(φ x • ContinuousLinearMap.id ℝ E3 + (fderiv ℝ φ x).smulRight x) (bas E3 i), bas E3 i⟫ =
      φ x + ⟪(fderiv ℝ φ x).smulRight x (bas E3 i), bas E3 i⟫ := by
    intro i
    rw [ContinuousLinearMap.add_apply, inner_add_left, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
      (bas E3).orthonormal.1 i]
    ring
  simp_rw [e]
  rw [Finset.sum_add_distrib]
  have h2 := divg_smul_const hφ x
  unfold divg at h2
  rw [(hφ.hasFDerivAt.smul_const x).fderiv] at h2
  rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    finrank_euclideanSpace, Fintype.card_fin]
  push_cast; ring

theorem inner_smooth (e : E3) : ContDiff ℝ 1 fun y : E3 => ⟪y, e⟫ := contDiff_id.inner ℝ contDiff_const

theorem pow_fd (e : E3) (a : ℝ) (n : ℕ) (x v : E3) :
    fderiv ℝ (fun y : E3 => a * ⟪y, e⟫ ^ n) x v = a * (n * ⟪x, e⟫ ^ (n - 1) * ⟪v, e⟫) := by
  have hs : HasFDerivAt (fun y : E3 => ⟪y, e⟫) (innerSL ℝ e) x := by
    refine ((innerSL ℝ e).hasFDerivAt (x := x)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)
    simp [real_inner_comm]
  rw [((hs.pow n).const_mul a).fderiv]
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm v e]
  simp [mul_assoc]

theorem momField_smooth (e : E3) (n : ℕ) :
    ContDiff ℝ 1 (fun y : E3 => ((n : ℝ) + 3) * ⟪y, e⟫ ^ (n + 1)) ∧
      ContDiff ℝ 1 (fun y : E3 => ((n : ℝ) + 1) * ⟪y, e⟫ ^ n) :=
  ⟨contDiff_const.mul ((inner_smooth e).pow _), contDiff_const.mul ((inner_smooth e).pow _)⟩

theorem momField_div (e : E3) (he : ‖e‖ = 1) (n : ℕ) (x : E3) :
    divg (fun y : E3 => (((n : ℝ) + 3) * ⟪y, e⟫ ^ (n + 1)) • e - (((n : ℝ) + 1) * ⟪y, e⟫ ^ n) • y) x
      = 0 := by
  obtain ⟨s1, s2⟩ := momField_smooth e n
  have d1 := (s1.differentiable one_ne_zero) x
  have d2 := (s2.differentiable one_ne_zero) x
  have dF : DifferentiableAt ℝ (fun y : E3 => (((n : ℝ) + 3) * ⟪y, e⟫ ^ (n + 1)) • e) x := d1.smul_const e
  have dG : DifferentiableAt ℝ (fun y : E3 => (((n : ℝ) + 1) * ⟪y, e⟫ ^ n) • y) x :=
    d2.smul differentiableAt_id
  rw [divg_sub dF dG, divg_smul_const d1, divg_smul_id d2,
    pow_fd, pow_fd, real_inner_self_eq_norm_sq, he, Nat.add_sub_cancel]
  have hpow : (n : ℝ) * ⟪x, e⟫ ^ (n - 1) * ⟪x, e⟫ = n * ⟪x, e⟫ ^ n := by
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  rw [hpow]; push_cast; ring

theorem cont_inner_S2 (e : E3) : Continuous fun η : S2 => ⟪(η : E3), e⟫ :=
  continuous_subtype_val.inner continuous_const

theorem integrable_S2c {F : Type*} [NormedAddCommGroup F] {f : S2 → F} (hf : Continuous f) :
    Integrable f sigma2 :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem moment_rec (e : E3) (he : ‖e‖ = 1) (n : ℕ) :
    ((n : ℝ) + 3) * mom e (n + 2) = ((n : ℝ) + 1) * mom e n := by
  have hF : ContDiff ℝ 1 (fun y : E3 => (((n : ℝ) + 3) * ⟪y, e⟫ ^ (n + 1)) • e -
      (((n : ℝ) + 1) * ⟪y, e⟫ ^ n) • y) :=
    ((momField_smooth e n).1.smul contDiff_const).sub ((momField_smooth e n).2.smul contDiff_id)
  have h := divergence_ballR (volume : Measure E3) hF one_pos
  simp_rw [momField_div e he n] at h
  rw [integral_zero, one_pow, one_mul] at h
  have hpt : ∀ η : S2, ⟪(((n : ℝ) + 3) * ⟪(1 : ℝ) • (η : E3), e⟫ ^ (n + 1)) • e -
      (((n : ℝ) + 1) * ⟪(1 : ℝ) • (η : E3), e⟫ ^ n) • ((1 : ℝ) • (η : E3)), (η : E3)⟫ =
      ((n : ℝ) + 3) * ⟪(η : E3), e⟫ ^ (n + 2) - ((n : ℝ) + 1) * ⟪(η : E3), e⟫ ^ n := by
    intro η
    have h1 : ⟪(η : E3), (η : E3)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp η.2]; norm_num
    rw [one_smul, inner_sub_left, real_inner_smul_left, real_inner_smul_left, h1,
      real_inner_comm (η : E3) e]
    ring
  simp_rw [hpt] at h
  change 0 = ∫ η : S2, _ ∂sigma2 at h
  have i1 : Integrable (fun η : S2 => ((n : ℝ) + 3) * ⟪(η : E3), e⟫ ^ (n + 2)) sigma2 :=
    (integrable_S2c ((cont_inner_S2 e).pow (n + 2))).const_mul _
  have i2 : Integrable (fun η : S2 => ((n : ℝ) + 1) * ⟪(η : E3), e⟫ ^ n) sigma2 :=
    (integrable_S2c ((cont_inner_S2 e).pow n)).const_mul _
  rw [integral_sub i1 i2, integral_const_mul, integral_const_mul] at h
  unfold mom; linarith

theorem mom_zero (e : E3) : mom e 0 = 4 * π := by
  unfold mom; simp only [pow_zero, integral_const, smul_eq_mul, mul_one]; exact sigma2_univ

theorem mom_one (e : E3) : mom e 1 = 0 := by
  have h := (sphRot_mp (LinearIsometryEquiv.neg ℝ)).integral_comp' (fun η : S2 => ⟪(η : E3), e⟫ ^ 1)
  have h2 : ∀ η : S2, ⟪((sphRot (LinearIsometryEquiv.neg ℝ) η : S2) : E3), e⟫ ^ 1 =
      -(⟪(η : E3), e⟫ ^ 1) := fun η => by simp
  simp_rw [h2] at h
  rw [integral_neg] at h
  unfold mom; linarith

theorem moment_odd (e : E3) (he : ‖e‖ = 1) (m : ℕ) : mom e (2 * m + 1) = 0 := by
  induction m with
  | zero => exact mom_one e
  | succ m ih =>
    have h := moment_rec e he (2 * m + 1)
    rw [ih, mul_zero] at h
    have h3 : ((2 * m + 1 : ℕ) : ℝ) + 3 ≠ 0 := by positivity
    exact (mul_eq_zero.mp h).resolve_left h3

theorem moment_even (e : E3) (he : ‖e‖ = 1) (m : ℕ) : mom e (2 * m) = 4 * π / (2 * m + 1) := by
  induction m with
  | zero => rw [mul_zero, mom_zero]; simp
  | succ m ih =>
    have h := moment_rec e he (2 * m)
    rw [ih] at h
    have h1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have h3 : (2 * ((m + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, eq_div_iff h3]
    push_cast at h ⊢
    field_simp at h
    linarith

/-- `(−it)^n/n!`. -/
noncomputable def tm (t : ℝ) (n : ℕ) : ℂ := (-(Complex.I * t)) ^ n / (n.factorial : ℂ)

theorem tm_norm (t : ℝ) (n : ℕ) : ‖tm t n‖ = |t| ^ n / n.factorial := by
  rw [tm, norm_div, norm_pow, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_natCast]

theorem tm_sum (t s : ℝ) :
    HasSum (fun n => tm t n * ((s ^ n : ℝ) : ℂ)) (Complex.exp (-(Complex.I * ((t * s : ℝ) : ℂ)))) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (-(Complex.I * ((t * s : ℝ) : ℂ)))
  rw [← Complex.exp_eq_exp_ℂ] at h
  have e : (fun n : ℕ => tm t n * ((s ^ n : ℝ) : ℂ)) =
      fun n : ℕ => (-(Complex.I * ((t * s : ℝ) : ℂ))) ^ n / (n.factorial : ℂ) := by
    funext n
    rw [tm, div_mul_eq_mul_div, Complex.ofReal_pow, ← mul_pow]
    congr 2
    rw [Complex.ofReal_mul]; ring
  rw [e]; exact h

theorem inner_S2_le (e : E3) (he : ‖e‖ = 1) (η : S2) : |⟪(η : E3), e⟫| ≤ 1 := by
  have h := abs_real_inner_le_norm (η : E3) e
  rwa [he, mem_sphere_zero_iff_norm.mp η.2, mul_one] at h

theorem exp_int_hasSum (e : E3) (he : ‖e‖ = 1) (t : ℝ) :
    HasSum (fun n => tm t n * (mom e n : ℂ))
      (∫ η : S2, Complex.exp (-(Complex.I * ((t * ⟪(η : E3), e⟫ : ℝ) : ℂ))) ∂sigma2) := by
  have hint : ∀ n, ∫ η : S2, tm t n * ((⟪(η : E3), e⟫ ^ n : ℝ) : ℂ) ∂sigma2 = tm t n * (mom e n : ℂ) := by
    intro n
    rw [integral_const_mul]; congr 1; exact integral_complex_ofReal
  have h := MeasureTheory.hasSum_integral_of_dominated_convergence (μ := sigma2)
    (F := fun n (η : S2) => tm t n * ((⟪(η : E3), e⟫ ^ n : ℝ) : ℂ))
    (f := fun η : S2 => Complex.exp (-(Complex.I * ((t * ⟪(η : E3), e⟫ : ℝ) : ℂ))))
    (fun n _ => |t| ^ n / n.factorial)
    (fun n => (continuous_const.mul (Complex.continuous_ofReal.comp
      ((cont_inner_S2 e).pow n))).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun η => by
      rw [norm_mul, tm_norm, Complex.norm_real, Real.norm_eq_abs, abs_pow]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (abs_nonneg _) (inner_S2_le e he η)))
    (Eventually.of_forall fun _ => Real.summable_pow_div_factorial |t|)
    (integrable_const _)
    (Eventually.of_forall fun η => tm_sum t _)
  simpa only [hint] using h

theorem even_term {t : ℝ} (ht : t ≠ 0) (m : ℕ) :
    tm t (2 * m) * ((4 * π / (2 * m + 1) : ℝ) : ℂ) =
      ((4 * π / t : ℝ) : ℂ) * ((-1) ^ m * (t : ℂ) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ)) := by
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have h2 : (2 * (m : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * m))
  have h3 : (((2 * m).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hf : (((2 * m + 1).factorial : ℕ) : ℂ) = (2 * (m : ℂ) + 1) * ((2 * m).factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hp : (-(Complex.I * (t : ℂ))) ^ (2 * m) = (-1) ^ m * (t : ℂ) ^ (2 * m) := by
    rw [pow_mul, neg_sq, mul_pow, Complex.I_sq, mul_pow, ← pow_mul]
  have hr : ((4 * π / (2 * m + 1) : ℝ) : ℂ) = 4 * (π : ℂ) / (2 * (m : ℂ) + 1) := by push_cast; ring
  have hr2 : ((4 * π / t : ℝ) : ℂ) = 4 * (π : ℂ) / (t : ℂ) := by push_cast; ring
  rw [tm, hp, hf, hr, hr2, pow_succ]
  generalize (((2 * m).factorial : ℕ) : ℂ) = A at h3 ⊢
  generalize (t : ℂ) ^ (2 * m) = T
  generalize 2 * (m : ℂ) + 1 = B at h2 ⊢
  field_simp

theorem sphere_exp (e : E3) (he : ‖e‖ = 1) (t : ℝ) :
    ∫ η : S2, Complex.exp (-(Complex.I * ((t * ⟪(η : E3), e⟫ : ℝ) : ℂ))) ∂sigma2 =
      ((4 * π * Real.sinc t : ℝ) : ℂ) := by
  have h1 := exp_int_hasSum e he t
  rcases eq_or_ne t 0 with ht | ht
  · have h0 : HasSum (fun n => tm t n * (mom e n : ℂ)) (tm t 0 * (mom e 0 : ℂ)) := by
      refine hasSum_single 0 fun n hn => ?_
      rw [tm, ht]; simp [hn]
    rw [h1.unique h0, ht, mom_zero, Real.sinc_zero]
    simp [tm]
  have he2 : HasSum (fun m : ℕ => tm t (2 * m) * (mom e (2 * m) : ℂ))
      ((4 * π * Real.sinc t : ℝ) : ℂ) := by
    have h := (Complex.hasSum_sin (t : ℂ)).mul_left ((4 * π / t : ℝ) : ℂ)
    have e1 : ((4 * π / t : ℝ) : ℂ) * Complex.sin t = ((4 * π * Real.sinc t : ℝ) : ℂ) := by
      rw [Real.sinc_of_ne_zero ht, ← Complex.ofReal_sin, ← Complex.ofReal_mul]; congr 1; ring
    rw [e1] at h
    have e2 : (fun m : ℕ => tm t (2 * m) * (mom e (2 * m) : ℂ)) = fun m : ℕ =>
        ((4 * π / t : ℝ) : ℂ) * ((-1) ^ m * (t : ℂ) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ)) := by
      funext m; rw [moment_even e he, even_term ht]
    rw [e2]; exact h
  have ho : HasSum (fun m : ℕ => tm t (2 * m + 1) * (mom e (2 * m + 1) : ℂ)) 0 := by
    have e2 : (fun m : ℕ => tm t (2 * m + 1) * (mom e (2 * m + 1) : ℂ)) = fun _ => 0 := by
      funext m; rw [moment_odd e he, Complex.ofReal_zero, mul_zero]
    rw [e2]; exact hasSum_zero
  have h2 := HasSum.even_add_odd (f := fun n => tm t n * (mom e n : ℂ)) he2 ho
  rw [add_zero] at h2
  exact h1.unique h2

/-- **Average of a plane wave over the sphere**. -/
theorem sphere_exp' (k : ℝ) (w : E3) :
    ∫ η : S2, Complex.exp (-(Complex.I * ((k * ⟪(η : E3), w⟫ : ℝ) : ℂ))) ∂sigma2 =
      ((4 * π * Real.sinc (k * ‖w‖) : ℝ) : ℂ) := by
  obtain ⟨e, he, hw⟩ : ∃ e : E3, ‖e‖ = 1 ∧ w = ‖w‖ • e := by
    rcases eq_or_ne w 0 with h | h
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [h]⟩
    · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr h
      exact ⟨‖w‖⁻¹ • w, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn],
        by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]⟩
  rw [← sphere_exp e he (k * ‖w‖)]
  have hin : ∀ η : S2, k * ⟪(η : E3), w⟫ = k * ‖w‖ * ⟪(η : E3), e⟫ := fun η => by
    conv_lhs => rw [hw]
    rw [real_inner_smul_right, mul_assoc]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  beta_reduce
  rw [hin η]

end PaperVerify.IM8

#print axioms PaperVerify.IM8.sphere_exp'
