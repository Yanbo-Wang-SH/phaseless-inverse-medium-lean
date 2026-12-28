import PaperVerify.IM8ExtD

/-!
# Exterior estimate E: small on `∂Ω` implies small flux

**`flux_small`**: if `w` solves the equation in `Ω`, is bounded, and `|w| < e` on `∂Ω`, then
`|Im∫_Ω Σ∂ᵢχ w̄∂ᵢw| ≤ τ`.
Only the topological boundary `∂Ω` is used, not normal derivatives or surface integrals.
-/

open MeasureTheory Metric Set Filter Laplacian InnerProductSpace
open PaperVerify.PDE
open scoped Real ENNReal RealInnerProductSpace ContDiff Topology ComplexConjugate

namespace PaperVerify.IM8

local notation "eb" => bas E3

theorem SS_le {χ : E3 → ℝ} {w : E3 → ℂ} {G m : ℝ} (hm : 0 ≤ m) {x : E3} (hw : ‖w x‖ ≤ m)
    (hG : ∑ i, |fderiv ℝ χ x (eb i)| * ‖fderiv ℝ w x (eb i)‖ ≤ G) : ‖SS χ w x‖ ≤ m * G := by
  unfold SS
  calc _ ≤ ∑ i, ‖((fderiv ℝ χ x (eb i) : ℝ) : ℂ) * (conj (w x) * fderiv ℝ w x (eb i))‖ := norm_sum_le _ _
    _ = ‖w x‖ * ∑ i, |fderiv ℝ χ x (eb i)| * ‖fderiv ℝ w x (eb i)‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]; ring
    _ ≤ m * G := mul_le_mul hw hG (Finset.sum_nonneg fun i _ => by positivity) hm

theorem SS_zero {χ : E3 → ℝ} {w : E3 → ℂ} {x : E3} (hx : x ∉ tsupport χ) : SS χ w x = 0 := by
  have : fderiv ℝ χ x = 0 := image_eq_zero_of_notMem_tsupport fun hh => hx (tsupport_fderiv_subset ℝ hh)
  unfold SS; simp [this]

theorem TT_nonneg (w : E3 → ℂ) (x : E3) : 0 ≤ TT w x := Finset.sum_nonneg fun i _ => by positivity

theorem QQ_re {w : E3 → ℂ} (hw : ContDiff ℝ 2 w) (x : E3) : 0 ≤ (QQ w x).re := by
  unfold QQ
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Complex.re_ofReal_mul, sqn_fd hw]
  nlinarith [sq_nonneg (conj (w x) * fderiv ℝ w x (eb i)).re]

theorem QQ_le {w : E3 → ℂ} (hw : ContDiff ℝ 2 w) (x : E3) : ‖QQ w x‖ ≤ 2 * sqn w x * TT w x := by
  unfold QQ TT
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h1 : |(conj (w x) * fderiv ℝ w x (eb i)).re| ≤ ‖w x‖ * ‖fderiv ℝ w x (eb i)‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj]
  rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, sqn_fd hw, abs_mul,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have h2 : 0 ≤ ‖w x‖ * ‖fderiv ℝ w x (eb i)‖ := by positivity
  unfold sqn
  nlinarith [mul_le_mul_of_nonneg_right h1 h2]

theorem flux_small {k G : ℝ} (hG : 0 ≤ G) {Ω : Set E3} (hΩ : IsOpen Ω) {χ : E3 → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hχc : HasCompactSupport χ) (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) {τ : ℝ} (hτ : 0 < τ) :
    ∃ e > 0, ∀ w : E3 → ℂ, ContDiff ℝ 2 w → (∀ x ∈ Ω, Δ w x + (k : ℂ) ^ 2 * w x = 0) →
      (∀ x ∈ Ω, x ∈ tsupport χ → ‖w x‖ ≤ 1) →
      (∀ x ∈ Ω, ∑ i, |fderiv ℝ χ x (eb i)| * ‖fderiv ℝ w x (eb i)‖ ≤ G) →
      (∀ x ∈ frontier Ω, ‖w x‖ < e) →
      |∫ x, Ω.indicator (fun x => (SS χ w x).im) x| ≤ τ := by
  obtain ⟨Cθ, hCθ, hη⟩ := eta_ex
  set A := tsupport χ
  have hA : IsCompact A := hχc
  set V := (volume A).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  set M := (k ^ 2 + G) * V
  have hM : 0 ≤ M := by positivity
  set τ0 := τ / (4 * (M + 1))
  have hτ0 : 0 < τ0 := by positivity
  set σ := τ / (2 * (G + 1) * (V + 1))
  have hσ : 0 < σ := by positivity
  set c0 := σ ^ 2 / Real.exp (Cθ / τ0)
  have hc0 : 0 < c0 := by positivity
  set c1 := c0 / Real.exp (Cθ / 1)
  have hc1 : 0 < c1 := by positivity
  have hc10 : c1 ≤ c0 := div_le_self hc0.le (Real.one_le_exp (by positivity))
  have e0 : c0 * Real.exp (Cθ / τ0) = σ ^ 2 := div_mul_cancel₀ _ (Real.exp_pos _).ne'
  have e1 : c1 * Real.exp (Cθ / 1) = c0 := div_mul_cancel₀ _ (Real.exp_pos _).ne'
  obtain ⟨η1, a1, a2, a3, a4, a5, a6, a7⟩ := hη τ0 hτ0 c0 hc0
  obtain ⟨η2, b1, b2, b3, b4, b5, b6, b7⟩ := hη 1 one_pos c1 hc1
  rw [e0] at a7
  rw [e1] at b7
  refine ⟨Real.sqrt c1, Real.sqrt_pos.mpr hc1, fun w hw h0 hb hg hfr => ?_⟩
  have hfr1 : ∀ x ∈ frontier Ω, sqn w x < c1 := fun x hx => by
    have := hfr x hx
    unfold sqn
    calc ‖w x‖ ^ 2 < Real.sqrt c1 ^ 2 := by gcongr
      _ = c1 := Real.sq_sqrt hc1.le
  obtain ⟨i1, I1⟩ := trunc_id hΩ hχ hχc hw h0 a1 a3 fun x hx => (hfr1 x hx).trans_le hc10
  obtain ⟨i2, I2⟩ := trunc_id hΩ hχ hχc hw h0 b1 b3 hfr1
  set P1 := Ω.indicator fun x => ((η1 (sqn w x) : ℝ) : ℂ) * SS χ w x + ((χ x : ℝ) : ℂ) *
        (((η1 (sqn w x) * TT w x : ℝ) : ℂ) + ((deriv η1 (sqn w x) : ℝ) : ℂ) * QQ w x)
  set P2 := Ω.indicator fun x => ((η2 (sqn w x) : ℝ) : ℂ) * SS χ w x + ((χ x : ℝ) : ℂ) *
        (((η2 (sqn w x) * TT w x : ℝ) : ℂ) + ((deriv η2 (sqn w x) : ℝ) : ℂ) * QQ w x)
  set J : E3 → ℝ := A.indicator fun _ => 1
  have hJ0 : ∀ x, 0 ≤ J x := fun x => indicator_nonneg (fun _ _ => zero_le_one) x
  have hJi : Integrable J := (integrable_indicator_iff hA.measurableSet).mpr
    (integrableOn_const hA.measure_lt_top.ne)
  have hJV : ∫ x, J x = V := by
    simp only [J]; rw [integral_indicator hA.measurableSet, setIntegral_const, smul_eq_mul, mul_one]; rfl
  -- `|S| ≤ m G J`
  have hS : ∀ x ∈ Ω, ∀ m : ℝ, 0 ≤ m → ‖w x‖ ≤ m → ‖SS χ w x‖ ≤ m * G * J x := by
    intro x hx m hm hwm
    by_cases hxA : x ∈ A
    · simp only [J, indicator_of_mem hxA, mul_one]; exact SS_le hm hwm (hg x hx)
    · rw [SS_zero hxA, norm_zero]; exact mul_nonneg (mul_nonneg hm hG) (hJ0 x)
  have hS1 : ∀ x ∈ Ω, ‖SS χ w x‖ ≤ G * J x := by
    intro x hx
    by_cases hxA : x ∈ A
    · simpa using hS x hx 1 zero_le_one (hb x hx hxA)
    · rw [SS_zero hxA, norm_zero]; exact mul_nonneg hG (hJ0 x)
  have hdw : ∀ i, Continuous fun x => fderiv ℝ w x (eb i) := fun i => d_cont hw i
  have hdχ : ∀ i, Continuous fun x => fderiv ℝ χ x (eb i) := fun i =>
    (hχ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hTc : Continuous (TT w) := continuous_finsetSum _ fun i _ => (hdw i).norm.pow 2
  have hSc : Continuous (SS χ w) := continuous_finsetSum _ fun i _ =>
    (Complex.continuous_ofReal.comp (hdχ i)).mul ((conj_c hw).continuous.mul (hdw i))
  have hsc := (sqn_c hw).continuous
  -- energy
  set E2 := Ω.indicator fun x => χ x * (η2 (sqn w x) * TT w x)
  have hE0 : ∀ x, 0 ≤ E2 x := fun x => indicator_nonneg
    (fun x _ => mul_nonneg (h01 x).1 (mul_nonneg (b2 _).1 (TT_nonneg w x))) x
  have hElt : ∀ x, E2 x ≤ (P2 x).re + G * J x := by
    intro x
    by_cases hx : x ∈ Ω
    · simp only [E2, P2, indicator_of_mem hx]
      have h1 := (Complex.abs_re_le_norm (SS χ w x)).trans (hS1 x hx)
      have h2 : -(G * J x) ≤ η2 (sqn w x) * (SS χ w x).re := by
        have h3 : |η2 (sqn w x) * (SS χ w x).re| ≤ 1 * (G * J x) := by
          rw [abs_mul, abs_of_nonneg (b2 _).1]
          exact mul_le_mul (b2 _).2 h1 (abs_nonneg _) zero_le_one
        rw [one_mul] at h3
        exact (abs_le.mp h3).1
      have h4 : 0 ≤ χ x * (deriv η2 (sqn w x) * (QQ w x).re) :=
        mul_nonneg (h01 x).1 (mul_nonneg (b4 _) (QQ_re hw x))
      rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re,
        Complex.re_ofReal_mul]
      nlinarith
    · simp only [E2, P2, indicator_of_notMem hx, Complex.zero_re, zero_add]; exact mul_nonneg hG (hJ0 x)
  have hEi : Integrable E2 := by
    refine Integrable.mono' (i2.re.add (hJi.const_mul G)) ?_ (Eventually.of_forall fun x => ?_)
    · exact ((hχ.continuous.mul ((b1.continuous.comp hsc).mul hTc)).measurable.indicator
        hΩ.measurableSet).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (hE0 x)]; exact hElt x
  have hEM : ∫ x, E2 x ≤ M := by
    have r1 : Integrable fun x => (P2 x).re := i2.re
    have r2 : Integrable fun x => G * J x := hJi.const_mul G
    have h1 : ∫ x, E2 x ≤ ∫ x, ((P2 x).re + G * J x) := integral_mono hEi (r1.add r2) hElt
    have h2 : ∫ x, (P2 x).re = (∫ x, P2 x).re := Complex.reCLM.integral_comp_comm i2
    rw [integral_add r1 r2, h2, I2, Complex.ofReal_re, integral_const_mul, hJV] at h1
    have h3 : ∫ x, Ω.indicator (fun x => χ x * (η2 (sqn w x) * sqn w x)) x ≤ ∫ x, J x := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => indicator_nonneg
        (fun x _ => mul_nonneg (h01 x).1 (mul_nonneg (b2 _).1 (sq_nonneg _))) x) hJi
        (Eventually.of_forall fun x => ?_)
      show Ω.indicator (fun x => χ x * (η2 (sqn w x) * sqn w x)) x ≤ J x
      by_cases hx : x ∈ Ω
      · rw [indicator_of_mem hx]
        by_cases hxA : x ∈ A
        · simp only [J, indicator_of_mem hxA]
          have h5 : sqn w x ≤ 1 := by unfold sqn; exact pow_le_one₀ (norm_nonneg _) (hb x hx hxA)
          have h6 : 0 ≤ sqn w x := sq_nonneg _
          exact mul_le_one₀ (h01 x).2 (mul_nonneg (b2 _).1 h6) (mul_le_one₀ (b2 _).2 h6 h5)
        · rw [image_eq_zero_of_notMem_tsupport hxA, zero_mul]; exact hJ0 x
      · rw [indicator_of_notMem hx]; exact hJ0 x
    rw [hJV] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg k)
    simp only [M]; linarith
  -- difference
  have hdiff : ∀ x, |Ω.indicator (fun x => (SS χ w x).im) x - (P1 x).im| ≤ σ * G * J x + 2 * τ0 * E2 x := by
    intro x
    by_cases hx : x ∈ Ω
    · simp only [E2, P1, indicator_of_mem hx]
      rw [Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im,
        Complex.im_ofReal_mul, zero_add]
      have h1 : |(1 - η1 (sqn w x)) * (SS χ w x).im| ≤ σ * G * J x := by
        rcases lt_or_ge (sqn w x) (σ ^ 2) with h | h
        · have h2 : ‖w x‖ ≤ σ := by
            unfold sqn at h; exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hσ.le two_ne_zero).mp h |>.le
          have h3 := (Complex.abs_im_le_norm (SS χ w x)).trans (hS x hx σ hσ.le h2)
          rw [abs_mul, abs_of_nonneg (by linarith [(a2 (sqn w x)).2])]
          calc _ ≤ 1 * (σ * G * J x) :=
                mul_le_mul (by linarith [(a2 (sqn w x)).1]) h3 (abs_nonneg _) zero_le_one
            _ = _ := one_mul _
        · rw [a7 _ h, sub_self, zero_mul, abs_zero]
          exact mul_nonneg (mul_nonneg hσ.le hG) (hJ0 x)
      have h2 : |χ x * (deriv η1 (sqn w x) * (QQ w x).im)| ≤ 2 * τ0 * (χ x * (η2 (sqn w x) * TT w x)) := by
        rcases lt_or_ge (sqn w x) c0 with h | h
        · rw [a6 _ h, zero_mul, mul_zero, abs_zero]
          exact mul_nonneg (by positivity) (mul_nonneg (h01 x).1 (mul_nonneg (b2 _).1 (TT_nonneg w x)))
        · rw [b7 _ h, one_mul, abs_mul, abs_mul, abs_of_nonneg (h01 x).1, abs_of_nonneg (a4 _)]
          have h3 := (Complex.abs_im_le_norm (QQ w x)).trans (QQ_le hw x)
          have h4 : deriv η1 (sqn w x) * |(QQ w x).im| ≤ 2 * τ0 * TT w x := by
            calc _ ≤ deriv η1 (sqn w x) * (2 * sqn w x * TT w x) := mul_le_mul_of_nonneg_left h3 (a4 _)
              _ = 2 * (sqn w x * deriv η1 (sqn w x)) * TT w x := by ring
              _ ≤ 2 * τ0 * TT w x := by
                  have := a5 (sqn w x)
                  exact mul_le_mul_of_nonneg_right (by linarith) (TT_nonneg w x)
          calc _ ≤ χ x * (2 * τ0 * TT w x) := mul_le_mul_of_nonneg_left h4 (h01 x).1
            _ = _ := by ring
      have e : (SS χ w x).im - (η1 (sqn w x) * (SS χ w x).im + χ x * (deriv η1 (sqn w x) * (QQ w x).im)) =
          (1 - η1 (sqn w x)) * (SS χ w x).im - χ x * (deriv η1 (sqn w x) * (QQ w x).im) := by ring
      rw [e]
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    · simp only [E2, P1, indicator_of_notMem hx, Complex.zero_im, sub_zero, abs_zero, mul_zero, add_zero]
      exact mul_nonneg (mul_nonneg hσ.le hG) (hJ0 x)
  have hIi : Integrable (Ω.indicator fun x => (SS χ w x).im) := by
    have : Integrable fun x => (SS χ w x).im :=
      (Complex.continuous_im.comp hSc).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hχc fun x hx => by
          show (SS χ w x).im = 0
          rw [SS_zero hx, Complex.zero_im])
    exact this.indicator hΩ.measurableSet
  have hP0 : ∫ x, (P1 x).im = 0 := by
    have : ∫ x, (P1 x).im = (∫ x, P1 x).im := Complex.imCLM.integral_comp_comm i1
    rw [this, I1, Complex.ofReal_im]
  have hP1i : Integrable fun x => (P1 x).im := i1.im
  have e : ∫ x, Ω.indicator (fun x => (SS χ w x).im) x =
      ∫ x, (Ω.indicator (fun x => (SS χ w x).im) x - (P1 x).im) := by
    rw [integral_sub hIi hP1i, hP0, sub_zero]
  have r1 : Integrable fun x => σ * G * J x := hJi.const_mul _
  have r2 : Integrable fun x => 2 * τ0 * E2 x := hEi.const_mul _
  rw [e, ← Real.norm_eq_abs]
  calc _ ≤ ∫ x, (σ * G * J x + 2 * τ0 * E2 x) :=
        norm_integral_le_of_norm_le (r1.add r2) (Eventually.of_forall hdiff)
    _ = σ * G * V + 2 * τ0 * ∫ x, E2 x := by
        rw [integral_add r1 r2, integral_const_mul, integral_const_mul, hJV]
    _ ≤ σ * G * V + 2 * τ0 * M := by gcongr
    _ ≤ τ / 2 + τ / 2 := by
        refine add_le_add ?_ ?_
        · have : σ * G * V ≤ σ * ((G + 1) * (V + 1)) := by
            rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hσ.le; nlinarith
          refine this.trans (le_of_eq ?_)
          simp only [σ]; field_simp
        · simp only [τ0]
          rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    _ = τ := by ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.flux_small
