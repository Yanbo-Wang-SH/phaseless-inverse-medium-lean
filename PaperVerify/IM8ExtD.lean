import PaperVerify.IM8ExtC

/-!
# Exterior estimate D: truncated energy and flux identity

`Ω` open, `w ∈ C²` solves `Δw+k²w = 0` in `Ω`, `|w|² < c₀` on `∂Ω`. `η(s) = 0` (`s ≤ c₀`).
* `trunc_id`: `∫_Ω[ηS + χ(ηT + η′Σ∂ᵢu·w̄∂ᵢw)] = k²∫_Ωχηu`, `u = |w|²`, `S = Σ∂ᵢχ w̄∂ᵢw`, `T = Σ|∂ᵢw|²`;
* `eta_ex`: a logarithmic cutoff with `s|η′(s)| ≤ τ`;
* **`flux_small`**: `|Im∫_Ω S| ≤ A(τ + ε e^{C/τ})`. No surface integral over `∂Ω` is used and no regularity of
  `∂Ω` is required.
-/

open MeasureTheory Metric Set Filter Laplacian InnerProductSpace
open PaperVerify.PDE
open scoped Real ENNReal RealInnerProductSpace ContDiff Topology ComplexConjugate

namespace PaperVerify.IM8

local notation "eb" => bas E3

/-- `|w|²`. -/
noncomputable def sqn (w : E3 → ℂ) (x : E3) : ℝ := ‖w x‖ ^ 2

theorem sqn_c {w : E3 → ℂ} (hw : ContDiff ℝ 2 w) : ContDiff ℝ 2 (sqn w) := by
  have hre : sqn w = fun y => (conj (w y) * w y).re := by
    funext y; unfold sqn
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hre]; exact Complex.reCLM.contDiff.comp ((conj_c hw).mul hw)

theorem sqn_fd {w : E3 → ℂ} (hw : ContDiff ℝ 2 w) (x v : E3) :
    fderiv ℝ (sqn w) x v = 2 * (conj (w x) * fderiv ℝ w x v).re := by
  have hre : sqn w = fun y => (conj (w y) * w y).re := by
    funext y; unfold sqn
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have d1 : HasFDerivAt w (fderiv ℝ w x) x := ((hw.differentiable (by norm_num)) x).hasFDerivAt
  have d2 : HasFDerivAt (fun y => conj (w y)) (fderiv ℝ (fun y => conj (w y)) x) x :=
    (((conj_c hw).differentiable (by norm_num)) x).hasFDerivAt
  have d3 := Complex.reCLM.hasFDerivAt.comp x (d2.mul d1)
  have d4 : HasFDerivAt (fun y => (conj (w y) * w y).re) _ x := d3
  rw [hre, d4.fderiv]
  have e := fd_conj ((hw.differentiable (by norm_num)) x) v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    Complex.reCLM_apply, smul_eq_mul, e]
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

/-- `S`, `T`. -/
noncomputable def SS (χ : E3 → ℝ) (w : E3 → ℂ) (x : E3) : ℂ :=
  ∑ i, ((fderiv ℝ χ x (eb i) : ℝ) : ℂ) * (conj (w x) * fderiv ℝ w x (eb i))
noncomputable def TT (w : E3 → ℂ) (x : E3) : ℝ := ∑ i, ‖fderiv ℝ w x (eb i)‖ ^ 2
/-- `Σ∂ᵢu·w̄∂ᵢw`. -/
noncomputable def QQ (w : E3 → ℂ) (x : E3) : ℂ :=
  ∑ i, ((fderiv ℝ (sqn w) x (eb i) : ℝ) : ℂ) * (conj (w x) * fderiv ℝ w x (eb i))

theorem trunc_id {k : ℝ} {Ω : Set E3} (hΩ : IsOpen Ω) {χ : E3 → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hχc : HasCompactSupport χ) {w : E3 → ℂ} (hw : ContDiff ℝ 2 w)
    (h0 : ∀ x ∈ Ω, Δ w x + (k : ℂ) ^ 2 * w x = 0) {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) {c0 : ℝ}
    (hη0 : ∀ s ≤ c0, η s = 0) (hfr : ∀ x ∈ frontier Ω, sqn w x < c0) :
    Integrable (Ω.indicator fun x => ((η (sqn w x) : ℝ) : ℂ) * SS χ w x + ((χ x : ℝ) : ℂ) *
        (((η (sqn w x) * TT w x : ℝ) : ℂ) + ((deriv η (sqn w x) : ℝ) : ℂ) * QQ w x)) ∧
    ∫ x, Ω.indicator (fun x => ((η (sqn w x) : ℝ) : ℂ) * SS χ w x + ((χ x : ℝ) : ℂ) *
        (((η (sqn w x) * TT w x : ℝ) : ℂ) + ((deriv η (sqn w x) : ℝ) : ℂ) * QQ w x)) x =
      ((k ^ 2 * ∫ x, Ω.indicator (fun x => χ x * (η (sqn w x) * sqn w x)) x : ℝ) : ℂ) := by
  set a0 : E3 → ℂ := fun x => ((χ x * η (sqn w x) : ℝ) : ℂ) * conj (w x)
  have hs := sqn_c hw
  have hr0 : ContDiff ℝ 2 fun x => χ x * η (sqn w x) := hχ.mul (hη.comp hs)
  have ha0 : ContDiff ℝ 2 a0 := (Complex.ofRealCLM.contDiff.comp hr0).mul (conj_c hw)
  set a : E3 → ℂ := Ω.indicator a0
  -- local form
  have hloc : ∀ x, x ∉ Ω → a =ᶠ[𝓝 x] fun _ => 0 := by
    intro x hx
    by_cases hxc : x ∈ closure Ω
    · have hxf : x ∈ frontier Ω := by rw [hΩ.frontier_eq]; exact ⟨hxc, hx⟩
      filter_upwards [hs.continuous.continuousAt.eventually (gt_mem_nhds (hfr x hxf))] with y hy
      by_cases hyΩ : y ∈ Ω
      · simp only [a, indicator_of_mem hyΩ, a0]; rw [hη0 _ hy.le]; simp
      · simp only [a, indicator_of_notMem hyΩ]
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxc] with y hy
      simp only [a, indicator_of_notMem fun h => hy (subset_closure h)]
  have hin : ∀ x ∈ Ω, a =ᶠ[𝓝 x] a0 := fun x hx => by
    filter_upwards [hΩ.mem_nhds hx] with y hy; simp only [a, indicator_of_mem hy]
  have ha : ContDiff ℝ 1 a := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ω
    · exact ((ha0.contDiffAt.of_le (by norm_num)).congr_of_eventuallyEq (hin x hx))
    · exact contDiffAt_const.congr_of_eventuallyEq (hloc x hx)
  have hac : HasCompactSupport a := by
    refine HasCompactSupport.intro hχc fun x hx => ?_
    have h1 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    by_cases hxΩ : x ∈ Ω
    · simp only [a, indicator_of_mem hxΩ, a0, h1]; simp
    · simp only [a, indicator_of_notMem hxΩ]
  have hip := int_parts ha hac hw
  -- left-hand side, pointwise
  have hL : ∀ x, ∑ i, fderiv ℝ a x (eb i) * fderiv ℝ w x (eb i) =
      Ω.indicator (fun x => ((η (sqn w x) : ℝ) : ℂ) * SS χ w x + ((χ x : ℝ) : ℂ) *
        (((η (sqn w x) * TT w x : ℝ) : ℂ) + ((deriv η (sqn w x) : ℝ) : ℂ) * QQ w x)) x := by
    intro x
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx, (hin x hx).fderiv_eq]
      have hda : ∀ i, fderiv ℝ a0 x (eb i) =
          ((fderiv ℝ χ x (eb i) * η (sqn w x) + χ x * (deriv η (sqn w x) * fderiv ℝ (sqn w) x (eb i)) : ℝ) : ℂ) *
            conj (w x) + ((χ x * η (sqn w x) : ℝ) : ℂ) * conj (fderiv ℝ w x (eb i)) := by
        intro i
        have d1 : HasFDerivAt χ (fderiv ℝ χ x) x := ((hχ.differentiable (by norm_num)) x).hasFDerivAt
        have d2 : HasFDerivAt (sqn w) (fderiv ℝ (sqn w) x) x := ((hs.differentiable (by norm_num)) x).hasFDerivAt
        have d3 : HasFDerivAt (fun y => η (sqn w y)) (deriv η (sqn w x) • fderiv ℝ (sqn w) x) x :=
          (((hη.differentiable (by norm_num)) _).hasDerivAt).comp_hasFDerivAt x d2
        have d4 : HasFDerivAt (fun y => χ y * η (sqn w y))
            (χ x • (deriv η (sqn w x) • fderiv ℝ (sqn w) x) + η (sqn w x) • fderiv ℝ χ x) x := d1.mul d3
        have d5 : HasFDerivAt (fun y => ((χ y * η (sqn w y) : ℝ) : ℂ))
            (Complex.ofRealCLM.comp (χ x • (deriv η (sqn w x) • fderiv ℝ (sqn w) x) + η (sqn w x) • fderiv ℝ χ x)) x :=
          Complex.ofRealCLM.hasFDerivAt.comp x d4
        have d6 : HasFDerivAt (fun y => conj (w y)) (fderiv ℝ (fun y => conj (w y)) x) x :=
          (((conj_c hw).differentiable (by norm_num)) x).hasFDerivAt
        have d7 := d5.mul d6
        have d8 : HasFDerivAt a0 _ x := d7
        rw [d8.fderiv]
        have e := fd_conj ((hw.differentiable (by norm_num)) x) (eb i)
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
          Complex.ofRealCLM_apply, smul_eq_mul, e]
        push_cast; ring
      have cm : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      unfold SS TT QQ
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Complex.ofReal_sum, ← Finset.sum_add_distrib,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hda i]
      have := cm (fderiv ℝ w x (eb i))
      push_cast at this ⊢
      linear_combination ((χ x : ℂ) * (η (sqn w x) : ℂ)) * this
    · rw [indicator_of_notMem hx, (hloc x hx).fderiv_eq]; simp
  -- the right-hand side
  have hR : ∀ x, a x * Δ w x = ((-(k ^ 2 * Ω.indicator (fun x => χ x * (η (sqn w x) * sqn w x)) x) : ℝ) : ℂ) := by
    intro x
    by_cases hx : x ∈ Ω
    · simp only [a, indicator_of_mem hx, a0]
      have hΔ : Δ w x = -((k : ℂ) ^ 2 * w x) := eq_neg_of_add_eq_zero_left (h0 x hx)
      have cm : conj (w x) * w x = ((sqn w x : ℝ) : ℂ) := by
        unfold sqn; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hΔ]; push_cast
      linear_combination (-((χ x : ℂ) * (η (sqn w x) : ℂ) * (k : ℂ) ^ 2)) * cm
    · simp only [a, indicator_of_notMem hx]; simp
  constructor
  · have hc : Continuous fun x => ∑ i, fderiv ℝ a x (eb i) * fderiv ℝ w x (eb i) :=
      continuous_finsetSum _ fun i _ => ((ha.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul (d_cont hw i)
    have hi : Integrable fun x => ∑ i, fderiv ℝ a x (eb i) * fderiv ℝ w x (eb i) :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hac fun x hx => by
        have : fderiv ℝ a x = 0 := image_eq_zero_of_notMem_tsupport fun hh => hx (tsupport_fderiv_subset ℝ hh)
        simp only [this]; simp)
    exact hi.congr (Eventually.of_forall hL)
  · rw [← integral_congr_ae (Eventually.of_forall hL), hip]
    simp_rw [hR]
    rw [integral_complex_ofReal, integral_neg, integral_const_mul]
    push_cast; ring

/-- Logarithmic cutoff. -/
theorem eta_ex : ∃ Cθ : ℝ, 0 < Cθ ∧ ∀ τ > 0, ∀ c0 > 0, ∃ η : ℝ → ℝ, ContDiff ℝ 2 η ∧ (∀ s, 0 ≤ η s ∧ η s ≤ 1) ∧
    (∀ s ≤ c0, η s = 0) ∧ (∀ s, 0 ≤ deriv η s) ∧ (∀ s, s * deriv η s ≤ τ) ∧ (∀ s, s < c0 → deriv η s = 0) ∧
    ∀ s, c0 * Real.exp (Cθ / τ) ≤ s → η s = 1 := by
  set Θ := Real.smoothTransition
  have hΘ : ContDiff ℝ 2 Θ := Real.smoothTransition.contDiff
  have hΘc : HasCompactSupport (deriv Θ) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun x hx => ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · have : Θ =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [gt_mem_nhds hx] with y hy; exact Real.smoothTransition.zero_of_nonpos hy.le
      rw [this.deriv_eq]; simp
    · have : Θ =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [lt_mem_nhds hx] with y hy; exact Real.smoothTransition.one_of_one_le hy.le
      rw [this.deriv_eq]; simp
  obtain ⟨B, hB⟩ := hΘc.exists_bound_of_continuous (hΘ.continuous_deriv (by norm_num))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hmono : Monotone Θ := Real.smoothTransition.monotone
  refine ⟨B + 1, by linarith, fun τ hτ c0 hc0 => ?_⟩
  set t := τ / (B + 1)
  have ht : 0 < t := by positivity
  set η : ℝ → ℝ := fun s => if s ≤ c0 then 0 else Θ (t * Real.log (s / c0))
  have hz : ∀ s ≤ c0, η s = 0 := fun s hs => if_pos hs
  have hpos : ∀ s, 0 < s → η s = Θ (t * Real.log (s / c0)) := by
    intro s hs
    by_cases h : s ≤ c0
    · rw [hz s h]
      refine (Real.smoothTransition.zero_of_nonpos ?_).symm
      exact mul_nonpos_of_nonneg_of_nonpos ht.le (Real.log_nonpos (by positivity) ((div_le_one hc0).mpr h))
    · exact if_neg h
  have hev0 : ∀ s, s < c0 → η =ᶠ[𝓝 s] fun _ => 0 := fun s hs => by
    filter_upwards [gt_mem_nhds hs] with y hy; exact hz y hy.le
  have hev1 : ∀ s, 0 < s → η =ᶠ[𝓝 s] fun s => Θ (t * Real.log (s / c0)) := fun s hs => by
    filter_upwards [lt_mem_nhds hs] with y hy; exact hpos y hy
  have hder : ∀ s, 0 < s → HasDerivAt η (deriv Θ (t * Real.log (s / c0)) * (t * s⁻¹)) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => t * Real.log (s / c0)) (t * s⁻¹) s := by
      have h2 : HasDerivAt (fun s => s / c0) (1 / c0) s := (hasDerivAt_id s).div_const c0
      have h3 := (h2.log (by positivity)).const_mul t
      have e : 1 / c0 / (s / c0) = s⁻¹ := by field_simp
      rwa [e] at h3
    have h4 := ((hΘ.differentiable (by norm_num)) (t * Real.log (s / c0))).hasDerivAt.comp s h1
    exact h4.congr_of_eventuallyEq (hev1 s hs)
  have hΘd : ∀ x, 0 ≤ deriv Θ x := fun x => hmono.deriv_nonneg
  have hd0 : ∀ s, s < c0 → deriv η s = 0 := fun s hs => by rw [(hev0 s hs).deriv_eq]; simp
  refine ⟨η, ?_, fun s => ?_, hz, fun s => ?_, fun s => ?_, hd0, fun s hs => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro s
    rcases lt_or_ge s c0 with hs | hs
    · exact contDiffAt_const.congr_of_eventuallyEq (hev0 s hs)
    · have hs0 : 0 < s := hc0.trans_le hs
      have h1 : ContDiffAt ℝ 2 (fun s => t * Real.log (s / c0)) s :=
        contDiffAt_const.mul ((contDiffAt_id.div_const c0).log (by simp only [id]; positivity))
      exact (hΘ.contDiffAt.comp s h1).congr_of_eventuallyEq (hev1 s hs0)
  · by_cases h : s ≤ c0
    · rw [hz s h]; exact ⟨le_rfl, zero_le_one⟩
    · have : η s = Θ (t * Real.log (s / c0)) := if_neg h
      rw [this]; exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · rcases lt_or_ge s c0 with hs | hs
    · rw [hd0 s hs]
    · have hs0 : 0 < s := hc0.trans_le hs
      rw [(hder s hs0).deriv]; exact mul_nonneg (hΘd _) (by positivity)
  · rcases lt_or_ge s c0 with hs | hs
    · rw [hd0 s hs, mul_zero]; exact hτ.le
    · have hs0 : 0 < s := hc0.trans_le hs
      rw [(hder s hs0).deriv]
      have h1 : deriv Θ (t * Real.log (s / c0)) ≤ B := (le_abs_self _).trans (hB _)
      calc s * (deriv Θ (t * Real.log (s / c0)) * (t * s⁻¹)) = deriv Θ (t * Real.log (s / c0)) * t := by field_simp
        _ ≤ B * t := mul_le_mul_of_nonneg_right h1 ht.le
        _ ≤ τ := by simp only [t]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  · have he : 1 ≤ Real.exp ((B + 1) / τ) := Real.one_le_exp (by positivity)
    have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
    rw [hpos s hs0]
    refine Real.smoothTransition.one_of_one_le ?_
    have h1 : (B + 1) / τ ≤ Real.log (s / c0) := by
      rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hc0]; linarith
    calc (1 : ℝ) = t * ((B + 1) / τ) := by simp only [t]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 ht.le

end PaperVerify.IM8

#print axioms PaperVerify.IM8.trunc_id
#print axioms PaperVerify.IM8.eta_ex
