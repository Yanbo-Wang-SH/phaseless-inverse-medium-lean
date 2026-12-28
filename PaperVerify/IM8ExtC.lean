import PaperVerify.IM8ExtB

/-!
# Exterior estimate C: maximum principle in a thin layer near `Γ`

**`thin_max`**: `Γ` compact and null ⇒ there is `δ > 0` such that if `N` is open, `N ⊆ {dist(·,Γ) < δ}`,
`Δw+k²w = 0` in `N` and `|w| ≤ m` on `∂N`, then `|w|² ≤ 2m²` in `N`. The comparison function is `h = 1 + c Φ₀∗ρ`,
with `ρ = 1` on the thin layer.
-/

open MeasureTheory Metric Set Filter Laplacian InnerProductSpace
open PaperVerify.PDE
open scoped Real ENNReal RealInnerProductSpace ContDiff Topology ComplexConjugate Manifold

namespace PaperVerify.IM8

local notation "eb" => bas E3

/-- `ΔF ≤ 0` at a local maximum. -/
theorem lap_max {F : E3 → ℝ} (hF : ContDiff ℝ 2 F) {x0 : E3} (hm : IsLocalMax F x0) : Δ F x0 ≤ 0 := by
  rw [laplacian_eq_sum]
  refine Finset.sum_nonpos fun i _ => ?_
  by_contra hc
  have hc := not_le.mp hc
  set g : ℝ → ℝ := fun t => F (x0 + t • eb i)
  have hl : ∀ t, HasDerivAt (fun t : ℝ => x0 + t • eb i) (eb i) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const (eb i)).const_add x0
  have hg1 : ∀ t, HasDerivAt g (fderiv ℝ F (x0 + t • eb i) (eb i)) t := fun t =>
    ((hF.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t (hl t)
  have hd1 : deriv g = fun t => fderiv ℝ F (x0 + t • eb i) (eb i) := funext fun t => (hg1 t).deriv
  have hF1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hg2 : HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ F) x0 (eb i) (eb i)) 0 := by
    rw [hd1]
    have h1 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x0) (x0 + (0 : ℝ) • eb i) := by
      rw [zero_smul, add_zero]; exact ((hF1.differentiable one_ne_zero) x0).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ F (x0 + t • eb i)) (fderiv ℝ (fderiv ℝ F) x0 (eb i)) 0 :=
      h1.comp_hasDerivAt (0 : ℝ) (hl 0)
    have h3 := h2.clm_apply (hasDerivAt_const (0 : ℝ) (eb i))
    simpa using h3
  have hmg : IsLocalMax g 0 := by
    have hc0 : Tendsto (fun t : ℝ => x0 + t • eb i) (𝓝 0) (𝓝 x0) := by
      have := (hl 0).continuousAt.tendsto; simpa using this
    have h1 := hc0.eventually hm
    refine h1.mono fun t ht => ?_
    show F (x0 + t • eb i) ≤ F (x0 + (0 : ℝ) • eb i)
    rw [zero_smul, add_zero]; exact ht
  have hd0 : deriv g 0 = 0 := hmg.deriv_eq_zero
  have hmin := isLocalMin_of_deriv_deriv_pos (by rw [hg2.deriv]; exact hc) hd0 (hg1 0).continuousAt
  have hconst : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [hmg, hmin] with t h1 h2; exact le_antisymm h1 h2
  have h4 : deriv g =ᶠ[𝓝 0] fun _ => 0 := by
    have := hconst.deriv
    simpa using this
  have h5 : deriv (deriv g) 0 = 0 := by rw [h4.deriv_eq]; simp
  rw [hg2.deriv] at h5; linarith

theorem lap_aff {a h : E3 → ℝ} (ha : ContDiff ℝ 2 a) (hh : ContDiff ℝ 2 h) (b : ℝ) (x : E3) :
    Δ (fun y => a y + b * h y) x = Δ a x + b * Δ h x := by
  have h1 : ContDiffAt ℝ 2 (b • h) x := (hh.const_smul b).contDiffAt
  have h2 := ContDiffAt.laplacian_add ha.contDiffAt h1
  rw [laplacian_smul b hh.contDiffAt] at h2
  exact h2

/-- `Δ|w|² ≥ −2k²|w|²`. -/
theorem lap_sq {k : ℝ} {w : E3 → ℂ} (hw : ContDiff ℝ 2 w) {x : E3} (h0 : Δ w x + (k : ℂ) ^ 2 * w x = 0) :
    ContDiff ℝ 2 (fun y => ‖w y‖ ^ 2) ∧ -(2 * k ^ 2 * ‖w x‖ ^ 2) ≤ Δ (fun y => ‖w y‖ ^ 2) x := by
  have cm : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  set U : E3 → ℂ := fun y => conj (w y) * w y
  have hU : ContDiff ℝ 2 U := (conj_c hw).mul hw
  have hre : (fun y => ‖w y‖ ^ 2) = fun y => (U y).re := by
    funext y; simp only [U]; rw [cm, Complex.ofReal_re]
  refine ⟨by rw [hre]; exact Complex.reCLM.contDiff.comp hU, ?_⟩
  rw [hre]
  have e1 : Δ (fun y => (U y).re) x = (Δ U x).re := laplacian_re hU x
  rw [e1]
  have e2 : Δ U x = conj (w x) * Δ w x + 2 * ∑ i, fderiv ℝ (fun y => conj (w y)) x (eb i) * fderiv ℝ w x (eb i) +
      Δ (fun y => conj (w y)) x * w x :=
    laplacian_mul (Eventually.of_forall fun y => (conj_c hw).contDiffAt) (Eventually.of_forall fun y => hw.contDiffAt)
  have e3 : Δ (fun y => conj (w y)) x = conj (Δ w x) := by
    rw [laplacian_eq_sum, laplacian_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_fderiv_apply_eq (conj_c hw) x, fderiv_fderiv_apply_eq hw x]
    have e4 : (fun y => fderiv ℝ (fun y => conj (w y)) y (eb i)) = fun y => conj (fderiv ℝ w y (eb i)) := by
      funext y; exact fd_conj ((hw.differentiable (by norm_num)) y) _
    rw [e4]
    exact fd_conj ((d_c1 hw i).differentiable one_ne_zero x) _
  have hΔ : Δ w x = -((k : ℂ) ^ 2 * w x) := eq_neg_of_add_eq_zero_left h0
  have e5 : ∀ i, fderiv ℝ (fun y => conj (w y)) x (eb i) * fderiv ℝ w x (eb i) =
      ((‖fderiv ℝ w x (eb i)‖ ^ 2 : ℝ) : ℂ) := fun i => by
    rw [fd_conj ((hw.differentiable (by norm_num)) x), cm]
  have e6 : Δ U x = ((-(2 * k ^ 2 * ‖w x‖ ^ 2) + 2 * ∑ i, ‖fderiv ℝ w x (eb i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [e2, e3, hΔ]
    simp only [e5, map_neg, map_mul, map_pow, Complex.conj_ofReal]
    have := cm (w x)
    push_cast at this ⊢
    linear_combination (-(2 * (k : ℂ) ^ 2)) * this
  rw [e6, Complex.ofReal_re]
  have : 0 ≤ ∑ i, ‖fderiv ℝ w x (eb i)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- The integral of `|x−y|^{-1}` over a set of small measure is small. -/
theorem small_pot (R : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ A : Set E3, MeasurableSet A → volume A ≤ ENNReal.ofReal η →
    ∀ x : E3, A ⊆ ball x R → ∫ y in A, ‖y - x‖⁻¹ ≤ ε := by
  set I := ∫ w in ball (0 : E3) R, (‖w‖⁻¹) ^ 2
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  set τ := ε / (2 * (I + 1))
  have hτ : 0 < τ := by positivity
  refine ⟨2 * τ * ε, by positivity, fun A hA hvol x hAx => ?_⟩
  have hvf : volume A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol
  have hvr : (volume A).toReal ≤ 2 * τ * ε := ENNReal.toReal_le_of_le_ofReal (by positivity) hvol
  have hsq := inv_sq_ball x R
  have hsqA : IntegrableOn (fun y : E3 => (‖x - y‖⁻¹) ^ 2) A := hsq.mono_set hAx
  have hpt : ∀ y : E3, ‖y - x‖⁻¹ ≤ τ * (‖x - y‖⁻¹) ^ 2 + 1 / (4 * τ) := fun y => by
    rw [norm_sub_rev]
    set t := ‖x - y‖⁻¹
    have h : 0 ≤ (2 * τ * t - 1) ^ 2 / (4 * τ) := by positivity
    have e : (2 * τ * t - 1) ^ 2 / (4 * τ) = τ * t ^ 2 + 1 / (4 * τ) - t := by field_simp; ring
    linarith
  have hi2 : IntegrableOn (fun y : E3 => τ * (‖x - y‖⁻¹) ^ 2 + 1 / (4 * τ)) A :=
    (hsqA.const_mul τ).add (integrableOn_const hvf)
  have hi1 : IntegrableOn (fun y : E3 => ‖y - x‖⁻¹) A := (inv_ball x R).mono_set hAx
  refine (setIntegral_mono hi1 hi2 hpt).trans ?_
  have hc : IntegrableOn (fun _ : E3 => 1 / (4 * τ)) A := integrableOn_const hvf
  rw [integral_add (hsqA.const_mul τ) hc, integral_const_mul, setIntegral_const, smul_eq_mul]
  have h1 : ∫ y in A, (‖x - y‖⁻¹) ^ 2 ≤ I := by
    refine (setIntegral_mono_set hsq (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun y hy => hAx hy)).trans (le_of_eq ?_)
    have h4 := (measurePreserving_sub_right (volume : Measure E3) x).setIntegral_preimage_emb
      (MeasurableEquiv.subRight x).measurableEmbedding (fun w => (‖w‖⁻¹) ^ 2) (ball 0 R)
    have e6 : ball x R = (fun y : E3 => y - x) ⁻¹' ball 0 R := by ext z; simp [mem_ball, dist_eq_norm]
    rw [e6]
    simp only [norm_sub_rev x]
    exact h4
  have h2 : τ * I ≤ ε / 2 := by
    simp only [τ]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h3 : (volume : Measure E3).real A * (1 / (4 * τ)) ≤ ε / 2 := by
    show (volume A).toReal * _ ≤ _
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have := mul_le_mul_of_nonneg_left h1 hτ.le
  linarith

/-- **Maximum principle in a thin layer**. -/
theorem thin_max (k : ℝ) {Γ : Set E3} (hΓ : IsCompact Γ) (hΓ0 : volume Γ = 0) : ∃ δ > 0, ∀ (N : Set E3) (w : E3 → ℂ)
    (m : ℝ), IsOpen N → N ⊆ thickening δ Γ → ContDiff ℝ 2 w → (∀ x ∈ N, Δ w x + (k : ℂ) ^ 2 * w x = 0) →
    (∀ x ∈ frontier N, ‖w x‖ ≤ m) → ∀ x ∈ N, ‖w x‖ ^ 2 ≤ 2 * m ^ 2 := by
  obtain ⟨R0, hR0⟩ := hΓ.isBounded.subset_ball (0 : E3)
  set R := |R0| + 1
  have hR : 0 < R := by positivity
  set c := 4 * k ^ 2 + 1
  have hc : 0 < c := by positivity
  obtain ⟨η, hη, hsm⟩ := small_pot (4 * R + 4) (ε := 1 / (3 * c)) (by positivity)
  -- thin layer
  have hlim := tendsto_measure_cthickening_of_isClosed (μ := (volume : Measure E3)) (s := Γ)
    ⟨1, one_pos, (hΓ.cthickening.measure_lt_top).ne⟩ hΓ.isClosed
  rw [hΓ0] at hlim
  have hev : ∀ᶠ r : ℝ in 𝓝 0, volume (cthickening r Γ) < ENNReal.ofReal η :=
    hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  obtain ⟨r0, hr0, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  set d := min (r0 / 2) 1
  have hd : 0 < d := lt_min (by linarith) one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  have hvol : volume (cthickening d Γ) ≤ ENNReal.ofReal η := (hball d (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hd]
    exact (min_le_left _ _).trans_lt (by linarith))).le
  set A := cthickening d Γ
  have hAc : IsCompact A := hΓ.cthickening
  have hAb : ∀ y ∈ A, ‖y‖ ≤ R + 1 := by
    intro y hy
    have hy' : y ∈ ⋃ x ∈ Γ, closedBall x d := by
      rw [← hΓ.cthickening_eq_biUnion_closedBall hd.le]; exact hy
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp hy'
    have h1 := mem_ball_zero_iff.mp (hR0 hz)
    have h2 : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by simpa using norm_add_le (y - z) z
    rw [mem_closedBall, dist_eq_norm] at hyz
    linarith [le_abs_self R0]
  refine ⟨d / 2, by linarith, fun N w m hN hNs hw h0 hb => ?_⟩
  -- smooth cutoff
  have hdis : Disjoint (thickening d Γ)ᶜ (cthickening (d / 2) Γ) := by
    rw [disjoint_compl_left_iff_subset]
    exact cthickening_subset_thickening' hd (by linarith) Γ
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, E3)
    (isOpen_thickening (E := Γ) (δ := d)).isClosed_compl (isClosed_cthickening (E := Γ) (δ := d / 2)) hdis
  have hfc : ContDiff ℝ ∞ (f : E3 → ℝ) := f.contMDiff.contDiff
  set ρ : E3 → ℂ := fun x => ((f x : ℝ) : ℂ)
  have hρ : ContDiff ℝ 3 ρ := by
    exact_mod_cast contDiff_infty.mp (Complex.ofRealCLM.contDiff.comp hfc) 3
  have hρA : ∀ x, x ∉ A → ρ x = 0 := fun x hx => by
    have : f x = 0 := hf0 fun h => hx (thickening_subset_cthickening _ _ h)
    simp only [ρ, this, Complex.ofReal_zero]
  have hρc : HasCompactSupport ρ := HasCompactSupport.intro hAc hρA
  set V := conv (E := E3) 0 ρ
  have hV : ContDiff ℝ 2 V := contDiff_conv fr3 0 2 (by exact_mod_cast hρ) hρc
  have hVeq : ∀ x, Δ V x = -ρ x := fun x => by
    have := helm_conv fr3 0 hρ hρc x
    simpa using this
  have hpi := Real.pi_gt_three
  have hVb : ∀ x ∈ closedBall (0 : E3) (R + 1), ‖V x‖ ≤ 1 / (3 * c) := by
    intro x hx
    have hx' := mem_closedBall_zero_iff.mp hx
    have hAx : A ⊆ ball x (4 * R + 4) := fun y hy => by
      rw [mem_ball, dist_eq_norm]
      have := norm_sub_le y x; have := hAb y hy; linarith
    have e1 : V x = ∫ y in A, Phi 0 (y - x) * ρ y :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hρA y hy, mul_zero]).symm
    rw [e1]
    refine (norm_integral_le_of_norm_le ((inv_ball x (4 * R + 4)).mono_set hAx) (Eventually.of_forall fun y => ?_)).trans
      (hsm A hAc.measurableSet hvol x hAx)
    rw [norm_mul, norm_Phi]
    have h1 : ‖ρ y‖ ≤ 1 := by
      simp only [ρ]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf01 y).1]; exact (hf01 y).2
    have h2 : (4 * π * ‖y - x‖)⁻¹ ≤ ‖y - x‖⁻¹ := by
      rw [mul_inv]; exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    calc _ ≤ ‖y - x‖⁻¹ * 1 := mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  set h : E3 → ℝ := fun x => 1 + c * (V x).re
  have hVre : ContDiff ℝ 2 fun x => (V x).re := Complex.reCLM.contDiff.comp hV
  have hh : ContDiff ℝ 2 h := contDiff_const.add (contDiff_const.mul hVre)
  have hhb : ∀ x ∈ closedBall (0 : E3) (R + 1), 2 / 3 ≤ h x ∧ h x ≤ 4 / 3 := by
    intro x hx
    have h1 := (Complex.abs_re_le_norm (V x)).trans (hVb x hx)
    have h2 : |c * (V x).re| ≤ 1 / 3 := by
      rw [abs_mul, abs_of_pos hc]
      calc _ ≤ c * (1 / (3 * c)) := mul_le_mul_of_nonneg_left h1 hc.le
        _ = 1 / 3 := by field_simp
    have := abs_le.mp h2
    simp only [h]; constructor <;> linarith
  have hhΔ : ∀ x, f x = 1 → Δ h x = -c := by
    intro x hx
    have e2 : Δ h x = c * Δ (fun x => (V x).re) x := by
      have e3 := lap_aff (contDiff_const (c := (1 : ℝ))) hVre c x
      rw [congrFun (laplacian_const (E := E3) (c := (1 : ℝ))) x] at e3
      refine Eq.trans e3 ?_
      simp
    rw [e2, laplacian_re hV x, hVeq x]
    simp only [ρ, hx]; simp
  -- main argument
  have hNA : closure N ⊆ cthickening (d / 2) Γ := closure_minimal (hNs.trans (thickening_subset_cthickening _ _))
    isClosed_cthickening
  have hNA' : closure N ⊆ A := hNA.trans (cthickening_mono (by linarith) _)
  have hNc : IsCompact (closure N) := hAc.of_isClosed_subset isClosed_closure hNA'
  have hNb : ∀ x ∈ closure N, x ∈ closedBall (0 : E3) (R + 1) := fun x hx =>
    mem_closedBall_zero_iff.mpr (hAb x (hNA' hx))
  intro x hxN
  have hm2 : ∀ y ∈ frontier N, ‖w y‖ ^ 2 ≤ m ^ 2 := fun y hy =>
    pow_le_pow_left₀ (norm_nonneg _) (hb y hy) 2
  have hu : ContDiff ℝ 2 fun y => ‖w y‖ ^ 2 := (lap_sq hw (h0 x hxN)).1
  have hratio : ContinuousOn (fun y => ‖w y‖ ^ 2 / h y) (closure N) :=
    hu.continuous.continuousOn.div hh.continuous.continuousOn fun y hy => by
      have := (hhb y (hNb y hy)).1; positivity
  obtain ⟨x0, hx0, hmax⟩ := hNc.exists_isMaxOn ⟨x, subset_closure hxN⟩ hratio
  set lam := ‖w x0‖ ^ 2 / h x0
  have hh0 := hhb x0 (hNb x0 hx0)
  have hlam : lam ≤ 3 / 2 * m ^ 2 := by
    by_contra hcon
    have hcon := not_le.mp hcon
    have hlp : 0 < lam := lt_of_le_of_lt (by positivity) hcon
    have hx0N : x0 ∈ N := by
      by_contra hx0'
      have hfr : x0 ∈ frontier N := by rw [hN.frontier_eq]; exact ⟨hx0, hx0'⟩
      have h1 := hm2 x0 hfr
      have h2 : lam ≤ 3 / 2 * m ^ 2 := by
        simp only [lam]; rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg m]
      linarith
    set F : E3 → ℝ := fun y => ‖w y‖ ^ 2 - lam * h y
    have hF : ContDiff ℝ 2 F := hu.sub (contDiff_const.mul hh)
    have hh00 : h x0 ≠ 0 := by have := hh0.1; intro h9; rw [h9] at this; norm_num at this
    have hF0 : F x0 = 0 := by simp only [F, lam]; rw [div_mul_cancel₀ _ hh00, sub_self]
    have hloc : IsLocalMax F x0 := by
      filter_upwards [hN.mem_nhds hx0N] with y hy
      rw [hF0]
      have hy' := subset_closure hy
      have h1 : ‖w y‖ ^ 2 / h y ≤ lam := hmax hy'
      have h2 : 0 < h y := by linarith [(hhb y (hNb y hy')).1]
      rw [div_le_iff₀ h2] at h1
      simp only [F]; linarith
    have h1 := lap_max hF hloc
    have h2 := (lap_sq hw (h0 x0 hx0N)).2
    have hfx : f x0 = 1 := hf1 (hNA hx0)
    have h3 : Δ F x0 = Δ (fun y => ‖w y‖ ^ 2) x0 - lam * Δ h x0 := by
      have e3 : F = fun y => ‖w y‖ ^ 2 + (-lam) * h y := by funext y; simp only [F]; ring
      rw [e3, lap_aff hu hh]; ring
    rw [h3, hhΔ x0 hfx] at h1
    have h4 : ‖w x0‖ ^ 2 = lam * h x0 := by simp only [lam]; rw [div_mul_cancel₀ _ hh00]
    rw [h4] at h2
    have h5 : 2 * k ^ 2 * (lam * h x0) ≤ 2 * k ^ 2 * (lam * (4 / 3)) := by gcongr; exact hh0.2
    have h6 : lam * c = 4 * (k ^ 2 * lam) + lam := by simp only [c]; ring
    nlinarith [mul_nonneg (sq_nonneg k) hlp.le]
  have hx1 : ‖w x‖ ^ 2 / h x ≤ lam := hmax (subset_closure hxN)
  have hhx := hhb x (hNb x (subset_closure hxN))
  rw [div_le_iff₀ (by linarith)] at hx1
  have hl0 : 0 ≤ lam := by have : 0 < h x0 := by linarith
                           positivity
  nlinarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.thin_max
