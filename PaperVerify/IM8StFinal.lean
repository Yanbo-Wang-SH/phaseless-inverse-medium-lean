import PaperVerify.IM8StAdj

/-!
# steerlem (Simultaneous control on the outer shell)

* `yt_split`: `y_j(z) = Θ_j(z) + i Σ_a U_a(z)B_{aj}`;
* `right_inv`: `|T†y| ≥ c|y|` ⇒ a bounded right inverse with `‖S‖ ≤ c^{-1}`;
* `WB = ran Π_𝓑`: matrices that are symmetric and vanish on `𝓑ᗮ × 𝓑ᗮ`; `stT f = (∫fΘᵗU, Π_𝓑∫fUᵗU)`;
* **`steerlem`**: upper and lower bounds for `B`, a right inverse of `stT` of norm `≤ √2 e^{p₆}`, and `∫fΘᵗU`
  can be given any value while `Bᵗ∫fUᵗU = 0`.
-/

open MeasureTheory Metric Set Matrix
open PaperVerify.IM3 PaperVerify.PDE

namespace PaperVerify.IM8

theorem right_inv {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] (T : H →L[ℝ] E) {c : ℝ} (hc : 0 < c) (h : ∀ y, c * ‖y‖ ≤ ‖ContinuousLinearMap.adjoint T y‖) :
    ∃ S : E →L[ℝ] H, (∀ y, T (S y) = y) ∧ ‖S‖ ≤ c⁻¹ := by
  obtain ⟨A, hA⟩ : ∃ A : E →ₗ[ℝ] E, A = (T.comp (ContinuousLinearMap.adjoint T) : E →L[ℝ] E) := ⟨_, rfl⟩
  have hAx : ∀ x, A x = T (ContinuousLinearMap.adjoint T x) := fun x => by rw [hA]; rfl
  have hin : ∀ x, inner ℝ x (A x) = ‖ContinuousLinearMap.adjoint T x‖ ^ 2 := fun x => by
    rw [hAx, ← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  have hinj : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).mpr fun x hx => ?_
    have h1 := hin x
    rw [hx, inner_zero_right] at h1
    have h2 : ‖ContinuousLinearMap.adjoint T x‖ = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h1.symm
    have h3 := h x
    rw [h2] at h3
    have : ‖x‖ ≤ 0 := by by_contra h'; push_neg at h'; have := mul_pos hc h'; linarith
    exact norm_le_zero_iff.mp this
  obtain ⟨e, he⟩ : ∃ e : E ≃ₗ[ℝ] E, ∀ x, e x = A x := ⟨LinearEquiv.ofInjectiveEndo A hinj, fun x => rfl⟩
  have hAe : ∀ y, A (e.symm y) = y := fun y => by rw [← he, LinearEquiv.apply_symm_apply]
  have hb : ∀ y, ‖ContinuousLinearMap.adjoint T (e.symm y)‖ ≤ c⁻¹ * ‖y‖ := by
    intro y
    obtain ⟨x, hx⟩ : ∃ x, x = e.symm y := ⟨_, rfl⟩
    rw [← hx]
    have h1 := hin x
    rw [hx, hAe, ← hx] at h1
    have h2 := (le_abs_self _).trans (abs_real_inner_le_norm x y)
    have h3 := h x
    rcases (norm_nonneg (ContinuousLinearMap.adjoint T x)).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have h4 : ‖x‖ ≤ c⁻¹ * ‖ContinuousLinearMap.adjoint T x‖ := by rw [le_inv_mul_iff₀ hc]; exact h3
      refine le_of_mul_le_mul_left ?_ h0
      calc _ = ‖ContinuousLinearMap.adjoint T x‖ ^ 2 := by ring
        _ ≤ ‖x‖ * ‖y‖ := by rw [← h1]; exact h2
        _ ≤ (c⁻¹ * ‖ContinuousLinearMap.adjoint T x‖) * ‖y‖ := by gcongr
        _ = _ := by ring
  refine ⟨LinearMap.mkContinuous ((ContinuousLinearMap.adjoint T : E →ₗ[ℝ] H).comp e.symm.toLinearMap) c⁻¹ hb, fun y => ?_,
    LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr hc.le) _⟩
  change T (ContinuousLinearMap.adjoint T (e.symm y)) = y
  rw [← hAx, hAe]

/-- Bounded measurable functions supported in `|z| ≤ R`. -/
structure Bg (R : ℝ) (g : E3 → ℝ) : Prop where
  m : Measurable g
  b : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |g z| ≤ C
  z : ∀ z ∉ closedBall (0 : E3) R, g z = 0

theorem ell_int {s : ℝ} (hs : 3 / 2 < s) {A : Set E3} {R : ℝ} {g : E3 → ℝ} (hg : Bg R g) (f : shell s A) :
    Integrable fun z => (iF f.1 z).re * g z := by
  obtain ⟨C, hC0, hC⟩ := hg.b
  have hm : Measurable fun z => (iF f.1 z).re * g z := (Complex.measurable_re.comp (iF_meas hs f.1).measurable).mul hg.m
  have e : (fun z => (iF f.1 z).re * g z) = (closedBall (0 : E3) R).indicator fun z => (iF f.1 z).re * g z := by
    funext z
    by_cases hz : z ∈ closedBall (0 : E3) R
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, hg.z z hz, mul_zero]
  rw [e, integrable_indicator_iff measurableSet_closedBall]
  refine Measure.integrableOn_of_bounded (M := Cs s * ‖f.1‖ * C) measure_closedBall_lt_top.ne hm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((Complex.abs_re_le_norm _).trans (iF_bd hs f.1 z)) (hC z) (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- `f ↦ ∫ f g`. -/
noncomputable def ellF {s : ℝ} (hs : 3 / 2 < s) (A : Set E3) {R : ℝ} {g : E3 → ℝ} (hg : Bg R g) : shell s A →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ z, (iF f.1 z).re * g z
      map_add' := fun f f' => by
        rw [← integral_add (ell_int hs hg f) (ell_int hs hg f')]
        congr 1; funext z
        have : iF (f + f').1 z = iF f.1 z + iF f'.1 z := iF_add _ _ _
        rw [this, Complex.add_re, add_mul]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        congr 1; funext z
        have : iF (c • f).1 z = c * iF f.1 z := iF_smulR _ _ _
        rw [this, Complex.re_ofReal_mul, mul_assoc] }
    (Cs s * hg.b.choose * (volume.real (closedBall (0 : E3) R))) (fun f => by
      obtain ⟨hC0, hC⟩ := hg.b.choose_spec
      have e : ∫ z, (iF f.1 z).re * g z = ∫ z in closedBall (0 : E3) R, (iF f.1 z).re * g z :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hg.z z hz, mul_zero]).symm
      change ‖∫ z, (iF f.1 z).re * g z‖ ≤ _
      rw [e]
      have h := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure E3)) (s := closedBall (0 : E3) R) (f := fun z => (iF f.1 z).re * g z)
        (C := Cs s * ‖f.1‖ * hg.b.choose) measure_closedBall_lt_top fun z _ => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((Complex.abs_re_le_norm _).trans (iF_bd hs f.1 z)) (hC z) (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      refine h.trans (le_of_eq ?_)
      have : ‖f‖ = ‖f.1‖ := rfl
      rw [this]; ring)

theorem ell_apply {s : ℝ} (hs : 3 / 2 < s) (A : Set E3) {R : ℝ} {g : E3 → ℝ} (hg : Bg R g) (f : shell s A) : ellF hs A hg f = ∫ z, (iF f.1 z).re * g z := rfl

namespace FM
variable {F : FM} {n l0 : ℕ}

theorem Dj_star {Kb : XR F.R →L[ℂ] XR F.R} (hKb : KB F Kb) (j : JJ n l0) : star (F.Dj n Kb j) = F.Dj n Kb j := by
  have h : star (F.hb' n j.1) = F.hb' n j.1 := hv_star _ _ _ _
  rw [Dj, lstar_sub, h, ← hKb.real, ← V_star, h]

/-- `y_j = Θ_j + i(UB)_j` (pointwise). -/
theorem yt_split {K Kb : XR F.R →L[ℂ] XR F.R} (hKb : KB F Kb) (hK : F.CG * ‖K‖ ≤ 1 / 2) (hKr : ∀ f, K (star f) = star (K f)) (j : JJ n l0) (z : E3) :
    F.yt n K Kb j z = (F.TT n (l0 := l0) K Kb z (Sum.inr j) : ℂ) + Complex.I * ∑ a, (F.TT n (l0 := l0) K Kb z (Sum.inl a) : ℂ) * (BB K Kb a j : ℂ) := by
  have hUr : ∀ a, (F.TT n (l0 := l0) K Kb z (Sum.inl a) : ℂ) = F.Ut n K a z := by
    intro a
    have h1 : star (K (F.Uc n K a)) = K (F.Uc n K a) := by rw [← hKr, Uc_star hK hKr]
    have h2 := pair_real (Vz_star F.k F.R z) h1
    have h3 : (F.TT n (l0 := l0) K Kb z (Sum.inl a)) = (F.Ut n K a z).re := rfl
    rw [h3, Ut0_eq, Complex.add_re, Complex.ofReal_re, Complex.ofReal_add, h2]
  simp_rw [hUr]
  obtain ⟨w, hw⟩ : ∃ w, w = F.yc n K Kb j - ∑ a, (Complex.I * (BB K Kb a j : ℂ)) • F.Uc n K a := ⟨_, rfl⟩
  have htc : ∀ a, tc K Kb j a - Complex.I * (BB K Kb a j : ℂ) = ((tc K Kb j a).re : ℂ) := by
    intro a
    have : (BB K Kb a j : ℂ) = ((tc K Kb j a).im : ℂ) := rfl
    rw [this]; apply Complex.ext <;> simp
  have hwe : w = (∑ a, ((tc K Kb j a).re : ℂ) • F.h n a + Vre F.k F.R (F.Dj n Kb j)) + ((Vre F.k F.R).comp K) w := by
    have h1 := yc_eq (n := n) (Kb := Kb) hK j
    rw [F.Gn_eq n, Gw_apply, map_add] at h1
    have h2 : ∑ a, (Complex.I * (F.Om a.1 : ℂ) * F.hp n a (K (F.yc n K Kb j) + F.Dj n Kb j)) • F.h n a = ∑ c, tc K Kb j c • F.h n c := rfl
    rw [h2] at h1
    have h3 : ∑ a, (Complex.I * (BB K Kb a j : ℂ)) • F.Uc n K a = ∑ a, (Complex.I * (BB K Kb a j : ℂ)) • F.h n a +
        ∑ a, (Complex.I * (BB K Kb a j : ℂ)) • Vre F.k F.R (K (F.Uc n K a)) := by
      erw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => by erw [← smul_add, ← Uc_eq hK a]
    have h4 : ((Vre F.k F.R).comp K) w = Vre F.k F.R (K (F.yc n K Kb j)) - ∑ a, (Complex.I * (BB K Kb a j : ℂ)) • Vre F.k F.R (K (F.Uc n K a)) := by
      rw [ContinuousLinearMap.comp_apply, hw, map_sub, map_sub, map_sum, map_sum]; simp only [map_smul]
    have h5 : ∑ a, ((tc K Kb j a).re : ℂ) • F.h n a = ∑ a, tc K Kb j a • F.h n a - ∑ a, (Complex.I * (BB K Kb a j : ℂ)) • F.h n a := by
      erw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ => by erw [← sub_smul, htc]
    rw [h4, h5]
    conv_lhs => rw [hw, h1, h3]
    abel
  have hws : star w = w := by
    have h1 := congrArg star hwe
    have h2 : star w = (∑ a, ((tc K Kb j a).re : ℂ) • F.h n a + Vre F.k F.R (F.Dj n Kb j)) + ((Vre F.k F.R).comp K) (star w) := by
      conv_lhs => rw [h1]
      rw [lstar_add, lstar_add, lstar_sum, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← V_star, ← V_star, hKr, Dj_star hKb]
      congr 2
      refine Finset.sum_congr rfl fun a _ => ?_
      have h3 : star (F.h n a) = F.h n a := hv_star _ _ _ _
      apply Lp.ext
      filter_upwards [star_ae (((tc K Kb j a).re : ℂ) • F.h n a), Lp.coeFn_smul ((tc K Kb j a).re : ℂ) (F.h n a), F.h_ae n a] with x a1 a2 a3
      rw [a1, a2, Pi.smul_apply, a3, smul_eq_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    exact (ivO_uniq (VK_half hK) h2).trans (ivO_uniq (VK_half hK) hwe).symm
  have h1 : star (K w + F.Dj n Kb j) = K w + F.Dj n Kb j := by rw [lstar_add, ← hKr, hws, Dj_star hKb]
  have h2 := pair_real (Vz_star F.k F.R z) h1
  have h3 : F.yt n K Kb j z - Complex.I * ∑ a, F.Ut n K a z * (BB K Kb a j : ℂ) =
      ((∑ a, (tc K Kb j a).re * hx F.k F.R a z + (pair (muR F.R) (Vz F.k F.R z) (K w + F.Dj n Kb j)).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, h2, yt0_eq, hw]
    simp_rw [Ut0_eq]
    push_cast
    simp_rw [← htc]
    simp only [map_sub, map_add, map_sum, map_smul, smul_eq_mul, Finset.mul_sum, sub_mul, add_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have e1 : ∑ a, Complex.I * ((hx F.k F.R a z : ℂ) * (BB K Kb a j : ℂ)) = ∑ a, Complex.I * (BB K Kb a j : ℂ) * (hx F.k F.R a z : ℂ) :=
      Finset.sum_congr rfl fun a _ => by ring
    have e2 : ∑ a, Complex.I * (pair (muR F.R) (Vz F.k F.R z) (K (F.Uc n K a)) * (BB K Kb a j : ℂ)) =
        ∑ a, Complex.I * (BB K Kb a j : ℂ) * pair (muR F.R) (Vz F.k F.R z) (K (F.Uc n K a)) := Finset.sum_congr rfl fun a _ => by ring
    rw [e1, e2]; ring
  have h4 : (F.TT n (l0 := l0) K Kb z (Sum.inr j)) = (F.yt n K Kb j z).re := rfl
  have h5 : (Complex.I * ∑ a, F.Ut n K a z * (BB K Kb a j : ℂ)).re = 0 := by
    simp_rw [← hUr, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    simp
  have h6 := congrArg Complex.re h3
  rw [Complex.sub_re, h5, sub_zero, Complex.ofReal_re] at h6
  rw [h4, h6, ← h3]; ring

open Classical in
/-- `z ↦ T_i(z)T_j(z)` (set to 0 outside the annulus). -/
noncomputable def gij (K Kb : XR F.R →L[ℂ] XR F.R) (i j : WI n ⊕ JJ n l0) (z : E3) : ℝ := if z ∈ Sc F.R then F.TT n K Kb z i * F.TT n K Kb z j else 0

theorem gij_Bg (hbR : F.b ≤ F.R / 100) (hn : 1 ≤ n) {K Kb : XR F.R →L[ℂ] XR F.R} (hKb : KB F Kb) (hK : F.CG * ‖K‖ ≤ 1 / 2) (i j : WI n ⊕ JJ n l0) :
    Bg F.R (gij K Kb i j) := by
  classical
  obtain ⟨Ca, δa, hCa, -, -, HA⟩ := all_bds F hbR
  have h1 := (HA n l0 hn Kb hKb).1 K hK
  have hM : 0 ≤ Ca * (n : ℝ) ^ 12 := by positivity
  refine ⟨?_, ⟨(Ca * (n : ℝ) ^ 12) * (Ca * (n : ℝ) ^ 12), by positivity, fun z => ?_⟩, fun z hz => ?_⟩
  · unfold gij; exact Measurable.ite (Sc_meas _) ((TT_meas K Kb i).mul (TT_meas K Kb j)) measurable_const
  · rw [gij]
    split_ifs with hz
    · have hz0 : z ≠ 0 := fun h => by have := hz.1; have := F.hR; rw [h, norm_zero] at *; linarith
      have hb : ∀ i, |F.TT n (l0 := l0) K Kb z i| ≤ Ca * (n : ℝ) ^ 12 := fun i => by
        rw [TT_phf]; exact (Complex.abs_re_le_norm _).trans (h1 i z hz0 hz.2)
      rw [abs_mul]; exact mul_le_mul (hb i) (hb j) (abs_nonneg _) hM
    · rw [abs_zero]; positivity
  · rw [gij, ite_eq_right]
    intro h; exact hz (by rw [mem_closedBall_zero_iff]; exact h.2)

theorem dens_gij (K Kb : XR F.R →L[ℂ] XR F.R) (N : WI n ⊕ JJ n l0 → WI n ⊕ JJ n l0 → ℝ) (z : E3) :
    dens K Kb N z = ∑ i, ∑ j, N i j * gij K Kb i j z := by
  rw [dens]
  split_ifs with hz
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [gij, ite_eq_left hz]; ring
  · symm; exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [gij, ite_eq_right hz, mul_zero]

/-- `ran Π_𝓑`. -/
noncomputable def WB (l0 : ℕ) (K Kb : XR F.R →L[ℂ] XR F.R) : Submodule ℝ (EuclideanSpace ℝ (WI n × WI n)) where
  carrier := {W | (∀ a b, W (a, b) = W (b, a)) ∧ ∀ x ∈ (ranB (l0 := l0) K Kb)ᗮ, ∀ y ∈ (ranB (l0 := l0) K Kb)ᗮ, ∑ a, ∑ b, x a * W (a, b) * y b = 0}
  zero_mem' := ⟨fun a b => rfl, fun x _ y _ => by simp⟩
  add_mem' := fun {W W'} h h' => ⟨fun a b => by rw [PiLp.add_apply, PiLp.add_apply, h.1, h'.1], fun x hx y hy => by
    simp only [PiLp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]; rw [h.2 x hx y hy, h'.2 x hx y hy, add_zero]⟩
  smul_mem' := fun c W h => ⟨fun a b => by rw [PiLp.smul_apply, PiLp.smul_apply, h.1], fun x hx y hy => by
    have e : ∑ a, ∑ b, x a * (c • W) (a, b) * y b = c * ∑ a, ∑ b, x a * W (a, b) * y b := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by rw [PiLp.smul_apply, smul_eq_mul]; ring
    rw [e, h.2 x hx y hy, mul_zero]⟩

/-- `f ↦ ∫fUᵗU`. -/
noncomputable def intW {s : ℝ} (hs : 3 / 2 < s) (A : Set E3) {K Kb : XR F.R →L[ℂ] XR F.R} (hg : ∀ i j : WI n ⊕ JJ n l0, Bg F.R (gij K Kb i j)) :
    shell s A →L[ℝ] EuclideanSpace ℝ (WI n × WI n) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : WI n × WI n => ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun p => ellF hs A (hg (Sum.inl p.1) (Sum.inl p.2)))

/-- `f ↦ ∫fΘᵗU`. -/
noncomputable def intD {s : ℝ} (hs : 3 / 2 < s) (A : Set E3) {K Kb : XR F.R →L[ℂ] XR F.R} (hg : ∀ i j : WI n ⊕ JJ n l0, Bg F.R (gij K Kb i j)) :
    shell s A →L[ℝ] EuclideanSpace ℝ (JJ n l0 × WI n) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : JJ n l0 × WI n => ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun p => ellF hs A (hg (Sum.inr p.1) (Sum.inl p.2)))

theorem intW_apply {s : ℝ} (hs : 3 / 2 < s) (A : Set E3) {K Kb : XR F.R →L[ℂ] XR F.R} (hg : ∀ i j : WI n ⊕ JJ n l0, Bg F.R (gij K Kb i j))
    (f : shell s A) (a b : WI n) : intW hs A hg f (a, b) = ∫ z, (iF f.1 z).re * gij K Kb (Sum.inl a) (Sum.inl b : WI n ⊕ JJ n l0) z := rfl
theorem intD_apply {s : ℝ} (hs : 3 / 2 < s) (A : Set E3) {K Kb : XR F.R →L[ℂ] XR F.R} (hg : ∀ i j : WI n ⊕ JJ n l0, Bg F.R (gij K Kb i j))
    (f : shell s A) (j : JJ n l0) (b : WI n) : intD hs A hg f (j, b) = ∫ z, (iF f.1 z).re * gij K Kb (Sum.inr j) (Sum.inl b : WI n ⊕ JJ n l0) z := rfl

theorem gij_symm (K Kb : XR F.R →L[ℂ] XR F.R) (i j : WI n ⊕ JJ n l0) (z : E3) : gij K Kb i j z = gij K Kb j i z := by
  unfold gij; split_ifs <;> ring

theorem intW_symm {s : ℝ} (hs : 3 / 2 < s) (A : Set E3) {K Kb : XR F.R →L[ℂ] XR F.R} (hg : ∀ i j : WI n ⊕ JJ n l0, Bg F.R (gij K Kb i j))
    (f : shell s A) (a b : WI n) : intW hs A hg f (a, b) = intW hs A hg f (b, a) := by
  rw [intW_apply, intW_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by beta_reduce; rw [gij_symm K Kb (Sum.inl a) (Sum.inl b) z])

/-- The joint map `f ↦ (∫fΘᵗU, Π_𝓑∫fUᵗU)`. -/
noncomputable def stT {s : ℝ} (hs : 3 / 2 < s) (A : Set E3) {K Kb : XR F.R →L[ℂ] XR F.R} (hg : ∀ i j : WI n ⊕ JJ n l0, Bg F.R (gij K Kb i j)) :
    shell s A →L[ℝ] WithLp 2 (EuclideanSpace ℝ (JJ n l0 × WI n) × WB (n := n) l0 K Kb) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((intD hs A hg).prod (((WB (n := n) l0 K Kb).orthogonalProjection).comp (intW hs A hg)))

set_option maxHeartbeats 1000000 in
/-- **steerlem**. -/
theorem steerlem (F : FM) (hbR : F.b ≤ F.R / 100) (hR1 : F.R ≤ 1) (Φ : Prof) {s : ℝ} (hs : 3 / 2 < s) (C₀ : ℝ) (a : ℕ) (hC₀ : 32 ≤ C₀) (ha : 4 ≤ a) :
    ∃ (Km : ℝ) (n₀ : ℕ), 1 ≤ Km ∧ 8 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ (l0 : ℕ) (p1 p2 p23 p28 p4 p5 p6 : ℝ), Scl Km n l0 p1 p2 p23 p28 p4 p5 p6 →
      ∀ N₁ N₂ : Finset E3, Net F.R C₀ a n N₁ N₂ → ∀ (K Kb : XR F.R →L[ℂ] XR F.R) (v : E3 → ℝ), KB F Kb → Outer F Φ s N₁ N₂ p4 p6 K Kb v →
      F.CG * ‖K‖ ≤ 1 / 2 ∧ (∀ c j, |BB (n := n) (l0 := l0) K Kb c j| ≤ 4 * F.CW) ∧
      (∀ h : JJ n l0 → ℝ, Real.exp (-(Km * LL n l0)) * nm h ≤ nm (BB (n := n) K Kb *ᵥ h)) ∧
      ∃ hg : ∀ i j : WI n ⊕ JJ n l0, Bg F.R (gij K Kb i j),
        ∃ S : WithLp 2 (EuclideanSpace ℝ (JJ n l0 × WI n) × WB (n := n) l0 K Kb) →L[ℝ] shell s (shA F.R n),
          (∀ y, stT hs (shA F.R n) hg (S y) = y) ∧ ‖S‖ ≤ Real.sqrt 2 * Real.exp p6 ∧
          ∀ D : EuclideanSpace ℝ (JJ n l0 × WI n), ∃ f : shell s (shA F.R n), intD hs _ hg f = D ∧
            (∀ (h : JJ n l0 → ℝ) (x : WI n → ℝ), ∑ a, ∑ b, (BB (n := n) K Kb *ᵥ h) a * intW hs _ hg f (a, b) * x b = 0) ∧
            ‖f‖ ≤ Real.sqrt 2 * Real.exp p6 * ‖D‖ := by
  classical
  obtain ⟨Km, n₀, h1, h2, H⟩ := steer_adj F hbR hR1 Φ hs C₀ a hC₀ ha
  refine ⟨Km, n₀, h1, h2, fun n hn l0 p1 p2 p23 p28 p4 p5 p6 hS N₁ N₂ HN K Kb v hKb hO => ?_⟩
  obtain ⟨a1, a2, a3⟩ := H n hn l0 p1 p2 p23 p28 p4 p5 p6 hS N₁ N₂ HN K Kb v hKb hO
  have hn1 : 1 ≤ n := by omega
  have hg := gij_Bg (l0 := l0) hbR hn1 hKb a1
  refine ⟨a1, fun c j => (B_up a1 hKb.half c j).trans (by have := F.Om_abs c.1; have := le_abs_self (F.Om c.1); linarith), a2, hg, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T, T = stT hs (shA F.R n) hg := ⟨_, rfl⟩
  have hs2 : 0 < Real.sqrt 2 := by positivity
  -- lower bound for the adjoint
  have hlow : ∀ y, (Real.sqrt 2 * Real.exp p6)⁻¹ * ‖y‖ ≤ ‖ContinuousLinearMap.adjoint T y‖ := by
    intro y
    obtain ⟨D, hD⟩ : ∃ D : EuclideanSpace ℝ (JJ n l0 × WI n), D = y.fst := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W : WB (n := n) l0 K Kb, W = y.snd := ⟨_, rfl⟩
    obtain ⟨N, hN⟩ : ∃ N : WI n ⊕ JJ n l0 → WI n ⊕ JJ n l0 → ℝ, N = Sum.elim (fun a => Sum.elim (fun b => W.1 (a, b)) fun j => 1 / 2 * D (j, a))
      (fun j => Sum.elim (fun b => 1 / 2 * D (j, b)) fun _ => 0) := ⟨_, rfl⟩
    have hNT : Tst K Kb N := by
      refine ⟨fun i j => ?_, fun i j => by rw [hN]; rfl, fun x hx y hy => ?_⟩
      · rw [hN]; rcases i with i | i <;> rcases j with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr]
        exact W.2.1 i j
      · rw [hN]; exact W.2.2 x hx y hy
    have hNf : fs (Matrix.of N) = ‖W‖ ^ 2 + 1 / 2 * ‖D‖ ^ 2 := by
      have e1 : ‖W‖ ^ 2 = ∑ a, ∑ b, W.1 (a, b) ^ 2 := by
        have : ‖W‖ = ‖W.1‖ := rfl
        rw [this, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; simp only [Real.norm_eq_abs, sq_abs]
      have e2 : ‖D‖ ^ 2 = ∑ j, ∑ b, D (j, b) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; simp only [Real.norm_eq_abs, sq_abs]
      rw [fs, Fintype.sum_sum_type, e1, e2]
      simp only [Fintype.sum_sum_type, Matrix.of_apply, hN, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
      have e3 : ∑ a : WI n, ∑ j : JJ n l0, (1 / 2 * D (j, a)) ^ 2 = ∑ j : JJ n l0, ∑ a : WI n, (1 / 2 * D (j, a)) ^ 2 := Finset.sum_comm
      rw [e3]
      have e4 : ∑ j : JJ n l0, ∑ a : WI n, (1 / 2 * D (j, a)) ^ 2 = 1 / 4 * ∑ j, ∑ b, D (j, b) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      rw [e4]; simp; ring
    have hpair : ∀ f : shell s (shA F.R n), ∫ z, (iF f.1 z).re * dens K Kb N z = inner ℝ (T f) y := by
      intro f
      have i1 : ∀ i j, Integrable fun z => (iF f.1 z).re * gij K Kb i j z := fun i j => ell_int hs (hg i j) f
      have e1 : ∫ z, (iF f.1 z).re * dens K Kb N z = ∑ i, ∑ j, N i j * ∫ z, (iF f.1 z).re * gij K Kb i j z := by
        have : ∀ z, (iF f.1 z).re * dens K Kb N z = ∑ i, ∑ j, N i j * ((iF f.1 z).re * gij K Kb i j z) := fun z => by
          rw [dens_gij, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        simp_rw [this]
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (i1 i j).const_mul _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => (i1 i j).const_mul _]
        exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
      have hsw : ∀ i j z, gij K Kb i j z = gij (l0 := l0) (n := n) K Kb j i z := fun i j z => by simp only [gij]; split_ifs <;> ring
      have e2 : inner ℝ (T f) y = inner ℝ (intD hs _ hg f) D + inner ℝ (((WB (n := n) l0 K Kb).orthogonalProjection) (intW hs _ hg f)) W := by
        rw [WithLp.prod_inner_apply, hT, hD, hW]; rfl
      have e3 : inner ℝ (((WB (n := n) l0 K Kb).orthogonalProjection) (intW hs _ hg f)) W = inner ℝ (intW hs _ hg f) W.1 := by
        exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ _
      have e4 : ∀ {κ : Type} [Fintype κ] (u w : EuclideanSpace ℝ κ), inner ℝ u w = ∑ i, w i * u i := fun u w => by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp
      rw [e2, e3, e1, e4, e4, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_sum_type]
      simp only [Fintype.sum_sum_type, hN, Sum.elim_inl, Sum.elim_inr, intW_apply, intD_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib]
      have e5 : ∑ a : WI n, ∑ j : JJ n l0, 1 / 2 * D (j, a) * ∫ z, (iF f.1 z).re * gij K Kb (Sum.inl a) (Sum.inr j) z =
          ∑ j : JJ n l0, ∑ a : WI n, 1 / 2 * D (j, a) * ∫ z, (iF f.1 z).re * gij K Kb (Sum.inr j) (Sum.inl a) z := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by simp_rw [hsw (Sum.inl a) (Sum.inr j)]
      have e6 : ∑ j : JJ n l0, ∑ a : WI n, 1 / 2 * D (j, a) * ∫ z, (iF f.1 z).re * gij K Kb (Sum.inr j) (Sum.inl a) z =
          1 / 2 * ∑ j : JJ n l0, ∑ a : WI n, D (j, a) * ∫ z, (iF f.1 z).re * gij K Kb (Sum.inr j) (Sum.inl a) z := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      rw [e5, e6]; ring
    have h3 := a3 N hNT ‖ContinuousLinearMap.adjoint T y‖ (norm_nonneg _) fun f => by
      rw [hpair f, ← ContinuousLinearMap.adjoint_inner_right, mul_comm]
      exact abs_real_inner_le_norm _ _
    rw [hNf] at h3
    have h4 : ‖y‖ ^ 2 = ‖D‖ ^ 2 + ‖W‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2, hD, hW]
    have h5 : (Real.sqrt 2)⁻¹ * ‖y‖ ≤ Real.sqrt (‖W‖ ^ 2 + 1 / 2 * ‖D‖ ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num), h4]
      have := sq_nonneg ‖W‖; linarith
    rw [mul_inv, ← Real.exp_neg]
    calc _ = Real.exp (-p6) * ((Real.sqrt 2)⁻¹ * ‖y‖) := by ring
      _ ≤ _ := le_trans (by gcongr) h3
  obtain ⟨S, hS1, hS2⟩ := right_inv T (by positivity) hlow
  rw [inv_inv] at hS2
  refine ⟨S, fun y => by rw [← hT]; exact hS1 y, hS2, fun D => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y : WithLp 2 (EuclideanSpace ℝ (JJ n l0 × WI n) × WB (n := n) l0 K Kb), y = WithLp.toLp 2 (D, 0) := ⟨_, rfl⟩
  have hyT := hS1 y
  have k1 : (T (S y)).fst = intD hs _ hg (S y) := by rw [hT]; rfl
  have k2 : (T (S y)).snd = ((WB (n := n) l0 K Kb).orthogonalProjection) (intW hs _ hg (S y)) := by rw [hT]; rfl
  rw [hyT] at k1 k2
  have k1' : intD hs _ hg (S y) = D := by rw [← k1, hy] <;> rfl
  have k2' : ((WB (n := n) l0 K Kb).orthogonalProjection) (intW hs _ hg (S y)) = 0 := by rw [← k2, hy] <;> rfl
  refine ⟨S y, k1', fun h x => ?_, ?_⟩
  · obtain ⟨o, ho⟩ : ∃ o : WI n → ℝ, o = BB (n := n) K Kb *ᵥ h := ⟨_, rfl⟩
    rw [← ho]
    have hoR : (WithLp.toLp 2 o : EuclideanSpace ℝ (WI n)) ∈ ranB (l0 := l0) K Kb := ⟨WithLp.toLp 2 h, by rw [ho]; rfl⟩
    have hdot : ∀ u ∈ (ranB (n := n) (l0 := l0) K Kb)ᗮ, ∑ a, u a * o a = 0 := by
      intro u hu
      have := hu _ hoR
      rw [PiLp.inner_apply] at this
      rw [← this]; exact Finset.sum_congr rfl fun a _ => by simp [mul_comm]
    obtain ⟨W', hW'⟩ : ∃ W' : EuclideanSpace ℝ (WI n × WI n), ∀ a b, W' (a, b) = o a * x b + o b * x a := ⟨WithLp.toLp 2 fun p => o p.1 * x p.2 + o p.2 * x p.1, fun a b => rfl⟩
    have hWm : W' ∈ WB (n := n) l0 K Kb := by
      refine ⟨fun a b => by rw [hW', hW']; ring, fun u hu w hw => ?_⟩
      have e : ∑ a, ∑ b, u a * W' (a, b) * w b = (∑ a, u a * o a) * (∑ b, x b * w b) + (∑ a, u a * x a) * ∑ b, w b * o b := by
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => by rw [hW']; ring
      rw [e, hdot u hu, hdot w hw]; ring
    have h6 : inner ℝ (intW hs _ hg (S y)) W' = 0 := by
      have := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := WB (n := n) l0 K Kb) ⟨W', hWm⟩ (intW hs _ hg (S y))
      rw [k2'] at this
      first
        | (rw [← real_inner_comm] at this ⊢; simpa using this.symm)
        | (rw [real_inner_comm]; simpa using this.symm)
        | simpa using this.symm
        | (simp only [inner_zero_left] at this; rw [real_inner_comm]; exact this.symm)
    have hsy : ∀ a b, intW hs _ hg (S y) (a, b) = intW hs _ hg (S y) (b, a) := fun a b => intW_symm hs _ hg (S y) a b
    rw [PiLp.inner_apply, Fintype.sum_prod_type] at h6
    have h7 : ∑ a, ∑ b, inner ℝ (intW hs _ hg (S y) (a, b)) (W' (a, b)) = 2 * ∑ a, ∑ b, o a * intW hs _ hg (S y) (a, b) * x b := by
      have e1 : ∑ a, ∑ b, o b * intW hs _ hg (S y) (a, b) * x a = ∑ a, ∑ b, o a * intW hs _ hg (S y) (a, b) * x b := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hsy]
      rw [two_mul]; nth_rewrite 2 [← e1]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
      have : inner ℝ (intW hs _ hg (S y) (a, b)) (W' (a, b)) = W' (a, b) * intW hs _ hg (S y) (a, b) := by simp
      rw [this, hW']; ring
    linarith
  · have h8 : ‖y‖ = ‖D‖ := by
      have : ‖y‖ ^ 2 = ‖D‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2, hy]; simp
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
    rw [← h8]; exact S.le_of_opNorm_le hS2 y

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.yt_split
#print axioms PaperVerify.IM8.FM.steerlem
