import PaperVerify.IM8StTr2
import PaperVerify.IM8StPoles

/-!
# steerlem, Step 4: the adjoint estimate

Density `dens z = T(z)NT(z)ᵗ`, `T = [U, Θ]` (at the true exterior potential). `N` is symmetric, its `Θ×Θ` block
is zero, and it vanishes on `𝓑ᗮ × 𝓑ᗮ`.
**`steer_adj`**: `|∫ f·dens| ≤ c‖f‖_{H^s}` (for all `f ∈ ℋ_R`) ⇒ `e^{-p₆}‖N‖_F ≤ c`.
-/

open MeasureTheory Metric Set Matrix
open PaperVerify.IM3 PaperVerify.PDE

namespace PaperVerify.IM8

theorem Kre_kk (k : ℝ) (z w : E3) : Kre k (z, w) = (kk k z w : ℂ) := by
  rw [Kre, kk, dist_eq_norm]
  congr 1
  simp only [PhiK]
  rw [Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]

theorem shA_sub {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 8 ≤ n) : shA R n ⊆ Sc R := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  intro z hz
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 / n := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx1 : x ≤ 1 / 8 := by rw [hx]; exact one_div_le_one_div_of_le (by norm_num) hn'
  have hz' : |‖z‖ - R * (1 - 2 * x)| ≤ R * x := by
    have h1 : R * (1 - 2 / (n : ℝ)) = R * (1 - 2 * x) := by rw [hx]; ring
    have h2 : R / (n : ℝ) = R * x := by rw [hx]; ring
    rw [← h1, ← h2]; exact hz
  obtain ⟨h1, h2⟩ := abs_le.mp hz'
  have h3 : R * x ≤ R * (1 / 8) := by gcongr
  have h4 : 0 < R * x := by positivity
  exact ⟨by linarith, by linarith⟩

theorem us_bd (Φ : Prof) : ∃ Cφ : ℝ, 0 ≤ Cφ ∧ ∀ (N : Finset E3) (μ r : ℝ), 0 ≤ μ → 0 < r → ∀ x, |Φ.us N μ r x| ≤ N.card * (μ * ((r ^ 3)⁻¹ * Cφ)) := by
  obtain ⟨C, hC⟩ := Φ.cs.exists_bound_of_continuous Φ.smooth.continuous
  refine ⟨|C|, abs_nonneg _, fun N μ r hμ hr x => ?_⟩
  rw [Prof.us]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (μ * ((r ^ 3)⁻¹ * |C|)) fun w _ => ?_).trans (by rw [nsmul_eq_mul]))
  rw [abs_mul, abs_of_nonneg hμ, bmp, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r ^ 3)⁻¹)]
  have := (hC (r⁻¹ • (x - w))).trans (le_abs_self C)
  rw [Real.norm_eq_abs] at this
  gcongr

theorem us_meas (Φ : Prof) (N : Finset E3) (μ r : ℝ) : Measurable (Φ.us N μ r) := by
  unfold Prof.us
  exact Finset.measurable_sum _ fun w _ => (Φ.bmp_cont r w).measurable.const_mul _

theorem us_zero (Φ : Prof) {N : Finset E3} {μ r : ℝ} (hr : 0 < r) {x : E3} (hx : ∀ w ∈ N, x ∉ closedBall w r) : Φ.us N μ r x = 0 := by
  rw [Prof.us]; exact Finset.sum_eq_zero fun w hw => by rw [Φ.bmp_zero hr (hx w hw), mul_zero]

/-- Operator norm of a bounded multiplier. -/
theorem mul_norm {R : ℝ} {T : XR R →L[ℂ] XR R} {q : E3 → ℝ} {Q : ℝ} (hQ : 0 ≤ Q) (h : ∀ f, (T f : E3 → ℂ) =ᵐ[muR R] fun x => (q x : ℂ) * (f : E3 → ℂ) x)
    (hq : ∀ x, |q x| ≤ Q) : ‖T‖ ≤ Q := by
  refine ContinuousLinearMap.opNorm_le_bound _ hQ fun f => ?_
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [h f] with x hx
  rw [hx, norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_right (hq x) (norm_nonneg _)

theorem st_numQ {Cu K₁ A CG K : ℝ} {n l0 a : ℕ} (hn : 2 ≤ n) (hCu : 1 ≤ Cu) (hK₁ : 1 ≤ K₁) (hCG : 0 ≤ CG)
    (hK : 4 * (K₁ + Real.log (2 * Cu) + a + Real.log (4 * CG + 1)) ≤ K) {p4 p6 : ℝ} (h1 : K * LL n l0 ≤ p4) (h2 : K * (1 + Real.log n) ≤ p4) (h6 : p4 ≤ p6) (hA : A = Real.exp (-(p4 / 2))) :
    Cu * (n : ℝ) ^ a * A + Real.exp (-p6) ≤ Real.exp (-(K₁ * LL n l0)) ∧ CG * (Cu * (n : ℝ) ^ a * A + Real.exp (-p6)) ≤ 1 / 4 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hL : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hLL : 0 ≤ LL n l0 := by have := (LL_facts (l0 := l0) hn).1; linarith
  have hl1 : 0 ≤ Real.log (2 * Cu) := Real.log_nonneg (by linarith)
  have hl2 : 0 ≤ Real.log (4 * CG + 1) := Real.log_nonneg (by linarith)
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have hp4 : 0 ≤ p4 := le_trans (by positivity) h2
  have hna : (1 : ℝ) ≤ (n : ℝ) ^ a := one_le_pow₀ hn1
  have hsum : Cu * (n : ℝ) ^ a * A + Real.exp (-p6) ≤ Real.exp (Real.log (2 * Cu) + a * Real.log n - p4 / 2) := by
    have e : Real.exp (Real.log (2 * Cu) + a * Real.log n - p4 / 2) = 2 * Cu * (n : ℝ) ^ a * A := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_log (by linarith), Real.exp_nat_mul, Real.exp_log (by linarith), hA, Real.exp_neg]; ring
    have h3 : Real.exp (-p6) ≤ A := by rw [hA]; apply Real.exp_le_exp.mpr; linarith
    have hA0 : 0 ≤ A := by rw [hA]; positivity
    have h4 : A ≤ Cu * (n : ℝ) ^ a * A := by
      have := one_le_mul_of_one_le_of_one_le hCu hna
      exact le_mul_of_one_le_left hA0 this
    rw [e]; linarith
  have h1' : (K₁ + Real.log (2 * Cu) + a + Real.log (4 * CG + 1)) * LL n l0 ≤ p4 / 4 := by
    have := mul_le_mul_of_nonneg_right hK hLL; linarith
  have h2' : (K₁ + Real.log (2 * Cu) + a + Real.log (4 * CG + 1)) * (1 + Real.log n) ≤ p4 / 4 := by
    have := mul_le_mul_of_nonneg_right hK (by linarith : 0 ≤ 1 + Real.log n); linarith
  have c1 : K₁ * LL n l0 ≤ p4 / 4 := by
    refine le_trans ?_ h1'; gcongr; linarith
  have c2 : Real.log (2 * Cu) + a * Real.log n + Real.log (4 * CG + 1) ≤ p4 / 4 := by
    refine le_trans ?_ h2'
    have a1 : 0 ≤ K₁ * (1 + Real.log n) := by positivity
    have a2 : 0 ≤ Real.log (2 * Cu) * Real.log n := by positivity
    have a3 : 0 ≤ Real.log (4 * CG + 1) * Real.log n := by positivity
    linarith
  constructor
  · exact hsum.trans (Real.exp_le_exp.mpr (by linarith))
  · have h5 : Cu * (n : ℝ) ^ a * A + Real.exp (-p6) ≤ (4 * CG + 1)⁻¹ := by
      refine hsum.trans ?_
      rw [← Real.exp_log (by linarith : 0 < 4 * CG + 1), ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc _ ≤ CG * (4 * CG + 1)⁻¹ := by gcongr
      _ ≤ 1 / 4 := by rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith

theorem st_err {m M W Qu Qv Cu x y : ℝ} {na : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M) (hW : 1 ≤ W) (hna : 1 ≤ na) (hCu : 1 ≤ Cu) (hx : 0 ≤ x) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (h1 : Qu = Cu * na * x) (h2 : Qv = y) :
    m ^ 2 * (2 * M * (W * (Qu * (W * ((Qu + Qv) * M)) + Qv * M)) + (W * ((Qu + Qv) * M)) ^ 2) ≤ 5 * m ^ 2 * M ^ 2 * W ^ 2 * Cu ^ 2 * na ^ 2 * (x ^ 2 + y) := by
  have hQu : 0 ≤ Qu := by rw [h1]; positivity
  have hQv : 0 ≤ Qv := by rw [h2]; exact hy
  have hWW : W ≤ W ^ 2 := by nlinarith
  have e1 : m ^ 2 * (2 * M * (W * (Qu * (W * ((Qu + Qv) * M)) + Qv * M)) + (W * ((Qu + Qv) * M)) ^ 2) =
      m ^ 2 * M ^ 2 * (W ^ 2 * (2 * Qu * (Qu + Qv) + (Qu + Qv) ^ 2) + W * (2 * Qv)) := by ring
  rw [e1]
  have h3 : W ^ 2 * (2 * Qu * (Qu + Qv) + (Qu + Qv) ^ 2) + W * (2 * Qv) ≤ W ^ 2 * (5 * (Qu ^ 2 + Qv)) := by
    have a1 : W * (2 * Qv) ≤ W ^ 2 * (2 * Qv) := by gcongr
    have a2 : 2 * Qu * (Qu + Qv) + (Qu + Qv) ^ 2 + 2 * Qv ≤ 5 * (Qu ^ 2 + Qv) := by
      have : Qv ^ 2 ≤ Qv := by rw [h2]; nlinarith
      nlinarith [sq_nonneg (Qu - Qv)]
    calc _ ≤ W ^ 2 * (2 * Qu * (Qu + Qv) + (Qu + Qv) ^ 2 + 2 * Qv) := by linarith
      _ ≤ _ := by gcongr
  have h4 : Qu ^ 2 + Qv ≤ Cu ^ 2 * na ^ 2 * (x ^ 2 + y) := by
    have : (1 : ℝ) ≤ Cu ^ 2 * na ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCu) (one_le_pow₀ hna)
    have a1 : y ≤ Cu ^ 2 * na ^ 2 * y := le_mul_of_one_le_left hy this
    rw [h1, h2, mul_add]
    have e : (Cu * na * x) ^ 2 = Cu ^ 2 * na ^ 2 * x ^ 2 := by ring
    rw [e]; linarith
  calc _ ≤ m ^ 2 * M ^ 2 * (W ^ 2 * (5 * (Cu ^ 2 * na ^ 2 * (x ^ 2 + y)))) := by gcongr; exact h3.trans (by gcongr)
    _ = _ := by ring

namespace FM
variable {F : FM} {n l0 : ℕ}

open Classical in
/-- The density `T(z)NT(z)ᵗ` (set to 0 outside the annulus). -/
noncomputable def dens (K Kb : XR F.R →L[ℂ] XR F.R) (N : WI n ⊕ JJ n l0 → WI n ⊕ JJ n l0 → ℝ) (z : E3) : ℝ :=
  if z ∈ Sc F.R then ∑ i, ∑ j, F.TT n K Kb z i * N i j * F.TT n K Kb z j else 0

theorem TT_meas (K Kb : XR F.R →L[ℂ] XR F.R) (i : WI n ⊕ JJ n l0) : Measurable fun z => F.TT n K Kb z i := by
  have e : (fun z => F.TT n K Kb z i) = fun z => (F.phf n K Kb i z).re := funext fun z => TT_phf z i
  rw [e]; exact Complex.measurable_re.comp (F.fld_meas n _ _ _).measurable

theorem Sc_meas (R : ℝ) : MeasurableSet (Sc R) :=
  (measurableSet_le measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)

theorem dens_meas (K Kb : XR F.R →L[ℂ] XR F.R) (N : WI n ⊕ JJ n l0 → WI n ⊕ JJ n l0 → ℝ) : Measurable (dens K Kb N) := by
  classical
  unfold dens
  refine Measurable.ite (Sc_meas _) ?_ measurable_const
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ((TT_meas K Kb i).mul_const _).mul (TT_meas K Kb j)

/-- **Expansion of the density**, `u = u_o`, `|v| ≤ e^{-p₆}`. -/
theorem dens_exp (F : FM) (hbR : F.b ≤ F.R / 100) : ∃ Cd : ℝ, 1 ≤ Cd ∧ ∀ (n l0 : ℕ), 8 ≤ n → ∀ K Kb : XR F.R →L[ℂ] XR F.R, KB F Kb → F.CG * ‖K‖ ≤ 1 / 2 →
    ∀ (u v : E3 → ℝ) (Cu x y : ℝ) (a : ℕ), Measurable u → Measurable v → 1 ≤ Cu → 0 ≤ x → 0 ≤ y → y ≤ 1 → (∀ w, |u w| ≤ Cu * (n : ℝ) ^ a * x) → (∀ w, |v w| ≤ y) →
      (∀ f, ((K - Kb) f : E3 → ℂ) =ᵐ[muR F.R] fun x => ((u x + v x : ℝ) : ℂ) * (f : E3 → ℂ) x) →
      ∀ N : WI n ⊕ JJ n l0 → WI n ⊕ JJ n l0 → ℝ, (∀ i j, N i j = N j i) → (∀ i j, |N i j| ≤ 1) → ∀ z ∈ Sc F.R,
        |dens K Kb N z - (D00 N (fun i z => F.TT n Kb Kb z i) z + ∫ w, u w * (kk F.k z w * PPs N (fun i z => F.TT n Kb Kb z i) z w +
          HH N (fun i z => F.TT n Kb Kb z i) (F.phf n Kb Kb) (F.rh n Kb) z w) ∂(muR F.R))| ≤ Cd * Cu ^ 2 * (n : ℝ) ^ (56 + 2 * a) * (x ^ 2 + y) := by
  classical
  obtain ⟨Ca, δa, hCa, -, -, HA⟩ := all_bds F hbR
  obtain ⟨Ck, hCk, HCk⟩ := Ck_bd F.k F.R
  obtain ⟨V, hV⟩ : ∃ V, V = (muR F.R).real univ := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by rw [hV]; exact measureReal_nonneg
  have hR := F.hR
  obtain ⟨Cw, hCw⟩ : ∃ Cw, Cw = 1 + Ck + Ca * V := ⟨_, rfl⟩
  have hCw1 : 1 ≤ Cw := by rw [hCw]; have : 0 ≤ Ca * V := by positivity
                           linarith
  refine ⟨5 * 1024 * Ca ^ 2 * Cw ^ 2, ?_, ?_⟩
  · have a1 : (1 : ℝ) ≤ Ca ^ 2 := one_le_pow₀ hCa
    have a2 : (1 : ℝ) ≤ Cw ^ 2 := one_le_pow₀ hCw1
    nlinarith [one_le_mul_of_one_le_of_one_le a1 a2]
  intro n l0 hn K Kb hKb hK u v Cu x y a mu mv hCu hx hy hy1 bu bv hMq N hNs hN1 z hz
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨b1, b2, HP⟩ := HA n l0 (by omega) Kb hKb
  have hz0 : z ≠ 0 := fun h => by have := hz.1; rw [h, norm_zero] at this; linarith
  obtain ⟨M, hM⟩ : ∃ M, M = Ca * (n : ℝ) ^ 12 := ⟨_, rfl⟩
  rw [← hM] at b1 b2 HP
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hae : ∀ᵐ w ∂(muR F.R), w ≠ 0 ∧ ‖w‖ ≤ F.R := by
    have h1 : ∀ᵐ w ∂(muR F.R), w ≠ (0 : E3) := ae_restrict_of_ae (by simp [ae_iff])
    filter_upwards [h1, ae_restrict_mem measurableSet_ball] with w h1 h2
    exact ⟨h1, (mem_ball_zero_iff.mp h2).le⟩
  have hcard : (Fintype.card (WI n ⊕ JJ n l0) : ℝ) ≤ 32 * (n : ℝ) ^ 4 := by
    have h1 := card_WI (n := n) (by omega)
    have h2 : (Fintype.card (JJ n l0) : ℝ) ≤ Fintype.card (WI n) := by exact_mod_cast Fintype.card_subtype_le _
    rw [Fintype.card_sum]; push_cast; linarith
  obtain ⟨Qu, hQu⟩ : ∃ Qu, Qu = Cu * (n : ℝ) ^ a * x := ⟨_, rfl⟩
  rw [← hQu] at bu
  have hQu0 : 0 ≤ Qu := by rw [hQu]; positivity
  obtain ⟨W, hW⟩ : ∃ W, W = Ck + M * V := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  -- bound for the perturbation
  have hpert : ∀ i : WI n ⊕ JJ n l0, ∀ w, w ≠ 0 → ‖w‖ ≤ F.R → ‖F.phf n K Kb i w - F.phf n Kb Kb i w‖ ≤ W * ((Qu + y) * M) := by
    intro i w hw hwR
    rw [phf_expand hKb hK hMq i w]
    have hsum : Integrable (fun w' => (‖Kre F.k (w, w')‖ + M) * ((Qu + y) * M)) (muR F.R) := ((HCk w).1.norm.add (integrable_const _)).mul_const _
    refine (norm_integral_le_of_norm_le hsum ?_).trans ?_
    · filter_upwards [hae] with w' h1
      rw [norm_mul, norm_mul, Complex.norm_real]
      have a1 := b2 i w w' hw hwR h1.1 h1.2
      have a2 := b1 K hK i w' h1.1 h1.2
      have a3 : ‖u w' + v w'‖ ≤ Qu + y := (abs_add_le _ _).trans (add_le_add (bu w') (bv w'))
      exact mul_le_mul ((norm_add_le _ _).trans (by linarith)) (mul_le_mul a3 a2 (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
    · rw [integral_mul_const, integral_add (HCk w).1.norm (integrable_const _), integral_const, smul_eq_mul, hW, ← hV]
      have := (HCk w).2
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith [this, mul_comm M V]
  have key := dens_expand (μ := muR F.R) (N := N) hNs hN1 (m := 32 * (n : ℝ) ^ 4) (M := M) (E := W * ((Qu + y) * M)) (Mρ := M) (Qu := Qu) (Qv := y) (Ck := Ck) (V := V)
    hcard hV.ge (φ := fun i => F.phf n K Kb i) (φ0 := fun i => F.phf n Kb Kb i) (ρ := fun i w => F.rh n Kb i z w) (k := fun w => Kre F.k (z, w)) (u := u) (v := v)
    (a := fun i => F.phf n K Kb i z) (a0 := fun i => F.phf n Kb Kb i z) (HCk z).1 (HCk z).2 (fun w => by rw [Kre]; exact Complex.ofReal_im _)
    (fun i => (F.fld_meas n _ _ _).aestronglyMeasurable) (fun i => (F.fld_meas n _ _ _).aestronglyMeasurable)
    (fun i => by
      have e : (fun w => F.rh n Kb i z w) = F.fld n (F.om n i) (fun a => F.om n i a * (PaperVerify.IM8.hx F.k F.R a z : ℂ)) (F.Tw n Kb (F.om n i) (F.gz n (F.om n i) z)) :=
        funext fun w => F.rho_fld n _ _ z w
      rw [e]; exact (F.fld_meas n _ _ _).aestronglyMeasurable)
    mu mv (fun i => phf_expand hKb hK hMq i z) hM0 (by positivity) hM0 hQu0 hy
    (fun i => hae.mono fun w h => b1 K hK i w h.1 h.2) (fun i => hae.mono fun w h => b1 Kb hKb.half i w h.1 h.2)
    (fun i => hae.mono fun w h => hpert i w h.1 h.2) (fun i => hae.mono fun w h => b2 i z w hz0 hz.2 h.1 h.2) bu bv
    (fun i => b1 Kb hKb.half i z hz0 hz.2)
  have hWc : W ≤ Cw * (n : ℝ) ^ 12 := by
    have h12 : (1 : ℝ) ≤ (n : ℝ) ^ 12 := one_le_pow₀ hn1
    rw [hW, hM, hCw]
    have a1 : Ck ≤ Ck * (n : ℝ) ^ 12 := le_mul_of_one_le_right hCk h12
    have a2 : (1 + Ck + Ca * V) * (n : ℝ) ^ 12 = (n : ℝ) ^ 12 + Ck * (n : ℝ) ^ 12 + Ca * (n : ℝ) ^ 12 * V := by ring
    rw [a2]; linarith
  have e1 : dens K Kb N z = ∑ i, ∑ j, (F.phf n K Kb i z).re * N i j * (F.phf n K Kb j z).re := by
    rw [dens, ite_eq_left hz]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [TT_phf, TT_phf]
  have e2 : ∀ w, u w * (kk F.k z w * PPs N (fun i z => F.TT n Kb Kb z i) z w + HH N (fun i z => F.TT n Kb Kb z i) (F.phf n Kb Kb) (F.rh n Kb) z w) =
      u w * ((Kre F.k (z, w)).re * (2 * ∑ i, ∑ j, (F.phf n Kb Kb i z).re * N i j * (F.phf n Kb Kb j w).re) +
        2 * ∑ i, ∑ j, (F.phf n Kb Kb i z).re * N i j * (F.rh n Kb j z w * F.phf n Kb Kb j w).re) := by
    intro w
    rw [Kre_kk, Complex.ofReal_re, PPs, HH]
    simp only [TT_phf]
  have e3 : D00 N (fun i z => F.TT n Kb Kb z i) z = ∑ i, ∑ j, (F.phf n Kb Kb i z).re * N i j * (F.phf n Kb Kb j z).re := by
    rw [D00]; simp only [TT_phf]
  rw [e1, e3]
  simp_rw [e2]
  refine key.trans ?_
  rw [← hW]
  have hWM : W * ((Qu + y) * M) ≤ (Cw * (n : ℝ) ^ 12) * ((Qu + y) * M) := by gcongr
  have hCn : 1 ≤ Cw * (n : ℝ) ^ 12 := one_le_mul_of_one_le_of_one_le hCw1 (one_le_pow₀ hn1)
  calc _ ≤ (32 * (n : ℝ) ^ 4) ^ 2 * (2 * M * ((Cw * (n : ℝ) ^ 12) * (Qu * ((Cw * (n : ℝ) ^ 12) * ((Qu + y) * M)) + y * M)) + ((Cw * (n : ℝ) ^ 12) * ((Qu + y) * M)) ^ 2) := by gcongr
    _ ≤ 5 * (32 * (n : ℝ) ^ 4) ^ 2 * M ^ 2 * (Cw * (n : ℝ) ^ 12) ^ 2 * Cu ^ 2 * ((n : ℝ) ^ a) ^ 2 * (x ^ 2 + y) :=
        st_err (by positivity) hM0 hCn (one_le_pow₀ hn1) hCu hx hy hy1 hQu rfl
    _ = _ := by rw [hM]; ring

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.dens_exp
