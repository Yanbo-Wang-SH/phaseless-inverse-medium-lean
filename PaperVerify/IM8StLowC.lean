import PaperVerify.IM8StLowB

/-!
# steerlem, Step 2: lower bound for the traces on two spheres

`Ut K a`, `yt K j`: pointwise representatives of `U_a` and `y_j = Θ_j + i(UB)_j`; `TT = [Re U, Re y] = [U, Θ]`.
**`low_trace`**: at zero exterior potential `|b|² ≤ (Cn^{15}q^{l₀+1})² ∫(T(ρ₁η)·b)² + (T(ρ₂η)·b)² dσ`, where
`C, q` depend only on `k, R, b`.
-/

open MeasureTheory Metric Set Matrix
open PaperVerify.IM3 PaperVerify.PDE

namespace PaperVerify.IM8

theorem HExt.cont {R δ β M : ℝ} {f : E3 → ℂ} {F : (Fin 3 → ℂ) → ℂ} (h : HExt (Sc R) δ β M f F) (hδ : 0 < δ) {ρ : ℝ} (h1 : R / 2 ≤ ρ) (h2 : ρ ≤ R)
    (hR : 0 < R) : Continuous fun η : S2 => f (ρ • (η : E3)) := by
  have hρ : 0 < ρ := by linarith
  have hm : ∀ η : S2, ρ • (η : E3) ∈ Sc R := fun η => by
    have : ‖ρ • (η : E3)‖ = ρ := by rw [norm_smul, norm_S2, mul_one, Real.norm_eq_abs, abs_of_pos hρ]
    exact ⟨by rw [this]; exact h1, by rw [this]; exact h2⟩
  have e : (fun η : S2 => f (ρ • (η : E3))) = fun η : S2 => F (embC (ρ • (η : E3))) := by
    funext η; rw [h.re _ (hm η)]
  rw [e]
  have hc : Continuous fun η : S2 => embC (ρ • (η : E3)) := by unfold embC; fun_prop
  exact h.df.continuousOn.comp_continuous hc fun η => embC_mem hδ (hm η)

/-- Bessel inequality for a single function. -/
theorem bes1 {f Y : S2 → ℝ} (hf : Continuous f) (hY : Continuous Y) (h1 : ∫ η, Y η * Y η ∂sigma2 = 1) :
    (∫ η, f η * Y η ∂sigma2) ^ 2 ≤ ∫ η, f η ^ 2 ∂sigma2 := by
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ η, f η * Y η ∂sigma2 := ⟨_, rfl⟩
  have h2 : 0 ≤ ∫ η, (f η - c * Y η) ^ 2 ∂sigma2 := integral_nonneg fun η => sq_nonneg _
  have e : ∀ η, (f η - c * Y η) ^ 2 = f η ^ 2 - 2 * c * (f η * Y η) + c ^ 2 * (Y η * Y η) := fun η => by ring
  simp_rw [e] at h2
  have i1 : Integrable (fun η => f η ^ 2) sigma2 := integrable_S2 (hf.pow 2)
  have i2 : Integrable (fun η => 2 * c * (f η * Y η)) sigma2 := (integrable_S2 (hf.mul hY)).const_mul _
  have i3 : Integrable (fun η => c ^ 2 * (Y η * Y η)) sigma2 := (integrable_S2 (hY.mul hY)).const_mul _
  rw [integral_add (μ := sigma2) (f := fun η => f η ^ 2 - 2 * c * (f η * Y η)) (g := fun η => c ^ 2 * (Y η * Y η)) (by exact i1.sub i2) i3,
    integral_sub (μ := sigma2) (f := fun η => f η ^ 2) (g := fun η => 2 * c * (f η * Y η)) i1 i2, integral_const_mul, integral_const_mul, h1, ← hc] at h2
  rw [← hc]; nlinarith

namespace FM
variable (F : FM) (n : ℕ)

noncomputable def Ut (K : XR F.R →L[ℂ] XR F.R) (a : WI n) (z : E3) : ℂ := F.fld n (fun _ => 0) (Pi.single a 1) (K (F.Uc n K a)) z
noncomputable def yt {l0 : ℕ} (K Kb : XR F.R →L[ℂ] XR F.R) (j : JJ n l0) (z : E3) : ℂ := F.fld n (F.iO n) 0 (K (F.yc n K Kb j) + F.Dj n Kb j) z
noncomputable def TT {l0 : ℕ} (K Kb : XR F.R →L[ℂ] XR F.R) (z : E3) : WI n ⊕ JJ n l0 → ℝ :=
  Sum.elim (fun a => (F.Ut n K a z).re) fun j => (F.yt n K Kb j z).re

variable {F n} {Kb : XR F.R →L[ℂ] XR F.R}

theorem CG_pos : 0 < F.CG := by
  have h1 := alSq_pos 0 F.hk F.hR F.hkR
  have h2 : 0 < F.CW := by unfold CW; have := F.hk; have := F.hR; positivity
  exact add_pos_of_nonneg_of_pos (norm_nonneg _) h2

theorem Kb_le (hKb : KB F Kb) : ‖Kb‖ ≤ (4 * F.CG)⁻¹ := by
  have h := hKb.small
  have h1 := F.CG_pos
  rw [← one_div, le_div_iff₀ (by positivity)]; linarith

theorem Ut0_eq (K : XR F.R →L[ℂ] XR F.R) (a : WI n) (z : E3) :
    F.Ut n K a z = (hx F.k F.R a z : ℂ) + pair (muR F.R) (Vz F.k F.R z) (K (F.Uc n K a)) := by
  classical
  rw [Ut, fld_cf]
  congr 1
  rw [Finset.sum_eq_single a (fun c _ hc => by simp [cf, Pi.single_eq_of_ne hc]) (by simp)]
  simp [cf]

theorem yt0_eq {l0 : ℕ} (K : XR F.R →L[ℂ] XR F.R) (j : JJ n l0) (z : E3) :
    F.yt n K Kb j z = ∑ c, tc K Kb j c * (hx F.k F.R c z : ℂ) + pair (muR F.R) (Vz F.k F.R z) (K (F.yc n K Kb j) + F.Dj n Kb j) := by
  rw [yt, fld_cf]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [cf, tc, Pi.zero_apply, zero_add]

theorem tc_norm {K : XR F.R →L[ℂ] XR F.R} (hK : F.CG * ‖K‖ ≤ 1 / 2) (hKb : F.CG * ‖Kb‖ ≤ 1 / 2) {l0 : ℕ} (j : JJ n l0) (c : WI n) :
    ‖tc K Kb j c‖ ≤ 4 * |F.Om c.1| := by
  have h1 := (F.hp_le n c (K (F.yc n K Kb j) + F.Dj n Kb j)).trans (src_norm hK hKb j)
  rw [tc, iO, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  gcongr

theorem hb_pair (a c : WI n) : pair (muR F.R) (F.hb' n a) (F.hb' n c) = if a = c then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (F.hb_on n)) a c
  rw [← h, pair_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hv_ae F.k F.b F.R a] with x h1
  have h1' : (F.hb' n a : E3 → ℂ) x = (hfun F.k F.b a x : ℂ) := h1
  rw [h1', RCLike.inner_apply, Complex.conj_ofReal]; ring

/-- Normal form of a linear combination. -/
theorem comb_eq (hKb : KB F Kb) {l0 : ℕ} (b : WI n ⊕ JJ n l0 → ℝ) : ∃ (s : WI n → ℂ) (g : XR F.R), SupB F.b F.R g ∧
    (∀ c, s c = (b (Sum.inl c) : ℂ) + ∑ j, (b (Sum.inr j) : ℂ) * tc Kb Kb j c) ∧
    (∀ z, F.TT n Kb Kb z ⬝ᵥ b = (∑ c, s c * (hx F.k F.R c z : ℂ) + pair (muR F.R) (Vz F.k F.R z) g).re) ∧
    ∀ a : WI n, (pair (muR F.R) (F.hb' n a) g).re = ∑ c, (s c).re * (pair (muR F.R) (F.hb' n a) (Kb (F.Uc n Kb c))).re +
      ∑ j : JJ n l0, b (Sum.inr j) * if a = j.1 then 1 else 0 := by
  obtain ⟨s, hs⟩ : ∃ s : WI n → ℂ, ∀ c, s c = (b (Sum.inl c) : ℂ) + ∑ j, (b (Sum.inr j) : ℂ) * tc Kb Kb j c := ⟨_, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : XR F.R, g = ∑ a, (b (Sum.inl a) : ℂ) • Kb (F.Uc n Kb a) + ∑ j, (b (Sum.inr j) : ℂ) • (Kb (F.yc n Kb Kb j) + F.Dj n Kb j) := ⟨_, rfl⟩
  have hg2 : g = ∑ c, s c • Kb (F.Uc n Kb c) + ∑ j : JJ n l0, (b (Sum.inr j) : ℂ) • F.hb' n j.1 := by
    rw [hg]
    simp_rw [src0 hKb, hs, smul_add, add_smul, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]; abel
  refine ⟨s, g, ?_, hs, fun z => ?_, fun a => ?_⟩
  · rw [hg]
    exact (SupB.sum _ fun a => (hKb.sup _).smul _).add (SupB.sum _ fun j => ((hKb.sup _).add (Dj_supB hKb j)).smul _)
  · have e : ∑ c, s c * (hx F.k F.R c z : ℂ) + pair (muR F.R) (Vz F.k F.R z) g =
        ∑ a, (b (Sum.inl a) : ℂ) * F.Ut n Kb a z + ∑ j, (b (Sum.inr j) : ℂ) * F.yt n Kb Kb j z := by
      rw [hg]
      simp_rw [Ut0_eq, yt0_eq, hs, map_add, map_sum, map_smul, smul_eq_mul, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [mul_assoc]
      try simp only [map_add, mul_add, Finset.sum_add_distrib]
      ring
    rw [e, Complex.add_re, Complex.re_sum, Complex.re_sum, dotProduct, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.re_ofReal_mul, mul_comm]; rfl
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.re_ofReal_mul, mul_comm]; rfl
  · rw [hg2, map_add, map_sum, map_sum, Complex.add_re, Complex.re_sum, Complex.re_sum]
    congr 1
    · refine Finset.sum_congr rfl fun c _ => ?_
      have h1 : star (Kb (F.Uc n Kb c)) = Kb (F.Uc n Kb c) := by rw [← hKb.real, Uc_star hKb.half hKb.real]
      have h2 := pair_real (f := F.hb' n a) (g := Kb (F.Uc n Kb c)) (hv_star _ _ _ a) h1
      rw [map_smul, smul_eq_mul, ← h2, Complex.re_mul_ofReal, Complex.ofReal_re]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, hb_pair, Complex.re_ofReal_mul]
      split_ifs <;> simp

/-- Real form of the projection. -/
theorem coef_eq' {g : XR F.R} (hg : SupB F.b F.R g) (s : WI n → ℂ) (a : WI n) {ρ : ℝ} (hbρ : F.b < ρ) :
    ∫ η : S2, (∑ c, s c * (hx F.k F.R c (ρ • (η : E3)) : ℂ) + pair (muR F.R) (Vz F.k F.R (ρ • (η : E3))) g).re * res (ph a.1 a.2) η ∂sigma2 =
      ((s a).re * (Real.sqrt (alSq a.1 F.k F.R))⁻¹) * sbj a.1 (F.k * ρ) +
        (-(F.k * Real.sqrt (alSq a.1 F.k F.b)) * (pair (muR F.R) (F.hb' n a) g).re) * sby a.1 (F.k * ρ) := by
  obtain ⟨h1, h2⟩ := proj_fld hg s a hbρ
  have h3 := Complex.reCLM.integral_comp_comm h1
  simp only [Complex.reCLM_apply, Complex.re_mul_ofReal] at h3
  rw [h3, h2, Complex.add_re, Complex.re_mul_ofReal, Complex.re_ofReal_mul]
  ring

/-- The traces are continuous on each sphere. -/
theorem TT_cont (hbR : F.b ≤ F.R / 100) (hKb : KB F Kb) {l0 : ℕ} {ρ : ℝ} (h1 : F.R / 2 ≤ ρ) (h2 : ρ ≤ F.R) (i : WI n ⊕ JJ n l0) :
    Continuous fun η : S2 => F.TT n Kb Kb (ρ • (η : E3)) i := by
  obtain ⟨δ, C, hδ, -, -, H⟩ := F.fld_hext hbR
  cases i with
  | inl a => exact Complex.continuous_re.comp ((H n _ _ _ (hKb.sup _)).1.cont hδ h1 h2 F.hR)
  | inr j => exact Complex.continuous_re.comp ((H n _ _ _ ((hKb.sup _).add (Dj_supB hKb j))).1.cont hδ h1 h2 F.hR)

theorem low_num {n l0 : ℕ} {q c1 Cm CW C1 C2 N X : ℝ} (hn : (1 : ℝ) ≤ n) (hq : 1 ≤ q) (hc1 : 0 ≤ c1) (hCm : 0 ≤ Cm) (hCW : 0 ≤ CW) (hN : 0 ≤ N)
    (hC1 : C1 = 200 * (1 + 16 * Cm * c1)) (hC2 : C2 = 200 * c1 + 64 * C1 * CW) (hX : X = 16 * (n : ℝ) ^ 4) :
    200 * (n : ℝ) ^ 5 * N * q ^ (l0 + 1) + X * (c1 * (200 * (n : ℝ) ^ 5 * N) * Cm) ≤ C1 * (n : ℝ) ^ 9 * q ^ (l0 + 1) * N ∧
    c1 * (200 * (n : ℝ) ^ 5 * N) + X * (C1 * (n : ℝ) ^ 9 * q ^ (l0 + 1) * N * (4 * CW)) ≤ C2 * (n : ℝ) ^ 13 * q ^ (l0 + 1) * N := by
  have hQ : 1 ≤ q ^ (l0 + 1) := one_le_pow₀ hq
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = q ^ (l0 + 1) := ⟨_, rfl⟩
  rw [← hQd] at hQ ⊢
  have h59 : (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 9 := pow_le_pow_right₀ hn (by norm_num)
  have h513 : (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 13 := pow_le_pow_right₀ hn (by norm_num)
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  constructor
  · have e1 : 200 * (n : ℝ) ^ 5 * N * Q ≤ 200 * (n : ℝ) ^ 9 * Q * N := by
      calc _ = 200 * (n : ℝ) ^ 5 * (N * Q) := by ring
        _ ≤ 200 * (n : ℝ) ^ 9 * (N * Q) := by gcongr
        _ = _ := by ring
    have e2 : X * (c1 * (200 * (n : ℝ) ^ 5 * N) * Cm) ≤ 200 * (16 * Cm * c1) * (n : ℝ) ^ 9 * Q * N := by
      calc _ = 200 * (16 * Cm * c1) * (n : ℝ) ^ 9 * 1 * N := by rw [hX]; ring
        _ ≤ _ := by gcongr
    rw [hC1]; linarith
  · have e1 : c1 * (200 * (n : ℝ) ^ 5 * N) ≤ 200 * c1 * (n : ℝ) ^ 13 * Q * N := by
      calc _ = 200 * c1 * (n : ℝ) ^ 5 * 1 * N := by ring
        _ ≤ _ := by gcongr
    have e2 : X * (C1 * (n : ℝ) ^ 9 * Q * N * (4 * CW)) = 64 * C1 * CW * (n : ℝ) ^ 13 * Q * N := by rw [hX]; ring
    rw [hC2, e2]; linarith

set_option maxHeartbeats 1000000 in
/-- **Lower bound for the traces on two spheres**. -/
theorem low_trace (F : FM) (hbR : F.b ≤ F.R / 100) : ∃ C q : ℝ, 0 < C ∧ 1 ≤ q ∧ ∀ (n l0 : ℕ), 8 ≤ n → ∀ Kb : XR F.R →L[ℂ] XR F.R, KB F Kb →
    ∀ ρ₁ ρ₂ : ℝ, ρ₁ = F.R * (1 - 2 / n) → ρ₂ = F.R * (1 - 2 / n - ((n : ℝ) ^ 5)⁻¹) → ∀ b : WI n ⊕ JJ n l0 → ℝ,
      b ⬝ᵥ b ≤ (C * (n : ℝ) ^ 15 * q ^ (l0 + 1)) ^ 2 *
        ∫ η : S2, ((F.TT n Kb Kb (ρ₁ • (η : E3)) ⬝ᵥ b) ^ 2 + (F.TT n Kb Kb (ρ₂ • (η : E3)) ⬝ᵥ b) ^ 2) ∂sigma2 := by
  have hR := F.hR
  have hk := F.hk
  obtain ⟨κ, hκ0, hκ1, Hκ⟩ := al_w F.hb F.hbR
  obtain ⟨q, hqd⟩ : ∃ q, q = (Real.sqrt κ)⁻¹ := ⟨_, rfl⟩
  have hsκ : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ0
  have hq : 1 ≤ q := by rw [hqd, one_le_inv₀ hsκ]; exact Real.sqrt_le_one.mpr hκ1
  obtain ⟨c1, hc1d⟩ : ∃ c1, c1 = Real.sqrt (25 / 9 * Real.exp 8 * F.R ^ 3) := ⟨_, rfl⟩
  have hc1 : 0 ≤ c1 := by rw [hc1d]; exact Real.sqrt_nonneg _
  obtain ⟨Cm, hCmd⟩ : ∃ Cm, Cm = (2 * F.CG)⁻¹ := ⟨_, rfl⟩
  have hCm : 0 ≤ Cm := by rw [hCmd]; have := F.CG_nonneg; positivity
  have hCW := F.CW_nonneg
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = 200 * (1 + 16 * Cm * c1) := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ C2, C2 = 200 * c1 + 64 * C1 * F.CW := ⟨_, rfl⟩
  have hC10 : 0 < C1 := by rw [hC1]; positivity
  have hC20 : 0 ≤ C2 := by rw [hC2]; positivity
  refine ⟨6 * (C1 + C2), q, by positivity, hq, fun n l0 hn Kb hKb ρ₁ ρ₂ h1 h2 b => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨r1, r2, r3, r4, -, -⟩ := rho_facts hn hR h1 h2
  have hρ1 : 0 < ρ₁ := r1.trans r2
  obtain ⟨s, g, hg, hs, hT, hπ⟩ := comb_eq hKb b
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ η : S2, ((F.TT n Kb Kb (ρ₁ • (η : E3)) ⬝ᵥ b) ^ 2 + (F.TT n Kb Kb (ρ₂ • (η : E3)) ⬝ᵥ b) ^ 2) ∂sigma2 := ⟨_, rfl⟩
  rw [← hI]
  have hTc : ∀ ρ, F.R / 2 ≤ ρ → ρ ≤ F.R → Continuous fun η : S2 => F.TT n Kb Kb (ρ • (η : E3)) ⬝ᵥ b := fun ρ a1 a2 => by
    unfold dotProduct; exact continuous_finsetSum _ fun i _ => (TT_cont hbR hKb a1 a2 i).mul continuous_const
  have c1' := hTc ρ₁ (by linarith) r3.le
  have c2' := hTc ρ₂ r4 (by linarith)
  have hIs : I = (∫ η : S2, (F.TT n Kb Kb (ρ₁ • (η : E3)) ⬝ᵥ b) ^ 2 ∂sigma2) + ∫ η : S2, (F.TT n Kb Kb (ρ₂ • (η : E3)) ⬝ᵥ b) ^ 2 ∂sigma2 := by
    rw [hI]; exact integral_add (integrable_S2 (c1'.pow 2)) (integrable_S2 (c2'.pow 2))
  have hI1 : 0 ≤ ∫ η : S2, (F.TT n Kb Kb (ρ₁ • (η : E3)) ⬝ᵥ b) ^ 2 ∂sigma2 := integral_nonneg fun η => sq_nonneg _
  have hI2 : 0 ≤ ∫ η : S2, (F.TT n Kb Kb (ρ₂ • (η : E3)) ⬝ᵥ b) ^ 2 ∂sigma2 := integral_nonneg fun η => sq_nonneg _
  have hI0 : 0 ≤ I := by rw [hIs]; positivity
  obtain ⟨N, hN⟩ : ∃ N, N = Real.sqrt I := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; exact Real.sqrt_nonneg _
  have hNN : N ^ 2 = I := by rw [hN]; exact Real.sq_sqrt hI0
  have hcf : ∀ ρ, (ρ = ρ₁ ∨ ρ = ρ₂) → ∀ a : WI n, |((s a).re * (Real.sqrt (alSq a.1 F.k F.R))⁻¹) * sbj a.1 (F.k * ρ) +
        (-(F.k * Real.sqrt (alSq a.1 F.k F.b)) * (pair (muR F.R) (F.hb' n a) g).re) * sby a.1 (F.k * ρ)| ≤ N := by
    intro ρ hρ a
    have hbρ : F.b < ρ := by rcases hρ with rfl | rfl <;> linarith
    have a1 := coef_eq' hg s a hbρ
    simp_rw [← hT] at a1
    rw [← a1]
    refine abs_le_of_sq_le_sq ?_ hN0
    rw [hNN]
    have hy : ∫ η, res (ph a.1 a.2) η * res (ph a.1 a.2) η ∂sigma2 = 1 := by rw [ph_ON', ite_eq_left rfl]
    rcases hρ with rfl | rfl
    · exact (bes1 c1' (res_cont (ph_SH _ _)) hy).trans (by rw [hIs]; linarith)
    · exact (bes1 c2' (res_cont (ph_SH _ _)) hy).trans (by rw [hIs]; linarith)
  have hn5 : (0 : ℝ) ≤ 100 * (n : ℝ) ^ 5 := by positivity
  have hln : ∀ a : WI n, (a.1 : ℕ) ≤ n := fun a => Nat.lt_succ_iff.mp a.1.2
  have hinv := fun a : WI n => two_inv hn (hln a) hk hR F.hkR h1 h2 ((s a).re * (Real.sqrt (alSq a.1 F.k F.R))⁻¹)
    (-(F.k * Real.sqrt (alSq a.1 F.k F.b)) * (pair (muR F.R) (F.hb' n a) g).re)
  have hbig : ∀ a : WI n, 100 * (n : ℝ) ^ 5 * (|((s a).re * (Real.sqrt (alSq a.1 F.k F.R))⁻¹) * sbj a.1 (F.k * ρ₁) +
        (-(F.k * Real.sqrt (alSq a.1 F.k F.b)) * (pair (muR F.R) (F.hb' n a) g).re) * sby a.1 (F.k * ρ₁)| +
        |((s a).re * (Real.sqrt (alSq a.1 F.k F.R))⁻¹) * sbj a.1 (F.k * ρ₂) +
        (-(F.k * Real.sqrt (alSq a.1 F.k F.b)) * (pair (muR F.R) (F.hb' n a) g).re) * sby a.1 (F.k * ρ₂)|) ≤ 200 * (n : ℝ) ^ 5 * N := by
    intro a
    have b1 := hcf ρ₁ (Or.inl rfl) a
    have b2 := hcf ρ₂ (Or.inr rfl) a
    calc _ ≤ 100 * (n : ℝ) ^ 5 * (N + N) := by gcongr
      _ = _ := by ring
  -- regular coefficients
  have hsa : ∀ a : WI n, |(s a).re| ≤ c1 * (200 * (n : ℝ) ^ 5 * N) := by
    intro a
    have b1 := (hinv a).1.trans (hbig a)
    have hal := alSq_pos a.1 hk hR F.hkR
    have hsq : 0 < Real.sqrt (alSq a.1 F.k F.R) := Real.sqrt_pos.mpr hal
    have b2 : Real.sqrt (alSq a.1 F.k F.R) ≤ c1 * |sbj a.1 (F.k * ρ₁)| := by
      rw [hc1d, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (al_u hn (hln a) hk hR F.hkR h1)
    have e : |(s a).re| = |(s a).re * (Real.sqrt (alSq a.1 F.k F.R))⁻¹| * Real.sqrt (alSq a.1 F.k F.R) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hsq), mul_assoc, inv_mul_cancel₀ hsq.ne', mul_one]
    rw [e]
    calc _ ≤ |(s a).re * (Real.sqrt (alSq a.1 F.k F.R))⁻¹| * (c1 * |sbj a.1 (F.k * ρ₁)|) := by gcongr
      _ = c1 * |(s a).re * (Real.sqrt (alSq a.1 F.k F.R))⁻¹ * sbj a.1 (F.k * ρ₁)| := by rw [abs_mul _ (sbj _ _)]; ring
      _ ≤ _ := by gcongr
  -- irregular coefficients
  have hpa : ∀ a : WI n, (a.1 : ℕ) ≤ l0 → |(pair (muR F.R) (F.hb' n a) g).re| ≤ 200 * (n : ℝ) ^ 5 * N * q ^ (l0 + 1) := by
    intro a ha
    have b1 := (hinv a).2.trans (hbig a)
    have b2 : Real.sqrt κ ^ (l0 + 1) ≤ F.k * Real.sqrt (alSq a.1 F.k F.b) * |sby a.1 (F.k * ρ₁)| := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have b3 := Hκ a.1 F.k ρ₁ hk F.hkR hρ1 r3.le
      rw [mul_pow, mul_pow, Real.sq_sqrt (alSq_pos a.1 hk F.hb F.hkb).le, sq_abs, ← pow_mul, mul_comm (l0 + 1) 2, pow_mul, Real.sq_sqrt hκ0.le]
      exact (pow_le_pow_of_le_one hκ0.le hκ1 (by omega)).trans b3
    have e1 : |(-(F.k * Real.sqrt (alSq a.1 F.k F.b)) * (pair (muR F.R) (F.hb' n a) g).re) * sby a.1 (F.k * ρ₁)| =
        |(pair (muR F.R) (F.hb' n a) g).re| * (F.k * Real.sqrt (alSq a.1 F.k F.b) * |sby a.1 (F.k * ρ₁)|) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ F.k * Real.sqrt (alSq a.1 F.k F.b))]; ring
    rw [e1] at b1
    have b4 : |(pair (muR F.R) (F.hb' n a) g).re| * Real.sqrt κ ^ (l0 + 1) ≤ 200 * (n : ℝ) ^ 5 * N := le_trans (by gcongr) b1
    rw [hqd, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact b4
  have hcard : (Fintype.card (WI n) : ℝ) ≤ 16 * (n : ℝ) ^ 4 := by
    have : (Fintype.card (WI n) : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := by exact_mod_cast WI_card n
    calc _ ≤ ((n : ℝ) + 1) ^ 4 := this
      _ ≤ (2 * (n : ℝ)) ^ 4 := by gcongr; linarith
      _ = _ := by ring
  have hcardJ : (Fintype.card (JJ n l0) : ℝ) ≤ 16 * (n : ℝ) ^ 4 := le_trans (by exact_mod_cast Fintype.card_subtype_le _) hcard
  obtain ⟨X, hX⟩ : ∃ X, X = 16 * (n : ℝ) ^ 4 := ⟨_, rfl⟩
  rw [← hX] at hcard hcardJ
  obtain ⟨n1, n2⟩ := low_num (l0 := l0) hn1 hq hc1 hCm hCW hN0 hC1 hC2 hX
  have hm : ∀ a c : WI n, |(pair (muR F.R) (F.hb' n a) (Kb (F.Uc n Kb c))).re| ≤ Cm := by
    intro a c
    refine (Complex.abs_re_le_norm _).trans ((pair_le _ _ _).trans ?_)
    have a1 : ‖F.hb' n a‖ = 1 := (F.hb_on n).1 a
    rw [a1, one_mul]
    calc ‖Kb (F.Uc n Kb c)‖ ≤ ‖Kb‖ * ‖F.Uc n Kb c‖ := Kb.le_opNorm _
      _ ≤ (4 * F.CG)⁻¹ * 2 := by exact mul_le_mul (Kb_le hKb) (Uc_norm hKb.half c) (norm_nonneg _) (inv_nonneg.mpr (by have := F.CG_pos; linarith))
      _ = Cm := by rw [hCmd]; have := F.CG_pos; field_simp; norm_num
  -- β
  have hβ : ∀ j : JJ n l0, |b (Sum.inr j)| ≤ C1 * (n : ℝ) ^ 9 * q ^ (l0 + 1) * N := by
    intro j
    have a1 := hπ j.1
    have a2 : ∑ i : JJ n l0, b (Sum.inr i) * (if j.1 = i.1 then 1 else 0) = b (Sum.inr j) := by
      rw [Finset.sum_eq_single j (fun i _ hi => by rw [ite_eq_right (fun h => hi (Subtype.ext h.symm)), mul_zero]) (by simp)]; simp
    rw [a2] at a1
    have a3 : b (Sum.inr j) = (pair (muR F.R) (F.hb' n j.1) g).re - ∑ c, (s c).re * (pair (muR F.R) (F.hb' n j.1) (Kb (F.Uc n Kb c))).re := by linarith
    rw [a3]
    refine (abs_sub _ _).trans (le_trans (add_le_add (hpa j.1 j.2) ?_) n1)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (c1 * (200 * (n : ℝ) ^ 5 * N) * Cm) fun c _ => ?_).trans ?_)
    · rw [abs_mul]; exact mul_le_mul (hsa c) (hm _ c) (abs_nonneg _) (by positivity)
    · rw [nsmul_eq_mul, Finset.card_univ]; gcongr
  have hα : ∀ a : WI n, |b (Sum.inl a)| ≤ C2 * (n : ℝ) ^ 13 * q ^ (l0 + 1) * N := by
    intro a
    have a1 := congrArg Complex.re (hs a)
    rw [Complex.add_re, Complex.ofReal_re, Complex.re_sum] at a1
    have a3 : b (Sum.inl a) = (s a).re - ∑ j, ((b (Sum.inr j) : ℂ) * tc Kb Kb j a).re := by linarith
    rw [a3]
    refine (abs_sub _ _).trans (le_trans (add_le_add (hsa a) ?_) n2)
    have hB0 : 0 ≤ C1 * (n : ℝ) ^ 9 * q ^ (l0 + 1) * N := by positivity
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (C1 * (n : ℝ) ^ 9 * q ^ (l0 + 1) * N * (4 * F.CW)) fun j _ => ?_).trans ?_)
    · refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_real]
      refine mul_le_mul (hβ j) ((tc_norm hKb.half hKb.half j a).trans ?_) (norm_nonneg _) hB0
      have := F.Om_abs a.1; gcongr
    · rw [nsmul_eq_mul, Finset.card_univ]; gcongr
  have hall : ∀ i, |b i| ≤ (C1 + C2) * (n : ℝ) ^ 13 * q ^ (l0 + 1) * N := by
    have h913 : (n : ℝ) ^ 9 ≤ (n : ℝ) ^ 13 := pow_le_pow_right₀ hn1 (by norm_num)
    rintro (a | j)
    · refine (hα a).trans ?_; gcongr; linarith
    · refine (hβ j).trans ?_; gcongr; linarith
  rw [← hNN]
  calc b ⬝ᵥ b ≤ ∑ _i : WI n ⊕ JJ n l0, ((C1 + C2) * (n : ℝ) ^ 13 * q ^ (l0 + 1) * N) ^ 2 := by
        rw [dotProduct]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← pow_two, ← sq_abs]; have := hall i; gcongr
    _ = (Fintype.card (WI n) + Fintype.card (JJ n l0) : ℝ) * ((C1 + C2) * (n : ℝ) ^ 13 * q ^ (l0 + 1) * N) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_sum]; push_cast; ring
    _ ≤ (36 * (n : ℝ) ^ 4) * ((C1 + C2) * (n : ℝ) ^ 13 * q ^ (l0 + 1) * N) ^ 2 := by
        gcongr
        have : (0 : ℝ) ≤ (n : ℝ) ^ 4 := by positivity
        linarith
    _ = _ := by ring

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.comb_eq
#print axioms PaperVerify.IM8.FM.low_trace
