import PaperVerify.IM8DcJet
import PaperVerify.IM8FmDiff

/-!
# lem:decay, moving combination of measurements (concrete finite model)

**`mov_fm`**: at a point of large volume there is a coefficient function `γ : ℋ_R → ℝ^{k}`, `γ(v₀) = c₀`, such that
for every `x = (x′,Y′;c) ∈ 𝔛 ⊕ ℝ^k`, `H_x(v) = Σ_j γ_j(v)(dF_j(v)[κ(x′,Y′)] + λc_j)` is `C²`, and at `v₀`
(including the case `|v₀| = R_v`)
`|H_x| ≤ ‖x‖`, `|DH_x[f]| ≤ Cn^{40}R_v^{-1}‖f‖‖x‖`, `|½D²H_x[f,f]| ≤ Cn^{40}R_v^{-2}‖f‖²‖x‖`.
-/

open MeasureTheory Metric Set

namespace PaperVerify.IM8

section gen
variable {𝔄 : Type*} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] [CompleteSpace 𝔄] [NormOneClass 𝔄]
variable {𝔛 : Type*} [NormedAddCommGroup 𝔛] [InnerProductSpace ℝ 𝔛] [CompleteSpace 𝔛]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem inv_smooth {X : 𝔄} (h : ‖X‖ ≤ 1 / 2) : ContDiffAt ℝ 2 (fun X : 𝔄 => Ring.inverse (1 - X)) X := by
  obtain ⟨u, hu⟩ := unit_sub h
  have h1 : ContDiffAt ℂ 2 (Ring.inverse : 𝔄 → 𝔄) (1 - X) := by rw [← hu]; exact contDiffAt_ringInverse ℂ u
  have h2 : ContDiffAt ℝ 2 (Ring.inverse : 𝔄 → 𝔄) (1 - X) := h1.restrict_scalars ℝ
  have h3 : ContDiffAt ℝ 2 (fun X : 𝔄 => 1 - X) X := contDiffAt_const.sub contDiffAt_id
  exact ContDiffAt.comp X h2 h3

theorem dTn_zero (G K : 𝔄) : dTn G K 0 = 0 := by simp [dTn]

theorem dTn_smooth {G : 𝔄} {K : V → 𝔄} {v : V} (hK : ContDiffAt ℝ 2 K v) (h : ‖K v‖ * ‖G‖ ≤ 1 / 2) (f : 𝔄) :
    ContDiffAt ℝ 2 (fun v => dTn G (K v) f) v := by
  have h1 : ContDiffAt ℝ 2 (fun v => K v * G) v := hK.mul contDiffAt_const
  have h2 : ContDiffAt ℝ 2 (fun v => G * K v) v := contDiffAt_const.mul hK
  have h3 : ContDiffAt ℝ 2 (fun v => Ring.inverse (1 - K v * G)) v := ContDiffAt.comp v (g := fun X : 𝔄 => Ring.inverse (1 - X)) (inv_smooth (KG_le h).1) h1
  have h4 : ContDiffAt ℝ 2 (fun v => Ring.inverse (1 - G * K v)) v := ContDiffAt.comp v (g := fun X : 𝔄 => Ring.inverse (1 - X)) (inv_smooth (KG_le h).2) h2
  exact (h3.mul contDiffAt_const).mul h4

theorem frM_entry {k : ℕ} (G : 𝔄) (Λ : Fin k → 𝔄 →L[ℂ] ℂ) (κ : 𝔛 →L[ℝ] 𝔄) (lam : ℝ) (K : 𝔄) (f : Fin k → EE 𝔛 k) :
    frM (Acol G Λ κ lam K) f = Matrix.of fun i j => (Λ j (dTn G K (κ (f i).fst))).re + lam * (f i).snd j := by
  ext i j; rw [frM, Matrix.of_apply, Matrix.of_apply, Acol_inner]

theorem frM_smooth {k : ℕ} {G : 𝔄} (Λ : Fin k → 𝔄 →L[ℂ] ℂ) (κ : 𝔛 →L[ℝ] 𝔄) (lam : ℝ) {K : V → 𝔄} {v : V} (hK : ContDiffAt ℝ 2 K v)
    (h : ‖K v‖ * ‖G‖ ≤ 1 / 2) (f : Fin k → EE 𝔛 k) : ContDiffAt ℝ 2 (fun v => (frM (Acol G Λ κ lam (K v)) f).det) v := by
  have h0 : ∀ i j, ContDiffAt ℝ 2 (fun v => frM (Acol G Λ κ lam (K v)) f i j) v := by
    intro i j
    have h1 := dTn_smooth (G := G) hK h (κ (f i).fst)
    have h2 : ContDiffAt ℝ 2 (fun v => (Λ j (dTn G (K v) (κ (f i).fst))).re) v := by
      have h1' : ContDiffAt ℝ 2 (fun v => Λ j (dTn G (K v) (κ (f i).fst))) v := ((Λ j).restrictScalars ℝ).contDiff.contDiffAt.comp v h1
      have hre : ContDiffAt ℝ 2 Complex.re (Λ j (dTn G (K v) (κ (f i).fst))) := Complex.reCLM.contDiff.contDiffAt
      exact hre.comp v h1'
    simp_rw [frM_entry, Matrix.of_apply]
    exact h2.add contDiffAt_const
  simp_rw [Matrix.det_apply]
  refine ContDiffAt.sum fun τ _ => ?_
  have h1 : ContDiffAt ℝ 2 (fun v => ∏ i, frM (Acol G Λ κ lam (K v)) f (τ i) i) v := contDiffAt_prod fun i _ => h0 _ _
  exact h1.const_smul _

end gen

namespace FM
variable (F : FM) {s : ℝ} (hs : 3 / 2 < s)

/-- Only `v` varies. -/
noncomputable def KV (n : ℕ) (AR Ab : Set E3) (Kt : XR F.R →L[ℂ] XR F.R) (ξ : Xsp s Ab n) (v : shell s AR) : XR F.R →L[ℂ] XR F.R :=
  Kt + F.emP n hs AR Ab (WithLp.toLp 2 (v, ξ))

theorem KV_eq (n : ℕ) (AR Ab : Set E3) (Kt : XR F.R →L[ℂ] XR F.R) (ξ : Xsp s Ab n) (v : shell s AR) :
    F.KV hs n AR Ab Kt ξ v = (Kt + F.kap n hs 1 Ab ξ) + mulS hs F.R AR v := by
  rw [KV, emP_apply, add_assoc, add_comm (F.kap n hs 1 Ab ξ), kap_apply]
  rfl

theorem KV_line (n : ℕ) (AR Ab : Set E3) (Kt : XR F.R →L[ℂ] XR F.R) (ξ : Xsp s Ab n) (v f : shell s AR) (τ : ℝ) :
    F.KV hs n AR Ab Kt ξ (v + τ • f) = F.KV hs n AR Ab Kt ξ v + τ • mulS hs F.R AR f := by
  rw [KV_eq, KV_eq, map_add, map_smul]
  abel

theorem KV_smooth (n : ℕ) (AR Ab : Set E3) (Kt : XR F.R →L[ℂ] XR F.R) (ξ : Xsp s Ab n) (v : shell s AR) : ContDiffAt ℝ 2 (F.KV hs n AR Ab Kt ξ) v := by
  have : F.KV hs n AR Ab Kt ξ = fun v => (Kt + F.kap n hs 1 Ab ξ) + mulS hs F.R AR v := funext fun v => F.KV_eq hs n AR Ab Kt ξ v
  rw [this]
  exact contDiffAt_const.add (mulS hs F.R AR).contDiff.contDiffAt

/-- `H_x(v)`. -/
noncomputable def HX (n : ℕ) {k : ℕ} (M : Fin k → Matrix (WI n) (WI n) ℂ) (AR Ab : Set E3) (β lam : ℝ) (Kt : XR F.R →L[ℂ] XR F.R) (ξ : Xsp s Ab n)
    (γ : shell s AR → Fin k → ℝ) (x : EE (Xsp s Ab n) k) (v : shell s AR) : ℝ :=
  ∑ j, γ v j * ((F.LamM n (M j) (dTn (F.Gn n) (F.KV hs n AR Ab Kt ξ v) (F.kap n hs β Ab x.fst))).re + lam * x.snd j)

set_option maxHeartbeats 1600000 in
/-- **The coefficient function**. -/
theorem mov_fm {CM c₀ : ℝ} (hCM : 0 ≤ CM) (hc : 0 ≤ c₀) : ∃ (C' : ℝ) (n₀ : ℕ), 0 ≤ C' ∧ ∀ n ≥ n₀, ∀ k ≤ 2 * n ^ 4,
    ∀ (M : Fin k → Matrix (WI n) (WI n) ℂ), (∀ j a b, ‖M j a b‖ ≤ CM) → ∀ (AR Ab : Set E3) (β lam : ℝ), 0 ≤ β → β ≤ 1 →
      lam = Real.exp (-(c₀ * n / 4)) → ∀ (Kt : XR F.R →L[ℂ] XR F.R) (Rv Rx RY : ℝ),
      (‖Kt‖ + Cs s * Rv + Cs s * Rx + RY) * F.CG ≤ 1 / 4 → 0 < Rv → Rv ≤ 1 / 2 →
      ∀ (v₀ : shell s AR) (ξ : Xsp s Ab n), WithLp.toLp 2 (v₀, ξ) ∈ Bset n AR Ab Rv Rx RY →
      sSup ((fun p => Vol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam (Kt + F.emP n hs AR Ab p)) '' Bset n AR Ab Rv Rx RY) ≤
        4 * Vol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam (F.KV hs n AR Ab Kt ξ v₀) →
      ∀ c : Fin k → ℝ, ‖∑ j, c j • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam (F.KV hs n AR Ab Kt ξ v₀) j‖ = 1 →
      ∃ γ : shell s AR → Fin k → ℝ, γ v₀ = c ∧ (∀ x, ContDiffAt ℝ 2 (F.HX hs n M AR Ab β lam Kt ξ γ x) v₀) ∧ (∀ j, ContDiffAt ℝ 2 (fun v => γ v j) v₀) ∧
        ∀ x, |F.HX hs n M AR Ab β lam Kt ξ γ x v₀| ≤ C' * (n : ℝ) ^ 40 * ‖x‖ ∧ ∀ f : shell s AR,
          |fderiv ℝ (F.HX hs n M AR Ab β lam Kt ξ γ x) v₀ f| ≤ C' * (n : ℝ) ^ 40 * ‖x‖ * (‖f‖ / Rv) ∧
          |(1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (F.HX hs n M AR Ab β lam Kt ξ γ x)) v₀ f f| ≤ C' * (n : ℝ) ^ 40 * ‖x‖ * (‖f‖ / Rv) ^ 2 := by
  classical
  have hCs := Cs_nonneg s
  haveI := F.XR_nontrivial
  have hCG : 0 ≤ F.CG := add_nonneg (norm_nonneg _) F.CW_nonneg
  obtain ⟨C₁, n₁, H₁⟩ := F.lem_diff_frame_fm hs hCM (Cf := Cs s + 1) (by positivity)
  have hC1 : 1 ≤ F.Cd s CM := by unfold Cd; linarith
  obtain ⟨n₂, hn₂, hsc⟩ := df_scale 1 le_rfl 0 c₀ hc
  refine ⟨16 * |C₁| + 1, max n₁ n₂, by positivity, fun n hn k hk M hM AR Ab β lam hβ0 hβ1 hlam Kt Rv Rx RY hsm hRv hRv1 v₀ ξ hp0 hvol c hcn => ?_⟩
  have hn3 : 3 ≤ n := hn₂.trans ((le_max_right _ _).trans hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn40 : (1 : ℝ) ≤ (n : ℝ) ^ 40 := one_le_pow₀ hn1
  obtain ⟨-, hL⟩ := hsc n ((le_max_right _ _).trans hn) k hk
  have hl0 : 0 < lam := by rw [hlam]; exact Real.exp_pos _
  have hl1 : lam ≤ 1 := by
    rw [hlam, Real.exp_le_one_iff]
    have : 0 ≤ c₀ * n / 4 := by positivity
    linarith
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Fin k → (XR F.R →L[ℂ] XR F.R) →L[ℂ] ℂ, Λ = fun j => F.LamM n (M j) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = F.kap n hs β Ab := ⟨_, rfl⟩
  obtain ⟨KK, hKK⟩ : ∃ KK, KK = F.KV hs n AR Ab Kt ξ := ⟨_, rfl⟩
  rw [← hΛ, ← hκ] at hvol hcn
  obtain ⟨Vs, hVs⟩ : ∃ Vs, Vs = sSup ((fun p => Vol (F.Gn n) Λ κ lam (Kt + F.emP n hs AR Ab p)) '' Bset n AR Ab Rv Rx RY) := ⟨_, rfl⟩
  rw [← hVs, ← hKK] at hvol
  rw [← hKK] at hcn
  have hsmall : ∀ p ∈ Bset n AR Ab Rv Rx RY, ‖Kt + F.emP n hs AR Ab p‖ * ‖F.Gn n‖ ≤ 1 / 2 := fun p hp => (F.small_on n hs hsm p hp).trans (by norm_num)
  have hle : ∀ p ∈ Bset n AR Ab Rv Rx RY, Vol (F.Gn n) Λ κ lam (Kt + F.emP n hs AR Ab p) ≤ Vs := by
    intro p hp
    rw [hVs]
    refine le_csSup ⟨(k.factorial : ℝ) * (4 * (256 * CM * (n : ℝ) ^ 8) * (Cs s + 1) + 1) ^ k, ?_⟩ ⟨p, hp, rfl⟩
    rintro _ ⟨q, hq, rfl⟩
    refine Vol_le (hsmall q hq) Λ κ hl0.le fun j => ?_
    have h1 : ‖Λ j‖ ≤ 256 * CM * (n : ℝ) ^ 8 := by rw [hΛ]; exact F.Lam_poly n hCM (by omega) (hM j)
    have h2 : ‖κ‖ ≤ Cs s + 1 := by rw [hκ]; exact F.kap_norm n hs hβ0 hβ1 Ab
    have h3 := mul_le_mul h1 h2 (norm_nonneg κ) (by positivity)
    have h4 : 4 * ‖Λ j‖ * ‖κ‖ + lam ≤ 4 * (256 * CM * (n : ℝ) ^ 8) * (Cs s + 1) + 1 := by nlinarith [h3, hl1]
    exact h4
  obtain ⟨V0, hV0⟩ : ∃ V0, V0 = Vol (F.Gn n) Λ κ lam (KK v₀) := ⟨_, rfl⟩
  rw [← hV0] at hvol
  have hVge : Real.exp (-(n : ℝ) ^ 8) ≤ V0 := by
    refine hL.trans ?_; rw [← hlam, hV0]; exact Vol_ge _ Λ κ hl0 _
  have hV0p : 0 < V0 := (Real.exp_pos _).trans_le hVge
  have hV0s : V0 ≤ Vs := by rw [hV0, hKK]; exact hle _ hp0
  have hVsq : Real.sqrt (Matrix.gram ℝ (Acol (F.Gn n) Λ κ lam (KK v₀))).det = V0 := by rw [hV0]; rfl
  have hd : 0 < (Matrix.gram ℝ (Acol (F.Gn n) Λ κ lam (KK v₀))).det := by rw [← Real.sqrt_pos, hVsq]; exact hV0p
  obtain ⟨e, i0, σ, he, hσ, hcc⟩ := mov_coef _ hd c hcn
  rw [hVsq] at hσ
  have hK0 : ‖KK v₀‖ * ‖F.Gn n‖ ≤ 1 / 2 := by rw [hKK]; exact hsmall _ hp0
  have hKs : ContDiffAt ℝ 2 KK v₀ := by rw [hKK]; exact F.KV_smooth hs n AR Ab Kt ξ v₀
  -- orthonormal frame
  have frame : ∀ f : Fin k → EE (Xsp s Ab n) k, Orthonormal ℝ f → ∀ g : shell s AR → ℝ, (g = fun v => (frM (Acol (F.Gn n) Λ κ lam (KK v)) f).det) →
      ContDiffAt ℝ 2 g v₀ ∧ |g v₀| ≤ V0 ∧ ∀ f' : shell s AR, |fderiv ℝ g v₀ f'| ≤ 2 * (|C₁| * (n : ℝ) ^ 40 * Vs) / Rv * ‖f'‖ ∧
        |(1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ g) v₀ f' f'| ≤ 4 * (|C₁| * (n : ℝ) ^ 40 * Vs) / Rv ^ 2 * ‖f'‖ ^ 2 := by
    intro f hf g hg
    have hgs : ContDiffAt ℝ 2 g v₀ := by rw [hg]; exact frM_smooth Λ κ lam hKs hK0 f
    have hgV : ∀ v, |g v| ≤ Vol (F.Gn n) Λ κ lam (KK v) := fun v => by rw [hg]; exact frM_le _ hf
    have hv0 : ‖v₀‖ ≤ Rv := hp0.1
    refine ⟨hgs, (hgV v₀).trans hV0.ge, ball_jet hgs hRv hRv1 (by have := hV0p.le.trans hV0s; positivity) hv0 fun e' h h1 h2 h3 h4 => ?_⟩
    obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Psp s AR Ab n, p₀ = WithLp.toLp 2 (v₀, ξ) := ⟨_, rfl⟩
    obtain ⟨ee, hee⟩ : ∃ ee : Psp s AR Ab n, ee = WithLp.toLp 2 (e', 0) := ⟨_, rfl⟩
    have hee1 : ‖ee‖ = 1 := by
      have : ‖ee‖ ^ 2 = 1 := by rw [WithLp.prod_norm_sq_eq_of_L2, hee]; simp [h1]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this
    have hpe : ∀ u : ℝ, p₀ + u • ee = WithLp.toLp 2 (v₀ + u • e', ξ) := fun u => by
      rw [hp₀, hee, ← WithLp.toLp_smul, ← WithLp.toLp_add, Prod.smul_mk, Prod.mk_add_mk]
      congr 2; exact (congrArg (ξ + ·) (smul_zero u)).trans (add_zero ξ)
    have hseg : ∀ u ∈ Icc (0 : ℝ) h, p₀ + u • ee ∈ Bset n AR Ab Rv Rx RY := fun u hu => by
      rw [hpe]; exact ⟨h4 u hu, hp0.2.1, hp0.2.2⟩
    have hKu : ∀ u : ℝ, Kt + F.emP n hs AR Ab (p₀ + u • ee) = KK (v₀ + u • e') := fun u => by rw [hpe, hKK]; rfl
    have key := H₁ n ((le_max_left _ _).trans hn) k hk M hM AR Ab Kt Rv Rx RY hsm (fun i => κ (f i).fst) (fun i j => lam * (f i).snd j)
      (fun i => by
        have a1 := κ.le_opNorm (f i).fst
        have a2 : ‖κ‖ ≤ Cs s + 1 := by rw [hκ]; exact F.kap_norm n hs hβ0 hβ1 Ab
        have a3 : ‖(f i).fst‖ ≤ 1 := (fst_le (f i)).trans (hf.1 i).le
        calc _ ≤ ‖κ‖ * ‖(f i).fst‖ := a1
          _ ≤ (Cs s + 1) * 1 := by gcongr
          _ = _ := mul_one _)
      (fun i j => by
        have a1 : |(f i).snd j| ≤ 1 := (PiLp.norm_apply_le _ _).trans ((snd_le (f i)).trans (hf.1 i).le)
        rw [abs_mul, abs_of_pos hl0]
        calc lam * |(f i).snd j| ≤ 1 * 1 := by gcongr
          _ = 1 := one_mul _)
      p₀ ee h hee1 h2 h3 hseg (fun u : ℝ => g (v₀ + u • e')) Vs (by
        funext u
        rw [hKu, hg]
        change (frM (Acol (F.Gn n) Λ κ lam (KK (v₀ + u • e'))) f).det = _
        erw [frM_entry]; simp only [hΛ]; try rfl)
      (hVge.trans hV0s) (fun u hu => (hgV _).trans (by rw [← hKu]; exact hle _ (hseg u hu))) 0 ⟨le_rfl, h2.le⟩
    obtain ⟨-, -, k1, k2⟩ := key
    have hh : 0 < h⁻¹ := inv_pos.mpr h2
    have hVs0 : 0 < Vs := hV0p.trans_le hV0s
    have hab := le_abs_self C₁
    constructor
    · refine k1.trans ?_
      calc _ ≤ |C₁| * (n : ℝ) ^ 40 * h⁻¹ * Vs := by gcongr
        _ = _ := by ring
    · refine k2.trans ?_
      calc _ ≤ |C₁| * (n : ℝ) ^ 40 * (h⁻¹) ^ 2 * Vs := by gcongr
        _ = _ := by ring
  obtain ⟨γ, hγ⟩ : ∃ γ : shell s AR → Fin k → ℝ, γ = fun v => cc σ e i0 (Acol (F.Gn n) Λ κ lam (KK v)) := ⟨_, rfl⟩
  -- `H_x = σ det(…)`
  have hH : ∀ x v, F.HX hs n M AR Ab β lam Kt ξ γ x v = σ * (frM (Acol (F.Gn n) Λ κ lam (KK v)) (Function.update e i0 x)).det := by
    intro x v
    rw [← cc_inner, sum_inner, HX]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left]; erw [Acol_inner]; rw [hγ, hΛ, hκ, hKK]
    try rfl
  refine ⟨γ, by rw [hγ]; exact hcc, fun x => ?_, fun j => ?_, fun x => ?_⟩
  · have : F.HX hs n M AR Ab β lam Kt ξ γ x = fun v => σ * (frM (Acol (F.Gn n) Λ κ lam (KK v)) (Function.update e i0 x)).det := funext (hH x)
    rw [this]; exact contDiffAt_const.mul (frM_smooth Λ κ lam hKs hK0 _)
  · -- `γ_j = λ^{-1}H_{(0,ε_j)}`
    obtain ⟨x, hx⟩ : ∃ x : EE (Xsp s Ab n) k, x = WithLp.toLp 2 (0, EuclideanSpace.single j 1) := ⟨_, rfl⟩
    have h1 : ∀ v, γ v j = lam⁻¹ * (σ * (frM (Acol (F.Gn n) Λ κ lam (KK v)) (Function.update e i0 x)).det) := by
      intro v
      rw [← hH, HX, Finset.sum_eq_single j]
      · have a1 : x.fst = 0 := by rw [hx]; rfl
        have a2 : x.snd j = 1 := by rw [hx]; simp
        rw [a1, a2, map_zero, dTn_zero, map_zero, Complex.zero_re, zero_add, mul_one]; field_simp
      · intro i _ hij
        have a1 : x.fst = 0 := by rw [hx]; rfl
        have a2 : x.snd i = 0 := by rw [hx]; simp [hij]
        rw [a1, a2, map_zero, dTn_zero, map_zero, Complex.zero_re, zero_add, mul_zero, mul_zero]
      · simp
    have : (fun v => γ v j) = fun v => lam⁻¹ * (σ * (frM (Acol (F.Gn n) Λ κ lam (KK v)) (Function.update e i0 x)).det) := funext h1
    rw [this]; exact contDiffAt_const.mul (contDiffAt_const.mul (frM_smooth Λ κ lam hKs hK0 _))
  · obtain ⟨c', f, hc0, hc1, hf, hfd⟩ := frame_proj he i0 x
    obtain ⟨g, hg⟩ : ∃ g : shell s AR → ℝ, g = fun v => (frM (Acol (F.Gn n) Λ κ lam (KK v)) f).det := ⟨_, rfl⟩
    obtain ⟨g1, g2, g3⟩ := frame f hf g hg
    have hHg : F.HX hs n M AR Ab β lam Kt ξ γ x = fun v => (σ * c') • g v := by
      funext v; rw [hH, hfd, hg, smul_eq_mul]; ring
    obtain ⟨q, hq⟩ : ∃ q, q = σ * c' := ⟨_, rfl⟩
    rw [← hq] at hHg
    have hqb : |q| * V0 ≤ ‖x‖ := by
      rw [hq, abs_mul, hσ, abs_of_nonneg hc0]
      calc V0⁻¹ * c' * V0 = c' := by field_simp
        _ ≤ _ := hc1
    have hqs : |q| * Vs ≤ 4 * ‖x‖ := by
      calc |q| * Vs ≤ |q| * (4 * V0) := by gcongr
        _ = 4 * (|q| * V0) := by ring
        _ ≤ _ := by gcongr
    have hev : ∀ᶠ v in nhds v₀, DifferentiableAt ℝ g v := by
      filter_upwards [g1.eventually (by simp)] with v hv
      exact hv.differentiableAt (by norm_num)
    have hf1 : fderiv ℝ (F.HX hs n M AR Ab β lam Kt ξ γ x) =ᶠ[nhds v₀] fun v => q • fderiv ℝ g v := by
      rw [hHg]
      filter_upwards [hev] with v hv
      exact fderiv_const_smul hv q
    have hg' : DifferentiableAt ℝ (fderiv ℝ g) v₀ := (g1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hf2 : fderiv ℝ (fderiv ℝ (F.HX hs n M AR Ab β lam Kt ξ γ x)) v₀ = q • fderiv ℝ (fderiv ℝ g) v₀ := by
      rw [hf1.fderiv_eq]; exact congrFun (fderiv_const_smul_field q (f := fderiv ℝ g) (𝕜 := ℝ)) v₀
    have hab : 0 ≤ |C₁| := abs_nonneg _
    refine ⟨?_, fun f' => ⟨?_, ?_⟩⟩
    · rw [hHg]
      change |q * g v₀| ≤ _
      rw [abs_mul]
      calc |q| * |g v₀| ≤ |q| * V0 := by gcongr
        _ ≤ 1 * 1 * ‖x‖ := by rw [one_mul, one_mul]; exact hqb
        _ ≤ _ := by gcongr; linarith
    · rw [hf1.self_of_nhds, ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul]
      calc |q| * |fderiv ℝ g v₀ f'| ≤ |q| * (2 * (|C₁| * (n : ℝ) ^ 40 * Vs) / Rv * ‖f'‖) := by gcongr; exact (g3 f').1
        _ = 2 * |C₁| * (n : ℝ) ^ 40 * (‖f'‖ / Rv) * (|q| * Vs) := by ring
        _ ≤ 2 * |C₁| * (n : ℝ) ^ 40 * (‖f'‖ / Rv) * (4 * ‖x‖) := by gcongr
        _ = 8 * |C₁| * ((n : ℝ) ^ 40 * (‖f'‖ / Rv) * ‖x‖) := by ring
        _ ≤ (16 * |C₁| + 1) * ((n : ℝ) ^ 40 * (‖f'‖ / Rv) * ‖x‖) := by gcongr; linarith
        _ = _ := by ring
    · erw [hf2, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_comm, smul_eq_mul (a := q), abs_mul]
      calc |q| * |(1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ g) v₀ f' f'| ≤ |q| * (4 * (|C₁| * (n : ℝ) ^ 40 * Vs) / Rv ^ 2 * ‖f'‖ ^ 2) := by gcongr; exact (g3 f').2
        _ = 4 * |C₁| * (n : ℝ) ^ 40 * (‖f'‖ / Rv) ^ 2 * (|q| * Vs) := by ring
        _ ≤ 4 * |C₁| * (n : ℝ) ^ 40 * (‖f'‖ / Rv) ^ 2 * (4 * ‖x‖) := by gcongr
        _ = 16 * |C₁| * ((n : ℝ) ^ 40 * (‖f'‖ / Rv) ^ 2 * ‖x‖) := by ring
        _ ≤ (16 * |C₁| + 1) * ((n : ℝ) ^ 40 * (‖f'‖ / Rv) ^ 2 * ‖x‖) := by gcongr; linarith
        _ = _ := by ring

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.mov_fm
