import PaperVerify.IM8CyFrame

/-!
# lem:cyl: derivatives of the volume along the path and in the direction `Y`

* `ball_one`: a derivative bound `K/h` on every segment of unit direction in the ball ⇒ `|dH_v(f)| ≤ (2K/R)‖f‖`
  (using the two segments `-v ± (R/2)f`);
* `x_deriv`: `|∂_{(0,f,0)}𝒱| ≤ C n^40 R_x^{-1}V_*‖f‖` (at every point of the admissible set);
* **`dir_bd`**: `𝒱(p₀) ≥ V_*/2`, and `|c·dF[D]| ≤ B‖c·𝖠‖` at the points where `𝒱 ≥ V_*/4` ⇒
  `|∂_D𝒱(p₀)| ≤ C n^84 (R_x^{-1} + βR_Y^{-1}) B V_*`.
-/

open MeasureTheory Metric Set Matrix Filter Topology

namespace PaperVerify.IM8

section ball
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ball_one {L : E →L[ℝ] ℝ} {v : E} {R K : ℝ} (hR : 0 < R) (hR1 : R ≤ 1 / 2) (hK : 0 ≤ K) (hv : ‖v‖ ≤ R)
    (hs : ∀ (e : E) (h : ℝ), ‖e‖ = 1 → 0 < h → h ≤ 1 → (∀ u ∈ Icc (0 : ℝ) h, ‖v + u • e‖ ≤ R) → |L e| ≤ K * h⁻¹) (f : E) :
    |L f| ≤ 2 * K / R * ‖f‖ := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
  obtain ⟨f0, hf0⟩ : ∃ f0, f0 = ‖f‖⁻¹ • f := ⟨_, rfl⟩
  have hf1 : ‖f0‖ = 1 := by rw [hf0, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hfn.ne']
  have key : ∀ σ : ℝ, |σ| = 1 → |L (-v + (σ * (R / 2)) • f0)| ≤ K := by
    intro σ hσ
    obtain ⟨d, hd⟩ : ∃ d, d = -v + (σ * (R / 2)) • f0 := ⟨_, rfl⟩
    rw [← hd]
    rcases eq_or_ne d 0 with h0 | h0
    · rw [h0, map_zero, abs_zero]; exact hK
    have hdn : 0 < ‖d‖ := norm_pos_iff.mpr h0
    have hs0 : ‖(σ * (R / 2)) • f0‖ = R / 2 := by rw [norm_smul, hf1, mul_one, Real.norm_eq_abs, abs_mul, hσ, one_mul, abs_of_pos (by positivity)]
    have hd1 : ‖d‖ ≤ 1 := by
      rw [hd]; refine (norm_add_le _ _).trans ?_
      rw [norm_neg, hs0]; linarith
    have h1 := hs (‖d‖⁻¹ • d) ‖d‖ (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hdn.ne']) hdn hd1 fun u hu => by
      obtain ⟨w, hw⟩ : ∃ w, w = u * ‖d‖⁻¹ := ⟨_, rfl⟩
      have hw0 : 0 ≤ w := by rw [hw]; exact mul_nonneg hu.1 (inv_nonneg.mpr hdn.le)
      have hw1 : w ≤ 1 := by rw [hw, ← div_eq_mul_inv, div_le_one hdn]; exact hu.2
      have e1 : v + u • (‖d‖⁻¹ • d) = (1 - w) • v + w • ((σ * (R / 2)) • f0) := by erw [smul_smul, ← hw, hd, smul_add, smul_neg, sub_smul, one_smul]; abel
      rw [e1]
      calc _ ≤ (1 - w) * ‖v‖ + w * (R / 2) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul w, hs0, Real.norm_of_nonneg hw0, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - w)]
        _ ≤ (1 - w) * R + w * R := by gcongr <;> linarith
        _ = R := by ring
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hdn), mul_comm] at h1
    exact le_of_mul_le_mul_right h1 (inv_pos.mpr hdn)
  have h1 := key 1 abs_one
  have h2 := key (-1) (by rw [abs_neg, abs_one])
  have h3 : L (-v + (1 * (R / 2)) • f0) - L (-v + (-1 * (R / 2)) • f0) = R * L f0 := by
    rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have h4 : |R * L f0| ≤ 2 * K := by rw [← h3]; refine (abs_sub _ _).trans ?_; linarith
  rw [abs_mul, abs_of_pos hR] at h4
  have h5 : |L f0| ≤ 2 * K / R := by rw [le_div_iff₀ hR]; linarith
  have h6 : L f = ‖f‖ * L f0 := by rw [hf0, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hfn.ne', one_mul]
  rw [h6, abs_mul, abs_of_pos hfn, mul_comm]; gcongr

theorem line_at {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {g : P → ℝ} {p : P} (hd : DifferentiableAt ℝ g p) (q : P) :
    HasDerivAt (fun u : ℝ => g (p + u • q)) (fderiv ℝ g p q) 0 := by
  have hline : HasDerivAt (fun u : ℝ => p + u • q) q 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add p
    simpa using this
  have a1 : HasFDerivAt g (fderiv ℝ g p) (p + (0 : ℝ) • q) := by erw [zero_smul, add_zero]; exact hd.hasFDerivAt
  exact a1.comp_hasDerivAt (0 : ℝ) hline

theorem slice {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {g : P → ℝ} {p : P} (hd : DifferentiableAt ℝ g p) {S : Set P} {K : ℝ} (hK : 0 ≤ K)
    (seg : ∀ (e : P) (h : ℝ), ‖e‖ = 1 → 0 < h → h ≤ 1 → (∀ u ∈ Icc (0 : ℝ) h, p + u • e ∈ S) → |deriv (fun u : ℝ => g (p + u • e)) 0| ≤ K * h⁻¹)
    (ι : E →L[ℝ] P) (hι : ∀ x, ‖ι x‖ = ‖x‖) {v : E} {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1 / 2) (hv : ‖v‖ ≤ R) (hS : ∀ w, ‖v + w‖ ≤ R → p + ι w ∈ S) (f : E) :
    |fderiv ℝ g p (ι f)| ≤ 2 * K / R * ‖f‖ := by
  refine ball_one (L := (fderiv ℝ g p).comp ι) hR hR1 hK hv (fun e h h1 h2 h3 h4 => ?_) f
  have h6 := seg (ι e) h (by rw [hι, h1]) h2 h3 fun u hu => by rw [← map_smul]; exact hS _ (h4 u hu)
  rw [(line_at hd (ι e)).deriv] at h6
  exact h6
end ball

section inj
variable (A B : Type*) [NormedAddCommGroup A] [NormedAddCommGroup B] [InnerProductSpace ℝ A] [InnerProductSpace ℝ B]

noncomputable def il : A →L[ℝ] WithLp 2 (A × B) :=
  LinearMap.mkContinuous { toFun := fun a => WithLp.toLp 2 (a, 0)
                           map_add' := fun a a' => by rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero]
                           map_smul' := fun c a => by erw [RingHom.id_apply, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero] } 1 (fun a => by
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp)

noncomputable def ir : B →L[ℝ] WithLp 2 (A × B) :=
  LinearMap.mkContinuous { toFun := fun a => WithLp.toLp 2 (0, a)
                           map_add' := fun a a' => by rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero]
                           map_smul' := fun c a => by erw [RingHom.id_apply, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero] } 1 (fun a => by
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp)

variable {A B}
theorem il_ap (a : A) : il A B a = WithLp.toLp 2 (a, 0) := rfl
theorem ir_ap (b : B) : ir A B b = WithLp.toLp 2 (0, b) := rfl
theorem il_norm (a : A) : ‖il A B a‖ = ‖a‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, il_ap]; simp
theorem ir_norm (b : B) : ‖ir A B b‖ = ‖b‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, ir_ap]; simp
end inj

theorem exp_lower {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ 2 * n ^ 4) {c₀ : ℝ} (hc4 : c₀ ≤ 4) :
    Real.exp (-(n : ℝ) ^ 8) ≤ Real.exp (-n) * Real.exp (-(c₀ * n / 4)) ^ k := by
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (k : ℝ) ≤ 2 * (n : ℝ) ^ 4 := by exact_mod_cast hk
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : (k : ℝ) * (c₀ * n / 4) ≤ 2 * (n : ℝ) ^ 4 * n := by
    have h2 : c₀ * n / 4 ≤ n := by nlinarith
    calc (k : ℝ) * (c₀ * n / 4) ≤ k * n := by gcongr
      _ ≤ _ := by gcongr
  have h3 : (3 : ℝ) * (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 8 := by
    have h4 : (3 : ℝ) ≤ (n : ℝ) ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hn1 3)
    calc _ ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ 5 := by gcongr
      _ = _ := by ring
  have h5 : (n : ℝ) ≤ (n : ℝ) ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have h6 : 2 * (n : ℝ) ^ 4 * n = 2 * (n : ℝ) ^ 5 := by ring
  linarith

namespace FM
variable (F : FM) {s : ℝ} (hs : 3 / 2 < s)

/-- The volume is bounded above on the admissible set. -/
theorem Vol_bdd {CM c₀ : ℝ} (hCM : 0 ≤ CM) {n k : ℕ} (hn : 1 ≤ n) {M : Fin k → Matrix (WI n) (WI n) ℂ} (hM : ∀ j a b, ‖M j a b‖ ≤ CM) (AR Ab : Set E3) {β lam : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hl0 : 0 < lam) (hl1 : lam ≤ 1) : ∃ B : ℝ, ∀ (Kt : XR F.R →L[ℂ] XR F.R) (Rv Rx RY : ℝ),
    (‖Kt‖ + Cs s * Rv + Cs s * Rx + RY) * F.CG ≤ 1 / 4 → ∀ p ∈ Bset n AR Ab Rv Rx RY,
      Vol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam (Kt + F.emP n hs AR Ab p) ≤ B := by
  haveI := F.XR_nontrivial
  have hCs := Cs_nonneg s
  refine ⟨(k.factorial : ℝ) * (4 * (256 * CM * (n : ℝ) ^ 8) * (Cs s + 1) + 1) ^ k, fun Kt Rv Rx RY hsm p hp => ?_⟩
  refine Vol_le ((F.small_on n hs hsm p hp).trans (by norm_num)) _ _ hl0.le fun j => ?_
  have h1 := F.Lam_poly n hCM hn (hM j)
  have h2 := F.kap_norm n hs hβ0 hβ1 Ab
  have h3 := mul_le_mul h1 h2 (norm_nonneg (F.kap n hs β Ab)) (by positivity)
  have h4 : 4 * ‖F.LamM n (M j)‖ * ‖F.kap n hs β Ab‖ + lam ≤ 4 * (256 * CM * (n : ℝ) ^ 8) * (Cs s + 1) + 1 := by nlinarith [h3, hl1]
  exact h4

theorem emP_smooth (n : ℕ) (AR Ab : Set E3) (Kt : XR F.R →L[ℂ] XR F.R) (p : Psp s AR Ab n) : ContDiffAt ℝ 2 (fun p => Kt + F.emP n hs AR Ab p) p :=
  contDiffAt_const.add (F.emP n hs AR Ab).contDiff.contDiffAt

/-- The `x`-derivative of the volume on the admissible set. -/
theorem x_deriv {CM c₀ : ℝ} (hCM : 0 ≤ CM) (hc : 0 ≤ c₀) : ∃ (C : ℝ) (n₀ : ℕ), 1 ≤ C ∧ ∀ n ≥ n₀, ∀ k ≤ 2 * n ^ 4,
    ∀ (M : Fin k → Matrix (WI n) (WI n) ℂ), (∀ j a b, ‖M j a b‖ ≤ CM) → ∀ (AR Ab : Set E3) (β lam : ℝ), 0 ≤ β → β ≤ 1 →
      lam = Real.exp (-(c₀ * n / 4)) → ∀ (Kt : XR F.R →L[ℂ] XR F.R) (Rv Rx RY : ℝ),
      (‖Kt‖ + Cs s * Rv + Cs s * Rx + RY) * F.CG ≤ 1 / 4 →
      ∀ (V : Psp s AR Ab n → ℝ) (Vs : ℝ), (V = fun p => Vol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam (Kt + F.emP n hs AR Ab p)) →
        Vs = sSup (V '' Bset n AR Ab Rv Rx RY) →
      (∀ (p₀ e : Psp s AR Ab n) (h : ℝ), ‖e‖ = 1 → 0 < h → h ≤ 1 → (∀ u ∈ Icc (0 : ℝ) h, p₀ + u • e ∈ Bset n AR Ab Rv Rx RY) →
        ∀ u ∈ Icc (0 : ℝ) h, DifferentiableAt ℝ (fun u : ℝ => V (p₀ + u • e)) u ∧ |deriv (fun u : ℝ => V (p₀ + u • e)) u| ≤ C * (n : ℝ) ^ 40 * h⁻¹ * Vs) ∧
      (∀ p ∈ Bset n AR Ab Rv Rx RY, V p ≤ Vs) ∧
      ∀ p ∈ Bset n AR Ab Rv Rx RY, 0 < Vs ∧ DifferentiableAt ℝ V p ∧ (0 < Rx → Rx ≤ 1 / 2 → ∀ f : shell s Ab, |fderiv ℝ V p (ir _ _ (il _ _ f))| ≤ 2 * (C * (n : ℝ) ^ 40 * Vs) / Rx * ‖f‖) := by
  haveI := F.XR_nontrivial
  have hCs := Cs_nonneg s
  obtain ⟨C₁, n₁, H₁⟩ := F.lem_diff_fm hs hCM hc
  refine ⟨|C₁| + 1, max n₁ 1, by linarith [abs_nonneg C₁], fun n hn k hk M hM AR Ab β lam hβ0 hβ1 hlam Kt Rv Rx RY hsm V Vs hV hVs => ?_⟩
  have hn1' : 1 ≤ n := (le_max_right _ _).trans hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1'
  have hl0 : 0 < lam := by rw [hlam]; exact Real.exp_pos _
  have hl1 : lam ≤ 1 := by
    rw [hlam, Real.exp_le_one_iff]
    have : 0 ≤ c₀ * n / 4 := by positivity
    linarith
  obtain ⟨Bd, hBd⟩ := F.Vol_bdd (c₀ := c₀) hs hCM hn1' hM AR Ab hβ0 hβ1 hl0 hl1
  have hle : ∀ p ∈ Bset n AR Ab Rv Rx RY, V p ≤ Vs := fun p hp => by
    rw [hVs]
    refine le_csSup ⟨Bd, ?_⟩ ⟨p, hp, rfl⟩
    rintro _ ⟨q, hq, rfl⟩
    rw [hV]; exact hBd Kt Rv Rx RY hsm q hq
  have hVp : ∀ p, 0 < V p := fun p => by rw [hV]; exact (pow_pos hl0 k).trans_le (Vol_ge _ _ _ hl0 _)
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ (EE (Xsp s Ab n) k)
  have seg : ∀ (p₀ e : Psp s AR Ab n) (h : ℝ), ‖e‖ = 1 → 0 < h → h ≤ 1 → (∀ u ∈ Icc (0 : ℝ) h, p₀ + u • e ∈ Bset n AR Ab Rv Rx RY) →
      ∀ u ∈ Icc (0 : ℝ) h, DifferentiableAt ℝ (fun u : ℝ => V (p₀ + u • e)) u ∧ |deriv (fun u : ℝ => V (p₀ + u • e)) u| ≤ (|C₁| + 1) * (n : ℝ) ^ 40 * h⁻¹ * Vs := by
    intro p₀ e h he h0 h1 hp u hu
    obtain ⟨-, -, -, -, a1, a2⟩ := H₁ n ((le_max_left _ _).trans hn) k hk M hM AR Ab β lam hβ0 hβ1 hlam Kt Rv Rx RY hsm b p₀ e h he h0 h1 hp u hu _
      (fun u : ℝ => V (p₀ + u • e)) Vs rfl (by rw [hV]) (by rw [hVs, hV])
    refine ⟨a1, a2.trans ?_⟩
    have h2 : 0 < Vs := (hVp _).trans_le (hle _ (hp 0 ⟨le_rfl, h0.le⟩))
    have h3 : C₁ ≤ |C₁| + 1 := (le_abs_self _).trans (by linarith)
    have h4 : 0 < h⁻¹ := inv_pos.mpr h0
    gcongr
  refine ⟨seg, hle, fun p hp => ?_⟩
  have hVs0 : 0 < Vs := (hVp p).trans_le (hle p hp)
  have hd : DifferentiableAt ℝ V p := by
    rw [hV]
    exact DifferentiableAt.comp (g := fun K => Vol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam K) p (Vol_diff ((F.small_on n hs hsm p hp).trans (by norm_num)) _ _ hl0) ((F.emP_smooth hs n AR Ab Kt p).differentiableAt (by norm_num))
  refine ⟨hVs0, hd, fun hRx hRx1 f => ?_⟩
  refine slice hd (S := Bset n AR Ab Rv Rx RY) (K := (|C₁| + 1) * (n : ℝ) ^ 40 * Vs) (by positivity) (fun e h h1 h2 h3 h4 => ?_)
    ((ir (shell s AR) (Xsp s Ab n)).comp (il (shell s Ab) (SymF n))) (fun x => ?_) hRx hRx1 (v := p.snd.fst) hp.2.1 (fun w hw => ?_) f
  · refine (seg p e h h1 h2 h3 h4 0 ⟨le_rfl, h2.le⟩).2.trans (le_of_eq (by ring))
  · rw [ContinuousLinearMap.comp_apply, ir_norm, il_norm]
  · refine ⟨?_, hw, ?_⟩
    · change ‖p.fst + (0 : shell s AR)‖ ≤ Rv; rw [add_zero]; exact hp.1
    · change ‖p.snd.snd + (0 : SymF n)‖ ≤ RY; rw [add_zero]; exact hp.2.2

set_option maxHeartbeats 1000000 in
/-- **The derivative along `D`**. -/
theorem dir_bd {CM c₀ : ℝ} (hCM : 0 ≤ CM) (hc : 0 ≤ c₀) (hc4 : c₀ ≤ 4) : ∃ (C : ℝ) (n₀ : ℕ), 1 ≤ C ∧ ∀ n ≥ n₀, ∀ k ≤ 2 * n ^ 4,
    ∀ (M : Fin k → Matrix (WI n) (WI n) ℂ), (∀ j a b, ‖M j a b‖ ≤ CM) → ∀ (AR Ab : Set E3) (β lam : ℝ), 0 ≤ β → β ≤ 1 →
      lam = Real.exp (-(c₀ * n / 4)) → ∀ (Kt : XR F.R →L[ℂ] XR F.R) (Rv Rx RY : ℝ),
      (‖Kt‖ + Cs s * Rv + Cs s * Rx + RY) * F.CG ≤ 1 / 4 → 0 < Rx → Rx ≤ 1 / 2 → 0 < RY → RY ≤ 1 / 2 →
      ∀ (V : Psp s AR Ab n → ℝ) (Vs : ℝ), (V = fun p => Vol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam (Kt + F.emP n hs AR Ab p)) →
        Vs = sSup (V '' Bset n AR Ab Rv Rx RY) →
      ∀ (D : XR F.R →L[ℂ] XR F.R) (B : ℝ), ‖D‖ ≤ 1 → Real.exp (-n) ≤ B →
        (∀ p ∈ Bset n AR Ab Rv Rx RY, Vs ≤ 4 * V p → ∀ c : Fin k → ℝ, |∑ j, c j * (F.LamM n (M j) (dTn (F.Gn n) (Kt + F.emP n hs AR Ab p) D)).re| ≤
          B * ‖∑ j, c j • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam (Kt + F.emP n hs AR Ab p) j‖) →
      ∀ p ∈ Bset n AR Ab Rv Rx RY, Vs ≤ 2 * V p →
        |fderiv ℝ (fun K => Vol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam K) (Kt + F.emP n hs AR Ab p) D| ≤ C * (n : ℝ) ^ 84 * (Rx⁻¹ + β * RY⁻¹) * B * Vs := by
  classical
  haveI := F.XR_nontrivial
  have hCs := Cs_nonneg s
  obtain ⟨C₁, n₁, hC1, H₁⟩ := F.x_deriv hs hCM hc
  obtain ⟨C₂, n₂, H₂⟩ := F.lem_diff_frame_fm hs hCM (Cf := Cs s + 2) (by positivity)
  refine ⟨16 * C₁ * (|C₂| + 1), max (max n₁ n₂) 2, ?_, fun n hn k hk M hM AR Ab β lam hβ0 hβ1 hlam Kt Rv Rx RY hsm hRx hRx1 hRY hRY1 V Vs hV hVs D B hD hB hdual p hp hVp2 => ?_⟩
  · have := abs_nonneg C₂; nlinarith
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hl0 : 0 < lam := by rw [hlam]; exact Real.exp_pos _
  have hl1 : lam ≤ 1 := by
    rw [hlam, Real.exp_le_one_iff]
    have : 0 ≤ c₀ * n / 4 := by positivity
    linarith
  obtain ⟨segV, hle, hpp⟩ := H₁ n (((le_max_left _ _).trans (le_max_left _ _)).trans hn) k hk M hM AR Ab β lam hβ0 hβ1 hlam Kt Rv Rx RY hsm V Vs hV hVs
  obtain ⟨hVs0, -, -⟩ := hpp p hp
  have hB0 : 0 < B := (Real.exp_pos _).trans_le hB
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Fin k → (XR F.R →L[ℂ] XR F.R) →L[ℂ] ℂ, Λ = fun j => F.LamM n (M j) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = F.kap n hs β Ab := ⟨_, rfl⟩
  rw [← hΛ, ← hκ]
  have hdual' : ∀ p ∈ Bset n AR Ab Rv Rx RY, Vs ≤ 4 * V p → ∀ c : Fin k → ℝ, |∑ j, c j * (Λ j (dTn (F.Gn n) (Kt + F.emP n hs AR Ab p) D)).re| ≤
          B * ‖∑ j, c j • Acol (F.Gn n) Λ κ lam (Kt + F.emP n hs AR Ab p) j‖ := by rw [hΛ, hκ]; exact hdual
  have hV' : ∀ p, V p = Vol (F.Gn n) Λ κ lam (Kt + F.emP n hs AR Ab p) := fun p => by rw [hV, hΛ, hκ]
  obtain ⟨mm, hmm⟩ : ∃ mm, mm = B * Vs := ⟨_, rfl⟩
  have hmm0 : 0 < mm := by rw [hmm]; positivity
  have hmmL : Real.exp (-(n : ℝ) ^ 8) ≤ mm := by
    refine (exp_lower hn2 hk hc4).trans ?_
    rw [hmm]
    have h1 : Real.exp (-(c₀ * n / 4)) ^ k ≤ Vs := by
      refine le_trans ?_ (hle p hp)
      rw [← hlam, hV']; exact Vol_ge _ Λ κ hl0 _
    gcongr
  obtain ⟨N, hN⟩ : ∃ N, N = 4 * (C₁ * (n : ℝ) ^ 40) := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by
    have : 1 ≤ C₁ * (n : ℝ) ^ 40 := one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ hn1)
    rw [hN]; linarith
  obtain ⟨K, hK⟩ : ∃ K, K = (|C₂| + 1) * (n : ℝ) ^ 40 * N * mm := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hsmall : ‖Kt + F.emP n hs AR Ab p‖ * ‖F.Gn n‖ ≤ 1 / 2 := (F.small_on n hs hsm p hp).trans (by norm_num)
  have hκn : ‖κ‖ ≤ Cs s + 1 := by rw [hκ]; exact F.kap_norm n hs hβ0 hβ1 Ab
  have main := vol_dir (G := F.Gn n) (K := Kt + F.emP n hs AR Ab p) hsmall Λ κ hl0 D (m := 2 * K / Rx + β * (2 * K / RY)) (by
    intro e he i d hd
    obtain ⟨a, ha⟩ : ∃ a : shell s Ab, a = (e i).fst.fst := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : SymF n, b = (e i).fst.snd := ⟨_, rfl⟩
    have hei : ‖(e i).fst‖ ≤ 1 := (fst_le (e i)).trans (he.1 i).le
    have han : ‖a‖ ≤ 1 := by rw [ha]; exact (two_le _).1.trans hei
    have hbn : ‖b‖ ≤ 1 := by rw [hb]; exact (two_le _).2.trans hei
    obtain ⟨f, hf⟩ : ∃ f : Fin k → (XR F.R →L[ℂ] XR F.R), f = fun l => if l = i then D else κ (e l).fst := ⟨_, rfl⟩
    obtain ⟨ν, hν⟩ : ∃ ν : Fin k → Fin k → ℝ, ν = fun l j => if l = i then 0 else lam * (e l).snd j := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g : Psp s AR Ab n → ℝ, g = fun p => (Matrix.of fun l j => (Λ j (dTn (F.Gn n) (Kt + F.emP n hs AR Ab p) (f l))).re + ν l j).det := ⟨_, rfl⟩
    have hgU : ∀ K : XR F.R →L[ℂ] XR F.R, (Matrix.of fun l j => (Λ j (dTn (F.Gn n) K (f l))).re + ν l j) = (frM (Acol (F.Gn n) Λ κ lam K) e).updateRow i fun j => (Λ j (dTn (F.Gn n) K D)).re := by
      intro K; ext l j
      rw [Matrix.of_apply, hf, hν]; dsimp only
      by_cases hl : l = i
      · subst hl; rw [Matrix.updateRow_self, ite_eq_left rfl, ite_eq_left rfl, add_zero]
      · rw [Matrix.updateRow_ne hl, ite_eq_right hl, ite_eq_right hl]
        erw [frM_entry]
        try rfl
    have hgs : DifferentiableAt ℝ g p := by
      have h0 : ∀ l j, ContDiffAt ℝ 2 (fun p => (Matrix.of fun l j => (Λ j (dTn (F.Gn n) (Kt + F.emP n hs AR Ab p) (f l))).re + ν l j) l j) p := by
        intro l j
        simp_rw [Matrix.of_apply]
        have h1 := dTn_smooth (G := F.Gn n) (F.emP_smooth hs n AR Ab Kt p) hsmall (f l)
        have h2 : ContDiff ℝ 2 (Complex.reCLM.comp ((Λ j).restrictScalars ℝ)) := ContinuousLinearMap.contDiff _
        exact (ContDiffAt.comp p h2.contDiffAt h1).add contDiffAt_const
      have h1 : ContDiffAt ℝ 2 g p := by
        rw [hg]; simp_rw [Matrix.det_apply]
        refine ContDiffAt.sum fun τ _ => ?_
        have h1 : ContDiffAt ℝ 2 (fun p => ∏ x, (Matrix.of fun l j => (Λ j (dTn (F.Gn n) (Kt + F.emP n hs AR Ab p) (f l))).re + ν l j) (τ x) x) p := contDiffAt_prod fun i _ => h0 _ _
        exact h1.const_smul _
      exact h1.differentiableAt (by norm_num)
    -- segments
    have hseg : ∀ (q : Psp s AR Ab n) (h : ℝ), ‖q‖ = 1 → 0 < h → h ≤ 1 → (∀ u ∈ Icc (0 : ℝ) h, p + u • q ∈ Bset n AR Ab Rv Rx RY) → |deriv (fun u : ℝ => g (p + u • q)) 0| ≤ K * h⁻¹ := by
      intro q h hq h0 h1 hin
      obtain ⟨h', hh'⟩ : ∃ h', h' = h / N := ⟨_, rfl⟩
      have hN0 : 0 < N := by linarith
      have h'0 : 0 < h' := by rw [hh']; positivity
      have h'h : h' ≤ h := by rw [hh']; exact div_le_self h0.le hN1
      have hin' : ∀ u ∈ Icc (0 : ℝ) h', p + u • q ∈ Bset n AR Ab Rv Rx RY := fun u hu => hin u ⟨hu.1, hu.2.trans h'h⟩
      have hVu : ∀ u ∈ Icc (0 : ℝ) h', Vs ≤ 4 * V (p + u • q) := by
        intro u hu
        have a1 := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := fun u : ℝ => V (p + u • q)) (C := C₁ * (n : ℝ) ^ 40 * h⁻¹ * Vs) (s := Icc (0 : ℝ) h) (x := 0) (y := u)
          (fun x hx => (segV p q h hq h0 h1 hin x hx).1) (fun x hx => (segV p q h hq h0 h1 hin x hx).2) (convex_Icc _ _) ⟨le_rfl, h0.le⟩ ⟨hu.1, hu.2.trans h'h⟩
        have a2 : ‖u - 0‖ ≤ h' := by rw [sub_zero, Real.norm_of_nonneg hu.1]; exact hu.2
        have a3 : C₁ * (n : ℝ) ^ 40 * h⁻¹ * Vs * h' = Vs / 4 := by rw [hh', hN]; field_simp
        have a4 : ‖V (p + u • q) - V (p + (0 : ℝ) • q)‖ ≤ Vs / 4 := by
          rw [← a3]; refine a1.trans ?_
          have : 0 ≤ C₁ * (n : ℝ) ^ 40 * h⁻¹ * Vs := by positivity
          gcongr
        rw [show p + (0 : ℝ) • q = p by rw [show (0 : ℝ) • q = 0 from zero_smul ℝ q, add_zero], Real.norm_eq_abs] at a4
        have := (abs_le.mp a4).1
        linarith
      have hgb : ∀ u ∈ Icc (0 : ℝ) h', |g (p + u • q)| ≤ mm := by
        intro u hu
        rw [hg]; dsimp only; rw [hgU]
        refine (row_sub _ he i _ hB0.le (hdual' _ (hin' u hu) (hVu u hu))).trans ?_
        rw [hmm]
        have := hle _ (hin' u hu)
        rw [hV'] at this
        exact mul_le_mul_of_nonneg_left this hB0.le
      obtain ⟨-, -, k1, -⟩ := H₂ n (((le_max_right _ _).trans (le_max_left _ _)).trans hn) k hk M hM AR Ab Kt Rv Rx RY hsm f ν (fun l => by
          rw [hf]; dsimp only
          by_cases hl : l = i
          · rw [ite_eq_left hl]; linarith
          · rw [ite_eq_right hl]
            have a3 : ‖(e l).fst‖ ≤ 1 := (fst_le (e l)).trans (he.1 l).le
            calc _ ≤ ‖κ‖ * ‖(e l).fst‖ := κ.le_opNorm _
              _ ≤ (Cs s + 1) * 1 := by gcongr
              _ ≤ _ := by linarith)
        (fun l j => by
          rw [hν]; dsimp only
          by_cases hl : l = i
          · rw [ite_eq_left hl, abs_zero]; exact zero_le_one
          · rw [ite_eq_right hl]
            have a1 : |(e l).snd j| ≤ 1 := (PiLp.norm_apply_le _ _).trans ((snd_le (e l)).trans (he.1 l).le)
            rw [abs_mul, abs_of_pos hl0]
            calc lam * |(e l).snd j| ≤ 1 * 1 := by gcongr
              _ = 1 := one_mul _)
        p q h' hq h'0 (h'h.trans h1) hin' (fun u : ℝ => g (p + u • q)) mm (by funext u; rw [hg, hΛ]) hmmL hgb 0 ⟨le_rfl, h'0.le⟩
      refine k1.trans ?_
      have e1 : h'⁻¹ = N * h⁻¹ := by rw [hh', inv_div, div_eq_mul_inv]
      have h3 : C₂ ≤ |C₂| + 1 := (le_abs_self _).trans (by linarith)
      have h4 : 0 < h⁻¹ := inv_pos.mpr h0
      rw [e1, hK]
      calc _ ≤ (|C₂| + 1) * (n : ℝ) ^ 40 * (N * h⁻¹) * mm := by gcongr
        _ = _ := by ring
    have s1 := slice hgs hK0 hseg ((ir (shell s AR) (Xsp s Ab n)).comp (il (shell s Ab) (SymF n))) (fun x => by rw [ContinuousLinearMap.comp_apply, ir_norm, il_norm]) hRx hRx1 (v := p.snd.fst) hp.2.1
      (fun w hw => ⟨by change ‖p.fst + (0 : shell s AR)‖ ≤ Rv; rw [add_zero]; exact hp.1, hw, by change ‖p.snd.snd + (0 : SymF n)‖ ≤ RY; rw [add_zero]; exact hp.2.2⟩) a
    have s2 := slice hgs hK0 hseg ((ir (shell s AR) (Xsp s Ab n)).comp (ir (shell s Ab) (SymF n))) (fun x => by rw [ContinuousLinearMap.comp_apply, ir_norm, ir_norm]) hRY hRY1 (v := p.snd.snd) hp.2.2
      (fun w hw => ⟨by change ‖p.fst + (0 : shell s AR)‖ ≤ Rv; rw [add_zero]; exact hp.1, by change ‖p.snd.fst + (0 : shell s Ab)‖ ≤ Rx; rw [add_zero]; exact hp.2.1, hw⟩) b
    simp only [ContinuousLinearMap.comp_apply] at s1 s2
    obtain ⟨q1, hq1⟩ : ∃ q1 : Psp s AR Ab n, q1 = ir (shell s AR) (Xsp s Ab n) (il (shell s Ab) (SymF n) a) := ⟨_, rfl⟩
    obtain ⟨q2, hq2⟩ : ∃ q2 : Psp s AR Ab n, q2 = ir (shell s AR) (Xsp s Ab n) (ir (shell s Ab) (SymF n) b) := ⟨_, rfl⟩
    rw [← hq1] at s1
    rw [← hq2] at s2
    have e1 : F.emP n hs AR Ab q1 = mulS hs F.R Ab a := by
      rw [hq1, emP_apply]
      change mulS hs F.R AR (0 : shell s AR) + (mulS hs F.R Ab a + (1 : ℝ) • F.hYh n (0 : SymF n)) = _
      rw [show mulS hs F.R AR (0 : shell s AR) = 0 from map_zero _, show F.hYh n (0 : SymF n) = 0 from map_zero _]
      module
    have e2 : F.emP n hs AR Ab q2 = F.hYh n b := by
      rw [hq2, emP_apply]
      change mulS hs F.R AR (0 : shell s AR) + (mulS hs F.R Ab (0 : shell s Ab) + (1 : ℝ) • F.hYh n b) = _
      rw [show mulS hs F.R AR (0 : shell s AR) = 0 from map_zero _, show mulS hs F.R Ab (0 : shell s Ab) = 0 from map_zero _]
      module
    have e3 : κ (e i).fst = F.emP n hs AR Ab (q1 + β • q2) := by
      rw [map_add, map_smul, e1, e2, hκ, kap_apply, ha, hb]
    have h1 := line_at hgs (q1 + β • q2)
    have h2 : (fun u : ℝ => g (p + u • (q1 + β • q2))) = fun τ : ℝ => ((frM (Acol (F.Gn n) Λ κ lam (Kt + F.emP n hs AR Ab p + τ • κ (e i).fst)) e).updateRow i
        fun j => (Λ j (dTn (F.Gn n) (Kt + F.emP n hs AR Ab p + τ • κ (e i).fst) D)).re).det := by
      funext τ
      rw [hg]; dsimp only
      rw [hgU, e3, map_add (F.emP n hs AR Ab) p, map_smul (F.emP n hs AR Ab) τ, add_assoc]
    rw [h2] at h1
    rw [hd.unique h1, map_add, map_smul, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hβ0]
    have t1 : 0 ≤ 2 * K / Rx := by positivity
    have t2 : 0 ≤ 2 * K / RY := by positivity
    have t3 : 2 * K / Rx * ‖a‖ ≤ 2 * K / Rx := mul_le_of_le_one_right t1 han
    have t4 : 2 * K / RY * ‖b‖ ≤ 2 * K / RY := mul_le_of_le_one_right t2 hbn
    exact add_le_add (s1.trans t3) (mul_le_mul_of_nonneg_left (s2.trans t4) hβ0))
  refine main.trans ?_
  have hk' : (k : ℝ) ≤ 2 * (n : ℝ) ^ 4 := by exact_mod_cast hk
  have hx : 0 < Rx⁻¹ := inv_pos.mpr hRx
  have hy : 0 < RY⁻¹ := inv_pos.mpr hRY
  calc (k : ℝ) * (2 * K / Rx + β * (2 * K / RY)) = k * (2 * K * (Rx⁻¹ + β * RY⁻¹)) := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    _ ≤ (2 * (n : ℝ) ^ 4) * (2 * K * (Rx⁻¹ + β * RY⁻¹)) := by gcongr
    _ = _ := by rw [hK, hN, hmm]; ring

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.x_deriv
#print axioms PaperVerify.IM8.FM.dir_bd
