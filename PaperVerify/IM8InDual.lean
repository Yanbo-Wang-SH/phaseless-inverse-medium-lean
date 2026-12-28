import PaperVerify.IM8InBridge

/-!
# lem:inner, Step 1: the dual norm

`‖𝒜c‖ = 1` ⇒ the dual norm of `x′ ↦ ∫x′·U_bPU_bᵗ` is `≤ 2` (`P = 𝖲Re(ZC₀Zᵗ)𝖲ᵗ`, and `U_b` is the field of the
inner model at `Kin K_b`).
-/

open MeasureTheory Metric Set Matrix Filter Topology

namespace PaperVerify.IM8
namespace FM
variable {F : FM} {n : ℕ} {K Kb : XR F.R →L[ℂ] XR F.R}

/-- `Λ_M(dT[f]) = Σ_{cd}(ZMZᵗ)_{cd}(U_c, fU_d)`. -/
theorem LamM_dT_U (hKs : ∀ f g, pair (muR F.R) (K f) g = pair (muR F.R) f (K g)) (hK : F.CG * ‖K‖ ≤ 1 / 2) {M : Matrix (WI n) (WI n) ℂ} (hM : Mᵀ = M) (f : XR F.R →L[ℂ] XR F.R) :
    F.LamM n M (dTn (F.Gn n) K f) = ∑ c, ∑ d, (ZM F n K * M * (ZM F n K)ᵀ) c d * pair (muR F.R) (F.Uc n K c) (f (F.Uc n K d)) := by
  have h1 : ∀ a b, inner ℂ (F.h n b) (dTn (F.Gn n) K f (F.h n a)) = pair (muR F.R) (F.Psi n K b) (f (F.Psi n K a)) := by
    intro a b
    have e1 : dTn (F.Gn n) K f (F.h n a) = ivO (K.comp (F.Gn n)) (f (F.Psi n K a)) := rfl
    have e3 : ∀ g, inner ℂ (F.h n b) g = pair (muR F.R) (F.h n b) g := fun g => (F.hp_inner n b g).symm
    rw [e1, e3, pair_symm, KG_transp hKs hK, pair_symm]; rfl
  have h2 : ∀ a b, pair (muR F.R) (F.Psi n K b) (f (F.Psi n K a)) = ∑ c, ∑ d, ZM F n K c b * ZM F n K d a * pair (muR F.R) (F.Uc n K c) (f (F.Uc n K d)) := by
    intro a b
    rw [Psi_UZ hK b, Psi_UZ hK a]
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [LamM_apply]
  simp_rw [h1, h2, tri_apply, Finset.mul_sum, Finset.sum_mul]
  -- interchange of the order
  have sw : ∀ g : WI n → WI n → WI n → WI n → ℂ, ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ c, ∑ d, ∑ b, ∑ a, g a b c d := by
    intro g
    have t1 : ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ x : (WI n × WI n) × (WI n × WI n), g x.1.1 x.1.2 x.2.1 x.2.2 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [Fintype.sum_prod_type]
    have t2 : ∑ c, ∑ d, ∑ b, ∑ a, g a b c d = ∑ x : (WI n × WI n) × (WI n × WI n), g x.2.2 x.2.1 x.1.1 x.1.2 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [Fintype.sum_prod_type]
    rw [t1, t2]
    exact Fintype.sum_equiv ((Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))) _ _ fun x => rfl
  rw [sw]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  have : M a b = M b a := by have := congrFun (congrFun hM b) a; rwa [Matrix.transpose_apply] at this
  rw [this]; ring

theorem ZM_bd (hK : F.CG * ‖K‖ ≤ 1 / 2) (c b : WI n) : ‖ZM F n K c b‖ ≤ 2 + F.CG⁻¹ * F.CW := by
  have hCG := F.CG_pos
  have hCW := F.CW_nonneg
  rw [ZM, Matrix.of_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs <;> simp
  · rw [norm_mul]
    have h1 : ‖F.iO n c‖ ≤ F.CW := by simp only [iO, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]; exact F.Om_abs _
    have h2 : ‖F.hp n c (K (F.Psi n K b))‖ ≤ F.CG⁻¹ := by
      refine (F.hp_le n c _).trans ((K.le_opNorm _).trans ?_)
      calc _ ≤ (2 * F.CG)⁻¹ * 2 := by have := K_le hK; have := Psi_norm hK (n := n) b; gcongr
        _ = _ := by field_simp
    calc _ ≤ F.CW * F.CG⁻¹ := by gcongr
      _ = _ := mul_comm _ _

/-- Multiplication operator supported in `B_b`. -/
theorem pair_mul_in {s : ℝ} (hs : 3 / 2 < s) (hn : 8 ≤ n) (x : shell s (shA F.b n)) (p q : XR F.R) :
    pair (muR F.R) p (mulS hs F.R _ x q) = pair (muR F.b) (rs F.hbR p) (mulS hs F.b _ x (rs F.hbR q)) := by
  have hb := F.hb
  have hz : ∀ z ∉ ball (0 : E3) F.b, iF x.1 z = 0 := by
    intro z hz
    refine x.2.2 z fun hA => hz ?_
    rw [mem_ball_zero_iff]
    have h3 : |‖z‖ - F.b * (1 - 2 / n)| ≤ F.b / n := hA
    have h4 := (abs_le.mp h3).2
    have h5 : F.b * (1 - 2 / (n : ℝ)) + F.b / n = F.b - F.b / n := by ring
    have h6 : 0 < F.b / (n : ℝ) := by
      have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      positivity
    linarith
  rw [pair_apply, pair_apply]
  have e : ∫ z, (rs F.hbR p : E3 → ℂ) z * (mulS hs F.b (shA F.b n) x (rs F.hbR q) : E3 → ℂ) z ∂(muR F.b) =
      ∫ z, (ball (0 : E3) F.b).indicator (fun z => (rs F.hbR p : E3 → ℂ) z * (mulS hs F.b (shA F.b n) x (rs F.hbR q) : E3 → ℂ) z) z ∂(muR F.R) := by
    rw [integral_indicator measurableSet_ball, muR_restr F.hbR]
  rw [e]
  refine integral_congr_ae ?_
  filter_upwards [mulS_ae hs F.R _ x q, up_ae F.hbR (mulS_ae hs F.b _ x (rs F.hbR q)), up_ae F.hbR (rs_ae F.hbR p), up_ae F.hbR (rs_ae F.hbR q)] with z a1 a2 a3 a4
  rw [a1]
  by_cases h : z ∈ ball (0 : E3) F.b
  · rw [indicator_of_mem h, a2 h, a3 h, a4 h]
  · rw [indicator_of_notMem h, hz z h]; ring

theorem pow_exp_small (C : ℝ) (m : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, C * (n : ℝ) ^ m * ((1 / 4 : ℝ) ^ n * Real.exp n) ≤ 1 := by
  have hq : (0 : ℝ) < 1 / 4 * Real.exp 1 ∧ 1 / 4 * Real.exp 1 < 1 := ⟨by positivity, by have := Real.exp_one_lt_d9; linarith⟩
  have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one m (r := 1 / 4 * Real.exp 1) (by rw [abs_of_pos hq.1]; exact hq.2)
  have h2 := (h1.const_mul |C|).eventually (gt_mem_nhds (by rw [mul_zero]; exact zero_lt_one))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp h2
  refine ⟨n₀, fun n hn => ?_⟩
  have h3 := hn₀ n hn
  have e : (1 / 4 : ℝ) ^ n * Real.exp n = (1 / 4 * Real.exp 1) ^ n := by rw [mul_pow, ← Real.exp_nat_mul, mul_one]
  rw [e]
  have h4 : 0 ≤ (n : ℝ) ^ m * (1 / 4 * Real.exp 1) ^ n := by positivity
  calc _ = C * ((n : ℝ) ^ m * (1 / 4 * Real.exp 1) ^ n) := by ring
    _ ≤ |C| * ((n : ℝ) ^ m * (1 / 4 * Real.exp 1) ^ n) := by gcongr; exact le_abs_self C
    _ ≤ 1 := h3.le

set_option maxHeartbeats 1000000 in
/-- **The dual norm**. -/
theorem in_dual (F : FM) (hbR : F.b ≤ F.R / 100) {s : ℝ} (hs : 3 / 2 < s) {CM c₀ : ℝ} (hCM : 0 ≤ CM) (hc4 : c₀ ≤ 4) :
    ∃ n₀ : ℕ, 8 ≤ n₀ ∧ ∀ (rc : ℝ) (h0 : 0 < rc) (h1 : rc ≤ F.b), rc ≤ F.b / 100 → ∀ n ≥ n₀, ∀ k ≤ 2 * n ^ 4,
    ∀ (M : Fin k → Matrix (WI n) (WI n) ℂ), (∀ j, (M j)ᵀ = M j) → (∀ j a b, ‖M j a b‖ ≤ CM) → ∀ (β lam : ℝ), lam = Real.exp (-(c₀ * n / 4)) →
      ∀ c : Fin k → ℝ, ∀ K Kb : XR F.R →L[ℂ] XR F.R,
      ‖∑ j, c j • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β (shA F.b n)) lam K j‖ = 1 → KB F Kb → F.CG * ‖K‖ ≤ 1 / 2 →
      (∀ p q, pair (muR F.R) (K p) q = pair (muR F.R) p (K q)) → (∀ f, K (star f) = star (K f)) → OutK (K - Kb) → (F.inn rc h0 h1).CG * ‖F.Kin Kb‖ ≤ 1 / 2 →
      ∀ Kc : XR F.b →L[ℂ] XR F.b, KB (F.inn rc h0 h1) Kc → ∀ x : shell s (shA F.b n), |∫ z, (iF x.1 z).re * ((fun a => (F.inn rc h0 h1).TT n (l0 := 0) (F.Kin Kb) Kc z (Sum.inl a)) ⬝ᵥ
        ((SM F n K Kb * reM (ZM F n K * (∑ j, (c j : ℂ) • M j) * (ZM F n K)ᵀ) * (SM F n K Kb)ᵀ) *ᵥ
          fun a => (F.inn rc h0 h1).TT n (l0 := 0) (F.Kin Kb) Kc z (Sum.inl a)))| ≤ 2 * ‖x‖ := by
  haveI := F.XR_nontrivial
  classical
  obtain ⟨C, hC, HU⟩ := U_inner (F := F) hbR
  have hCG := F.CG_pos
  have hCW := F.CW_nonneg
  have hCs := Cs_nonneg s
  obtain ⟨CZ, hCZ⟩ : ∃ CZ, CZ = 2 + F.CG⁻¹ * F.CW := ⟨_, rfl⟩
  have hCZ0 : 0 ≤ CZ := by rw [hCZ]; positivity
  obtain ⟨n₁, H₁⟩ := pow_exp_small (16 ^ 4 * CZ ^ 2 * (2 * CM) * (C * Cs s * (4 + C))) 20
  refine ⟨max n₁ 8, le_max_right _ _, fun rc h0 h1 h100 n hn k hk M hMs hM β lam hlam c K Kb hcn hKb hK hKs hKr hO hK' Kc hKc x => ?_⟩
  have hn8 : 8 ≤ n := (le_max_right _ _).trans hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hl0 : 0 < lam := by rw [hlam]; exact Real.exp_pos _
  obtain ⟨S, hS⟩ : ∃ S, S = SM F n K Kb := ⟨_, rfl⟩
  obtain ⟨A0, hA0⟩ : ∃ A0, A0 = ZM F n K * (∑ j, (c j : ℂ) • M j) * (ZM F n K)ᵀ := ⟨_, rfl⟩
  rw [← hS, ← hA0]
  obtain ⟨Ui, hUi⟩ : ∃ Ui, Ui = (F.inn rc h0 h1).Uc n (F.Kin Kb) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = mulS hs F.b _ x := ⟨_, rfl⟩
  have hDn : ‖D‖ ≤ Cs s * ‖x‖ := by rw [hD]; exact (mulS hs F.b _).le_of_opNorm_le (mulS_norm hs F.b _) x
  -- coefficients
  have hcb : ∀ j, |c j| ≤ lam⁻¹ := by
    intro j
    have h1 : (∑ i, c i • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β (shA F.b n)) lam K i).snd j = lam * c j := by
      have : ∀ y : Fin k → EE (Xsp s (shA F.b n) n) k, (∑ i, y i).snd j = ∑ i, (y i).snd j := fun y => by
        have := map_sum (WithLp.sndL 2 ℝ (Xsp s (shA F.b n) n) (EuclideanSpace ℝ (Fin k))) y Finset.univ
        have h2 : (∑ i, y i).snd = ∑ i, (y i).snd := this
        rw [h2]; simp
      rw [this, Finset.sum_eq_single j (fun i _ hi => by
        change c i * (Acol _ _ _ _ _ i).snd j = 0; erw [Acol_snd, ite_eq_right hi.symm, mul_zero]) (by simp)]
      change c j * (Acol _ _ _ _ _ j).snd j = _
      erw [Acol_snd, ite_eq_left rfl]; ring
    have h2 := (PiLp.norm_apply_le (∑ i, c i • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β (shA F.b n)) lam K i).snd j).trans (snd_le _)
    rw [h1, hcn, Real.norm_eq_abs, abs_mul, abs_of_pos hl0] at h2
    rw [← one_div, le_div_iff₀ hl0]; linarith
  have hcard := card_WI (n := n) (by omega)
  have hA0b : ∀ a b, ‖A0 a b‖ ≤ (16 * (n : ℝ) ^ 4) ^ 2 * (CZ * (k * (lam⁻¹ * CM)) * CZ) := by
    intro a b
    rw [hA0]
    refine (tri_bd (A := CZ) (B := k * (lam⁻¹ * CM)) (C := CZ) (fun a b => by rw [hCZ]; exact ZM_bd hK a b) (fun a b => ?_) (fun a b => by rw [hCZ]; exact ZM_bd hK a b) hCZ0 (by positivity) a b).trans
      (by gcongr)
    rw [Matrix.sum_apply]
    calc _ ≤ ∑ _j : Fin k, lam⁻¹ * CM := norm_sum_le_of_le _ fun j _ => by
          rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real]
          exact mul_le_mul (hcb j) (hM j a b) (norm_nonneg _) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- `c·D_xF[x]`
  have hdx : |∑ j, c j * (F.LamM n (M j) (dTn (F.Gn n) K (mulS hs F.R _ x))).re| ≤ ‖x‖ := by
    obtain ⟨e, he⟩ : ∃ e : EE (Xsp s (shA F.b n) n) k, e = WithLp.toLp 2 (WithLp.toLp 2 (x, 0), 0) := ⟨_, rfl⟩
    have hen : ‖e‖ = ‖x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      have a1 : e.fst = WithLp.toLp 2 (x, 0) := by rw [he] <;> rfl
      have a2 : e.snd = 0 := by rw [he] <;> rfl
      rw [WithLp.prod_norm_sq_eq_of_L2, a1, a2, WithLp.prod_norm_sq_eq_of_L2]; simp
    have h1 : inner ℝ (∑ j, c j • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β (shA F.b n)) lam K j) e =
        ∑ j, c j * (F.LamM n (M j) (dTn (F.Gn n) K (mulS hs F.R _ x))).re := by
      rw [sum_inner]; refine Finset.sum_congr rfl fun j _ => ?_
      first
        | erw [real_inner_smul_left, Acol_inner]
        | (refine (real_inner_smul_left (Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β (shA F.b n)) lam K j) e (c j)).trans ?_; refine (congrArg (fun r => c j * r) (Acol_inner (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β (shA F.b n)) lam K j e)).trans ?_)
      have a1 : F.kap n hs β (shA F.b n) e.fst = mulS hs F.R _ x := by
        erw [he, kap_apply]; change mulS hs F.R _ x + β • F.hYh n 0 = _; rw [map_zero]; convert add_zero (mulS hs F.R _ x) using 2; first | (ext f : 1; simp) | (ext1 f; rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, smul_zero]; rfl) | rfl
      have a2 : e.snd j = 0 := by rw [he]; rfl
      erw [a1, a2, mul_zero, add_zero]
    rw [← h1]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hcn, one_mul, hen]
  -- replace by `U`
  have hrealD : ∀ f, D (star f) = star (D f) := fun f => by
    rw [hD]; apply Lp.ext
    filter_upwards [mulS_ae hs F.b _ x (star f), star_ae (mulS hs F.b _ x f), mulS_ae hs F.b _ x f, star_ae f] with z a1 a2 a3 a4
    have : (starRingEnd ℂ) (iF x.1 z) = iF x.1 z := Complex.conj_eq_iff_im.mpr (x.2.1 z)
    rw [a1, a2, a3, a4, map_mul, this]
  obtain ⟨uu, huu⟩ : ∃ uu : WI n → XR F.b, uu = fun c => rs F.hbR (F.Uc n K c) := ⟨_, rfl⟩
  have hus : ∀ c, star (uu c) = uu c := fun c => by rw [huu]; dsimp only; rw [← rs_star, Uc_star hK hKr]
  obtain ⟨B, hB⟩ : ∃ B : WI n → WI n → ℝ, B = fun c d => (pair (muR F.b) (uu c) (D (uu d))).re := ⟨_, rfl⟩
  have hBr : ∀ c d, (B c d : ℂ) = pair (muR F.b) (uu c) (D (uu d)) := fun c d => by
    rw [hB]; exact pair_real (hus c) (by rw [← hrealD, hus])
  have hdx2 : ∑ j, c j * (F.LamM n (M j) (dTn (F.Gn n) K (mulS hs F.R _ x))).re = ∑ a, ∑ b, reM A0 a b * B a b := by
    have h1 : ∑ j, (c j : ℂ) * F.LamM n (M j) (dTn (F.Gn n) K (mulS hs F.R _ x)) = ∑ a, ∑ b, A0 a b * (B a b : ℂ) := by
      have h2 : ∀ j, F.LamM n (M j) (dTn (F.Gn n) K (mulS hs F.R _ x)) = ∑ a, ∑ b, (ZM F n K * M j * (ZM F n K)ᵀ) a b * (B a b : ℂ) := fun j => by
        rw [LamM_dT_U hKs hK (hMs j)]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hBr, pair_mul_in hs hn8, huu, hD]
      simp_rw [h2, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [hA0, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_assoc] <;> ring
    have h3 := congrArg Complex.re h1
    rw [Complex.re_sum, Complex.re_sum] at h3
    simp only [Complex.re_ofReal_mul] at h3
    rw [h3]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.re_sum]; exact Finset.sum_congr rfl fun b _ => Complex.re_mul_ofReal _ _
  -- `U ≈ U_b𝖲`
  obtain ⟨vv, hvv⟩ : ∃ vv : WI n → XR F.b, vv = fun c => ∑ a, (S a c : ℂ) • Ui a := ⟨_, rfl⟩
  have huv : ∀ c, ‖uu c - vv c‖ ≤ C * (1 / 4) ^ n := fun c => by
    rw [huu, hvv, hS, hUi]; exact HU rc h0 h1 n K Kb hKb hK hKr hO hK' c
  have hq : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have huun : ∀ c, ‖uu c‖ ≤ 2 := fun c => by rw [huu]; exact (rs_norm _ _).trans (Uc_norm hK c)
  have hvvn : ∀ c, ‖vv c‖ ≤ 2 + C := fun c => by
    have h1 := norm_sub_le (uu c) (uu c - vv c)
    rw [sub_sub_cancel] at h1
    have h2 := huv c; have h3 := huun c
    have : C * (1 / 4) ^ n ≤ C * 1 := by gcongr
    linarith
  obtain ⟨T, hT⟩ : ∃ T : E3 → WI n → ℝ, T = fun z a => (F.inn rc h0 h1).TT n (l0 := 0) (F.Kin Kb) Kc z (Sum.inl a) := ⟨_, rfl⟩
  have hTi : ∀ a b, pair (muR F.b) (Ui a) (D (Ui b)) = ((∫ z, (iF x.1 z).re * (T z a * T z b) : ℝ) : ℂ) := by
    intro a b
    have e1 : ∀ a, (Ui a : E3 → ℂ) =ᵐ[muR (F.inn rc h0 h1).R] fun z => (T z a : ℂ) := fun a => by
      have := Uc_ae (F := F.inn rc h0 h1) (K := F.Kin Kb) hK' a
      rw [hUi]
      filter_upwards [this] with z hz
      rw [hz, hT, Ut_real' (F := F.inn rc h0 h1) hK' (Kin_real hKb) a]
    have e2 := pair_mulS (F := F.inn rc h0 h1) (n := n) hs hn8 x (e1 a) (e1 b)
    rw [hD]
    refine e2.trans ?_
    rw [← integral_complex_ofReal]; congr 1; funext z; push_cast; ring
  have i1 : ∀ a b, Integrable fun z => (iF x.1 z).re * (T z a * T z b) := by
    intro a b
    have h2 := gij_Bg (F := F.inn rc h0 h1) (l0 := 0) (n := n) (K := F.Kin Kb) (Kb := Kc) h100 (by omega) hKc hK' (Sum.inl a) (Sum.inl b)
    refine (ell_int hs h2 x).congr (Filter.Eventually.of_forall fun z => ?_)
    beta_reduce
    by_cases hz : z ∈ Sc F.b
    · rw [gij, ite_eq_left (show z ∈ Sc (F.inn rc h0 h1).R from hz), hT]
    · have h3 : iF x.1 z = 0 := x.2.2 z fun hA => hz (shA_sub F.hb hn8 hA)
      rw [h3, Complex.zero_re, zero_mul, zero_mul]
  have hvvB : ∑ c, ∑ d, reM A0 c d * (pair (muR F.b) (vv c) (D (vv d))).re = ∫ z, (iF x.1 z).re * (T z ⬝ᵥ ((S * reM A0 * Sᵀ) *ᵥ T z)) := by
    have e1 : ∀ z, (iF x.1 z).re * (T z ⬝ᵥ ((S * reM A0 * Sᵀ) *ᵥ T z)) = ∑ a, ∑ b, (S * reM A0 * Sᵀ) a b * ((iF x.1 z).re * (T z a * T z b)) := fun z => by
      rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    simp_rw [e1]
    rw [integral_finsetSum Finset.univ fun a _ => integrable_finsetSum Finset.univ fun b _ => (i1 a b).const_mul ((S * reM A0 * Sᵀ) a b)]
    simp_rw [integral_finsetSum _ fun b _ => (i1 _ b).const_mul _, integral_const_mul]
    have e2 : ∀ c d, (pair (muR F.b) (vv c) (D (vv d))).re = ∑ a, ∑ b, S a c * S b d * ∫ z, (iF x.1 z).re * (T z a * T z b) := fun c d => by
      rw [hvv]; dsimp only
      simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, Complex.re_sum, hTi]
      refine Finset.sum_comm.trans ?_
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [Complex.re_ofReal_mul, Complex.ofReal_re]; ring
    simp_rw [e2, tri_apply, Finset.mul_sum, Finset.sum_mul]
    have sw : ∀ g : WI n → WI n → WI n → WI n → ℝ, ∑ c, ∑ d, ∑ a, ∑ b, g c d a b = ∑ a, ∑ b, ∑ c, ∑ d, g c d a b := by
      intro g
      have t1 : ∑ c, ∑ d, ∑ a, ∑ b, g c d a b = ∑ x : (WI n × WI n) × (WI n × WI n), g x.1.1 x.1.2 x.2.1 x.2.2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [Fintype.sum_prod_type]
      have t2 : ∑ a, ∑ b, ∑ c, ∑ d, g c d a b = ∑ x : (WI n × WI n) × (WI n × WI n), g x.2.1 x.2.2 x.1.1 x.1.2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [Fintype.sum_prod_type]
      rw [t1, t2]
      exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun x => rfl
    rw [sw]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  change |∫ z, (iF x.1 z).re * _| ≤ _
  have hgoal : ∀ z, (fun a => (F.inn rc h0 h1).TT n (l0 := 0) (F.Kin Kb) Kc z (Sum.inl a)) = T z := fun z => by rw [hT]
  simp_rw [hgoal]
  rw [← hvvB]
  have hd1 : ∀ a b, |(pair (muR F.b) (vv a) (D (vv b))).re - B a b| ≤ C * (1 / 4) ^ n * (Cs s * ‖x‖) * (4 + C) := by
    intro a b
    have e1 : ((pair (muR F.b) (vv a) (D (vv b))).re - B a b : ℝ) = -((pair (muR F.b) (uu a - vv a) (D (uu b)) + pair (muR F.b) (vv a) (D (uu b - vv b))).re) := by
      rw [hB]; dsimp only
      rw [map_sub, map_sub, map_sub, ContinuousLinearMap.sub_apply]
      simp only [Complex.add_re, Complex.sub_re]; ring
    rw [e1, abs_neg]
    refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    have k1 : ‖pair (muR F.b) (uu a - vv a) (D (uu b))‖ ≤ (C * (1 / 4) ^ n) * ((Cs s * ‖x‖) * 2) :=
      (pair_le _ _ _).trans (mul_le_mul (huv a) ((D.le_opNorm _).trans (mul_le_mul hDn (huun b) (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity))
    have k2 : ‖pair (muR F.b) (vv a) (D (uu b - vv b))‖ ≤ (2 + C) * ((Cs s * ‖x‖) * (C * (1 / 4) ^ n)) :=
      (pair_le _ _ _).trans (mul_le_mul (hvvn a) ((D.le_opNorm _).trans (mul_le_mul hDn (huv b) (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity))
    calc _ ≤ (C * (1 / 4) ^ n) * ((Cs s * ‖x‖) * 2) + (2 + C) * ((Cs s * ‖x‖) * (C * (1 / 4) ^ n)) := add_le_add k1 k2
      _ = _ := by ring
  obtain ⟨Ab, hAb⟩ : ∃ Ab, Ab = (16 * (n : ℝ) ^ 4) ^ 2 * (CZ * (k * (lam⁻¹ * CM)) * CZ) := ⟨_, rfl⟩
  have hAb0 : 0 ≤ Ab := by rw [hAb]; positivity
  have hdiff : |∑ a, ∑ b, reM A0 a b * (pair (muR F.b) (vv a) (D (vv b))).re - ∑ a, ∑ b, reM A0 a b * B a b| ≤ ‖x‖ := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ _a : WI n, ∑ _b : WI n, Ab * (C * (1 / 4) ^ n * (Cs s * ‖x‖) * (4 + C)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by
            rw [← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
            rw [← mul_sub, abs_mul]
            exact mul_le_mul ((Complex.abs_re_le_norm _).trans (by rw [hAb]; exact hA0b a b)) (hd1 a b) (abs_nonneg _) hAb0)
      _ = (Fintype.card (WI n) : ℝ) * (Fintype.card (WI n) : ℝ) * (Ab * (C * (1 / 4) ^ n * (Cs s * ‖x‖) * (4 + C))) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ (16 * (n : ℝ) ^ 4) * (16 * (n : ℝ) ^ 4) * (Ab * (C * (1 / 4) ^ n * (Cs s * ‖x‖) * (4 + C))) := by gcongr
      _ = 16 ^ 4 * CZ ^ 2 * CM * (C * Cs s * (4 + C)) * ((k : ℝ) * (n : ℝ) ^ 16 * ((1 / 4) ^ n * lam⁻¹)) * ‖x‖ := by rw [hAb]; ring
      _ ≤ 16 ^ 4 * CZ ^ 2 * CM * (C * Cs s * (4 + C)) * ((2 * (n : ℝ) ^ 4) * (n : ℝ) ^ 16 * ((1 / 4) ^ n * Real.exp n)) * ‖x‖ := by
          have h2 : (k : ℝ) ≤ 2 * (n : ℝ) ^ 4 := by exact_mod_cast hk
          have h3 : lam⁻¹ ≤ Real.exp n := by
            rw [hlam, ← Real.exp_neg, neg_neg]; apply Real.exp_le_exp.mpr; nlinarith
          gcongr
      _ = (16 ^ 4 * CZ ^ 2 * (2 * CM) * (C * Cs s * (4 + C)) * (n : ℝ) ^ 20 * ((1 / 4) ^ n * Real.exp n)) * ‖x‖ := by ring
      _ ≤ 1 * ‖x‖ := by gcongr; exact H₁ n ((le_max_left _ _).trans hn)
      _ = _ := one_mul _
  rw [hdx2] at hdx
  have := abs_add_le (∑ a, ∑ b, reM A0 a b * (pair (muR F.b) (vv a) (D (vv b))).re - ∑ a, ∑ b, reM A0 a b * B a b) (∑ a, ∑ b, reM A0 a b * B a b)
  rw [sub_add_cancel] at this
  linarith

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.in_dual
