import PaperVerify.IM8CoTail
import PaperVerify.IM8InDual

/-!
# (dual) of lem:comp

* `bridge`: for a real operator `D` on `B_b`, `c·dF[D] = Σ P_ab (U_a, D U_b) + O(e^{-n/4}‖D‖)`, `‖c·𝖠‖ = 1`;
* **`comp_Y`**: `|c·D_YF[Y]| ≤ C n^8 Θ‖Y‖`;
* **`comp_t`**: `|c·∂_tF| ≤ C n^16 Θ 2^{-m}` (`2m < J`).
-/

open MeasureTheory Metric Set Matrix Filter Topology

namespace PaperVerify.IM8

theorem pow_exp_small' (C : ℝ) (m : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, C * (n : ℝ) ^ m * ((1 / 4 : ℝ) ^ n * Real.exp n) ≤ Real.exp (-(n / 4)) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / 4 * Real.exp (5 / 4) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r < 1 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp (1 / 4) ≤ 4 / 3 := by
      have := Real.add_one_le_exp (-(1 / 4 : ℝ))
      rw [Real.exp_neg] at this
      have h3 := Real.exp_pos (1 / 4 : ℝ)
      have h4 : (3 / 4 : ℝ) * Real.exp (1 / 4) ≤ 1 := by
        calc _ ≤ (Real.exp (1 / 4))⁻¹ * Real.exp (1 / 4) := by gcongr; linarith
          _ = 1 := inv_mul_cancel₀ h3.ne'
      linarith
    have h5 : Real.exp (5 / 4) = Real.exp 1 * Real.exp (1 / 4) := by rw [← Real.exp_add]; norm_num
    have h6 := Real.exp_pos (1 : ℝ)
    rw [hr, h5]; nlinarith
  have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one m (r := r) (by rw [abs_of_pos hr0]; exact hr1)
  have h2 := (h1.const_mul |C|).eventually (gt_mem_nhds (by rw [mul_zero]; exact zero_lt_one))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp h2
  refine ⟨n₀, fun n hn => ?_⟩
  have h3 := hn₀ n hn
  have e : (1 / 4 : ℝ) ^ n * Real.exp n = r ^ n * Real.exp (-(n / 4)) := by
    rw [hr, mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [e]
  have h4 : 0 ≤ (n : ℝ) ^ m * r ^ n := by positivity
  have h5 : C * ((n : ℝ) ^ m * r ^ n) ≤ 1 := (mul_le_mul_of_nonneg_right (le_abs_self C) h4).trans h3.le
  calc _ = C * ((n : ℝ) ^ m * r ^ n) * Real.exp (-(n / 4)) := by ring
    _ ≤ 1 * Real.exp (-(n / 4)) := by gcongr
    _ = _ := one_mul _

namespace FM
variable {F : FM} {n : ℕ} {K Kb : XR F.R →L[ℂ] XR F.R}

theorem hYh_ap (Y : SymF n) (f : XR F.R) : F.hYh n Y f = ∑ i, (∑ j, (Y.1 (i, j) : ℂ) * pair (muR F.R) (F.hb' n j) f) • F.hb' n i := by
  change cong (F.hb_on n) (mCLM fun p => Y.1 p) f = _
  rw [cong_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mCLM_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  change inner ℂ (F.hb' n j) f = _
  rw [pair_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [star_ae (F.hb' n j)] with x h
  rw [hb_star] at h
  rw [RCLike.inner_apply, mul_comm]; congr 1; exact h.symm

theorem hYh_SRS (Y : SymF n) : SRS F.b (F.hYh n Y) := by
  refine ⟨fun f g => ?_, fun f => ?_, fun f => ?_⟩
  · rw [hYh_ap, hYh_ap, map_sum, map_sum, ContinuousLinearMap.sum_apply]
    simp_rw [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : Y.1 (j, i) = Y.1 (i, j) := Y.2 j i
    rw [this, pair_symm _ f (F.hb' n i)]; ring
  · rw [hYh_ap, hYh_ap, lstar_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lstar_smul, hb_star]; congr 1
    first | rw [lstar_sum] | rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := pair_star (F.hb' n j) f
    rw [hb_star] at h
    first | rw [h, star_mul'] | rw [h, map_mul]
    congr 1 <;> exact (Complex.conj_ofReal _).symm
  · rw [hYh_ap]; exact SupB.sum _ fun i => (hv_supB _ _ _ _).smul _

/-- An operator supported in `B_b` is determined by its restriction to `B_b`. -/
theorem SRS_ext {T : XR F.R →L[ℂ] XR F.R} (hT : SRS F.b T) (f : XR F.R) : T f = exz F.hbR (F.Kin T (rs F.hbR f)) := by
  have h0 : F.b ≤ F.R := F.hbR
  have h1 : T f = T (exz F.hbR (rs F.hbR f)) := by
    rw [← sub_eq_zero, ← map_sub]
    refine pair_zero fun g => ?_
    rw [hT.sym, ← ex_rs F.hbR (hT.sup g), pair_symm, pair_ex, map_sub, rs_ex, sub_self, map_zero]
  rw [h1]
  exact (ex_rs F.hbR (hT.sup _)).symm

theorem Kin_star {T : XR F.R →L[ℂ] XR F.R} (hT : SRS F.b T) (f : XR F.b) : F.Kin T (star f) = star (F.Kin T f) := by
  simp only [Kin, ContinuousLinearMap.comp_apply]; rw [ex_star, hT.real, rs_star]

/-- `dF` along `exz D rs`. -/
theorem lift_pair (D : XR F.b →L[ℂ] XR F.b) (p q : XR F.R) :
    pair (muR F.R) p ((exz F.hbR).comp (D.comp (rs F.hbR)) q) = pair (muR F.b) (rs F.hbR p) (D (rs F.hbR q)) := by
  rw [pair_symm, ContinuousLinearMap.comp_apply, pair_ex, pair_symm, ContinuousLinearMap.comp_apply]

theorem coef_bd {s : ℝ} (hs : 3 / 2 < s) {k : ℕ} (M : Fin k → Matrix (WI n) (WI n) ℂ) (Ab : Set E3) {β lam : ℝ} (hl0 : 0 < lam) (c : Fin k → ℝ)
    (hcn : ‖∑ j, c j • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam K j‖ = 1) (j : Fin k) : |c j| ≤ lam⁻¹ := by
  haveI := F.XR_nontrivial
  have h1 : (∑ i, c i • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam K i).snd j = lam * c j := by
    have : ∀ y : Fin k → EE (Xsp s Ab n) k, (∑ i, y i).snd j = ∑ i, (y i).snd j := fun y => by
      have := map_sum (WithLp.sndL 2 ℝ (Xsp s Ab n) (EuclideanSpace ℝ (Fin k))) y Finset.univ
      have h2 : (∑ i, y i).snd = ∑ i, (y i).snd := this
      rw [h2]; simp
    rw [this, Finset.sum_eq_single j (fun i _ hi => by
      change c i * (Acol _ _ _ _ _ i).snd j = 0; erw [Acol_snd, ite_eq_right hi.symm, mul_zero]) (by simp)]
    change c j * (Acol _ _ _ _ _ j).snd j = _
    erw [Acol_snd, ite_eq_left rfl]; ring
  have h2 := (PiLp.norm_apply_le (∑ i, c i • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam K i).snd j).trans (snd_le _)
  rw [h1, hcn, Real.norm_eq_abs, abs_mul, abs_of_pos hl0] at h2
  rw [← one_div, le_div_iff₀ hl0]; linarith

set_option maxHeartbeats 1000000 in
/-- **Passage to the interior model**. -/
theorem bridge (F : FM) (hbR : F.b ≤ F.R / 100) {s : ℝ} (hs : 3 / 2 < s) {CM c₀ : ℝ} (hCM : 0 ≤ CM) (hc4 : c₀ ≤ 4) :
    ∃ n₀ : ℕ, 8 ≤ n₀ ∧ ∀ (rc : ℝ) (h0 : 0 < rc) (h1 : rc ≤ F.b), ∀ n ≥ n₀, ∀ k ≤ 2 * n ^ 4,
    ∀ (M : Fin k → Matrix (WI n) (WI n) ℂ), (∀ j, (M j)ᵀ = M j) → (∀ j a b, ‖M j a b‖ ≤ CM) → ∀ (Ab : Set E3) (β lam : ℝ), lam = Real.exp (-(c₀ * n / 4)) →
      ∀ c : Fin k → ℝ, ∀ K Kb : XR F.R →L[ℂ] XR F.R,
      ‖∑ j, c j • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam K j‖ = 1 → KB F Kb → F.CG * ‖K‖ ≤ 1 / 2 →
      (∀ p q, pair (muR F.R) (K p) q = pair (muR F.R) p (K q)) → (∀ f, K (star f) = star (K f)) → OutK (K - Kb) → (F.inn rc h0 h1).CG * ‖F.Kin Kb‖ ≤ 1 / 2 →
      ∀ P : Matrix (WI n) (WI n) ℝ, P = SM F n K Kb * reM (ZM F n K * (∑ j, (c j : ℂ) • M j) * (ZM F n K)ᵀ) * (SM F n K Kb)ᵀ →
      ∀ D : XR F.b →L[ℂ] XR F.b, (∀ f, D (star f) = star (D f)) →
        |∑ j, c j * (F.LamM n (M j) (dTn (F.Gn n) K ((exz F.hbR).comp (D.comp (rs F.hbR))))).re -
          ∑ a, ∑ b, P a b * (pair (muR F.b) ((F.inn rc h0 h1).Uc n (F.Kin Kb) a) (D ((F.inn rc h0 h1).Uc n (F.Kin Kb) b))).re| ≤ Real.exp (-(n / 4)) * ‖D‖ := by
  classical
  obtain ⟨C, hC, HU⟩ := U_inner (F := F) hbR
  have hCG := F.CG_pos
  have hCW := F.CW_nonneg
  obtain ⟨CZ, hCZ⟩ : ∃ CZ, CZ = 2 + F.CG⁻¹ * F.CW := ⟨_, rfl⟩
  have hCZ0 : 0 ≤ CZ := by rw [hCZ]; positivity
  obtain ⟨n₁, H₁⟩ := pow_exp_small' (16 ^ 4 * CZ ^ 2 * (2 * CM) * (C * (4 + C))) 20
  refine ⟨max n₁ 8, le_max_right _ _, fun rc h0 h1 n hn k hk M hMs hM Ab β lam hlam c K Kb hcn hKb hK hKs hKr hO hK' P hP D hrealD => ?_⟩
  have hn8 : 8 ≤ n := (le_max_right _ _).trans hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hl0 : 0 < lam := by rw [hlam]; exact Real.exp_pos _
  obtain ⟨S, hS⟩ : ∃ S, S = SM F n K Kb := ⟨_, rfl⟩
  obtain ⟨A0, hA0⟩ : ∃ A0, A0 = ZM F n K * (∑ j, (c j : ℂ) • M j) * (ZM F n K)ᵀ := ⟨_, rfl⟩
  rw [← hS, ← hA0] at hP
  obtain ⟨Ui, hUi⟩ : ∃ Ui, Ui = (F.inn rc h0 h1).Uc n (F.Kin Kb) := ⟨_, rfl⟩
  rw [← hUi]
  have hcb := coef_bd hs M Ab hl0 c hcn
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
  obtain ⟨uu, huu⟩ : ∃ uu : WI n → XR F.b, uu = fun c => rs F.hbR (F.Uc n K c) := ⟨_, rfl⟩
  have hus : ∀ c, star (uu c) = uu c := fun c => by rw [huu]; dsimp only; rw [← rs_star, Uc_star hK hKr]
  obtain ⟨B, hB⟩ : ∃ B : WI n → WI n → ℝ, B = fun c d => (pair (muR F.b) (uu c) (D (uu d))).re := ⟨_, rfl⟩
  have hBr : ∀ c d, (B c d : ℂ) = pair (muR F.b) (uu c) (D (uu d)) := fun c d => by
    rw [hB]; exact pair_real (hus c) (by rw [← hrealD, hus])
  have hdx2 : ∑ j, c j * (F.LamM n (M j) (dTn (F.Gn n) K ((exz F.hbR).comp (D.comp (rs F.hbR))))).re = ∑ a, ∑ b, reM A0 a b * B a b := by
    have h1 : ∑ j, (c j : ℂ) * F.LamM n (M j) (dTn (F.Gn n) K ((exz F.hbR).comp (D.comp (rs F.hbR)))) = ∑ a, ∑ b, A0 a b * (B a b : ℂ) := by
      have h2 : ∀ j, F.LamM n (M j) (dTn (F.Gn n) K ((exz F.hbR).comp (D.comp (rs F.hbR)))) = ∑ a, ∑ b, (ZM F n K * M j * (ZM F n K)ᵀ) a b * (B a b : ℂ) := fun j => by
        rw [LamM_dT_U hKs hK (hMs j)]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hBr, lift_pair, huu]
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
  have hvvB : ∑ c, ∑ d, reM A0 c d * (pair (muR F.b) (vv c) (D (vv d))).re = ∑ a, ∑ b, P a b * (pair (muR F.b) (Ui a) (D (Ui b))).re := by
    have e2 : ∀ c d, (pair (muR F.b) (vv c) (D (vv d))).re = ∑ a, ∑ b, S a c * S b d * (pair (muR F.b) (Ui a) (D (Ui b))).re := fun c d => by
      rw [hvv]; dsimp only
      simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, Complex.re_sum]
      first
        | ((conv_lhs => rw [Finset.sum_comm]); exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
            rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring)
        | (exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
            rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring)
    rw [hP]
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
  rw [hdx2, ← hvvB, abs_sub_comm]
  have hD0 := norm_nonneg D
  have hd1 : ∀ a b, |(pair (muR F.b) (vv a) (D (vv b))).re - B a b| ≤ C * (1 / 4) ^ n * ‖D‖ * (4 + C) := by
    intro a b
    have e1 : ((pair (muR F.b) (vv a) (D (vv b))).re - B a b : ℝ) = -((pair (muR F.b) (uu a - vv a) (D (uu b)) + pair (muR F.b) (vv a) (D (uu b - vv b))).re) := by
      rw [hB]; dsimp only
      rw [map_sub, map_sub, map_sub, ContinuousLinearMap.sub_apply]
      simp only [Complex.add_re, Complex.sub_re]; ring
    rw [e1, abs_neg]
    refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    have k1 : ‖pair (muR F.b) (uu a - vv a) (D (uu b))‖ ≤ (C * (1 / 4) ^ n) * (‖D‖ * 2) :=
      (pair_le _ _ _).trans (mul_le_mul (huv a) ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (huun b) hD0)) (norm_nonneg _) (by positivity))
    have k2 : ‖pair (muR F.b) (vv a) (D (uu b - vv b))‖ ≤ (2 + C) * (‖D‖ * (C * (1 / 4) ^ n)) :=
      (pair_le _ _ _).trans (mul_le_mul (hvvn a) ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (huv b) hD0)) (norm_nonneg _) (by positivity))
    calc _ ≤ (C * (1 / 4) ^ n) * (‖D‖ * 2) + (2 + C) * (‖D‖ * (C * (1 / 4) ^ n)) := add_le_add k1 k2
      _ = _ := by ring
  obtain ⟨Am, hAm⟩ : ∃ Am, Am = (16 * (n : ℝ) ^ 4) ^ 2 * (CZ * (k * (lam⁻¹ * CM)) * CZ) := ⟨_, rfl⟩
  have hAm0 : 0 ≤ Am := by rw [hAm]; positivity
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ _a : WI n, ∑ _b : WI n, Am * (C * (1 / 4) ^ n * ‖D‖ * (4 + C)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
          rw [← mul_sub, abs_mul]
          exact mul_le_mul ((Complex.abs_re_le_norm _).trans (by rw [hAm]; exact hA0b a b)) (hd1 a b) (abs_nonneg _) hAm0)
    _ = (Fintype.card (WI n) : ℝ) * (Fintype.card (WI n) : ℝ) * (Am * (C * (1 / 4) ^ n * ‖D‖ * (4 + C))) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ (16 * (n : ℝ) ^ 4) * (16 * (n : ℝ) ^ 4) * (Am * (C * (1 / 4) ^ n * ‖D‖ * (4 + C))) := by gcongr
    _ = 16 ^ 4 * CZ ^ 2 * CM * (C * (4 + C)) * ((k : ℝ) * (n : ℝ) ^ 16 * ((1 / 4) ^ n * lam⁻¹)) * ‖D‖ := by rw [hAm]; ring
    _ ≤ 16 ^ 4 * CZ ^ 2 * CM * (C * (4 + C)) * ((2 * (n : ℝ) ^ 4) * (n : ℝ) ^ 16 * ((1 / 4) ^ n * Real.exp n)) * ‖D‖ := by
        have h2 : (k : ℝ) ≤ 2 * (n : ℝ) ^ 4 := by exact_mod_cast hk
        have h3 : lam⁻¹ ≤ Real.exp n := by
          rw [hlam, ← Real.exp_neg, neg_neg]; apply Real.exp_le_exp.mpr; nlinarith
        gcongr
    _ = (16 ^ 4 * CZ ^ 2 * (2 * CM) * (C * (4 + C)) * (n : ℝ) ^ 20 * ((1 / 4) ^ n * Real.exp n)) * ‖D‖ := by ring
    _ ≤ _ := by gcongr; exact H₁ n ((le_max_left _ _).trans hn)

theorem P_ent {P : Matrix (WI n) (WI n) ℝ} {Θ : ℝ} (h : Real.sqrt (fs P) ≤ Θ) (a b : WI n) : |P a b| ≤ Θ := by
  refine le_trans ?_ h
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  calc P a b ^ 2 ≤ ∑ j, P a j ^ 2 := Finset.single_le_sum (f := fun j => P a j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ b)
    _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ j, P i j ^ 2) (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ a)

theorem P_sum (hn : 1 ≤ n) {P : Matrix (WI n) (WI n) ℝ} {Θ : ℝ} (h : Real.sqrt (fs P) ≤ Θ) {g : WI n → WI n → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hg : ∀ a b, |g a b| ≤ δ) :
    |∑ a, ∑ b, P a b * g a b| ≤ 256 * (n : ℝ) ^ 8 * (Θ * δ) := by
  have hΘ : 0 ≤ Θ := (Real.sqrt_nonneg _).trans h
  have hcard := card_WI (n := n) hn
  calc _ ≤ ∑ _a : WI n, ∑ _b : WI n, Θ * δ := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => by rw [abs_mul]; exact mul_le_mul (P_ent h a b) (hg a b) (abs_nonneg _) hΘ))
    _ = (Fintype.card (WI n) : ℝ) * (Fintype.card (WI n) : ℝ) * (Θ * δ) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ (16 * (n : ℝ) ^ 4) * (16 * (n : ℝ) ^ 4) * (Θ * δ) := by gcongr
    _ = _ := by ring

/-- **(dual)**: both formulas. -/
theorem comp_dual (F : FM) (hbR : F.b ≤ F.R / 100) {s : ℝ} (hs : 3 / 2 < s) (rc : ℝ) (h0 : 0 < rc) (h1 : rc ≤ F.b / 100) (h1' : rc ≤ F.b) {CM c₀ : ℝ} (hCM : 0 ≤ CM) (hc4 : c₀ ≤ 4) :
    ∃ (C : ℝ) (n₀ : ℕ), 1 ≤ C ∧ 8 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ k ≤ 2 * n ^ 4,
    ∀ (M : Fin k → Matrix (WI n) (WI n) ℂ), (∀ j, (M j)ᵀ = M j) → (∀ j a b, ‖M j a b‖ ≤ CM) → ∀ (Ab : Set E3) (β lam : ℝ), lam = Real.exp (-(c₀ * n / 4)) →
      ∀ c : Fin k → ℝ, ∀ K Kb : XR F.R →L[ℂ] XR F.R,
      ‖∑ j, c j • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam K j‖ = 1 → KB F Kb → F.CG * ‖K‖ ≤ 1 / 2 →
      (∀ p q, pair (muR F.R) (K p) q = pair (muR F.R) p (K q)) → (∀ f, K (star f) = star (K f)) → OutK (K - Kb) → (F.inn rc h0 h1').CG * ‖F.Kin Kb‖ ≤ 1 / 2 →
      ∀ (P : Matrix (WI n) (WI n) ℝ) (Θ : ℝ), P = SM F n K Kb * reM (ZM F n K * (∑ j, (c j : ℂ) • M j) * (ZM F n K)ᵀ) * (SM F n K Kb)ᵀ → Real.sqrt (fs P) ≤ Θ → 1 ≤ Θ →
      (∀ Y : SymF n, |∑ j, c j * (F.LamM n (M j) (dTn (F.Gn n) K (F.hYh n Y))).re| ≤ C * (n : ℝ) ^ 16 * Θ * ‖Y‖) ∧
      ∀ (J m : ℕ), 2 * m < J → ∀ (q : E3 → ℝ) (Mq W A : XR F.b →L[ℂ] XR F.b) (e t : ℝ), MulBy Mq q → (∀ x ∉ ball (0 : E3) rc, q x = 0) →
        (∀ x, q (rotZ (Real.pi / J) x) = -q x) → ‖Mq‖ ≤ e → (F.inn rc h0 h1').CG * e ≤ 1 / 8 → 0 ≤ t → t ≤ 1 →
        F.Kin Kb = Kct (Vre F.k F.b) Mq t + W + A → OutK W → (∀ f, ∃ η : WI n → ℂ, (∀ c, ‖η c‖ ≤ ‖f‖) ∧ A f = ∑ c, η c • (F.inn rc h0 h1').h n c) → ‖A‖ ≤ 1 →
        |∑ j, c j * (F.LamM n (M j) (dTn (F.Gn n) K ((exz F.hbR).comp ((Kcd (Vre F.k F.b) Mq t).comp (rs F.hbR))))).re| ≤
          C * (n : ℝ) ^ 16 * Θ * (e * ((1 / 2) ^ m + Real.exp (-(n / 4)))) := by
  classical
  obtain ⟨n₀, hn₀, HB⟩ := bridge F hbR hs hCM hc4
  obtain ⟨I, hI⟩ : ∃ I, I = F.inn rc h0 h1' := ⟨_, rfl⟩
  obtain ⟨Ct, hCt, HT⟩ := T_tail (F.inn rc h0 h1') h1
  obtain ⟨C, hCd⟩ : ∃ C, C = 1025 + 256 * (4 * (16 * Ct) * (8 + 16 * Ct)) := ⟨_, rfl⟩
  have hC1 : 1025 ≤ C := by rw [hCd]; have : 0 ≤ 256 * (4 * (16 * Ct) * (8 + 16 * Ct)) := by positivity
                            linarith
  refine ⟨C, n₀, by linarith, hn₀, fun n hn k hk M hMs hM Ab β lam hlam c K Kb hcn hKb hK hKs hKr hO hK' P Θ hP hPΘ hΘ => ⟨fun Y => ?_, ?_⟩⟩
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hY := hYh_SRS (F := F) Y
    have h2 := HB rc h0 h1' n hn k hk M hMs hM Ab β lam hlam c K Kb hcn hKb hK hKs hKr hO hK' P hP (F.Kin (F.hYh n Y)) (Kin_star hY)
    have e1 : (exz F.hbR).comp ((F.Kin (F.hYh n Y)).comp (rs F.hbR)) = F.hYh n Y := by ext1 f; exact (SRS_ext hY f).symm
    rw [e1] at h2
    have hDn : ‖F.Kin (F.hYh n Y)‖ ≤ ‖Y‖ := (Kin_norm _).trans (by have := (F.hYh n).le_of_opNorm_le (F.hYh_norm n) Y; rwa [one_mul] at this)
    have h3 := P_sum (n := n) (by omega) hPΘ (g := fun a b => (pair (muR F.b) ((F.inn rc h0 h1').Uc n (F.Kin Kb) a) (F.Kin (F.hYh n Y) ((F.inn rc h0 h1').Uc n (F.Kin Kb) b))).re)
      (δ := 4 * ‖Y‖) (by positivity) fun a b => by
        refine (Complex.abs_re_le_norm _).trans ((pair_le _ _ _).trans ?_)
        have b1 : ‖(F.inn rc h0 h1').Uc n (F.Kin Kb) a‖ ≤ 2 := Uc_norm (F := F.inn rc h0 h1') hK' a
        have b2 : ‖(F.inn rc h0 h1').Uc n (F.Kin Kb) b‖ ≤ 2 := Uc_norm (F := F.inn rc h0 h1') hK' b
        calc _ ≤ 2 * (‖Y‖ * 2) := mul_le_mul b1 (((F.Kin (F.hYh n Y)).le_opNorm _).trans (mul_le_mul hDn b2 (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _) (by norm_num)
          _ = _ := by ring
    have h4 : Real.exp (-((n : ℝ) / 4)) ≤ 1 := Real.exp_le_one_iff.mpr (by have : (0 : ℝ) ≤ n / 4 := (by positivity); linarith)
    have h5 := abs_sub_abs_le_abs_sub (∑ j, c j * (F.LamM n (M j) (dTn (F.Gn n) K (F.hYh n Y))).re)
      (∑ a, ∑ b, P a b * (pair (muR F.b) ((F.inn rc h0 h1').Uc n (F.Kin Kb) a) (F.Kin (F.hYh n Y) ((F.inn rc h0 h1').Uc n (F.Kin Kb) b))).re)
    have h6 : Real.exp (-((n : ℝ) / 4)) * ‖F.Kin (F.hYh n Y)‖ ≤ 1 * ‖Y‖ := mul_le_mul h4 hDn (norm_nonneg _) zero_le_one
    have h7 : (n : ℝ) ^ 8 ≤ (n : ℝ) ^ 16 := pow_le_pow_right₀ hn1 (by norm_num)
    have h8 : 1 ≤ (n : ℝ) ^ 16 * Θ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn1) hΘ
    have hY0 := norm_nonneg Y
    calc _ ≤ 256 * (n : ℝ) ^ 8 * (Θ * (4 * ‖Y‖)) + 1 * ‖Y‖ := by linarith
      _ ≤ 256 * (n : ℝ) ^ 16 * (Θ * (4 * ‖Y‖)) + ((n : ℝ) ^ 16 * Θ) * ‖Y‖ := by gcongr
      _ = 1025 * ((n : ℝ) ^ 16 * Θ * ‖Y‖) := by ring
      _ ≤ C * ((n : ℝ) ^ 16 * Θ * ‖Y‖) := by gcongr
      _ = _ := by ring
  · intro J m hJ q Mq W A e t hMq hq0 hq hMe he8 ht0 ht1 hKin hW hA hAn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have he : 0 ≤ e := (norm_nonneg _).trans hMe
    obtain ⟨V, hV⟩ : ∃ V, V = Vre F.k F.b := ⟨_, rfl⟩
    have hVn : ‖Vre F.k F.b‖ ≤ (F.inn rc h0 h1').CG := (F.inn rc h0 h1').V_le_CG
    have hCGi := (F.inn rc h0 h1').CG_nonneg
    obtain ⟨hKcS, hDdS⟩ := Kct_SRS (b := rc) hMq hq0 hVn hMe he8 hCGi ht0 ht1
    have hKcn := Kct_norm hVn hMe he8 hCGi ht0 ht1
    -- `K̇_c` is real and bounded
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = Kcd (Vre F.k F.b) Mq t := ⟨_, rfl⟩
    obtain ⟨T, hTd⟩ : ∃ T : WI n → XR F.b, T = fun a => (F.inn rc h0 h1').Uc n (F.Kin Kb) a - Vre F.k F.b (Kct (Vre F.k F.b) Mq t ((F.inn rc h0 h1').Uc n (F.Kin Kb) a)) := ⟨_, rfl⟩
    have hpair : ∀ f g, pair (muR F.b) f (Q g) = pair (muR F.b) (f - Vre F.k F.b (Kct (Vre F.k F.b) Mq t f)) (Ddt (Vre F.k F.b) Mq (g - Vre F.k F.b (Kct (Vre F.k F.b) Mq t g))) :=
      fun f g => by rw [hQ]; exact Kcd_pair hMq hq0 hVn hMe he8 hCGi ht0 ht1 f g
    have hQr : ∀ f, Q (star f) = star (Q f) := by
      intro f
      rw [← sub_eq_zero]
      refine pair_zero fun g => ?_
      rw [pair_symm, map_sub, sub_eq_zero, hpair]
      have h2 : pair (muR F.b) g (star (Q f)) = (starRingEnd ℂ) (pair (muR F.b) (star g) (Q f)) := by rw [← pair_star, star_star]
      rw [h2, hpair, ← pair_star]
      simp only [lstar_sub, ← V_star, ← hKcS.real, ← hDdS.real, star_star]
    have hQn : ‖Q‖ ≤ 16 * e := by
      obtain ⟨-, a2, a3⟩ := Dt_norm (t := t) hVn hMe he8 hCGi ht0 ht1
      have b1 : ‖Ddt (Vre F.k F.b) Mq‖ ≤ 4 * e := by
        rw [Ddt]; refine (norm_sub_le _ _).trans ?_
        have := (Tp_norm hVn hMe he8 hCGi).2
        have := (Tp_norm (M := -Mq) hVn (by rw [norm_neg]; exact hMe) he8 hCGi).2
        linarith
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
      rw [hQ, Kcd]
      simp only [ContinuousLinearMap.comp_apply]
      have c1 := (ivO_spec (A := -((Dt (Vre F.k F.b) Mq t).comp (Vre F.k F.b))) (by rw [norm_neg]; linarith)).2.2 (Ddt (Vre F.k F.b) Mq (ivO (-((Vre F.k F.b).comp (Dt (Vre F.k F.b) Mq t))) f))
      have c2 := (ivO_spec (A := -((Vre F.k F.b).comp (Dt (Vre F.k F.b) Mq t))) (by rw [norm_neg]; linarith)).2.2 f
      have c3 := (Ddt (Vre F.k F.b) Mq).le_opNorm (ivO (-((Vre F.k F.b).comp (Dt (Vre F.k F.b) Mq t))) f)
      calc _ ≤ 2 * ((4 * e) * (2 * ‖f‖)) := c1.trans (by gcongr; exact c3.trans (by gcongr))
        _ = _ := by ring
    have h2 := HB rc h0 h1' n hn k hk M hMs hM Ab β lam hlam c K Kb hcn hKb hK hKs hKr hO hK' P hP Q hQr
    rw [hQ] at h2
    -- decomposition of the field
    obtain ⟨ε, hε⟩ : ∃ ε, ε = Ct * ((n : ℝ) + 1) ^ 4 * (1 / 2) ^ m := ⟨_, rfl⟩
    have hε0 : 0 ≤ ε := by rw [hε]; positivity
    have hKch : (F.inn rc h0 h1').CG * ‖Kct (Vre F.k F.b) Mq t‖ ≤ 1 / 2 := by
      calc _ ≤ (F.inn rc h0 h1').CG * (4 * e) := by gcongr
        _ ≤ _ := by linarith
    have hT := fun a => HT n J m (F.Kin Kb) (Kct (Vre F.k F.b) Mq t) W A hK' hKch hKin hW hA hAn a
    have hUn : ∀ a, ‖(F.inn rc h0 h1').Uc n (F.Kin Kb) a‖ ≤ 2 := fun a => Uc_norm (F := F.inn rc h0 h1') hK' a
    have hTn : ∀ a, ‖T a‖ ≤ 4 := fun a => by
      rw [hTd]; refine (norm_sub_le _ _).trans ?_
      have b1 : ‖Vre F.k F.b (Kct (Vre F.k F.b) Mq t ((F.inn rc h0 h1').Uc n (F.Kin Kb) a))‖ ≤ (F.inn rc h0 h1').CG * (‖Kct (Vre F.k F.b) Mq t‖ * 2) :=
        ((Vre F.k F.b).le_opNorm _).trans (mul_le_mul hVn (((Kct (Vre F.k F.b) Mq t).le_opNorm _).trans (by gcongr; exact hUn a)) (norm_nonneg _) hCGi)
      have := hUn a
      linarith
    have hone : ∀ a b, |(pair (muR F.b) ((F.inn rc h0 h1').Uc n (F.Kin Kb) a) (Kcd (Vre F.k F.b) Mq t ((F.inn rc h0 h1').Uc n (F.Kin Kb) b))).re| ≤ 4 * e * ε * (8 + ε) := by
      intro a b
      refine (Complex.abs_re_le_norm _).trans ?_
      erw [← hQ, hpair]
      obtain ⟨f', hf', e1⟩ := hT a
      obtain ⟨g', hg', e2⟩ := hT b
      rw [← hε] at e1 e2
      have e3 := odd_small (F := F.inn rc h0 h1') hJ hMq hq0 hq hMe he8 hε0 hf' hg' e1 e2
      refine e3.trans ?_
      have t1 := hTn a; have t2 := hTn b
      rw [hTd] at t1 t2
      have t3 : 0 ≤ 4 * e * ε := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) t3
    have h3 := P_sum (n := n) (by omega) hPΘ (δ := 4 * e * ε * (8 + ε)) (by positivity) hone
    have h5 := abs_sub_abs_le_abs_sub (∑ j, c j * (F.LamM n (M j) (dTn (F.Gn n) K ((exz F.hbR).comp ((Kcd (Vre F.k F.b) Mq t).comp (rs F.hbR))))).re)
      (∑ a, ∑ b, P a b * (pair (muR F.b) ((F.inn rc h0 h1').Uc n (F.Kin Kb) a) (Kcd (Vre F.k F.b) Mq t ((F.inn rc h0 h1').Uc n (F.Kin Kb) b))).re)
    rw [← hQ] at h2 h3 h5 ⊢
    have h6 : Real.exp (-((n : ℝ) / 4)) * ‖Q‖ ≤ Real.exp (-((n : ℝ) / 4)) * (16 * e) := by gcongr
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.exp (-((n : ℝ) / 4)) := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (1 / 2 : ℝ) ^ m := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by rw [hx]; positivity
    have hz0 : 0 ≤ z := by rw [hz]; positivity
    have hz1 : z ≤ 1 := by rw [hz]; exact pow_le_one₀ (by norm_num) (by norm_num)
    have hN4 : ((n : ℝ) + 1) ^ 4 ≤ 16 * (n : ℝ) ^ 4 := by
      calc ((n : ℝ) + 1) ^ 4 ≤ (2 * n) ^ 4 := by gcongr; linarith
        _ = _ := by ring
    have hεb : ε ≤ 16 * Ct * (n : ℝ) ^ 4 * z := by rw [hε, ← hz]; calc _ ≤ Ct * (16 * (n : ℝ) ^ 4) * z := by gcongr
                                                                       _ = _ := by ring
    have hn4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn1
    have hεb' : 8 + ε ≤ (8 + 16 * Ct) * (n : ℝ) ^ 4 := by
      have : 16 * Ct * (n : ℝ) ^ 4 * z ≤ 16 * Ct * (n : ℝ) ^ 4 * 1 := by gcongr
      linarith
    have h8 : 1 ≤ (n : ℝ) ^ 16 * Θ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn1) hΘ
    rw [← hx, ← hz]
    rw [← hx] at h2 h6
    calc _ ≤ 256 * (n : ℝ) ^ 8 * (Θ * (4 * e * ε * (8 + ε))) + x * (16 * e) := by linarith
      _ ≤ 256 * (n : ℝ) ^ 8 * (Θ * (4 * e * (16 * Ct * (n : ℝ) ^ 4 * z) * ((8 + 16 * Ct) * (n : ℝ) ^ 4))) + (x * (16 * e)) * ((n : ℝ) ^ 16 * Θ) := by
          refine add_le_add ?_ (le_mul_of_one_le_right (by positivity) h8)
          gcongr
      _ = (256 * (4 * (16 * Ct) * (8 + 16 * Ct))) * ((n : ℝ) ^ 16 * Θ * e * z) + 16 * ((n : ℝ) ^ 16 * Θ * e * x) := by ring
      _ ≤ C * ((n : ℝ) ^ 16 * Θ * e * z) + C * ((n : ℝ) ^ 16 * Θ * e * x) := by
          gcongr
          · rw [hCd]; linarith
          · linarith
      _ = _ := by ring

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.bridge
#print axioms PaperVerify.IM8.FM.comp_dual
