import PaperVerify.IM8PmDual
import PaperVerify.IM8V12DcMain

/-! `dual_all` with the counting hypothesis replaced by `24k < r²` or the source structure (see `IM8V11DcMain`).
The proof is the same. -/

open MeasureTheory Metric Set Matrix Filter Topology

namespace PaperVerify.IM8

namespace FM

set_option maxHeartbeats 1000000 in
theorem dual_all_s2 (F : FM) (hbR : F.b ≤ F.R / 100) (hR1 : F.R ≤ 1) (Φ : Prof) {s : ℝ} (hs : 3 / 2 < s) (C₀ : ℝ) (aN : ℕ) (hC₀ : 32 ≤ C₀) (haN : 4 ≤ aN)
    (rc : ℝ) (h0 : 0 < rc) (h1 : rc ≤ F.b / 100) (h1' : rc ≤ F.b) {CM c₀ : ℝ} (hCM : 0 ≤ CM) (hc : 0 ≤ c₀) (hc4 : c₀ ≤ 4) :
    ∃ (K₁ K₂ κ ε₀ C : ℝ) (n₀ : ℕ), 1 ≤ K₁ ∧ 1 ≤ K₂ ∧ 0 < κ ∧ 0 < ε₀ ∧ 1 ≤ C ∧ 8 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ (l0 : ℕ) (p1 p2 p23 p28 p4 p5 p6 : ℝ), Scl K₁ n l0 p1 p2 p23 p28 p4 p5 p6 →
      ∀ N₁ N₂ : Finset E3, FM.Net F.R C₀ aN n N₁ N₂ → ∀ (N J0 Kk : ℕ) (g p p₁ p₂ Θ Q : ℝ), InSc K₂ κ n N J0 Kk g p p₁ p₂ Θ Q →
      ∀ 𝒩 : Finset E3, (∀ w ∈ 𝒩, ‖w‖ = F.b * (1 - 2 / n)) → (∀ w ∈ 𝒩, ∀ w' ∈ 𝒩, w' ≠ w → (n : ℝ) ^ (-10 : ℤ) ≤ dist w w') →
      (∀ x : E3, ‖x‖ = F.b * (1 - 2 / n) → ∃ w ∈ 𝒩, dist w x ≤ (n : ℝ) ^ (-10 : ℤ)) → (𝒩.card : ℝ) ≤ C₀ * (n : ℝ) ^ aN →
      ∀ k ≤ 2 * n ^ 4,
      ∀ (M : Fin k → Matrix (WI n) (WI n) ℂ), (∀ j, (M j)ᵀ = M j) → (∀ j a b, ‖M j a b‖ ≤ CM) →
      (24 * k < Fintype.card (JJ n l0) ^ 2 ∨ ∃ (𝔰 : ℕ) (u : Fin 𝔰 → WI n → ℂ), 24 * (2 * 𝔰 * Fintype.card (JJ n l0)) < Fintype.card (JJ n l0) ^ 2 ∧
        ∀ j, ∃ w : Fin 𝔰 → WI n → ℂ, M j = ∑ i, symOut (u i) (w i)) → ∀ (β lam : ℝ), 0 < β → β ≤ 1 → lam = Real.exp (-(c₀ * n / 4)) →
      ∀ (Rv Rx RY : ℝ), 0 < Rv → Rv ≤ 1 / 2 → C * (n : ℝ) ^ 88 * β⁻¹ * (Rv ^ 2)⁻¹ * Real.exp (3 * p4 + 3 * p6) ≤ Q → Cs s * Rv ≤ Real.exp (-p6) → Cs s * Rx ≤ Real.exp (-p₂) →
      K₂ * (n : ℝ) ^ 20 * RY ≤ Real.exp (-p₂) → RY ≤ 1 → 1 ≤ Θ →
      ∀ (J m : ℕ) (h : E3 → ℝ) (Mh Mi : XR F.b →L[ℂ] XR F.b) (Mo : XR F.R →L[ℂ] XR F.R) (e mi mo : ℝ), 2 * m < J → Mdl F Φ s rc n N₁ N₂ 𝒩 p4 p J h Mh Mi Mo e mi mo → 4 * e ≤ ε₀ →
      (F.CG + (F.inn rc h0 h1').CG) * (4 * e + mi + mo + Cs s * Rv + Cs s * Rx + RY) ≤ 1 / 8 →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ (Bset n (shA F.R n) (shA F.b n) Rv Rx RY : Set (Psp s (shA F.R n) (shA F.b n) n)),
        sSup ((fun p => Vol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β (shA F.b n)) lam (F.KtM Mh Mi Mo t + F.emP n hs (shA F.R n) (shA F.b n) p)) '' Bset n (shA F.R n) (shA F.b n) Rv Rx RY) ≤
          4 * Vol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β (shA F.b n)) lam (F.KtM Mh Mi Mo t + F.emP n hs (shA F.R n) (shA F.b n) q) →
        ∀ c : Fin k → ℝ, |∑ j, c j * (F.LamM n (M j) (dTn (F.Gn n) (F.KtM Mh Mi Mo t + F.emP n hs (shA F.R n) (shA F.b n) q) (F.lift (Kcd (Vre F.k F.b) Mh t)))).re| ≤
            C * (n : ℝ) ^ 16 * Θ * (e * ((1 / 2) ^ m + Real.exp (-(n / 4)))) *
              ‖∑ j, c j • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β (shA F.b n)) lam (F.KtM Mh Mi Mo t + F.emP n hs (shA F.R n) (shA F.b n) q) j‖ ∧
          ∀ Y : SymF n, |∑ j, c j * (F.LamM n (M j) (dTn (F.Gn n) (F.KtM Mh Mi Mo t + F.emP n hs (shA F.R n) (shA F.b n) q) (F.hYh n Y))).re| ≤
            C * (n : ℝ) ^ 16 * Θ * ‖Y‖ *
              ‖∑ j, c j • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β (shA F.b n)) lam (F.KtM Mh Mi Mo t + F.emP n hs (shA F.R n) (shA F.b n) q) j‖ := by
  haveI := F.XR_nontrivial
  classical
  obtain ⟨Ka, Ca, na, hKa, hCa, Ha⟩ := lem_decay_s2 F hbR hR1 Φ hs C₀ aN hC₀ haN hCM hc hc4
  obtain ⟨Kr, hKr, Hr⟩ := outer_facts F Φ hs C₀ aN
  obtain ⟨Kb', κ₀, ε₀, hKb', hκ₀, hε₀, Hb⟩ := lem_inner F hbR hR1 Φ hs C₀ aN (by linarith) rc h0 h1 h1' hCM hc4
  obtain ⟨nb, Hb⟩ := Hb κ₀ hκ₀ le_rfl
  obtain ⟨Cc, nc, hCc, hnc, Hc⟩ := comp_dual F hbR hs rc h0 h1 h1' hCM hc4
  have hCs := Cs_nonneg s
  have hCG := F.CG_nonneg
  have hCGi := (F.inn rc h0 h1').CG_nonneg
  refine ⟨Ka + Kr, Kb', κ₀, ε₀, Ca + Cc, max (max na nb) nc, by linarith, hKb', hκ₀, hε₀, by linarith, hnc.trans (le_max_right _ _),
    fun n hn l0 p1 p2 p23 p28 p4 p5 p6 hScl N₁ N₂ hNet N J0 Kk g p p₁ p₂ Θ Q hInSc 𝒩 h𝒩1 h𝒩2 h𝒩3 h𝒩4 k hk M hMs hM hcount β lam hβ hβ1 hlam Rv Rx RY hRv hRv1 hQ hRv6 hRx2 hRY2 hRY1 hΘ
      J m h Mh Mi Mo e mi mo hJ hMd hε hsm t ht q hq hvol => ?_⟩
  have hn8 : 8 ≤ n := hnc.trans ((le_max_right _ _).trans hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hl0 : 0 < lam := by rw [hlam]; exact Real.exp_pos _
  obtain ⟨hScA, -⟩ := hScl.mono (K' := Ka) (by linarith) (by linarith) (by omega)
  obtain ⟨hScR, -, -, -, hp28, -, -⟩ := hScl.mono (K' := Kr) hKr (by linarith) (by omega)
  obtain ⟨v, x, Y, rfl⟩ : ∃ (v : shell s (shA F.R n)) (x : shell s (shA F.b n)) (Y : SymF n), q = WithLp.toLp 2 (v, WithLp.toLp 2 (x, Y)) := ⟨q.fst, q.snd.fst, q.snd.snd, rfl⟩
  obtain ⟨hv, hx, hY⟩ := hq
  have hv' : ‖v‖ ≤ Rv := hv
  have hx' : ‖x‖ ≤ Rx := hx
  have hY' : ‖Y‖ ≤ RY := hY
  have he0 : 0 ≤ e := (norm_nonneg _).trans hMd.he
  have hmi0 : 0 ≤ mi := (norm_nonneg _).trans hMd.him
  have hmo0 : 0 ≤ mo := (norm_nonneg _).trans hMd.hom
  have hRx0 : 0 ≤ Rx := (norm_nonneg _).trans hx'
  have hRY0 : 0 ≤ RY := (norm_nonneg _).trans hY'
  obtain ⟨sg, hsg⟩ : ∃ sg, sg = 4 * e + mi + mo + Cs s * Rv + Cs s * Rx + RY := ⟨_, rfl⟩
  rw [← hsg] at hsm
  have hsg0 : 0 ≤ sg := by rw [hsg]; positivity
  have hsm1 : F.CG * sg ≤ 1 / 8 := le_trans (by gcongr; linarith) hsm
  have hsm2 : (F.inn rc h0 h1').CG * sg ≤ 1 / 8 := le_trans (by gcongr; linarith) hsm
  have hle : ∀ {a : ℝ}, a ≤ sg → F.CG * a ≤ 1 / 8 ∧ (F.inn rc h0 h1').CG * a ≤ 1 / 8 := fun ha => ⟨le_trans (by gcongr) hsm1, le_trans (by gcongr) hsm2⟩
  have t1 : 0 ≤ Cs s * Rv := by positivity
  have t2 : 0 ≤ Cs s * Rx := by positivity
  have he8 : (F.inn rc h0 h1').CG * e ≤ 1 / 8 := (hle (by rw [hsg]; linarith)).2
  have hVn : ‖Vre F.k F.b‖ ≤ (F.inn rc h0 h1').CG := (F.inn rc h0 h1').V_le_CG
  -- the core
  obtain ⟨Kc, hKc⟩ : ∃ Kc, Kc = Kct (Vre F.k F.b) Mh t := ⟨_, rfl⟩
  have hKcS : SRS rc Kc := by rw [hKc]; exact (Kct_SRS (b := rc) hMd.hh hMd.h0 hVn hMd.he he8 hCGi ht.1 ht.2).1
  have hKcn : ‖Kc‖ ≤ 4 * e := by rw [hKc]; exact Kct_norm hVn hMd.he he8 hCGi ht.1 ht.2
  -- the inner shell
  have hb := F.hb
  have hui : ∀ z, ‖z‖ < F.b / 2 → Φ.us 𝒩 (Real.exp (-p)) (Real.exp (-(nuP s * p))) z = 0 := by
    intro z hz
    refine us_zero Φ (Real.exp_pos _) fun w hw hzw => ?_
    have := (sc_ball hb hn8 (Or.inl (h𝒩1 w hw)) hMd.hri hzw).1
    linarith
  obtain ⟨Mx, hMx⟩ : ∃ Mx, Mx = mulS hs F.b (shA F.b n) x := ⟨_, rfl⟩
  have hMxb : MulBy Mx fun z => (iF x.1 z).re := by rw [hMx]; exact mulS_by hs _ _ x
  have hMxn : ‖Mx‖ ≤ Cs s * Rx := by
    rw [hMx]; refine ((mulS hs F.b _).le_of_opNorm_le (mulS_norm hs F.b _) x).trans ?_; gcongr
  obtain ⟨L, hL⟩ : ∃ L, L = Kc + (Mi + Mx) := ⟨_, rfl⟩
  have hLn : ‖L‖ ≤ 4 * e + mi + Cs s * Rx := by
    rw [hL]; refine (norm_add_le _ _).trans ?_
    have := norm_add_le Mi Mx; have := hMd.him; linarith
  have hWS : SRS F.b (Mi + Mx) := (hMd.hi.SRS').add hMxb.SRS'
  obtain ⟨Kb, hKbd⟩ : ∃ Kb, Kb = F.lift L + F.hYh n Y := ⟨_, rfl⟩
  have hYn : ‖F.hYh n Y‖ ≤ RY := by
    have := (F.hYh n).le_of_opNorm_le (F.hYh_norm n) Y
    rw [one_mul] at this; exact this.trans hY'
  have hLS : SRS F.b (F.lift L) := by
    rw [hL, lift_add]; exact (lift_SRS hKcS).add (lift_SRS hWS)
  have hKbS : SRS F.b Kb := by rw [hKbd]; exact hLS.add (hYh_SRS Y)
  have hKbn : ‖Kb‖ ≤ 4 * e + mi + Cs s * Rx + RY := by
    rw [hKbd]; refine (norm_add_le _ _).trans ?_
    have := (F.lift_norm L).trans hLn; linarith
  have hKB : KB F Kb := ⟨hKbS.sym, hKbS.real, hKbS.sup, by
    refine le_trans ?_ ((hle (a := 4 * e + mi + Cs s * Rx + RY) (by rw [hsg]; linarith)).1.trans (by norm_num)); gcongr⟩
  -- the full operator
  obtain ⟨K, hK⟩ : ∃ K, K = F.KtM Mh Mi Mo t + F.emP n hs (shA F.R n) (shA F.b n) (WithLp.toLp 2 (v, WithLp.toLp 2 (x, Y))) := ⟨_, rfl⟩
  have hKe : K - Kb = Mo + mulS hs F.R (shA F.R n) v := by
    have e1 : F.emP n hs (shA F.R n) (shA F.b n) (WithLp.toLp 2 (v, WithLp.toLp 2 (x, Y))) = mulS hs F.R (shA F.R n) v + (F.lift Mx + F.hYh n Y) := by
      erw [emP_apply, one_smul]; (try dsimp only); erw [hMx, ← mulS_lift hs hn8] <;> rfl
    rw [hK, e1, KtM, hKbd, hL, ← hKc, lift_add, lift_add, lift_add]; abel
  have hmv : MulBy (mulS hs F.R (shA F.R n) v) fun z => (iF v.1 z).re := mulS_by hs _ _ v
  have hiv : ∀ z, |(iF v.1 z).re| ≤ Real.exp (-p6) := fun z => by
    refine (Complex.abs_re_le_norm _).trans ((iF_bd hs v.1 z).trans (le_trans ?_ hRv6))
    have : ‖(v : HsSp s)‖ ≤ Rv := hv'
    gcongr
  have hOut : Outer F Φ s N₁ N₂ p4 p6 K Kb (fun z => (iF v.1 z).re) :=
    ⟨Complex.measurable_re.comp (iF_meas hs v.1).measurable, hiv, by rw [hKe]; exact hMd.ho.add hmv⟩
  obtain ⟨hO, hKs, hKr'⟩ := Hr n hn8 l0 p1 p2 p23 p28 p4 p5 p6 hScR hp28 N₁ N₂ hNet K Kb _ hKB hOut (shA_in F.hR hn8 v)
  have hKtn : ‖F.KtM Mh Mi Mo t‖ ≤ 4 * e + mi + mo := by
    rw [KtM]; refine (norm_add_le _ _).trans ?_
    have a1 := (F.lift_norm (Kct (Vre F.k F.b) Mh t + Mi)).trans (norm_add_le _ _)
    rw [← hKc] at a1
    have := hMd.him; have := hMd.hom
    rw [← hKc]; linarith
  have hsm4 : (‖F.KtM Mh Mi Mo t‖ + Cs s * Rv + Cs s * Rx + RY) * F.CG ≤ 1 / 4 := by
    rw [mul_comm]
    refine le_trans ?_ (hsm1.trans (by norm_num)); gcongr; rw [hsg]; linarith
  have hKn : F.CG * ‖K‖ ≤ 1 / 2 := by
    have a1 := F.KV_small hs (n := n) (AR := shA F.R n) (Ab := shA F.b n) hsm4 (v := v) (ξ := WithLp.toLp 2 (x, Y)) ⟨hv, hx, hY⟩
    have a2 : K = F.KV hs n (shA F.R n) (shA F.b n) (F.KtM Mh Mi Mo t) (WithLp.toLp 2 (x, Y)) v := by rw [hK]; rfl
    rw [a2]; linarith
  -- the inner model
  obtain ⟨A, hA⟩ : ∃ A, A = F.Kin (F.hYh n Y) := ⟨_, rfl⟩
  have hKin : F.Kin Kb = Kct (Vre F.k F.b) Mh t + (Mi + Mx) + A := by rw [hKbd, Kin_add, Kin_lift, hL, hKc, hA]
  have hAn : ‖A‖ ≤ RY := by rw [hA]; exact (Kin_norm _).trans hYn
  have hKinn : ‖F.Kin Kb‖ ≤ 4 * e + mi + Cs s * Rx + RY := (Kin_norm _).trans hKbn
  have hhalf : (F.inn rc h0 h1').CG * ‖F.Kin Kb‖ ≤ 1 / 2 := by
    refine le_trans ?_ ((hle (a := 4 * e + mi + Cs s * Rx + RY) (by rw [hsg]; linarith)).2.trans (by norm_num)); gcongr
  have hAe : ∀ f, ∃ η : WI n → ℂ, (∀ c, ‖η c‖ ≤ ‖f‖) ∧ A f = ∑ c, η c • (F.inn rc h0 h1').h n c := by
    intro f
    refine ⟨fun i => ∑ j, (Y.1 (i, j) : ℂ) * pair (muR F.R) (F.hb' n j) (exz F.hbR f), fun c => ?_, ?_⟩
    · have a1 : inner ℂ (F.hb' n c) (F.hYh n Y (exz F.hbR f)) = ∑ j, (Y.1 (c, j) : ℂ) * pair (muR F.R) (F.hb' n j) (exz F.hbR f) := by
        rw [hYh_ap]; exact (F.hb_on n).inner_right_fintype _ c
      dsimp only
      rw [← a1]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [(F.hb_on n).1 c, one_mul]
      calc _ ≤ ‖F.hYh n Y‖ * ‖exz F.hbR f‖ := (F.hYh n Y).le_opNorm _
        _ ≤ 1 * ‖f‖ := mul_le_mul (hYn.trans hRY1) (exz_norm _ _) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [hA, Kin]
      simp only [ContinuousLinearMap.comp_apply]
      rw [hYh_ap, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_smul]; congr 1
      erw [← ex_h rc h0 h1' c, rs_ex]
  have hWO : OutK (Mi + Mx) := by
    refine (hMd.hi.add hMxb).out fun z hz => ?_
    rw [hui z hz, shA_in hb hn8 x z hz, add_zero]
  have hKBi : KB (F.inn rc h0 h1') Kc := ⟨hKcS.sym, hKcS.real, hKcS.sup, by
    refine le_trans ?_ ((hle (a := 4 * e) (by rw [hsg]; linarith)).2.trans (by norm_num)); gcongr <;> first | assumption | linarith | positivity⟩
  have hInner : Inner F rc h0 h1' Φ s n 𝒩 p Kc L Kb (fun z => (iF x.1 z).re) := by
    refine ⟨hKBi, fun f => ?_, ?_, hhalf⟩
    · have : L - Kc = Mi + Mx := by rw [hL]; abel
      rw [this]; exact (hMd.hi.add hMxb) f
    · refine le_trans ?_ ((hle (a := 4 * e + mi + Cs s * Rx) (by rw [hsg]; linarith)).2.trans (by norm_num)); gcongr
  -- normalized `c`
  rw [← hK]
  have hhom : ∀ c : Fin k → ℝ, ∀ j, lam * |c j| ≤ ‖∑ j, c j • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β (shA F.b n)) lam K j‖ := by
    intro c j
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
    rwa [h1, Real.norm_eq_abs, abs_mul, abs_of_pos hl0] at h2
  have key : ∀ c : Fin k → ℝ, ‖∑ j, c j • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β (shA F.b n)) lam K j‖ = 1 →
      |∑ j, c j * (F.LamM n (M j) (dTn (F.Gn n) K (F.lift (Kcd (Vre F.k F.b) Mh t)))).re| ≤ (Ca + Cc) * (n : ℝ) ^ 16 * Θ * (e * ((1 / 2) ^ m + Real.exp (-(n / 4)))) ∧
      ∀ Y : SymF n, |∑ j, c j * (F.LamM n (M j) (dTn (F.Gn n) K (F.hYh n Y))).re| ≤ (Ca + Cc) * (n : ℝ) ^ 16 * Θ * ‖Y‖ := by
    intro c hcn
    obtain ⟨P, hP⟩ : ∃ P, P = SM F n K Kb * reM (ZM F n K * (∑ j, (c j : ℂ) • M j) * (ZM F n K)ᵀ) * (SM F n K Kb)ᵀ := ⟨_, rfl⟩
    have hKV : K = F.KV hs n (shA F.R n) (shA F.b n) (F.KtM Mh Mi Mo t) (WithLp.toLp 2 (x, Y)) v := by rw [hK]; rfl
    have hdec : ∀ (l : ℕ) (a : WI n → ℝ), (∀ i, (i.1 : ℕ) < l → a i = 0) → |a ⬝ᵥ (P *ᵥ a)| ≤ Q * (1 / 4) ^ l * (a ⬝ᵥ a) := by
      intro l a ha
      rw [← nm_sq]
      rcases eq_or_lt_of_le (nm_nonneg a) with h0 | h0
      · have h00 : a = 0 := by
          have h1 : (WithLp.toLp 2 a : EuclideanSpace ℝ (WI n)) = 0 := norm_eq_zero.mp h0.symm
          funext i; exact congrArg (fun z : EuclideanSpace ℝ (WI n) => z i) h1
        rw [← h0, h00]; simp
      · obtain ⟨a', ha'⟩ : ∃ a' : WI n → ℝ, a' = (nm a)⁻¹ • a := ⟨_, rfl⟩
        have h1 : nm a' = 1 := by rw [ha', nm_smul, abs_of_pos (inv_pos.mpr h0), inv_mul_cancel₀ h0.ne']
        have h2 : a = nm a • a' := by erw [ha', smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
        have h3 := Ha n (((le_max_left _ _).trans (le_max_left _ _)).trans hn) l0 p1 p2 p23 p28 p4 p5 p6 hScA N₁ N₂ hNet k hk M hMs hM hcount (shA F.b n) β lam hβ hβ1 hlam
          (F.KtM Mh Mi Mo t) Rv Rx RY hsm4 hRv hRv1 v (WithLp.toLp 2 (x, Y)) ⟨hv, hx, hY⟩ hvol c (by rw [← hKV]; exact hcn) K Kb hKV hKB hOut l a' h1
          (fun i hi => by erw [ha', Pi.smul_apply, ha i hi, smul_zero])
        rw [← hP] at h3
        have h4 : a ⬝ᵥ (P *ᵥ a) = nm a ^ 2 * (a' ⬝ᵥ (P *ᵥ a')) := by
          conv_lhs => rw [h2]
          rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
        have h5 : Ca * (n : ℝ) ^ 88 * β⁻¹ * (Rv ^ 2)⁻¹ * Real.exp (3 * p4 + 3 * p6) ≤ Q := by
          refine le_trans ?_ hQ; gcongr; linarith
        rw [h4, abs_mul, abs_of_nonneg (sq_nonneg _)]
        calc _ ≤ nm a ^ 2 * (Q * (1 / 4) ^ l) := by gcongr; exact h3.trans (by gcongr)
          _ = _ := by ring
    have hQ0 : 0 ≤ Q := le_trans (by positivity) hQ
    have hPΘ : Real.sqrt (fs P) ≤ Θ := Hb n (((le_max_right _ _).trans (le_max_left _ _)).trans hn) N J0 Kk g p p₁ p₂ Θ Q hInSc hQ0 𝒩 h𝒩1 h𝒩2 h𝒩3 h𝒩4 k hk M hMs hM β lam hlam c K Kb hcn hKB hKn hKs hKr' hO
      Kc L _ hInner (hKcn.trans hε) (Complex.measurable_re.comp (iF_meas hs x.1).measurable) (fun z => by
        refine (Complex.abs_re_le_norm _).trans ((iF_bd hs x.1 z).trans (le_trans ?_ hRx2))
        have : ‖(x : HsSp s)‖ ≤ Rx := hx'
        gcongr) (by
        have : L - F.Kin Kb = -A := by rw [hKin, hL, hKc]; abel
        rw [this, norm_neg]
        refine le_trans ?_ hRY2; gcongr) P hP hdec
    obtain ⟨r1, r2⟩ := Hc n ((le_max_right _ _).trans hn) k hk M hMs hM (shA F.b n) β lam hlam c K Kb hcn hKB hKn hKs hKr' hO hhalf P Θ hP hPΘ hΘ
    have r3 := r2 J m hJ h Mh (Mi + Mx) A e t hMd.hh hMd.h0 hMd.hr hMd.he he8 ht.1 ht.2 hKin hWO hAe (hAn.trans hRY1)
    have hΘ0 : 0 ≤ Θ := by linarith
    refine ⟨?_, fun Y' => (r1 Y').trans (by gcongr; linarith)⟩
    refine le_trans (le_of_eq rfl) (r3.trans ?_)
    have : 0 ≤ (1 / 2 : ℝ) ^ m + Real.exp (-(n / 4)) := by positivity
    gcongr; linarith
  try intro c
  refine ⟨homog _ hl0 hhom _ (fun c hc => (key c hc).1) c, fun Y' => ?_⟩
  exact homog _ hl0 hhom _ (fun c hc => (key c hc).2 Y') c

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.dual_all_s2
