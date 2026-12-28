import PaperVerify.IM8PmDual
import PaperVerify.IM8CyEuler
import PaperVerify.IM8KcIncr2

/-!
# The path in prop:matrix (scales given)

**`path_main`**: for scales satisfying the listed numerical conditions there are `v, x₀, x₁` such that the two
endpoint operators are multiplication by `∓h + u_i + x + u_o + v`, and `‖F(K₁) - F(K₀)‖ ≤ 3λB`.
-/

open MeasureTheory Metric Set Matrix Filter Topology

namespace PaperVerify.IM8

section kc
variable {D : ℝ} {V M : XR D →L[ℂ] XR D}

theorem ivO_ring {X : XR D →L[ℂ] XR D} (h : ‖X‖ ≤ 1 / 2) : (1 + X) * ivO (-X) = 1 ∧ ivO (-X) * (1 + X) = 1 := by
  obtain ⟨a, b, -⟩ := ivO_spec (A := -X) (by rw [norm_neg]; exact h)
  constructor
  · ext1 f
    have := a f
    rw [ContinuousLinearMap.neg_apply, sub_neg_eq_add] at this
    exact this
  · ext1 f
    have := b f
    rw [ContinuousLinearMap.neg_apply, sub_neg_eq_add] at this
    exact this

theorem ivO_nm {X : XR D →L[ℂ] XR D} (h : ‖X‖ ≤ 1 / 2) : ‖ivO (-X)‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (ivO_spec (A := -X) (by rw [norm_neg]; exact h)).2.2

theorem Ddt_norm {v e : ℝ} (hV : ‖V‖ ≤ v) (hM : ‖M‖ ≤ e) (h : v * e ≤ 1 / 8) (hv : 0 ≤ v) : ‖Ddt V M‖ ≤ 4 * e := by
  rw [Ddt]; refine (norm_sub_le _ _).trans ?_
  have := (Tp_norm hV hM h hv).2
  have := (Tp_norm (M := -M) hV (by rw [norm_neg]; exact hM) h hv).2
  linarith

theorem Kcd_norm {v e t : ℝ} (hV : ‖V‖ ≤ v) (hM : ‖M‖ ≤ e) (h : v * e ≤ 1 / 8) (hv : 0 ≤ v) (h0 : 0 ≤ t) (h1 : t ≤ 1) : ‖Kcd V M t‖ ≤ 16 * e := by
  obtain ⟨-, a2, a3⟩ := Dt_norm (t := t) hV hM h hv h0 h1
  have he : 0 ≤ e := (norm_nonneg _).trans hM
  have b1 := Ddt_norm hV hM h hv
  have b2 := ivO_nm (X := (Dt V M t).comp V) (by linarith)
  have b3 := ivO_nm (X := V.comp (Dt V M t)) (by linarith)
  calc _ ≤ ‖ivO (-((Dt V M t).comp V))‖ * (‖Ddt V M‖ * ‖ivO (-(V.comp (Dt V M t)))‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 2 * ((4 * e) * 2) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- Second-order remainder along the path. -/
theorem Kct_incr {v e t t' : ℝ} (hV : ‖V‖ ≤ v) (hM : ‖M‖ ≤ e) (h : v * e ≤ 1 / 8) (hv : 0 ≤ v) (h0 : 0 ≤ t) (h1 : t ≤ 1) (h0' : 0 ≤ t') (h1' : t' ≤ 1) :
    ‖Kct V M t' - Kct V M t - (t' - t) • Kcd V M t‖ ≤ 8 * ((4 * e) ^ 2 * v) * (t' - t) ^ 2 := by
  obtain ⟨-, a2, a3⟩ := Dt_norm (t := t) hV hM h hv h0 h1
  obtain ⟨-, a2', a3'⟩ := Dt_norm (t := t') hV hM h hv h0' h1'
  have he : 0 ≤ e := (norm_nonneg _).trans hM
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = Dt V M t := ⟨_, rfl⟩
  obtain ⟨Δ', hΔ'⟩ : ∃ Δ', Δ' = Dt V M t' := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = Ddt V M := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = ivO (-(V.comp Δ)) := ⟨_, rfl⟩
  obtain ⟨U', hU'⟩ : ∃ U', U' = ivO (-(V.comp Δ')) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ivO (-(Δ.comp V)) := ⟨_, rfl⟩
  obtain ⟨W', hW'⟩ : ∃ W', W' = ivO (-(Δ'.comp V)) := ⟨_, rfl⟩
  rw [← hΔ] at a2 a3
  rw [← hΔ'] at a2' a3'
  have q1 : (1 + V * Δ) * U = 1 := by rw [hU]; exact (ivO_ring (X := V.comp Δ) (by linarith)).1
  have q1' : U * (1 + V * Δ) = 1 := by rw [hU]; exact (ivO_ring (X := V.comp Δ) (by linarith)).2
  have q2 : (1 + V * Δ') * U' = 1 := by rw [hU']; exact (ivO_ring (X := V.comp Δ') (by linarith)).1
  have q3 : W' * (1 + Δ' * V) = 1 := by rw [hW']; exact (ivO_ring (X := Δ'.comp V) (by linarith)).2
  have q4 : (1 + Δ * V) * W = 1 := by rw [hW]; exact (ivO_ring (X := Δ.comp V) (by linarith)).1
  have hd : Δ' - Δ = (t' - t) • X := by
    rw [hΔ, hΔ', hX]; unfold Dt Ddt; module
  have e1 : Kct V M t' - Kct V M t = W' * (Δ' - Δ) * U := by
    have := KcB.Kc_increment q1 q2 q3 q1'
    rw [← this, hU, hU', hΔ, hΔ']; rfl
  have e2 : W' - W = -(W' * ((Δ' - Δ) * V) * W) := by
    calc W' - W = W' * ((1 + Δ * V) * W) - (W' * (1 + Δ' * V)) * W := by rw [q4, q3, mul_one, one_mul]
      _ = _ := by noncomm_ring
  have e3 : Kcd V M t = W * (X * U) := by rw [hW, hX, hU, hΔ]; rfl
  have e4 : Kct V M t' - Kct V M t - (t' - t) • Kcd V M t = -((t' - t) ^ 2 • (W' * (X * V) * W * (X * U))) := by
    have : Kct V M t' - Kct V M t - (t' - t) • Kcd V M t = (t' - t) • ((W' - W) * (X * U)) := by
      erw [e1, e3, hd]
      simp only [← Complex.coe_smul, mul_smul_comm, smul_mul_assoc, smul_sub, sub_mul, mul_assoc]
    rw [this, e2, hd, pow_two]
    simp only [← Complex.coe_smul, mul_smul_comm, smul_mul_assoc, neg_mul, mul_neg, smul_neg, smul_smul, Complex.ofReal_mul, mul_assoc]
  have n1 : ‖X‖ ≤ 4 * e := by rw [hX]; exact Ddt_norm hV hM h hv
  have n2 : ‖U‖ ≤ 2 := by rw [hU]; exact ivO_nm (by linarith)
  have n3 : ‖W‖ ≤ 2 := by rw [hW]; exact ivO_nm (by linarith)
  have n4 : ‖W'‖ ≤ 2 := by rw [hW']; exact ivO_nm (by linarith)
  rw [e4, norm_neg, norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc _ ≤ ((‖W'‖ * (‖X‖ * ‖V‖)) * ‖W‖) * (‖X‖ * ‖U‖) := by
        refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _)))
          (norm_mul_le _ _) (norm_nonneg _) (by positivity))
    _ ≤ ((2 * ((4 * e) * v)) * 2) * ((4 * e) * 2) := by gcongr
    _ = _ := by ring

end kc

namespace FM
variable {F : FM} {n : ℕ}

noncomputable def liftL (F : FM) : (XR F.b →L[ℂ] XR F.b) →L[ℝ] (XR F.R →L[ℂ] XR F.R) :=
  LinearMap.mkContinuous { toFun := F.lift, map_add' := lift_add, map_smul' := lift_smul } 1 (fun L => by rw [one_mul]; exact lift_norm L)

theorem liftL_ap (L : XR F.b →L[ℂ] XR F.b) : F.liftL L = F.lift L := rfl

theorem lift_by {L : XR F.b →L[ℂ] XR F.b} {q : E3 → ℝ} (h : MulBy L q) (hq : ∀ z ∉ ball (0 : E3) F.b, q z = 0) : MulBy (F.lift L) q := fun f => by
  filter_upwards [ex_ae F.hbR (L (rs F.hbR f)), up_ae F.hbR (h (rs F.hbR f)), up_ae F.hbR (rs_ae F.hbR f)] with z a1 a2 a3
  change (exz F.hbR (L (rs F.hbR f)) : E3 → ℂ) z = _
  rw [a1]
  by_cases hz : z ∈ ball (0 : E3) F.b
  · rw [indicator_of_mem hz, a2 hz, a3 hz]
  · rw [indicator_of_notMem hz, hq z hz, Complex.ofReal_zero, zero_mul]

/-- Endpoint potentials. -/
noncomputable def endq (Φ : Prof) (s : ℝ) {A B : Set E3} (N₁ N₂ 𝒩 : Finset E3) (p4 p : ℝ) (σ : ℝ) (h : E3 → ℝ) (v : shell s A) (x : shell s B) (z : E3) : ℝ :=
  (σ * h z + (Φ.us 𝒩 (Real.exp (-p)) (Real.exp (-(nuP s * p))) z + (iF x.1 z).re)) +
    (@Prof.us Φ ((by classical exact N₁ ∪ N₂ : Finset E3)) (Real.exp (-p4)) (Real.exp (-(nuP s * p4))) z + (iF v.1 z).re)

set_option maxHeartbeats 1000000 in
theorem path_main (F : FM) (hbR : F.b ≤ F.R / 100) (hR1 : F.R ≤ 1) (Φ : Prof) {s : ℝ} (hs : 3 / 2 < s) (C₀ : ℝ) (aN : ℕ) (hC₀ : 32 ≤ C₀) (haN : 4 ≤ aN)
    (rc : ℝ) (h0 : 0 < rc) (h1 : rc ≤ F.b / 100) (h1' : rc ≤ F.b) {CM c₀ : ℝ} (hCM : 0 ≤ CM) (hc : 0 ≤ c₀) (hc4 : c₀ ≤ 4) :
    ∃ (K₁ K₂ κ ε₀ C : ℝ) (n₀ : ℕ), 1 ≤ K₁ ∧ 1 ≤ K₂ ∧ 0 < κ ∧ 0 < ε₀ ∧ 1 ≤ C ∧ 8 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ (l0 : ℕ) (p1 p2 p23 p28 p4 p5 p6 : ℝ), Scl K₁ n l0 p1 p2 p23 p28 p4 p5 p6 →
      ∀ N₁ N₂ : Finset E3, FM.Net F.R C₀ aN n N₁ N₂ → ∀ (N J0 Kk : ℕ) (g p p₁ p₂ Θ Q : ℝ), InSc K₂ κ n N J0 Kk g p p₁ p₂ Θ Q →
      ∀ 𝒩 : Finset E3, (∀ w ∈ 𝒩, ‖w‖ = F.b * (1 - 2 / n)) → (∀ w ∈ 𝒩, ∀ w' ∈ 𝒩, w' ≠ w → (n : ℝ) ^ (-10 : ℤ) ≤ dist w w') →
      (∀ x : E3, ‖x‖ = F.b * (1 - 2 / n) → ∃ w ∈ 𝒩, dist w x ≤ (n : ℝ) ^ (-10 : ℤ)) → (𝒩.card : ℝ) ≤ C₀ * (n : ℝ) ^ aN →
      ∀ k ≤ 2 * n ^ 4, 24 * k < Fintype.card (JJ n l0) ^ 2 →
      ∀ (M : Fin k → Matrix (WI n) (WI n) ℂ), (∀ j, (M j)ᵀ = M j) → (∀ j a b, ‖M j a b‖ ≤ CM) → ∀ (β lam : ℝ), 0 < β → β ≤ 1 → lam = Real.exp (-(c₀ * n / 4)) →
      ∀ (Rv Rx RY : ℝ), 0 < Rv → Rv ≤ 1 / 2 → C * (n : ℝ) ^ 88 * β⁻¹ * (Rv ^ 2)⁻¹ * Real.exp (3 * p4 + 3 * p6) ≤ Q → Cs s * Rv ≤ Real.exp (-p6) → Cs s * Rx ≤ Real.exp (-p₂) →
      K₂ * (n : ℝ) ^ 20 * RY ≤ Real.exp (-p₂) → 1 ≤ Θ → 0 < Rx → Rx ≤ 1 / 2 → 0 < RY → RY ≤ 1 / 2 →
      ∀ (J m : ℕ) (h : E3 → ℝ) (Mh Mi : XR F.b →L[ℂ] XR F.b) (Mo : XR F.R →L[ℂ] XR F.R) (e mi mo : ℝ), 2 * m < J → Mdl F Φ s rc n N₁ N₂ 𝒩 p4 p J h Mh Mi Mo e mi mo → 4 * e ≤ ε₀ → 16 * e ≤ 1 →
      (F.CG + (F.inn rc h0 h1').CG) * (4 * e + mi + mo + Cs s * Rv + Cs s * Rx + RY) ≤ 1 / 8 →
      ∀ Bt BY : ℝ, C * (n : ℝ) ^ 16 * Θ * (e * ((1 / 2) ^ m + Real.exp (-(n / 4)))) ≤ Bt → Real.exp (-n) ≤ Bt → C * (n : ℝ) ^ 16 * Θ * RY ≤ BY → Real.exp (-n) ≤ BY →
      4 * Bt ≤ Rx / 2 → C * (n : ℝ) ^ 84 * (Rx⁻¹ + β * RY⁻¹) * BY ≤ 1 / 20 → C * (n : ℝ) ^ 84 * (Rx⁻¹ + β * RY⁻¹) * Bt ≤ 1 / 20 →
      C * (n : ℝ) ^ 40 * Rx⁻¹ * (4 * Bt) ≤ 1 / 20 → β * (C * (n : ℝ) ^ 16 * Θ) ≤ 1 / 2 →
      ∃ (v : shell s (shA F.R n)) (x₀ x₁ : shell s (shA F.b n)) (K₀ K₁' : XR F.R →L[ℂ] XR F.R), ‖v‖ ≤ Rv ∧ ‖x₀‖ ≤ Rx ∧ ‖x₁‖ ≤ Rx ∧ ‖x₁ - x₀‖ ≤ 2 * Bt ∧
        MulBy K₀ (endq Φ s N₁ N₂ 𝒩 p4 p (-1) h v x₀) ∧ MulBy K₁' (endq Φ s N₁ N₂ 𝒩 p4 p 1 h v x₁) ∧ ‖F.Dat M K₁' - F.Dat M K₀‖ ≤ 3 * lam * Bt := by
  haveI := F.XR_nontrivial
  classical
  obtain ⟨K₁, K₂, κ, ε₀, Ca, na, hK₁, hK₂, hκ, hε₀, hCa, hna, HD⟩ := dual_all F hbR hR1 Φ hs C₀ aN hC₀ haN rc h0 h1 h1' hCM hc hc4
  obtain ⟨Cb, nb, hCb, HC⟩ := F.lem_cyl hs hCM hc hc4
  have hCs := Cs_nonneg s
  refine ⟨K₁, K₂, κ, ε₀, Ca + Cb, max na nb, hK₁, hK₂, hκ, hε₀, by linarith, hna.trans (le_max_left _ _),
    fun n hn l0 p1 p2 p23 p28 p4 p5 p6 hScl N₁ N₂ hNet N J0 Kk g p p₁ p₂ Θ Q hInSc 𝒩 h𝒩1 h𝒩2 h𝒩3 h𝒩4 k hk hcount M hMs hM β lam hβ hβ1 hlam Rv Rx RY hRv hRv1 hQ hRv6 hRx2 hRY2 hΘ hRx hRx1 hRY hRY1
      J m h Mh Mi Mo e mi mo hJ hMd hε he16 hsm Bt BY hBt1 hBt2 hBY1 hBY2 hr2 N1 N2 N3 N4 => ?_⟩
  have hn8 : 8 ≤ n := hna.trans ((le_max_left _ _).trans hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hl0 : 0 < lam := by rw [hlam]; exact Real.exp_pos _
  have hBt0 : 0 < Bt := (Real.exp_pos _).trans_le hBt2
  have hBY0 : 0 < BY := (Real.exp_pos _).trans_le hBY2
  have hb := F.hb
  have he0 : 0 ≤ e := (norm_nonneg _).trans hMd.he
  have hmi0 : 0 ≤ mi := (norm_nonneg _).trans hMd.him
  have hmo0 : 0 ≤ mo := (norm_nonneg _).trans hMd.hom
  have hCG := F.CG_nonneg
  have hCGi := (F.inn rc h0 h1').CG_nonneg
  obtain ⟨sg, hsg⟩ : ∃ sg, sg = 4 * e + mi + mo + Cs s * Rv + Cs s * Rx + RY := ⟨_, rfl⟩
  have t1 : 0 ≤ Cs s * Rv := by positivity
  have t2 : 0 ≤ Cs s * Rx := by positivity
  have hsg0 : 0 ≤ sg := by rw [hsg]; positivity
  have hsm0 := hsm
  rw [← hsg] at hsm
  have hsm1 : F.CG * sg ≤ 1 / 8 := le_trans (by gcongr; linarith) hsm
  have hsm2 : (F.inn rc h0 h1').CG * sg ≤ 1 / 8 := le_trans (by gcongr; linarith) hsm
  have he8 : (F.inn rc h0 h1').CG * e ≤ 1 / 8 := le_trans (by gcongr; rw [hsg]; linarith) hsm2
  have hVn : ‖Vre F.k F.b‖ ≤ (F.inn rc h0 h1').CG := (F.inn rc h0 h1').V_le_CG
  have hKtn : ∀ t ∈ Icc (0 : ℝ) 1, ‖F.KtM Mh Mi Mo t‖ ≤ 4 * e + mi + mo := fun t ht => by
    rw [KtM]; refine (norm_add_le _ _).trans ?_
    have a1 := (F.lift_norm (Kct (Vre F.k F.b) Mh t + Mi)).trans (norm_add_le _ _)
    have a2 := Kct_norm hVn hMd.he he8 hCGi ht.1 ht.2
    have := hMd.him; have := hMd.hom
    linarith
  have hsm4 : ∀ t ∈ Icc (0 : ℝ) 1, (‖F.KtM Mh Mi Mo t‖ + Cs s * Rv + Cs s * Rx + RY) * F.CG ≤ 1 / 4 := fun t ht => by
    rw [mul_comm]
    refine le_trans ?_ (hsm1.trans (by norm_num)); have := hKtn t ht; gcongr; rw [hsg]; linarith
  have hKd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (F.KtM Mh Mi Mo) (F.lift (Kcd (Vre F.k F.b) Mh t)) t ∧ ‖F.lift (Kcd (Vre F.k F.b) Mh t)‖ ≤ 1 := fun t ht => by
    refine ⟨?_, (F.lift_norm _).trans ((Kcd_norm hVn hMd.he he8 hCGi ht.1 ht.2).trans he16)⟩
    have a1 := (Kct_deriv hVn hMd.he he8 hCGi ht.1 ht.2).add_const Mi
    have a2 := (F.liftL.hasFDerivAt (x := Kct (Vre F.k F.b) Mh t + Mi)).comp_hasDerivAt t a1
    exact a2.add_const Mo
  have HD' := HD n ((le_max_left _ _).trans hn) l0 p1 p2 p23 p28 p4 p5 p6 hScl N₁ N₂ hNet N J0 Kk g p p₁ p₂ Θ Q hInSc 𝒩 h𝒩1 h𝒩2 h𝒩3 h𝒩4 k hk hcount M hMs hM β lam hβ hβ1 hlam Rv Rx RY hRv hRv1
    (le_trans (by gcongr; linarith) hQ) hRv6 hRx2 hRY2 (by linarith) hΘ J m h Mh Mi Mo e mi mo hJ hMd hε hsm0
  have hΘ0 : 0 ≤ Θ := by linarith
  have hBt' : Ca * (n : ℝ) ^ 16 * Θ * (e * ((1 / 2) ^ m + Real.exp (-(n / 4)))) ≤ Bt := by
    refine le_trans ?_ hBt1
    have : 0 ≤ (1 / 2 : ℝ) ^ m + Real.exp (-(n / 4)) := by positivity
    gcongr; linarith
  have hBY' : ∀ y : ℝ, 0 ≤ y → y ≤ RY → Ca * (n : ℝ) ^ 16 * Θ * y ≤ BY := fun y hy hy1 => le_trans (by gcongr; linarith) hBY1
  have hx : 0 < Rx⁻¹ := inv_pos.mpr hRx
  have hy : 0 < RY⁻¹ := inv_pos.mpr hRY
  obtain ⟨v, xb, hv, hxb, HV⟩ := HC n ((le_max_right _ _).trans hn) k hk M hM (shA F.R n) (shA F.b n) β lam hβ.le hβ1 hlam (F.KtM Mh Mi Mo) (fun t => F.lift (Kcd (Vre F.k F.b) Mh t)) Rv Rx RY (4 * Bt) Bt BY
    hsm4 hKd hRv.le hRx hRx1 hRY hRY1 (by positivity) hr2 hBt2 hBY2 (le_trans (by gcongr; linarith) N1) (le_trans (by gcongr; linarith) N2) (le_trans (by gcongr; linarith) N3) _ rfl
    (fun t ht q hq h4 c => by
      obtain ⟨r1, r2⟩ := HD' t ht q hq h4 c
      exact ⟨r1.trans (by gcongr), fun Y hY => (r2 Y).trans (by gcongr; exact hBY' _ (norm_nonneg _) hY)⟩)
  obtain ⟨KK, hKK⟩ : ∃ KK : ℝ → shell s (shA F.b n) → XR F.R →L[ℂ] XR F.R, KK = fun t x => F.KtM Mh Mi Mo t + F.emP n hs (shA F.R n) (shA F.b n) (WithLp.toLp 2 (v, WithLp.toLp 2 (x, 0))) := ⟨_, rfl⟩
  obtain ⟨x₁, hx₁, hD⟩ := F.path_end hs M (shA F.R n) (shA F.b n) (β := β) (lam := lam) (B := Bt) (BY := Ca * (n : ℝ) ^ 16 * Θ) hβ.le hl0 hBt0 (le_trans (by gcongr; linarith) N4)
    (F.KtM Mh Mi Mo) (fun t => F.lift (Kcd (Vre F.k F.b) Mh t)) v xb (CK := 8 * ((4 * e) ^ 2 * (F.inn rc h0 h1').CG)) (by positivity) (fun t ht t' ht' => by
      have a1 := Kct_incr hVn hMd.he he8 hCGi ht.1 ht.2 ht'.1 ht'.2
      have a2 : F.KtM Mh Mi Mo t' - F.KtM Mh Mi Mo t - (t' - t) • F.lift (Kcd (Vre F.k F.b) Mh t) = F.lift (Kct (Vre F.k F.b) Mh t' - Kct (Vre F.k F.b) Mh t - (t' - t) • Kcd (Vre F.k F.b) Mh t) := by
        rw [← liftL_ap (Kct (Vre F.k F.b) Mh t' - Kct (Vre F.k F.b) Mh t - (t' - t) • Kcd (Vre F.k F.b) Mh t), map_sub, map_sub, map_smul, liftL_ap, liftL_ap, liftL_ap, KtM, KtM, lift_add, lift_add]; abel
      rw [a2]; exact (F.lift_norm _).trans a1) (fun t ht => (hKd t ht).2) hKK
    (fun t ht x hx => by
      rw [hKK]; exact (F.small_on n hs (hsm4 t ht) _ (HV x hx t ht).1).trans (by norm_num))
    (fun t ht x hx c => by
      obtain ⟨c1, c2⟩ := HV x hx t ht
      have c0 := HD' t ht _ c1 (c2.trans (by
        have := (pow_pos hl0 k).trans_le (Vol_ge (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β (shA F.b n)) hl0 (F.KtM Mh Mi Mo t + F.emP n hs (shA F.R n) (shA F.b n) (WithLp.toLp 2 (v, WithLp.toLp 2 (x, 0)))))
        (try dsimp only); linarith)) c
      obtain ⟨r1, r2⟩ := c0
      rw [hKK]
      exact ⟨r1.trans (by gcongr), r2⟩)
  have hem : ∀ x : shell s (shA F.b n), F.emP n hs (shA F.R n) (shA F.b n) (WithLp.toLp 2 (v, WithLp.toLp 2 (x, 0))) = mulS hs F.R (shA F.R n) v + F.lift (mulS hs F.b (shA F.b n) x) := by
    intro x
    rw [emP_apply, ← mulS_lift hs hn8]
    change mulS hs F.R (shA F.R n) v + (mulS hs F.R (shA F.b n) x + (1 : ℝ) • F.hYh n (0 : SymF n)) = _
    simp only [map_zero]; simp
  have hn0 : (0 : ℝ) < n := by linarith
  have huo : ∀ z ∉ ball (0 : E3) F.b, Φ.us 𝒩 (Real.exp (-p)) (Real.exp (-(nuP s * p))) z = 0 := by
    intro z hz
    refine us_zero Φ (Real.exp_pos _) fun w hw hzw => hz ?_
    rw [mem_ball_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hzw
    have a1 := norm_add_le (z - w) w
    rw [sub_add_cancel, h𝒩1 w hw] at a1
    have a2 := hMd.hri
    have a3 : F.b * (1 - 2 / (n : ℝ)) = F.b - 2 * (F.b / n) := by ring
    have a4 : F.b / 8 / (n : ℝ) = (F.b / n) / 8 := by ring
    have a5 : 0 < F.b / (n : ℝ) := by positivity
    rw [a3] at a1
    rw [a4] at a2
    linarith
  have hh0 : ∀ z ∉ ball (0 : E3) F.b, h z = 0 := fun z hz => hMd.h0 z fun hz' => hz (ball_subset_ball h1' hz')
  have hend : ∀ (σ : ℝ) (t : ℝ) (Mσ : XR F.b →L[ℂ] XR F.b), Kct (Vre F.k F.b) Mh t = Mσ → MulBy Mσ (fun z => σ * h z) → ∀ x, MulBy (KK t x) (endq Φ s N₁ N₂ 𝒩 p4 p σ h v x) := by
    intro σ t Mσ e1 e2 x
    have b1 := (e2.add (hMd.hi.add (mulS_by hs F.b (shA F.b n) x)))
    have b2 := lift_by b1 (fun z hz => by rw [hh0 z hz, huo z hz, shA_ball hb hn8 x z hz]; ring)
    have b3 := b2.add (hMd.ho.add (mulS_by hs F.R (shA F.R n) v))
    have b4 : KK t x = F.lift (Mσ + (Mi + mulS hs F.b (shA F.b n) x)) + (Mo + mulS hs F.R (shA F.R n) v) := by
      rw [hKK]; dsimp only; rw [hem, KtM, e1, lift_add, lift_add, lift_add]; abel
    rw [b4]; exact b3
  obtain ⟨E0, E1⟩ := Kct_ends hVn hMd.he he8 hCGi
  have hxb0 : ‖xb‖ ≤ Rx := by linarith
  refine ⟨v, xb, x₁, KK 0 xb, KK 1 x₁, hv, hxb0, ?_, hx₁, hend (-1) 0 _ E0 ?_ xb, hend 1 1 _ E1 ?_ x₁, hD⟩
  · have := norm_add_le (x₁ - xb) xb
    rw [sub_add_cancel] at this; linarith
  · have := hMd.hh.neg
    have e : (fun z => -1 * h z) = fun z => -h z := by funext z; ring
    rw [e]; exact this
  · have e : (fun z => 1 * h z) = h := by funext z; ring
    rw [e]; exact hMd.hh

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.path_main
