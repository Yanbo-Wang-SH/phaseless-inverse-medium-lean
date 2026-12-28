import PaperVerify.IM8V11Rate
import PaperVerify.IM8V11MatSrc
import PaperVerify.IM8V11WIcard

/-!
# The lower bound in cor:sources: main construction (source structure)

**`main_src`**: given `𝔰` sources `y_i` (`2304𝔰²(log n)⁸ ≤ δn⁴`), there are `J ≲ (𝔰^{1/2} + log n)(log n)²`
and `qp, qm ∈ 𝒦` such that for each `i` and **every** receiver `x ∈ Γ` the two fields at `(x, y_i)` differ by
`≤ C n² e^{-n}`, while `‖qp − qm‖_{H^t} ≥ c J^{-(s-t)}`. As in the proof of cor:sources in the paper, prop:matrix
(`mat_core_src`) is applied to the `2𝔰d` matrices `sym(f(y_i) e_jᵀ)`, `−i·sym(f(y_i) e_jᵀ)`.
`d = #WI n ≤ (n+1)²` (`WI_card2`).
-/

open MeasureTheory Metric Set Filter Topology Matrix
open scoped Real ENNReal ContDiff SchwartzMap BoundedContinuousFunction

namespace PaperVerify.IM8

theorem symOut_apply {d : Type*} (h w : d → ℂ) (a b : d) : symOut h w a b = (1 / 2 : ℂ) * (h a * w b + w a * h b) := by
  simp [symOut, vecMulVec_apply]

theorem symOut_t {d : Type*} (h w : d → ℂ) : (symOut h w)ᵀ = symOut h w := by
  ext a b; rw [transpose_apply, symOut_apply, symOut_apply]; ring

theorem trace_symOut_sym {d : Type*} [Fintype d] [DecidableEq d] (X : Matrix d d ℂ) (hX : Xᵀ = X) (u w : d → ℂ) :
    trace (symOut u w * X) = w ⬝ᵥ (X *ᵥ u) := by
  have h := trace_symOut X (1 : Matrix d d ℂ) u w
  rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mulVec, Matrix.one_mulVec, hX] at h
  rw [trace_mul_comm, h, Matrix.add_mulVec, dotProduct_add]; ring

theorem symOut_norm {d : Type*} {B : ℝ} (u w : d → ℂ) (hu : ∀ a, ‖u a‖ ≤ B) (hw : ∀ a, ‖w a‖ ≤ 1) (a b : d) :
    ‖symOut u w a b‖ ≤ B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hu a)
  rw [symOut_apply, norm_mul]
  have h1 : ‖u a * w b + w a * u b‖ ≤ B * 1 + 1 * B := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
    · exact mul_le_mul (hu a) (hw b) (norm_nonneg _) hB
    · exact mul_le_mul (hw a) (hu b) (norm_nonneg _) zero_le_one
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [h2]; linarith

namespace Setup

set_option maxHeartbeats 2000000 in
/-- **Main construction for the lower bound in cor:sources**. -/
theorem main_src (S : Setup) (h0 : (0 : E3) ∈ interior S.K) {σ : ℕ} (hσ : S.s = σ) (hM : 0 < S.M) {t : ℝ} (ht0 : 0 ≤ t) (hts : t < S.s) :
    ∃ ct C : ℝ, 0 < ct ∧ 0 ≤ C ∧ ∀ η : ℝ, 0 < η → ∃ (δ CJ : ℝ) (n₀ : ℕ), 0 < δ ∧ 0 ≤ CJ ∧ ∀ n ≥ n₀, ∀ 𝔰 : ℕ, 1 ≤ 𝔰 →
      ((2304 * 𝔰 ^ 2 : ℕ) : ℝ) * Real.log n ^ 8 ≤ δ * (n : ℝ) ^ 4 → ∀ T : Finset S.Γ, T.card ≤ 𝔰 →
      ∃ (J : ℕ) (qp qm : S.KK), 1 ≤ J ∧ (J : ℝ) ≤ η * n ∧
        (J : ℝ) ≤ CJ * ((((2304 * 𝔰 ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) + Real.log n) * Real.log n ^ 2) ∧ qp ∈ S.KP ∧ qm ∈ S.KP ∧
        (∀ (x : S.Γ), ∀ y ∈ T, ‖S.WC qp (x, y) - S.WC qm (x, y)‖ ≤ C * (n : ℝ) ^ 2 * Real.exp (-n)) ∧
        (∀ (x : S.Γ), ∀ y ∈ T, ‖S.WC qp (y, x) - S.WC qm (y, x)‖ ≤ C * (n : ℝ) ^ 2 * Real.exp (-n)) ∧
        ct * (J : ℝ) ^ (-(S.s - t)) ≤ hsN t (fun x => qp.1 x - qm.1 x) := by
  classical
  obtain ⟨F, d₀, B, hg⟩ := geo_ex S h0
  have hBK : ball (0 : E3) F.R ⊆ S.K := ball_subset_closedBall.trans hg.hK
  obtain ⟨d₁, hd₁, hsep⟩ := S.sep
  obtain ⟨Cp, εp, hCp, hεp, HP⟩ := F.phys_end S.hDm S.hD (hBK.trans S.hKD) hg.hd hg.hRd hg.hΓ hd₁ hsep
  have hR2 : F.R ≤ d₀ / 2 := by have := hg.hRd; have := hg.hd; linarith
  obtain ⟨ct, hct, HM⟩ := mat_core_src S hσ hM hg ht0 hts
  obtain ⟨Φ0, hΦ0⟩ : ∃ Φ0 : ℝ, Φ0 = (measureUnivNNReal (muR F.R) : ℝ) ^ ((2 : ENNReal).toReal)⁻¹ * (d₀ / 2)⁻¹ := ⟨_, rfl⟩
  have hd := hg.hd
  have hΦ00 : 0 ≤ Φ0 := by rw [hΦ0]; positivity
  have hinc : ∀ y ∈ S.Γ, ‖inc F.k F.R y‖ ≤ Φ0 := fun y hy => by rw [hΦ0]; exact inc_norm hg.hd hR2 (hg.hΓ y hy).1
  have hCG := F.CG_nonneg
  refine ⟨ct, 8 * Φ0 + 2 * Cp, hct, by positivity, fun η hη => ?_⟩
  obtain ⟨δ, CJ, n₀, hδ, hCJ, HM⟩ := HM Φ0 (min εp (1 / (2 * (F.CG + 1)))) η hΦ00 (lt_min hεp (by positivity)) hη
  refine ⟨min δ 1, CJ, max n₀ 3, lt_min hδ one_pos, hCJ, fun n hn 𝔰 h𝔰 hmδ T hT => ?_⟩
  have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  -- source vectors and measurement matrices
  let eT := T.equivFin
  let y : Fin T.card → S.Γ := fun i => (eT.symm i : S.Γ)
  let u : Fin T.card → WI n → ℂ := fun i a => F.fy n (y i : E3) a
  have hu : ∀ i a, ‖u i a‖ ≤ Φ0 := fun i a => by
    have h1 : ‖u i a‖ ^ 2 ≤ ∑ b, ‖F.fy n (y i : E3) b‖ ^ 2 :=
      Finset.single_le_sum (f := fun b => ‖F.fy n (y i : E3) b‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    have h2 := (h1.trans (FM.fy_sq _)).trans (pow_le_pow_left₀ (norm_nonneg _) (hinc _ (y i).2) 2)
    exact (sq_le_sq₀ (norm_nonneg _) hΦ00).mp h2
  let wv : WI n → Bool → WI n → ℂ := fun c b => Pi.single c (if b then 1 else -Complex.I)
  have hwv : ∀ c b a, ‖wv c b a‖ ≤ 1 := fun c b a => by
    by_cases h : a = c
    · subst h; cases b <;> simp [wv]
    · simp [wv, Pi.single_apply, h]
  let eι := Fintype.equivFin (Fin T.card × WI n × Bool)
  let M : Fin (Fintype.card (Fin T.card × WI n × Bool)) → Matrix (WI n) (WI n) ℂ :=
    fun j => symOut (u (eι.symm j).1) (wv (eι.symm j).2.1 (eι.symm j).2.2)
  -- counting
  have hlog : (1 : ℝ) ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]; have := Real.exp_one_lt_d9; linarith
  have hs48 : 48 * 𝔰 ≤ n ^ 2 := by
    have a1 : ((2304 * 𝔰 ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 4 := by
      have b1 : (1 : ℝ) ≤ Real.log n ^ 8 := one_le_pow₀ hlog
      have b2 : (0 : ℝ) ≤ ((2304 * 𝔰 ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      calc ((2304 * 𝔰 ^ 2 : ℕ) : ℝ) ≤ ((2304 * 𝔰 ^ 2 : ℕ) : ℝ) * Real.log n ^ 8 := le_mul_of_one_le_right b2 b1
        _ ≤ min δ 1 * (n : ℝ) ^ 4 := hmδ
        _ ≤ 1 * (n : ℝ) ^ 4 := by gcongr; exact min_le_right _ _
        _ = _ := one_mul _
    have a2 : 2304 * 𝔰 ^ 2 ≤ n ^ 4 := by exact_mod_cast a1
    by_contra hh
    push_neg at hh
    have : (n ^ 2) ^ 2 < (48 * 𝔰) ^ 2 := Nat.pow_lt_pow_left hh (by norm_num)
    nlinarith
  have hk2 : Fintype.card (Fin T.card × WI n × Bool) ≤ 2 * n ^ 4 := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have a1 := WI_card2 n
    have a2 : (n + 1) ^ 2 ≤ 4 * n ^ 2 := by nlinarith
    have hT48 : 48 * T.card ≤ n ^ 2 := le_trans (by omega) hs48
    have a3 : 48 * (T.card * Fintype.card (WI n)) ≤ n ^ 2 * (4 * n ^ 2) := by
      calc 48 * (T.card * Fintype.card (WI n)) = (48 * T.card) * Fintype.card (WI n) := by ring
        _ ≤ n ^ 2 * (4 * n ^ 2) := Nat.mul_le_mul hT48 (a1.trans a2)
    nlinarith
  have hMs : ∀ j, (M j)ᵀ = M j := fun j => symOut_t _ _
  have hMb : ∀ j a b, ‖M j a b‖ ≤ Φ0 := fun j a b => symOut_norm _ _ (hu _) (hwv _ _) a b
  have hmδ' : ((2304 * 𝔰 ^ 2 : ℕ) : ℝ) * Real.log n ^ 8 ≤ δ * (n : ℝ) ^ 4 := hmδ.trans (by gcongr; exact min_le_left _ _)
  have hm1 : 1 ≤ 2304 * 𝔰 ^ 2 := by have : 1 ≤ 𝔰 ^ 2 := Nat.one_le_pow _ _ h𝔰; omega
  obtain ⟨J, qp, qm, Kp, Km, a1, a2, aJ, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := HM n hn0 (2304 * 𝔰 ^ 2) hm1 hmδ'
    (Fintype.card (Fin T.card × WI n × Bool)) hk2 M hMs hMb (Or.inr ⟨T.card, u, Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT 2), fun j => ⟨_, _, rfl⟩⟩)
  suffices key : ∀ (x : S.Γ) (i : Fin T.card), ‖S.WC qp (x, y i) - S.WC qm (x, y i)‖ ≤ (8 * Φ0 + 2 * Cp) * (n : ℝ) ^ 2 * Real.exp (-n) ∧
      ‖S.WC qp (y i, x) - S.WC qm (y i, x)‖ ≤ (8 * Φ0 + 2 * Cp) * (n : ℝ) ^ 2 * Real.exp (-n) from
    ⟨J, qp, qm, a1, a2, aJ, a3, a4,
      fun x y' hy' => by have h := (key x (eT ⟨y', hy'⟩)).1; simpa [y] using h,
      fun x y' hy' => by have h := (key x (eT ⟨y', hy'⟩)).2; simpa [y] using h, a11⟩
  intro x i
  have hsym : ∀ (q : S.KK) (K : XR F.R →L[ℂ] XR F.R), ‖q.1‖ ≤ min εp (1 / (2 * (F.CG + 1))) → MulBy K (fun z => (q.1 z).re) →
      (F.Xi n (TK (F.Gn n) K))ᵀ = F.Xi n (TK (F.Gn n) K) := by
    intro q K hq hK
    refine FM.TK_xi_symm hK.sym ?_
    have hKn : ‖K‖ ≤ 1 / (2 * (F.CG + 1)) := (mul_norm (norm_nonneg _) hK fun z => (Complex.abs_re_le_norm _).trans (q.1.norm_coe_le_norm z)).trans (hq.trans (min_le_right _ _))
    refine (comp_small (F.Gn_norm n) hKn hCG).trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hW : ∀ (q : S.KK) (K : XR F.R →L[ℂ] XR F.R), ‖q.1‖ ≤ min εp (1 / (2 * (F.CG + 1))) → (∀ z ∉ ball (0 : E3) F.R, q.1 z = 0) →
      MulBy K (fun z => (q.1 z).re) → ∀ z : S.Γ × S.Γ,
      ‖S.WC q z - ∑ a, ∑ b, F.fy n (z.1 : E3) a * F.Xi n (TK (F.Gn n) K) a b * F.fy n (z.2 : E3) b‖ ≤ Cp * (1 / 4) ^ n := by
    intro q K hq hq0 hK z
    have h1 := HP n q.1 K (hq.trans (min_le_left _ _)) q.2.2 hq0 hK z.1 z.1.2 z.2 z.2.2
    rw [← FM.pt_eq]
    have e : S.WC q z = Wq F.k S.hDm S.hD q.1 (embC (z.1 : E3)) (embC (z.2 : E3)) := by rw [hg.hk]; rfl
    rw [e]; exact h1
  obtain ⟨Xp, hXp⟩ : ∃ Xp, Xp = F.Xi n (TK (F.Gn n) Kp) := ⟨_, rfl⟩
  obtain ⟨Xm, hXm⟩ : ∃ Xm, Xm = F.Xi n (TK (F.Gn n) Km) := ⟨_, rfl⟩
  have hXps : Xpᵀ = Xp := by rw [hXp]; exact hsym qp Kp a5 a8
  have hXms : Xmᵀ = Xm := by rw [hXm]; exact hsym qm Km a6 a9
  -- each coordinate
  have hdat : ∀ (K : XR F.R →L[ℂ] XR F.R) (X : Matrix (WI n) (WI n) ℂ), X = F.Xi n (TK (F.Gn n) K) → Xᵀ = X → ∀ c b,
      F.Dat M K (eι (i, c, b)) = ((wv c b) ⬝ᵥ (X *ᵥ u i)).re := by
    intro K X hX hXs c b
    change (F.LamM n (M (eι (i, c, b))) (TK (F.Gn n) K)).re = _
    rw [FM.LamM_tr, ← hX]
    simp only [M, Equiv.symm_apply_apply]
    rw [trace_symOut_sym X hXs]
  have hj : ∀ c b, |((wv c b) ⬝ᵥ (Xp *ᵥ u i)).re - ((wv c b) ⬝ᵥ (Xm *ᵥ u i)).re| ≤ Real.exp (-n) := fun c b => by
    have h1 := (PiLp.norm_apply_le (F.Dat M Kp - F.Dat M Km) (eι (i, c, b))).trans a10
    rw [PiLp.sub_apply, hdat Kp Xp hXp hXps, hdat Km Xm hXm hXms] at h1
    rwa [Real.norm_eq_abs] at h1
  have hcoord : ∀ c, ‖((Xp - Xm) *ᵥ u i) c‖ ≤ 2 * Real.exp (-n) := fun c => by
    have e1 : ∀ X : Matrix (WI n) (WI n) ℂ, ((wv c true) ⬝ᵥ (X *ᵥ u i)) = (X *ᵥ u i) c := fun X => by
      simp [wv, dotProduct, Pi.single_apply]
    have e2 : ∀ X : Matrix (WI n) (WI n) ℂ, ((wv c false) ⬝ᵥ (X *ᵥ u i)) = -Complex.I * (X *ᵥ u i) c := fun X => by
      simp [wv, dotProduct, Pi.single_apply]
    have h1 := hj c true
    have h2 := hj c false
    rw [e1, e1] at h1
    rw [e2, e2] at h2
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im] at h2
    rw [Matrix.sub_mulVec, Pi.sub_apply]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im]
    have h2' : |((Xp *ᵥ u i) c).im - ((Xm *ᵥ u i) c).im| ≤ Real.exp (-n) := by
      have : (-0 * ((Xp *ᵥ u i) c).re - -1 * ((Xp *ᵥ u i) c).im) - (-0 * ((Xm *ᵥ u i) c).re - -1 * ((Xm *ᵥ u i) c).im) =
          ((Xp *ᵥ u i) c).im - ((Xm *ᵥ u i) c).im := by ring
      rwa [this] at h2
    linarith
  -- difference of the fields
  have hfx : ∀ a, ‖F.fy n (x : E3) a‖ ≤ Φ0 := fun a => by
    have h1 : ‖F.fy n (x : E3) a‖ ^ 2 ≤ ∑ b, ‖F.fy n (x : E3) b‖ ^ 2 :=
      Finset.single_le_sum (f := fun b => ‖F.fy n (x : E3) b‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    have h2 := (h1.trans (FM.fy_sq _)).trans (pow_le_pow_left₀ (norm_nonneg _) (hinc _ x.2) 2)
    exact (sq_le_sq₀ (norm_nonneg _) hΦ00).mp h2
  have hsum : ∀ X : Matrix (WI n) (WI n) ℂ, ∑ a, ∑ b, F.fy n (x : E3) a * X a b * F.fy n (y i : E3) b =
      ∑ a, F.fy n (x : E3) a * (X *ᵥ u i) a := fun X => by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mulVec, dotProduct, Finset.mul_sum, u]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hdiff : ‖∑ a, F.fy n (x : E3) a * (Xp *ᵥ u i) a - ∑ a, F.fy n (x : E3) a * (Xm *ᵥ u i) a‖ ≤ 8 * Φ0 * (n : ℝ) ^ 2 * Real.exp (-n) := by
    rw [← Finset.sum_sub_distrib]
    have e : ∀ a, F.fy n (x : E3) a * (Xp *ᵥ u i) a - F.fy n (x : E3) a * (Xm *ᵥ u i) a = F.fy n (x : E3) a * ((Xp - Xm) *ᵥ u i) a := fun a => by
      rw [Matrix.sub_mulVec, Pi.sub_apply]; ring
    simp_rw [e]
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ a ∈ Finset.univ, ‖F.fy n (x : E3) a * ((Xp - Xm) *ᵥ u i) a‖ ≤ Φ0 * (2 * Real.exp (-n)) := fun a _ => by
      rw [norm_mul]; exact mul_le_mul (hfx a) (hcoord a) (norm_nonneg _) hΦ00
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [Finset.card_univ, nsmul_eq_mul]
    have h2 : (Fintype.card (WI n) : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
      have b1 : (Fintype.card (WI n) : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by exact_mod_cast WI_card2 n
      nlinarith
    have h3 : 0 ≤ Φ0 * (2 * Real.exp (-n)) := by positivity
    calc (Fintype.card (WI n) : ℝ) * (Φ0 * (2 * Real.exp (-n))) ≤ 4 * (n : ℝ) ^ 2 * (Φ0 * (2 * Real.exp (-n))) := by gcongr
      _ = _ := by ring
  have hsum2 : ∀ X : Matrix (WI n) (WI n) ℂ, Xᵀ = X → ∑ a, ∑ b, F.fy n (y i : E3) a * X a b * F.fy n (x : E3) b =
      ∑ a, F.fy n (x : E3) a * (X *ᵥ u i) a := fun X hX => by
    rw [← hsum X, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have : X b a = X a b := by rw [← Matrix.transpose_apply X a b, hX]
    rw [this]; ring
  have h4 : (1 / 4 : ℝ) ^ n ≤ (n : ℝ) ^ 2 * Real.exp (-n) := by
    have : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; apply inv_anti₀ (Real.exp_pos _); have := Real.exp_one_lt_d9; linarith
    calc (1 / 4 : ℝ) ^ n ≤ Real.exp (-1) ^ n := by gcongr
      _ = Real.exp (-n) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (n : ℝ) ^ 2 * Real.exp (-n) := le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith)
  have fin : ∀ w1 w2 A Bm : ℂ, ‖w1 - A‖ ≤ Cp * (1 / 4) ^ n → ‖w2 - Bm‖ ≤ Cp * (1 / 4) ^ n →
      ‖A - Bm‖ ≤ 8 * Φ0 * (n : ℝ) ^ 2 * Real.exp (-n) → ‖w1 - w2‖ ≤ (8 * Φ0 + 2 * Cp) * (n : ℝ) ^ 2 * Real.exp (-n) := by
    intro w1 w2 A Bm hp hm' hd
    have h5 : w1 - w2 = (w1 - A) + (A - Bm) - (w2 - Bm) := by ring
    rw [h5]
    have h6 := norm_sub_le ((w1 - A) + (A - Bm)) (w2 - Bm)
    have h7 := norm_add_le (w1 - A) (A - Bm)
    have h8 : Cp * (1 / 4) ^ n ≤ Cp * ((n : ℝ) ^ 2 * Real.exp (-n)) := by gcongr
    nlinarith
  have hp := hW qp Kp a5 (fun z hz => (a7 z hz).1) a8 (x, y i)
  have hm' := hW qm Km a6 (fun z hz => (a7 z hz).2) a9 (x, y i)
  have hp2 := hW qp Kp a5 (fun z hz => (a7 z hz).1) a8 (y i, x)
  have hm2 := hW qm Km a6 (fun z hz => (a7 z hz).2) a9 (y i, x)
  simp only at hp hm' hp2 hm2
  rw [← hXp, hsum] at hp
  rw [← hXm, hsum] at hm'
  rw [← hXp, hsum2 Xp hXps] at hp2
  rw [← hXm, hsum2 Xm hXms] at hm2
  exact ⟨fin _ _ _ _ hp hm' hdiff, fin _ _ _ _ hp2 hm2 hdiff⟩

end Setup
end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.main_src
