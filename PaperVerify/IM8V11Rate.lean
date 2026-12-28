import PaperVerify.IM8PmFinal
import PaperVerify.IM8V11Mat
import PaperVerify.IM8SmpLower

/-!
# th:rate (three-term lower bound)

* `main_lin2`: `main_lin` with `mat_core2`, with the additional conclusion `J ≤ C_J (m^{1/4} + log n)(log n)²`;
* `rate_third`: when `m(log L)^8 ≤ δL^4`, the risk is `≥ c[(m^{1/4} + log L)(log L)²]^{-(s-t)}`;
* **`th_rate_v11`**: for all `m ≥ 1`, `L ≥ L₀`,
  `c max{L^{-(s-t)}, m^{-(s-t)/3}, [m^{1/4}(log L)²]^{-(s-t)}} ≤ R ≤ C max{m^{-(s-t)/4}, L^{-(s-t)}}`,
  with noise measured in RMS (Euclidean norm `≤ √m ε`, `ε = e^{-L}`). Conditional on Borsuk–Ulam (used only for
  the term `m^{-(s-t)/3}`).
-/

open MeasureTheory Metric Set Filter Topology Matrix
open scoped Real ENNReal ContDiff SchwartzMap BoundedContinuousFunction

namespace PaperVerify.IM8
namespace Setup
variable {S : Setup}


set_option maxHeartbeats 1000000 in
/-- **main (linear readings)**. -/
theorem main_lin2 (S : Setup) (h0 : (0 : E3) ∈ interior S.K) {σ : ℕ} (hσ : S.s = σ) (hM : 0 < S.M) {t : ℝ} (ht0 : 0 ≤ t) (hts : t < S.s) :
    ∃ ct C : ℝ, 0 < ct ∧ 0 ≤ C ∧ ∀ η : ℝ, 0 < η → ∃ (δ CJ : ℝ) (n₀ : ℕ), 0 < δ ∧ 0 ≤ CJ ∧ ∀ n ≥ n₀, ∀ m : ℕ, 1 ≤ m → (m : ℝ) * Real.log n ^ 8 ≤ δ * (n : ℝ) ^ 4 →
      ∀ κ : Fin m → C(S.Γ × S.Γ, ℂ) →L[ℝ] ℂ, (∀ i, ‖κ i‖ ≤ 1) → ∃ (J : ℕ) (qp qm : S.KK), 1 ≤ J ∧ (J : ℝ) ≤ η * n ∧ (J : ℝ) ≤ CJ * (((m : ℝ) ^ (1 / 4 : ℝ) + Real.log n) * Real.log n ^ 2) ∧ qp ∈ S.KP ∧ qm ∈ S.KP ∧
        (∀ i, ‖κ i (S.WC qp) - κ i (S.WC qm)‖ ≤ C * Real.exp (-n)) ∧ ct * (J : ℝ) ^ (-(S.s - t)) ≤ hsN t (fun x => qp.1 x - qm.1 x) := by
  classical
  obtain ⟨F, d₀, B, hg⟩ := geo_ex S h0
  have hBK : ball (0 : E3) F.R ⊆ S.K := ball_subset_closedBall.trans hg.hK
  obtain ⟨d₁, hd₁, hsep⟩ := S.sep
  obtain ⟨Cp, εp, hCp, hεp, HP⟩ := F.phys_end S.hDm S.hD (hBK.trans S.hKD) hg.hd hg.hRd hg.hΓ hd₁ hsep
  have hR2 : F.R ≤ d₀ / 2 := by have := hg.hRd; have := hg.hd; linarith
  obtain ⟨ct, hct, HM⟩ := mat_core2 S hσ hM hg ht0 hts
  obtain ⟨Φ0, hΦ0⟩ : ∃ Φ0 : ℝ, Φ0 = (measureUnivNNReal (muR F.R) : ℝ) ^ ((2 : ENNReal).toReal)⁻¹ * (d₀ / 2)⁻¹ := ⟨_, rfl⟩
  have hd := hg.hd
  have hΦ00 : 0 ≤ Φ0 := by rw [hΦ0]; positivity
  have hinc : ∀ y ∈ S.Γ, ‖inc F.k F.R y‖ ≤ Φ0 := fun y hy => by rw [hΦ0]; exact inc_norm hg.hd hR2 (hg.hΓ y hy).1
  have hCG := F.CG_nonneg
  refine ⟨ct, 2 * Cp + 2, hct, by positivity, fun η hη => ?_⟩
  obtain ⟨δ, CJ, n₀, hδ, hCJ, HM⟩ := HM (Φ0 ^ 2) (min εp (1 / (2 * (F.CG + 1)))) η (by positivity) (lt_min hεp (by positivity)) hη
  refine ⟨δ, CJ, n₀, hδ, hCJ, fun n hn m hm hmδ κ hκ => ?_⟩
  -- from the matrix to the field
  let P : Matrix (WI n) (WI n) ℂ → C(S.Γ × S.Γ, ℂ) := fun X => ⟨fun x => ∑ a, ∑ b, F.fy n (x.1 : E3) a * X a b * F.fy n (x.2 : E3) b, by
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    exact (((FM.fy_cont hg.hd hR2 (fun y hy => (hg.hΓ y hy).1) a).comp continuous_fst).mul continuous_const).mul ((FM.fy_cont hg.hd hR2 (fun y hy => (hg.hΓ y hy).1) b).comp continuous_snd)⟩
  have hPv : ∀ X x, P X x = ∑ a, ∑ b, F.fy n (x.1 : E3) a * X a b * F.fy n (x.2 : E3) b := fun X x => rfl
  have hPn : ∀ X, ‖P X‖ ≤ Φ0 ^ 2 * Real.sqrt (∑ a, ∑ b, ‖X a b‖ ^ 2) := fun X => by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
    rw [hPv, pow_two]
    exact dbl_cs _ _ X hΦ00 hΦ00 ((FM.fy_sq _).trans (by gcongr; exact hinc _ x.1.2)) ((FM.fy_sq _).trans (by gcongr; exact hinc _ x.2.2))
  let PL : Matrix (WI n) (WI n) ℂ →ₗ[ℝ] C(S.Γ × S.Γ, ℂ) :=
    { toFun := P
      map_add' := fun X Y => by
        ext x; rw [ContinuousMap.add_apply, hPv, hPv, hPv, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => by rw [Matrix.add_apply]; ring
      map_smul' := fun r X => by
        ext x; rw [RingHom.id_apply, ContinuousMap.smul_apply, hPv, hPv, Complex.real_smul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by rw [Matrix.smul_apply, Complex.real_smul]; ring }
  -- test functionals
  let ρ : Fin (2 * m) → Matrix (WI n) (WI n) ℂ →ₗ[ℝ] ℝ := fun j =>
    (if (j : ℕ) % 2 = 0 then Complex.reLm else Complex.imLm).comp ((κ ⟨(j : ℕ) / 2, by have := j.2; omega⟩).toLinearMap.comp PL)
  have hρb : ∀ j X, |ρ j X| ≤ Φ0 ^ 2 * Real.sqrt (∑ a, ∑ b, ‖X a b‖ ^ 2) := fun j X => by
    have h1 : ‖κ ⟨(j : ℕ) / 2, by have := j.2; omega⟩ (P X)‖ ≤ Φ0 ^ 2 * Real.sqrt (∑ a, ∑ b, ‖X a b‖ ^ 2) :=
      ((κ _).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hκ _)).trans (hPn X))
    by_cases hj : (j : ℕ) % 2 = 0
    · have : ρ j X = (κ ⟨(j : ℕ) / 2, by have := j.2; omega⟩ (P X)).re := by simp only [ρ, hj, if_true]; rfl
      rw [this]; exact (Complex.abs_re_le_norm _).trans h1
    · have : ρ j X = (κ ⟨(j : ℕ) / 2, by have := j.2; omega⟩ (P X)).im := by simp only [ρ, hj, if_false]; rfl
      rw [this]; exact (Complex.abs_im_le_norm _).trans h1
  have hMb : ∀ j a b, ‖Mrep (ρ j) a b‖ ≤ Φ0 ^ 2 := fun j a b => by
    have h1 := riesz_norm (ρ j) (B := Φ0 ^ 2) (by positivity) fun X _ => hρb j X
    have h2 : ‖Mrep (ρ j) a b‖ ^ 2 ≤ ∑ a, ∑ b, ‖Mrep (ρ j) a b‖ ^ 2 :=
      (Finset.single_le_sum (f := fun b => ‖Mrep (ρ j) a b‖ ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, ‖Mrep (ρ j) a b‖ ^ 2) (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _) (Finset.mem_univ a))
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (h2.trans h1)
  obtain ⟨J, qp, qm, Kp, Km, a1, a2, aJ, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := HM n hn m hm hmδ (fun j => Mrep (ρ j)) (fun j => Mrep_symm (ρ j)) hMb
  refine ⟨J, qp, qm, a1, a2, aJ, a3, a4, fun i => ?_, a11⟩
  have hsym : ∀ (q : S.KK) (K : XR F.R →L[ℂ] XR F.R), ‖q.1‖ ≤ min εp (1 / (2 * (F.CG + 1))) → MulBy K (fun z => (q.1 z).re) → (F.Xi n (TK (F.Gn n) K))ᵀ = F.Xi n (TK (F.Gn n) K) := by
    intro q K hq hK
    refine FM.TK_xi_symm hK.sym ?_
    have hKn : ‖K‖ ≤ 1 / (2 * (F.CG + 1)) := (mul_norm (norm_nonneg _) hK fun z => (Complex.abs_re_le_norm _).trans (q.1.norm_coe_le_norm z)).trans (hq.trans (min_le_right _ _))
    refine (comp_small (F.Gn_norm n) hKn hCG).trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hW : ∀ (q : S.KK) (K : XR F.R →L[ℂ] XR F.R), ‖q.1‖ ≤ min εp (1 / (2 * (F.CG + 1))) → (∀ z ∉ ball (0 : E3) F.R, q.1 z = 0) → MulBy K (fun z => (q.1 z).re) →
      ‖S.WC q - P (F.Xi n (TK (F.Gn n) K))‖ ≤ Cp * (1 / 4) ^ n := by
    intro q K hq hq0 hK
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
    have h1 := HP n q.1 K (hq.trans (min_le_left _ _)) q.2.2 hq0 hK x.1 x.1.2 x.2 x.2.2
    rw [ContinuousMap.sub_apply, hPv, ← FM.pt_eq]
    have e : S.WC q x = Wq F.k S.hDm S.hD q.1 (embC (x.1 : E3)) (embC (x.2 : E3)) := by rw [hg.hk]; rfl
    rw [e]; exact h1
  have hdat : ∀ (K : XR F.R →L[ℂ] XR F.R), (F.Xi n (TK (F.Gn n) K))ᵀ = F.Xi n (TK (F.Gn n) K) → ∀ j, F.Dat (fun j => Mrep (ρ j)) K j = ρ j (F.Xi n (TK (F.Gn n) K)) := by
    intro K hs j
    rw [riesz_sym (ρ j) hs, ← FM.LamM_tr]; rfl
  obtain ⟨Xp, hXp⟩ : ∃ Xp, Xp = F.Xi n (TK (F.Gn n) Kp) := ⟨_, rfl⟩
  obtain ⟨Xm, hXm⟩ : ∃ Xm, Xm = F.Xi n (TK (F.Gn n) Km) := ⟨_, rfl⟩
  have hj : ∀ j, |ρ j Xp - ρ j Xm| ≤ Real.exp (-n) := fun j => by
    have h1 := (PiLp.norm_apply_le (F.Dat (fun j => Mrep (ρ j)) Kp - F.Dat (fun j => Mrep (ρ j)) Km) j).trans a10
    rw [PiLp.sub_apply, hdat Kp (hsym qp Kp a5 a8) j, hdat Km (hsym qm Km a6 a9) j, ← hXp, ← hXm] at h1
    exact h1
  have h0' := hj ⟨2 * i, by have := i.2; omega⟩
  have h1' := hj ⟨2 * i + 1, by have := i.2; omega⟩
  have e0 : ∀ X, ρ ⟨2 * i, by have := i.2; omega⟩ X = (κ i (P X)).re := fun X => by
    have h2 : (2 * (i : ℕ)) % 2 = 0 := by omega
    have h3 : (⟨2 * (i : ℕ) / 2, by have := i.2; omega⟩ : Fin m) = i := Fin.ext (by simp)
    simp only [ρ, h2, if_true]
    change (κ ⟨2 * (i : ℕ) / 2, _⟩ (P X)).re = _
    rw [h3]
  have e1 : ∀ X, ρ ⟨2 * i + 1, by have := i.2; omega⟩ X = (κ i (P X)).im := fun X => by
    have h2 : ¬ (2 * (i : ℕ) + 1) % 2 = 0 := by omega
    have h3 : (⟨(2 * (i : ℕ) + 1) / 2, by have := i.2; omega⟩ : Fin m) = i := Fin.ext (by simp; omega)
    simp only [ρ, h2, if_false]
    change (κ ⟨(2 * (i : ℕ) + 1) / 2, _⟩ (P X)).im = _
    rw [h3]
  rw [e0, e0, ← Complex.sub_re] at h0'
  rw [e1, e1, ← Complex.sub_im] at h1'
  have h2 : ‖κ i (P Xp) - κ i (P Xm)‖ ≤ 2 * Real.exp (-n) := (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  have h3 : ∀ X Y, ‖κ i X - κ i Y‖ ≤ ‖X - Y‖ := fun X Y => by rw [← map_sub]; exact ((κ i).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hκ i))
  have hp := (h3 _ _).trans (hW qp Kp a5 (fun z hz => (a7 z hz).1) a8)
  have hm' := (h3 _ _).trans (hW qm Km a6 (fun z hz => (a7 z hz).2) a9)
  rw [← hXp] at hp
  rw [← hXm] at hm'
  have h4 : (1 / 4 : ℝ) ^ n ≤ Real.exp (-n) := by
    have : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; apply inv_anti₀ (Real.exp_pos _); have := Real.exp_one_lt_d9; linarith
    calc (1 / 4 : ℝ) ^ n ≤ Real.exp (-1) ^ n := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h5 : κ i (S.WC qp) - κ i (S.WC qm) = (κ i (S.WC qp) - κ i (P Xp)) + (κ i (P Xp) - κ i (P Xm)) - (κ i (S.WC qm) - κ i (P Xm)) := by ring
  rw [h5]
  have h6 := norm_sub_le ((κ i (S.WC qp) - κ i (P Xp)) + (κ i (P Xp) - κ i (P Xm))) (κ i (S.WC qm) - κ i (P Xm))
  have h7 := norm_add_le (κ i (S.WC qp) - κ i (P Xp)) (κ i (P Xp) - κ i (P Xm))
  have h8 : Cp * (1 / 4) ^ n ≤ Cp * Real.exp (-n) := by gcongr
  linarith


set_option maxHeartbeats 1000000 in
/-- **The third term of th:rate**: when `m(log L)^8 ≤ δL^4`, the risk is
`≥ c[(m^{1/4} + log L)(log L)²]^{-(s-t)}`. -/
theorem rate_third (S : Setup) (h0 : (0 : E3) ∈ interior S.K) {σ : ℕ} (hσ : S.s = σ) (hM : 0 < S.M) {t : ℝ} (ht0 : 0 ≤ t) (hts : t < S.s) :
    ∃ (c δ L₀ : ℝ), 0 < c ∧ 0 < δ ∧ ∀ L ≥ L₀, ∀ (m : ℕ) (κ : Fin m → C(S.Γ × S.Γ, ℂ) →L[ℝ] ℂ), (∀ i, ‖κ i‖ ≤ 1) →
      (m : ℝ) * Real.log L ^ 8 ≤ δ * L ^ 4 →
      ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (dat : S.KK → Y), (∀ q1 q2, ‖dat q1 - dat q2‖ ≤ ‖dLin κ q1 - dLin κ q2‖) →
      ENNReal.ofReal (c * (((m : ℝ) ^ (1 / 4 : ℝ) + Real.log L) * Real.log L ^ 2) ^ (-(S.s - t))) ≤
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) dat 0) (Real.sqrt m * Real.exp (-L)) := by
  obtain ⟨ct, C, hct, hC, H⟩ := main_lin2 S h0 hσ hM ht0 hts
  obtain ⟨p, hp⟩ : ∃ p, p = S.s - t := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; linarith
  rw [← hp] at H ⊢
  obtain ⟨δ, CJ, n₀, hδ, hCJ, H⟩ := H 1 one_pos
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 12 * CJ + 1 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = δ / 32 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hlog : ∃ L₁ : ℝ, ∀ L ≥ L₁, Real.log L ^ 8 ≤ c * L ^ 4 := by
    have h1 := (Real.isLittleO_pow_log_id_atTop (n := 8)).bound hc0
    obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.mp h1
    refine ⟨max L₁ 1, fun L hL => ?_⟩
    have h2 := hL₁ L ((le_max_left _ _).trans hL)
    have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
    have hl := Real.log_nonneg hL1
    simp only [id] at h2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith)] at h2
    refine h2.trans ?_
    have : L ≤ L ^ 4 := le_self_pow₀ hL1 (by norm_num)
    gcongr
  obtain ⟨L₁, hL₁⟩ := hlog
  refine ⟨ct / 2 * K ^ (-p), c, max (max L₁ 3) (max n₀ (Real.log (C + 1))), by positivity, hc0,
    fun L hL m κ hκ hmL Y _ _ dat hdat => ?_⟩
  have l1 : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have l2 : 3 ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have l3 : (n₀ : ℝ) ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have l4 : Real.log (C + 1) ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL0 : 0 < L := by linarith
  have hlL : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]; have := Real.exp_one_lt_d9; linarith
  obtain ⟨κ', hκ'⟩ : ∃ κ' : Fin (m + 1) → C(S.Γ × S.Γ, ℂ) →L[ℝ] ℂ, κ' = fun i : Fin (m + 1) => if h : (i : ℕ) < m then κ ⟨i, h⟩ else 0 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈2 * L⌉₊ := ⟨_, rfl⟩
  have hnl : 2 * L ≤ n := by rw [hn]; exact Nat.le_ceil _
  have hnu : (n : ℝ) ≤ 3 * L := by rw [hn]; have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * L); linarith
  have hnn : n₀ ≤ n := by
    have : (n₀ : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : Real.log n ≤ 2 * Real.log L := by
    calc Real.log n ≤ Real.log (L ^ 2) := Real.log_le_log hn0 (by nlinarith)
      _ = _ := by rw [Real.log_pow]; push_cast; ring
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hcond : ((m + 1 : ℕ) : ℝ) * Real.log n ^ 8 ≤ δ * (n : ℝ) ^ 4 := by
    have b1 := hL₁ L l1
    have b2 : (m : ℝ) * Real.log L ^ 8 ≤ c * L ^ 4 := hmL
    calc ((m + 1 : ℕ) : ℝ) * Real.log n ^ 8 ≤ ((m : ℝ) + 1) * (2 * Real.log L) ^ 8 := by push_cast; gcongr
      _ = 256 * (m * Real.log L ^ 8 + Real.log L ^ 8) := by ring
      _ ≤ 256 * (c * L ^ 4 + c * L ^ 4) := by gcongr
      _ = δ * (2 * L) ^ 4 := by rw [hc]; ring
      _ ≤ δ * (n : ℝ) ^ 4 := by gcongr
  obtain ⟨J, qp, qm, a1, a2, aJ, a3, a4, a5, a6⟩ := H n hnn (m + 1) (by omega) hcond κ' (fun i => by
    rw [hκ']; dsimp only
    by_cases h : (i : ℕ) < m
    · rw [dif_pos h]; exact hκ _
    · rw [dif_neg h, norm_zero]; exact zero_le_one)
  have hexp : C * Real.exp (-n) ≤ 2 * Real.exp (-L) := by
    have b1 : C + 1 ≤ Real.exp L := by rwa [← Real.log_le_iff_le_exp (by linarith)]
    have b2 : Real.exp (-(n : ℝ)) ≤ Real.exp (-L) * Real.exp (-L) := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have b3 := Real.exp_pos (-L)
    calc C * Real.exp (-n) ≤ Real.exp L * (Real.exp (-L) * Real.exp (-L)) := by gcongr; linarith
      _ = Real.exp (-L) := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ _ := by linarith
  have hd : ‖dat qp - dat qm‖ ≤ 2 * (Real.sqrt m * Real.exp (-L)) := by
    refine (hdat qp qm).trans ?_
    have b1 := vec_le (u := dLin κ qp - dLin κ qm) (F := 2 * Real.exp (-L)) (by positivity) fun i => by
      have h1 := a5 ⟨i, by have := i.2; omega⟩
      have h2 : κ' ⟨i, by have := i.2; omega⟩ = κ i := by rw [hκ']; dsimp only; rw [dif_pos i.2]
      rw [h2] at h1
      exact h1.trans hexp
    refine b1.trans (le_of_eq (by ring))
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast a1
  -- `J ≤ K Y`
  set Yv := ((m : ℝ) ^ (1 / 4 : ℝ) + Real.log L) * Real.log L ^ 2 with hYv
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hmq : 0 ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hY0 : 0 < Yv := by rw [hYv]; positivity
  have hJY : (J : ℝ) ≤ K * Yv := by
    have b1 : ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) + 1 := by
      push_cast
      have := Real.rpow_add_le_add_rpow hm0 zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      rwa [Real.one_rpow] at this
    have b2 : ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) + Real.log n ≤ 3 * ((m : ℝ) ^ (1 / 4 : ℝ) + Real.log L) := by linarith
    have b3 : Real.log n ^ 2 ≤ 4 * Real.log L ^ 2 := by nlinarith
    have b4 : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) + Real.log n := by positivity
    have b5 : (((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) + Real.log n) * Real.log n ^ 2 ≤ 12 * Yv := by
      rw [hYv]
      calc _ ≤ (3 * ((m : ℝ) ^ (1 / 4 : ℝ) + Real.log L)) * (4 * Real.log L ^ 2) := mul_le_mul b2 b3 (by positivity) (by positivity)
        _ = _ := by ring
    have b6 := mul_le_mul_of_nonneg_left b5 hCJ
    calc (J : ℝ) ≤ CJ * ((((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) + Real.log n) * Real.log n ^ 2) := aJ
      _ ≤ CJ * (12 * Yv) := b6
      _ ≤ K * Yv := by rw [hK]; nlinarith
  have hsep : 2 * (ct / 2 * K ^ (-p) * Yv ^ (-p)) ≤ hsN t (fun x => qp.1 x - qm.1 x) := by
    refine le_trans ?_ a6
    have b1 : (K * Yv) ^ (-p) ≤ (J : ℝ) ^ (-p) := Real.rpow_le_rpow_of_nonpos hJ0 hJY (by linarith)
    rw [Real.mul_rpow hK0.le hY0.le] at b1
    calc 2 * (ct / 2 * K ^ (-p) * Yv ^ (-p)) = ct * (K ^ (-p) * Yv ^ (-p)) := by ring
      _ ≤ _ := by gcongr
  have hlow := risk_low (S := S) hts.le ht0 a3 a4 hd hsep
  exact hlow


/-- **th:rate**: for all `m ≥ 1`, `L ≥ L₀` (`ε = e^{-L}`),
`c max{L^{-(s-t)}, m^{-(s-t)/3}, [m^{1/4}(log L)²]^{-(s-t)}} ≤ R ≤ C max{m^{-(s-t)/4}, L^{-(s-t)}}`;
the upper bound is attained for both observation maps by one list of `m` distinct point pairs in `U`.
Conditional on Borsuk–Ulam (used only for the term `m^{-(s-t)/3}`). -/
theorem th_rate_v11 (hBU : BorsukUlam) (X : S.ExtR) {σΓ : Measure S.Γ} (hσΓ : SurfDens σΓ) {U : Set (S.Γ × S.Γ)} (hU : MeasurableSet U)
    (hUX : U ⊆ OffDiag S.Γ) (hUpos : 0 < (σΓ.prod σΓ) U) (h0 : (0 : E3) ∈ interior S.K) {n : ℕ} (hn : S.s = n) (hM : 0 < S.M)
    {t : ℝ} (ht : 0 ≤ t) (hts : t < S.s) :
    ∃ c C L₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ L₀ ∧ ∀ m : ℕ, 1 ≤ m →
      (∀ (z : Fin m → S.Γ × S.Γ) (L : ℝ), L₀ ≤ L →
        ENNReal.ofReal (c * max (max (L ^ (-(S.s - t))) ((m : ℝ) ^ (-(S.s - t) / 3))) (((m : ℝ) ^ (1 / 4 : ℝ) * Real.log L ^ 2) ^ (-(S.s - t)))) ≤
          minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dMZ z) 0) (Real.sqrt m * Real.exp (-L)) ∧
        ENNReal.ofReal (c * max (max (L ^ (-(S.s - t))) ((m : ℝ) ^ (-(S.s - t) / 3))) (((m : ℝ) ^ (1 / 4 : ℝ) * Real.log L ^ 2) ^ (-(S.s - t)))) ≤
          minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dCZ z) 0) (Real.sqrt m * Real.exp (-L))) ∧
      ∃ z : Fin m → S.Γ × S.Γ, Function.Injective z ∧ (∀ i, z i ∈ U) ∧ ∀ L : ℝ, 1 ≤ L →
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dMZ z) 0) (Real.sqrt m * Real.exp (-L)) ≤
          ENNReal.ofReal (C * max ((m : ℝ) ^ (-(S.s - t) / 4)) (L ^ (-(S.s - t)))) ∧
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dCZ z) 0) (Real.sqrt m * Real.exp (-L)) ≤
          ENNReal.ofReal (C * max ((m : ℝ) ^ (-(S.s - t) / 4)) (L ^ (-(S.s - t)))) := by
  obtain ⟨c0, C, hc0, hC, HS⟩ := th_sample hBU X hσΓ hU hUX hUpos h0 hn hM ht hts
  obtain ⟨c3, δ, L₃, hc3, hδ, H3⟩ := rate_third S h0 hn hM ht hts
  obtain ⟨p, hp⟩ : ∃ p, p = S.s - t := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; linarith
  rw [← hp] at HS ⊢
  rw [← hp] at H3
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = min (min c0 (c0 * δ ^ (p / 4))) (c3 * 2 ^ (-p)) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcd]; exact lt_min (lt_min hc0 (by positivity)) (by positivity)
  have hcc0 : c ≤ c0 := by rw [hcd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hcδ : c ≤ c0 * δ ^ (p / 4) := by rw [hcd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hc3' : c ≤ c3 * 2 ^ (-p) := by rw [hcd]; exact min_le_right _ _
  refine ⟨c, C, max L₃ 3, hc, hC, by linarith [le_max_right L₃ 3], fun m hm => ⟨fun z L hL => ?_, ?_⟩⟩
  · have hL3 : L₃ ≤ L := (le_max_left _ _).trans hL
    have hL0 : 3 ≤ L := (le_max_right _ _).trans hL
    have hLpos : 0 < L := by linarith
    have hε : Real.exp (-L) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have hlogε : Real.log (1 / Real.exp (-L)) = L := by rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
    obtain ⟨S1, S2⟩ := (HS m hm).1 z (Real.exp (-L)) (Real.exp_pos _).le hε
    rw [hlogε] at S1 S2
    have hlL : 1 ≤ Real.log L := by
      rw [Real.le_log_iff_exp_le hLpos]; have := Real.exp_one_lt_d9; linarith
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (0 : ℝ) ≤ m := by linarith
    -- the third of the three terms
    set Y0 := (m : ℝ) ^ (1 / 4 : ℝ) * Real.log L ^ 2 with hY0
    have hmq1 : 1 ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
    have hY0pos : 0 < Y0 := by rw [hY0]; positivity
    -- key point: for any observation `R`, all three terms are controlled
    have key : ∀ R : ENNReal, ENNReal.ofReal (c0 * max ((m : ℝ) ^ (-p / 3)) (L ^ (-p))) ≤ R →
        ((m : ℝ) * Real.log L ^ 8 ≤ δ * L ^ 4 →
          ENNReal.ofReal (c3 * (((m : ℝ) ^ (1 / 4 : ℝ) + Real.log L) * Real.log L ^ 2) ^ (-p)) ≤ R) →
        ENNReal.ofReal (c * max (max (L ^ (-p)) ((m : ℝ) ^ (-p / 3))) (Y0 ^ (-p))) ≤ R := by
      intro R hR1 hR3
      have hmax : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ENNReal.ofReal b ≤ R → ENNReal.ofReal a ≤ R := fun a b _ hab h => (ENNReal.ofReal_le_ofReal hab).trans h
      have hL1 : ENNReal.ofReal (c0 * L ^ (-p)) ≤ R := hmax _ _ (by positivity) (by gcongr; exact le_max_right _ _) hR1
      have hM3 : ENNReal.ofReal (c0 * (m : ℝ) ^ (-p / 3)) ≤ R := hmax _ _ (by positivity) (by gcongr; exact le_max_left _ _) hR1
      have hT : ENNReal.ofReal (c * Y0 ^ (-p)) ≤ R := by
        by_cases hbig : (m : ℝ) * Real.log L ^ 8 ≤ δ * L ^ 4
        · by_cases hsmall : Real.log L ≤ (m : ℝ) ^ (1 / 4 : ℝ)
          · -- `(m^{1/4} + log L)(log L)² ≤ 2Y₀`
            have h1 : ((m : ℝ) ^ (1 / 4 : ℝ) + Real.log L) * Real.log L ^ 2 ≤ 2 * Y0 := by
              rw [hY0]; nlinarith [sq_nonneg (Real.log L)]
            have h2 : (2 * Y0) ^ (-p) ≤ (((m : ℝ) ^ (1 / 4 : ℝ) + Real.log L) * Real.log L ^ 2) ^ (-p) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
            rw [Real.mul_rpow (by norm_num) hY0pos.le] at h2
            refine hmax _ _ (by positivity) ?_ (hR3 hbig)
            calc c * Y0 ^ (-p) ≤ c3 * 2 ^ (-p) * Y0 ^ (-p) := by gcongr
              _ = c3 * (2 ^ (-p) * Y0 ^ (-p)) := by ring
              _ ≤ _ := by gcongr
          · -- `m^{1/4} < log L`: `Y₀ ≥ m^{1/3}`
            push_neg at hsmall
            have h1 : (m : ℝ) ^ (1 / 3 : ℝ) ≤ Y0 := by
              have e1 : (m : ℝ) ^ (1 / 3 : ℝ) = (m : ℝ) ^ (1 / 4 : ℝ) * ((m : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 3 : ℝ) := by
                rw [← Real.rpow_mul hm0, ← Real.rpow_add (by linarith)]; norm_num
              have e2 : ((m : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 3 : ℝ) ≤ Real.log L ^ 2 := by
                calc ((m : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 3 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_self_of_one_le hmq1 (by norm_num)
                  _ ≤ Real.log L := hsmall.le
                  _ ≤ Real.log L ^ 2 := le_self_pow₀ hlL (by norm_num)
              rw [e1, hY0]; gcongr
            have h2 : Y0 ^ (-p) ≤ ((m : ℝ) ^ (1 / 3 : ℝ)) ^ (-p) := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
            rw [← Real.rpow_mul hm0, show (1 / 3 : ℝ) * -p = -p / 3 by ring] at h2
            exact hmax _ _ (by positivity) (mul_le_mul hcc0 h2 (by positivity) hc0.le) hM3
        · -- `m(log L)^8 > δL^4`: `Y₀ > δ^{1/4} L`
          push_neg at hbig
          have h1 : δ ^ (1 / 4 : ℝ) * L ≤ Y0 := by
            have a1 : (δ * L ^ 4) ^ (1 / 4 : ℝ) ≤ ((m : ℝ) * Real.log L ^ 8) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hbig.le (by norm_num)
            have a2 : (δ * L ^ 4) ^ (1 / 4 : ℝ) = δ ^ (1 / 4 : ℝ) * L := by
              rw [Real.mul_rpow hδ.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num
            have a3 : ((m : ℝ) * Real.log L ^ 8) ^ (1 / 4 : ℝ) = Y0 := by
              rw [Real.mul_rpow hm0 (by positivity), ← Real.rpow_natCast (Real.log L) 8, ← Real.rpow_mul (by linarith), hY0]
              norm_num
            rw [a2, a3] at a1; exact a1
          have h2 : Y0 ^ (-p) ≤ (δ ^ (1 / 4 : ℝ) * L) ^ (-p) := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
          rw [Real.mul_rpow (by positivity) hLpos.le, ← Real.rpow_mul hδ.le] at h2
          refine hmax _ _ (by positivity) ?_ hL1
          calc c * Y0 ^ (-p) ≤ c * (δ ^ (1 / 4 * -p) * L ^ (-p)) := by gcongr
            _ ≤ c0 * δ ^ (p / 4) * (δ ^ (1 / 4 * -p) * L ^ (-p)) := by gcongr
            _ = c0 * L ^ (-p) * (δ ^ (p / 4) * δ ^ (1 / 4 * -p)) := by ring
            _ = c0 * L ^ (-p) := by rw [← Real.rpow_add hδ, show p / 4 + 1 / 4 * -p = 0 by ring, Real.rpow_zero, mul_one]
      -- combination
      have e : c * max (max (L ^ (-p)) ((m : ℝ) ^ (-p / 3))) (Y0 ^ (-p)) = max (max (c * L ^ (-p)) (c * (m : ℝ) ^ (-p / 3))) (c * Y0 ^ (-p)) := by
        rw [mul_max_of_nonneg _ _ hc.le, mul_max_of_nonneg _ _ hc.le]
      rw [e, ENNReal.ofReal_max, ENNReal.ofReal_max]
      refine max_le (max_le ?_ ?_) hT
      · exact (ENNReal.ofReal_le_ofReal (by gcongr)).trans hL1
      · exact (ENNReal.ofReal_le_ofReal (by gcongr)).trans hM3
    have eM : ∀ q : S.KK, dLin (fun i => evR (z i)) q = dCZ z q := fun q => rfl
    refine ⟨key _ S1 fun hb => H3 L hL3 m (fun i => evR (z i)) (fun i => evR_norm _) hb (dMZ z) (fun q1 q2 => by rw [eM, eM]; exact dM_le_dC z q1 q2),
      key _ S2 fun hb => H3 L hL3 m (fun i => evR (z i)) (fun i => evR_norm _) hb (dCZ z) (fun q1 q2 => by rw [eM, eM])⟩
  · obtain ⟨z, z1, z2, z3⟩ := (HS m hm).2
    refine ⟨z, z1, z2, fun L hL => ?_⟩
    have hε : Real.exp (-L) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have hlogε : Real.log (1 / Real.exp (-L)) = L := by rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
    have h := z3 (Real.exp (-L)) (Real.exp_pos _).le hε
    rw [hlogε] at h
    exact h

end Setup
end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.main_lin2
#print axioms PaperVerify.IM8.Setup.rate_third
#print axioms PaperVerify.IM8.Setup.th_rate_v11
