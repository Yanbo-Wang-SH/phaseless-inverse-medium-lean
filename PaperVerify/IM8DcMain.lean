import PaperVerify.IM8DcDecay

/-!
# lem:decay: main theorem
-/

open MeasureTheory Metric Set Matrix Filter Topology
open scoped Matrix.Norms.Frobenius

namespace PaperVerify.IM8

set_option maxRecDepth 20000 in
theorem num_decay {n l : ℕ} (hn : 1 ≤ n) {C C1 C2 β Rv p4 p6 CB : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hCB : 0 ≤ CB) (hβ : 0 < β) (hRv : 0 < Rv)
    (hp4 : 0 ≤ p4) (hp6 : 0 ≤ p6) (hCd : C = 16 * ((C1 * (2 * CB) ^ 2) + 2 * (C2 * (2 * CB) ^ 2 * (52 * C1)) + 2 * (C1 * (2 * CB) + C2 * (2 * CB) * (52 * C1)))) :
    16 * (n : ℝ) ^ 4 * ((C1 * (n : ℝ) ^ 64 * β⁻¹ * (Rv ^ 2)⁻¹) * ((Real.sqrt 2 * Real.exp p6) * (CB * (n : ℝ) ^ 8 * (1 / 4) ^ l)) ^ 2 +
      2 * ((C2 * (n : ℝ) ^ 4) * ((Real.sqrt 2 * Real.exp p6) * (CB * (n : ℝ) ^ 8 * (1 / 4) ^ l)) ^ 2 *
        (26 * Real.exp p4 ^ 3 * ((Real.sqrt 2 * Real.exp p6) * (C1 * (n : ℝ) ^ 64 * β⁻¹ * (Rv ^ 2)⁻¹)))) +
      2 * ((C1 * (n : ℝ) ^ 64 * β⁻¹ * (Rv ^ 2)⁻¹) * ((Real.sqrt 2 * Real.exp p6) * (CB * (n : ℝ) ^ 8 * (1 / 4) ^ l)) +
        (C2 * (n : ℝ) ^ 4) * ((Real.sqrt 2 * Real.exp p6) * (CB * (n : ℝ) ^ 8 * (1 / 4) ^ l)) *
          (26 * Real.exp p4 ^ 3 * ((Real.sqrt 2 * Real.exp p6) * (C1 * (n : ℝ) ^ 64 * β⁻¹ * (Rv ^ 2)⁻¹))))) ≤
      C * (n : ℝ) ^ 88 * β⁻¹ * (Rv ^ 2)⁻¹ * Real.exp (3 * p4 + 3 * p6) * (1 / 4) ^ l := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨g, hg⟩ : ∃ g, g = β⁻¹ * (Rv ^ 2)⁻¹ := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp p6 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = Real.exp p4 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (1 / 4 : ℝ) ^ l := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [hX]; exact Real.one_le_exp hp6
  have hU1 : 1 ≤ U := by rw [hU]; exact Real.one_le_exp hp4
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq1 : q ≤ 1 := by rw [hq]; exact pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.sqrt 2 := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
  have hσ2 : σ ≤ 2 := by rw [hσ]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have eE : Real.exp (3 * p4 + 3 * p6) = U ^ 3 * X ^ 3 := by rw [hU, hX, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  rw [eE, ← hX, ← hU, ← hq, ← hσ]
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (n : ℝ) := ⟨_, rfl⟩
  rw [← hN] at hn1 ⊢
  have hN0 : 0 ≤ N := by linarith
  have hT0 : 0 ≤ (σ * X) * (CB * N ^ 8 * q) := by positivity
  have hT : (σ * X) * (CB * N ^ 8 * q) ≤ 2 * CB * N ^ 8 * X * q := by
    calc _ ≤ (2 * X) * (CB * N ^ 8 * q) := by gcongr
      _ = _ := by ring
  have hL : C1 * N ^ 64 * β⁻¹ * (Rv ^ 2)⁻¹ = C1 * N ^ 64 * g := by rw [hg]; ring
  have hM : 26 * U ^ 3 * ((σ * X) * (C1 * N ^ 64 * g)) ≤ 52 * C1 * N ^ 64 * U ^ 3 * X * g := by
    calc _ ≤ 26 * U ^ 3 * ((2 * X) * (C1 * N ^ 64 * g)) := by gcongr
      _ = _ := by ring
  rw [hL]
  obtain ⟨T, hTd⟩ : ∃ T, T = (σ * X) * (CB * N ^ 8 * q) := ⟨_, rfl⟩
  rw [← hTd] at hT0 hT ⊢
  have hTs : T ^ 2 ≤ (2 * CB) ^ 2 * N ^ 16 * X ^ 2 * q := by
    calc T ^ 2 ≤ (2 * CB * N ^ 8 * X * q) ^ 2 := by gcongr
      _ = (2 * CB) ^ 2 * N ^ 16 * X ^ 2 * (q * q) := by ring
      _ ≤ (2 * CB) ^ 2 * N ^ 16 * X ^ 2 * (q * 1) := by gcongr
      _ = _ := by ring
  have pw : ∀ {i j : ℕ}, i ≤ j → N ^ i ≤ N ^ j := fun h => pow_le_pow_right₀ hn1 h
  have pX : ∀ {i j : ℕ}, i ≤ j → X ^ i ≤ X ^ j := fun h => pow_le_pow_right₀ hX1 h
  have pU : (1 : ℝ) ≤ U ^ 3 := one_le_pow₀ hU1
  have t1 : C1 * N ^ 64 * g * T ^ 2 ≤ C1 * (2 * CB) ^ 2 * (N ^ 84 * (U ^ 3 * X ^ 3) * g * q) := by
    calc _ ≤ C1 * N ^ 64 * g * ((2 * CB) ^ 2 * N ^ 16 * X ^ 2 * q) := by gcongr
      _ = C1 * (2 * CB) ^ 2 * (N ^ 80 * (1 * X ^ 2) * g * q) := by ring
      _ ≤ _ := by gcongr <;> first | assumption | (apply pw; norm_num) | (apply pX; norm_num) | norm_num
  have t2 : C2 * N ^ 4 * T ^ 2 * (26 * U ^ 3 * ((σ * X) * (C1 * N ^ 64 * g))) ≤ C2 * (2 * CB) ^ 2 * (52 * C1) * (N ^ 84 * (U ^ 3 * X ^ 3) * g * q) := by
    calc _ ≤ C2 * N ^ 4 * ((2 * CB) ^ 2 * N ^ 16 * X ^ 2 * q) * (52 * C1 * N ^ 64 * U ^ 3 * X * g) := by gcongr
      _ = _ := by ring
  have t3 : C1 * N ^ 64 * g * T ≤ C1 * (2 * CB) * (N ^ 84 * (U ^ 3 * X ^ 3) * g * q) := by
    calc _ ≤ C1 * N ^ 64 * g * (2 * CB * N ^ 8 * X * q) := by gcongr
      _ = C1 * (2 * CB) * (N ^ 72 * (1 * X ^ 1) * g * q) := by ring
      _ ≤ _ := by gcongr <;> first | assumption | (apply pw; norm_num) | (apply pX; norm_num) | norm_num
  have t4 : C2 * N ^ 4 * T * (26 * U ^ 3 * ((σ * X) * (C1 * N ^ 64 * g))) ≤ C2 * (2 * CB) * (52 * C1) * (N ^ 84 * (U ^ 3 * X ^ 3) * g * q) := by
    calc _ ≤ C2 * N ^ 4 * (2 * CB * N ^ 8 * X * q) * (52 * C1 * N ^ 64 * U ^ 3 * X * g) := by gcongr
      _ = C2 * (2 * CB) * (52 * C1) * (N ^ 76 * (U ^ 3 * X ^ 2) * g * q) := by ring
      _ ≤ _ := by gcongr <;> first | assumption | (apply pw; norm_num) | (apply pX; norm_num) | norm_num
  obtain ⟨Wt, hWt⟩ : ∃ Wt, Wt = N ^ 84 * (U ^ 3 * X ^ 3) * g * q := ⟨_, rfl⟩
  rw [← hWt] at t1 t2 t3 t4
  calc _ ≤ 16 * N ^ 4 * (C1 * (2 * CB) ^ 2 * Wt + 2 * (C2 * (2 * CB) ^ 2 * (52 * C1) * Wt) + 2 * (C1 * (2 * CB) * Wt + C2 * (2 * CB) * (52 * C1) * Wt)) := by gcongr
    _ = _ := by rw [hWt, hCd, hg]; ring

namespace FM

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **lem:decay**. `24k < r²` is (count), with `r = |{a : l_a ≤ l₀}|`. -/
theorem lem_decay (F : FM) (hbR : F.b ≤ F.R / 100) (hR1 : F.R ≤ 1) (Φ : Prof) {s : ℝ} (hs : 3 / 2 < s) (C₀ : ℝ) (aN : ℕ) (hC₀ : 32 ≤ C₀) (haN : 4 ≤ aN)
    {CM c₀ : ℝ} (hCM : 0 ≤ CM) (hc : 0 ≤ c₀) (hc4 : c₀ ≤ 4) :
    ∃ (Km C : ℝ) (n₀ : ℕ), 1 ≤ Km ∧ 0 ≤ C ∧ ∀ n ≥ n₀, ∀ (l0 : ℕ) (p1 p2 p23 p28 p4 p5 p6 : ℝ), Scl Km n l0 p1 p2 p23 p28 p4 p5 p6 →
      ∀ N₁ N₂ : Finset E3, Net F.R C₀ aN n N₁ N₂ → ∀ k ≤ 2 * n ^ 4, 24 * k < Fintype.card (JJ n l0) ^ 2 →
      ∀ (M : Fin k → Matrix (WI n) (WI n) ℂ), (∀ j, (M j)ᵀ = M j) → (∀ j a b, ‖M j a b‖ ≤ CM) → ∀ (Ab : Set E3) (β lam : ℝ), 0 < β → β ≤ 1 →
      lam = Real.exp (-(c₀ * n / 4)) → ∀ (Kt : XR F.R →L[ℂ] XR F.R) (Rv Rx RY : ℝ),
      (‖Kt‖ + Cs s * Rv + Cs s * Rx + RY) * F.CG ≤ 1 / 4 → 0 < Rv → Rv ≤ 1 / 2 →
      ∀ (v₀ : shell s (shA F.R n)) (ξ : Xsp s Ab n), WithLp.toLp 2 (v₀, ξ) ∈ Bset n (shA F.R n) Ab Rv Rx RY →
      sSup ((fun p => Vol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam (Kt + F.emP n hs (shA F.R n) Ab p)) '' Bset n (shA F.R n) Ab Rv Rx RY) ≤
        4 * Vol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam (F.KV hs n (shA F.R n) Ab Kt ξ v₀) →
      ∀ c : Fin k → ℝ, ‖∑ j, c j • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam (F.KV hs n (shA F.R n) Ab Kt ξ v₀) j‖ = 1 →
      ∀ K Kb : XR F.R →L[ℂ] XR F.R, K = F.KV hs n (shA F.R n) Ab Kt ξ v₀ → KB F Kb → Outer F Φ s N₁ N₂ p4 p6 K Kb (fun x => (iF v₀.1 x).re) →
      ∀ (l : ℕ) (a : WI n → ℝ), nm a = 1 → (∀ i, (i.1 : ℕ) < l → a i = 0) →
        |a ⬝ᵥ ((SM F n K Kb * reM (ZM F n K * (∑ j, (c j : ℂ) • M j) * (ZM F n K)ᵀ) * (SM F n K Kb)ᵀ) *ᵥ a)| ≤
          C * (n : ℝ) ^ 88 * β⁻¹ * (Rv ^ 2)⁻¹ * Real.exp (3 * p4 + 3 * p6) * (1 / 4) ^ l := by
  classical
  obtain ⟨K₁, n₁, hK₁, hn₁, H₁⟩ := steerlem F hbR hR1 Φ hs C₀ aN hC₀ haN
  obtain ⟨K₂, hK₂, H₂⟩ := outer_facts F Φ hs C₀ aN
  obtain ⟨C₃, n₃, hC₃, H₃⟩ := move_bd F hbR hs hCM hc hc4
  obtain ⟨C₄, hC₄, H₄⟩ := S_row F hbR
  have hCs := Cs_nonneg s
  have hCG := F.CG_nonneg
  have hCW := F.CW_nonneg
  obtain ⟨C2, hC2⟩ : ∃ C2, C2 = 16 * (8 * F.CG * Cs s + 16 * F.CG ^ 2 * Cs s ^ 2) := ⟨_, rfl⟩
  have hC20 : 0 ≤ C2 := by rw [hC2]; positivity
  obtain ⟨K₅, hK₅⟩ : ∃ K₅, K₅ = 4 + Real.log (64 * F.CW + 1) := ⟨_, rfl⟩
  have hlW : 0 ≤ Real.log (64 * F.CW + 1) := Real.log_nonneg (by linarith)
  have hK₅0 : 0 ≤ K₅ := by rw [hK₅]; linarith
  obtain ⟨Cf, hCf⟩ : ∃ Cf, Cf = 16 * (((C₃ + 1) * (2 * (256 * C₄)) ^ 2) + 2 * (C2 * (2 * (256 * C₄)) ^ 2 * (52 * (C₃ + 1))) +
      2 * ((C₃ + 1) * (2 * (256 * C₄)) + C2 * (2 * (256 * C₄)) * (52 * (C₃ + 1)))) := ⟨_, rfl⟩
  refine ⟨K₁ + K₂ + K₅, Cf, max n₁ n₃, by linarith, by rw [hCf]; positivity, fun n hn l0 p1 p2 p23 p28 p4 p5 p6 hS N₁ N₂ HN k hk hcount M hMs hM Ab β lam hβ hβ1 hlam Kt Rv Rx RY hsm hRv hRv1
    v₀ ξ hp hvol c hcn K Kb hKe hKb hO l a ha hal => ?_⟩
  · have hn8 : 8 ≤ n := hn₁.trans ((le_max_left _ _).trans hn)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hL : 0 ≤ Real.log n := Real.log_nonneg hn1
    obtain ⟨-, -, -, -, hp28, hp4, hp5⟩ := hS.mono (K' := 0) le_rfl (by linarith) (by omega)
    have hS1 := (hS.mono (K' := K₁) (by linarith) (by linarith) (by omega)).1
    have hS2 := (hS.mono (K' := K₂) hK₂ (by linarith) (by omega)).1
    have hS5 := (hS.mono (K' := K₅) hK₅0 (by linarith) (by omega)).1
    have hSo := (hS.mono (K' := 1) (by linarith) (by linarith) (by omega)).1
    have hp6 : 0 ≤ p6 := by have := hSo.h6; linarith
    obtain ⟨hKO, hKs, hKr⟩ := H₂ n hn8 l0 p1 p2 p23 p28 p4 p5 p6 hS2 hp28 N₁ N₂ HN K Kb _ hKb hO (fun x hx => by
      have : iF v₀.1 x = 0 := v₀.2.2 x fun hA => by have := shA_out F.hR hn8 x hA; linarith
      rw [this]; rfl)
    obtain ⟨hK, hBu, hBl, hg, S, hS', hSn, hS0⟩ := H₁ n ((le_max_left _ _).trans hn) l0 p1 p2 p23 p28 p4 p5 p6 hS1 N₁ N₂ HN K Kb _ hKb hO
    obtain ⟨c1, c2, H⟩ := H₃ n ((le_max_right _ _).trans hn) k hk M hMs hM Ab β lam hβ hβ1 hlam Kt Rv Rx RY hsm hRv hRv1 v₀ ξ hp hvol c hcn K Kb hKe hKb hKO hKs hKr
    have hdm := card_WI (n := n) (by omega)
    have hrd : (Fintype.card (JJ n l0) : ℝ) ≤ Fintype.card (WI n) := by exact_mod_cast Fintype.card_subtype_le _
    have hrm : (Fintype.card (JJ n l0) : ℝ) ≤ 16 * (n : ℝ) ^ 4 := hrd.trans hdm
    haveI : Nonempty (JJ n l0) := by
      rw [← Fintype.card_pos_iff]; by_contra h; have h0 : Fintype.card (JJ n l0) = 0 := by omega
      rw [h0] at hcount; simp at hcount
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = ZM F n K := ⟨_, rfl⟩
    -- `T₀(c) = Re(ZC₀(c)Zᵗ)`
    obtain ⟨T0, hT0⟩ : ∃ T0 : (Fin k → ℝ) →ₗ[ℝ] Matrix (WI n) (WI n) ℝ, ∀ c, T0 c = reM (Z * (∑ j, (c j : ℂ) • M j) * Zᵀ) :=
      ⟨{ toFun := fun c => reM (Z * (∑ j, (c j : ℂ) • M j) * Zᵀ)
         map_add' := fun c c' => by
           rw [← reM_add, ← Matrix.add_mul, ← Matrix.mul_add, ← Finset.sum_add_distrib]
           congr 4; funext j; erw [Pi.add_apply, Complex.ofReal_add, add_smul]
         map_smul' := fun x c => by
           have h1 : ∑ j, (((x • c) j : ℝ) : ℂ) • M j = (x : ℂ) • ∑ j, (c j : ℂ) • M j := by
             rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul]
           rw [h1, Matrix.mul_smul, Matrix.smul_mul]
           ext i j; simp [reM] }, fun _ => rfl⟩
    have hsymC : ∀ c : Fin k → ℝ, (Z * (∑ j, (c j : ℂ) • M j) * Zᵀ)ᵀ = Z * (∑ j, (c j : ℂ) • M j) * Zᵀ := by
      intro c
      have h1 : (∑ j, (c j : ℂ) • M j)ᵀ = ∑ j, (c j : ℂ) • M j := by
        rw [Matrix.transpose_sum]; exact Finset.sum_congr rfl fun j _ => by rw [Matrix.transpose_smul, hMs]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h1, Matrix.mul_assoc]
    have hT0s : ∀ c, (T0 c)ᵀ = T0 c := fun c => by rw [hT0, ← reM_t, hsymC]
    obtain ⟨A0, hA0⟩ : ∃ A0, A0 = Z * (∑ j, (c j : ℂ) • M j) * Zᵀ := ⟨_, rfl⟩
    have hA0s : A0ᵀ = A0 := by rw [hA0]; exact hsymC c
    rw [← hZ, ← hA0]
    rw [← hZ] at H
    obtain ⟨Df, hDf⟩ : ∃ Df : shell s (shA F.R n) → XR F.R →L[ℂ] XR F.R, Df = fun f => mulS hs F.R (shA F.R n) f := ⟨_, rfl⟩
    have hDn : ∀ f, ‖Df f‖ ≤ Cs s * ‖f‖ := fun f => by rw [hDf]; exact (mulS hs F.R _).le_of_opNorm_le (mulS_norm hs F.R _) f
    obtain ⟨Λ1, hΛ1⟩ : ∃ Λ1, Λ1 = (C₃ + 1) * (n : ℝ) ^ 64 * β⁻¹ * (Rv ^ 2)⁻¹ := ⟨_, rfl⟩
    have hΛ0 : 0 < Λ1 := by rw [hΛ1]; positivity
    have hri : Rv⁻¹ ≤ (Rv ^ 2)⁻¹ := by apply inv_anti₀ (by positivity); nlinarith
    have hb : ∀ f, ‖PaperVerify.IM8.p1 (SM F n K Kb) (reM A0) (imM A0) (reM (Q1 F n K Kb (Df f))) (imM (Q1 F n K Kb (Df f))) (T0 (c1 f))‖ ≤ Λ1 * ‖f‖ ∧
        ‖PaperVerify.IM8.p2 (SM F n K Kb) (reM A0) (imM A0) (reM (Q1 F n K Kb (Df f))) (imM (Q1 F n K Kb (Df f))) (T0 (c1 f)) (imM (Z * (∑ j, (c1 f j : ℂ) • M j) * Zᵀ))
          (reM (Q2 F n K Kb (Df f))) (imM (Q2 F n K Kb (Df f))) (T0 (c2 f))‖ ≤ Λ1 * ‖f‖ ^ 2 := by
      intro f
      obtain ⟨b1, b2⟩ := H f A0 _ _ hA0 rfl rfl
      rw [hT0, hT0, hDf]
      refine ⟨b1.trans ?_, b2.trans ?_⟩
      · calc _ = C₃ * (n : ℝ) ^ 64 * β⁻¹ * Rv⁻¹ * ‖f‖ := by ring
          _ ≤ (C₃ + 1) * (n : ℝ) ^ 64 * β⁻¹ * (Rv ^ 2)⁻¹ * ‖f‖ := by gcongr; linarith
          _ = _ := by rw [hΛ1]
      · calc _ = C₃ * (n : ℝ) ^ 64 * β⁻¹ * (Rv ^ 2)⁻¹ * ‖f‖ ^ 2 := by rw [div_pow]; ring
          _ ≤ (C₃ + 1) * (n : ℝ) ^ 64 * β⁻¹ * (Rv ^ 2)⁻¹ * ‖f‖ ^ 2 := by gcongr; linarith
          _ = _ := by rw [hΛ1]
    have hq1 : ∀ f a c, ‖Q1 F n K Kb (Df f) a c‖ ≤ 8 * F.CG * Cs s * ‖f‖ := fun f a c => by
      refine (Q_bd hK hKb.half (Df f) a c).1.trans ?_
      calc _ ≤ 8 * F.CG * (Cs s * ‖f‖) := by have := hDn f; gcongr
        _ = _ := by ring
    have hq2 : ∀ f a c, ‖Q2 F n K Kb (Df f) a c‖ ≤ 16 * F.CG ^ 2 * Cs s ^ 2 * ‖f‖ ^ 2 := fun f a c => by
      refine (Q_bd hK hKb.half (Df f) a c).2.trans ?_
      calc _ ≤ 16 * F.CG ^ 2 * (Cs s * ‖f‖) ^ 2 := by have := hDn f; gcongr
        _ = _ := by ring
    have hN1a : ∀ x : ℝ, 0 ≤ x → 16 * (n : ℝ) ^ 4 * (8 * F.CG * Cs s * x) ≤ C2 * (n : ℝ) ^ 4 * x := fun x hx => by
      rw [hC2]; have : 0 ≤ 16 * F.CG ^ 2 * Cs s ^ 2 := by positivity
      calc _ = 16 * (8 * F.CG * Cs s) * (n : ℝ) ^ 4 * x := by ring
        _ ≤ _ := by gcongr; linarith
    have hN1b : ∀ x : ℝ, 0 ≤ x → 16 * (n : ℝ) ^ 4 * (16 * F.CG ^ 2 * Cs s ^ 2 * x) ≤ C2 * (n : ℝ) ^ 4 * x := fun x hx => by
      rw [hC2]; have : 0 ≤ 8 * F.CG * Cs s := by positivity
      calc _ = 16 * (16 * F.CG ^ 2 * Cs s ^ 2) * (n : ℝ) ^ 4 * x := by ring
        _ ≤ _ := by gcongr; linarith
    have fr : ∀ {X : Matrix (WI n) (WI n) ℂ} {x : ℝ}, 0 ≤ x → (∀ a b, ‖X a b‖ ≤ x) → ‖reM X‖ ≤ 16 * (n : ℝ) ^ 4 * x ∧ ‖imM X‖ ≤ 16 * (n : ℝ) ^ 4 * x := fun {X x} hx h =>
      ⟨n_of_ent hx (fun a b => (Complex.abs_re_le_norm _).trans (h a b)) hdm hdm, n_of_ent hx (fun a b => (Complex.abs_im_le_norm _).trans (h a b)) hdm hdm⟩
    -- `B`
    have hE1 : 1 ≤ Real.exp p4 := Real.one_le_exp hp4
    have hlo : ∀ x : JJ n l0 → ℝ, (Real.exp p4 ^ 2)⁻¹ * (x ⬝ᵥ x) ≤ (BB (n := n) K Kb *ᵥ x) ⬝ᵥ (BB (n := n) K Kb *ᵥ x) := by
      intro x
      rw [← nm_sq, ← nm_sq]
      have h1 : (Real.exp p4)⁻¹ * nm x ≤ nm (BB (n := n) K Kb *ᵥ x) := by
        refine le_trans ?_ (hBl x)
        have := nm_nonneg x
        gcongr
        rw [← Real.exp_neg]; apply Real.exp_le_exp.mpr; have := hS1.h4L; linarith
      have h2 : 0 ≤ (Real.exp p4)⁻¹ * nm x := by have := nm_nonneg x; positivity
      calc _ = ((Real.exp p4)⁻¹ * nm x) ^ 2 := by rw [mul_pow, inv_pow]
        _ ≤ _ := by gcongr
    have hhi : ∀ x : JJ n l0 → ℝ, (BB (n := n) K Kb *ᵥ x) ⬝ᵥ (BB (n := n) K Kb *ᵥ x) ≤ Real.exp p4 ^ 2 * (x ⬝ᵥ x) := by
      intro x
      rw [← nm_sq, ← nm_sq, ← mul_pow]
      have h0 := nm_nonneg (BB (n := n) K Kb *ᵥ x)
      gcongr
      have hBn : ‖BB (n := n) (l0 := l0) K Kb‖ ≤ 16 * (n : ℝ) ^ 4 * (4 * F.CW) := n_of_ent (by positivity) hBu hdm hrm
      have h1 : nm (BB (n := n) K Kb *ᵥ x) ≤ ‖BB (n := n) (l0 := l0) K Kb‖ * nm x := by
        have h2 := dot_mul_le (BB (n := n) K Kb) (BB (n := n) K Kb *ᵥ x) x
        rw [← nm_sq, abs_of_nonneg (by positivity)] at h2
        rcases h0.eq_or_lt with h3 | h3
        · rw [← h3]; exact mul_nonneg (norm_nonneg _) (nm_nonneg _)
        · refine le_of_mul_le_mul_left ?_ h3
          calc _ = nm (BB (n := n) K Kb *ᵥ x) ^ 2 := by ring
            _ ≤ _ := h2
            _ = _ := by ring
      refine h1.trans ?_
      have h4 := nm_nonneg x
      gcongr
      refine hBn.trans ?_
      have h5 : 16 * (n : ℝ) ^ 4 * (4 * F.CW) ≤ (64 * F.CW + 1) * (n : ℝ) ^ 4 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ n) 4]
      have h6 : (64 * F.CW + 1) * (n : ℝ) ^ 4 = Real.exp (Real.log (64 * F.CW + 1) + 4 * Real.log n) := by
        rw [Real.exp_add, Real.exp_log (by linarith), show (4 : ℝ) * Real.log n = ((4 : ℕ) : ℝ) * Real.log n by norm_num, Real.exp_nat_mul, Real.exp_log (by linarith)]
      rw [h6] at h5
      refine h5.trans (Real.exp_le_exp.mpr ?_)
      have h7 := hS5.h4
      rw [hK₅] at h7
      have h8 : 0 ≤ Real.log (64 * F.CW + 1) * (p28 + Real.log n) := by positivity
      nlinarith
    -- rows
    have hYa : nm ((SM F n K Kb)ᵀ *ᵥ a) ≤ (256 * C₄) * (n : ℝ) ^ 8 * (1 / 4) ^ l := by
      have h1 : ∀ c, |((SM F n K Kb)ᵀ *ᵥ a) c| ≤ 16 * (n : ℝ) ^ 4 * (C₄ * (1 / 4) ^ l) := by
        intro c
        rw [Matrix.mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (C₄ * (1 / 4) ^ l) fun i _ => ?_).trans ?_)
        · rw [abs_mul, Matrix.transpose_apply]
          have h2 : |a i| ≤ 1 := by
            rw [← ha]; refine abs_le_of_sq_le_sq ?_ (nm_nonneg _)
            rw [nm_sq, dotProduct]
            calc a i ^ 2 = a i * a i := pow_two _
              _ ≤ _ := Finset.single_le_sum (f := fun i => a i * a i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
          by_cases hi : (i.1 : ℕ) < l
          · rw [hal i hi, abs_zero, mul_zero]; positivity
          · calc _ ≤ C₄ * (1 / 4) ^ (i.1 : ℕ) * 1 := by have := H₄ n K Kb hKb hK hKO i c; gcongr
              _ ≤ _ := by rw [mul_one]; gcongr C₄ * ?_; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (not_lt.mp hi)
        · rw [Finset.card_univ, nsmul_eq_mul]; gcongr
      refine (nm_le_of_abs (by positivity) h1).trans ?_
      calc _ ≤ 16 * (n : ℝ) ^ 4 * (16 * (n : ℝ) ^ 4 * (C₄ * (1 / 4) ^ l)) := by gcongr
        _ = _ := by ring
    have hs20 : 0 < Real.sqrt 2 * Real.exp p6 := by positivity
    have fin := decay_core (io := fun j : JJ n l0 => j.1) Subtype.val_injective (SM F n K Kb) (reM A0) (imM A0) (BB K Kb)
      (by rw [← reM_t, hA0s]) (by rw [← imM_t, hA0s]) T0 hT0s
      (fun f => reM (Q1 F n K Kb (Df f))) (fun f => imM (Q1 F n K Kb (Df f))) (fun f => T0 (c1 f)) (fun f => imM (Z * (∑ j, (c1 f j : ℂ) • M j) * Zᵀ))
      (fun f => reM (Q2 F n K Kb (Df f))) (fun f => imM (Q2 F n K Kb (Df f))) (fun f => T0 (c2 f)) c1 c2 (fun _ => rfl) (fun _ => rfl)
      (Λ1 := Λ1) (N1 := C2 * (n : ℝ) ^ 4) (E := Real.exp p4) (E6 := Real.sqrt 2 * Real.exp p6) (Y := (256 * C₄) * (n : ℝ) ^ 8 * (1 / 4) ^ l) (m := 16 * (n : ℝ) ^ 4)
      hΛ0 (by positivity) hE1 hs20 (by positivity) hrm (fun f => (hb f).1) (fun f => (hb f).2)
      (fun f => (fr (by positivity) (hq1 f)).1.trans (hN1a _ (norm_nonneg f))) (fun f => (fr (by positivity) (hq1 f)).2.trans (hN1a _ (norm_nonneg f)))
      (fun f => (fr (by positivity) (hq2 f)).1.trans (hN1b _ (by positivity))) (fun f => (fr (by positivity) (hq2 f)).2.trans (hN1b _ (by positivity)))
      (fun f => Matrix.of fun j c => intD hs _ hg f (j, c)) (fun f => Matrix.of fun a c => intW hs _ hg f (a, c))
      (fun f => by
        ext i j
        change intW hs _ hg f (j, i) = intW hs _ hg f (i, j)
        exact intW_symm hs _ hg f j i)
      (fun f => by
        ext j c'
        change (Q1 F n K Kb (Df f) j.1 c').re = intD hs _ hg f (j, c')
        rw [hDf, Q1_low hs hn8 hKb hK hKr hg f j c']
        simp [Complex.add_re, Complex.mul_re, ← Complex.ofReal_mul, ← Complex.ofReal_sum])
      (fun f => by
        ext j c'
        change (Q1 F n K Kb (Df f) j.1 c').im = ((BB K Kb)ᵀ * Matrix.of fun a c => intW hs _ hg f (a, c) : Matrix (JJ n l0) (WI n) ℝ) j c'
        rw [hDf, Q1_low hs hn8 hKb hK hKr hg f j c', Matrix.mul_apply]
        simp [Complex.add_im, Complex.mul_im, ← Complex.ofReal_mul, ← Complex.ofReal_sum])
      hlo hhi (fun D H' => right_core hs hg S hS' hSn D H')
      (fun D => by
        obtain ⟨f, f1, f2, f3⟩ := hS0 (WithLp.toLp 2 fun p => D p.1 p.2)
        refine ⟨f, ?_, ?_, f3.trans (le_of_eq ?_)⟩
        · ext j c'; rw [Matrix.of_apply, f1]
        · ext j c'
          have h1 := f2 (Pi.single j 1) (Pi.single c' 1)
          rw [Matrix.mul_apply, Matrix.zero_apply, ← h1]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single c' (fun b _ hb => by rw [Pi.single_eq_of_ne hb, mul_zero]) (by simp), Pi.single_eq_same, mul_one]
          have h2 : (BB (n := n) K Kb *ᵥ Pi.single j 1) i = BB K Kb i j := by simp [Matrix.mulVec_single_one]
          rw [h2]; rfl
        · rw [pn]; rfl)
      hcount ha hYa
    refine fin.trans ?_
    rw [hΛ1]
    exact num_decay (by omega) (by positivity) hC20 (by positivity) hβ hRv hp4 hp6 hCf

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.lem_decay
