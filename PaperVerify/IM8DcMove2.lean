import PaperVerify.IM8DcMove

/-!
# lem:decay (move): main theorem

**`move_bd`**: at a point of large volume with `‖𝒜c‖ = 1`, there are first and second order jets `c₁(f), c₂(f)` of
the coefficients such that the first and second order coefficients of `P(τ) = Re(𝒮(τ)ZC₀(c(τ))Zᵗ𝒮(τ)ᵗ)`
(written as `p1, p2` of `IM8DcCore2`) are `≤ Cn^{64}β^{-1}(‖f‖/R_v)^j`.
-/

open MeasureTheory Metric Set Matrix Filter Topology
open scoped Matrix.Norms.Frobenius

namespace PaperVerify.IM8
namespace FM

theorem KV_small (F : FM) {s : ℝ} (hs : 3 / 2 < s) {n : ℕ} {AR Ab : Set E3} {Rv Rx RY : ℝ} {Kt : XR F.R →L[ℂ] XR F.R}
    (hsm : (‖Kt‖ + Cs s * Rv + Cs s * Rx + RY) * F.CG ≤ 1 / 4) {v : shell s AR} {ξ : Xsp s Ab n} (hp : WithLp.toLp 2 (v, ξ) ∈ Bset n AR Ab Rv Rx RY) :
    F.CG * ‖F.KV hs n AR Ab Kt ξ v‖ ≤ 1 / 4 := by
  have hC := Cs_nonneg s
  have hCG := F.CG_nonneg
  obtain ⟨h1, h2, h3⟩ := hp
  have h1' : ‖v‖ ≤ Rv := h1
  have h2' : ‖ξ.fst‖ ≤ Rx := h2
  have h3' : ‖ξ.snd‖ ≤ RY := h3
  have h4 := (mulS hs F.R AR).le_of_opNorm_le (mulS_norm hs F.R AR) v
  have h5 := (mulS hs F.R Ab).le_of_opNorm_le (mulS_norm hs F.R Ab) ξ.fst
  have h6 := (F.hYh n).le_of_opNorm_le (F.hYh_norm n) ξ.snd
  rw [one_mul] at h6
  have h7 : ‖F.KV hs n AR Ab Kt ξ v‖ ≤ ‖Kt‖ + Cs s * Rv + Cs s * Rx + RY := by
    erw [KV_eq, kap_apply, one_smul]
    have a1 := norm_add_le (Kt + (mulS hs F.R Ab ξ.fst + F.hYh n ξ.snd)) (mulS hs F.R AR v)
    have a2 := norm_add_le Kt (mulS hs F.R Ab ξ.fst + F.hYh n ξ.snd)
    have a3 := norm_add_le (mulS hs F.R Ab ξ.fst) (F.hYh n ξ.snd)
    have b1 : Cs s * ‖v‖ ≤ Cs s * Rv := by gcongr
    have b2 : Cs s * ‖ξ.fst‖ ≤ Cs s * Rx := by gcongr
    linarith
  calc _ ≤ F.CG * (‖Kt‖ + Cs s * Rv + Cs s * Rx + RY) := by gcongr
    _ ≤ _ := by rw [mul_comm]; exact hsm

theorem shA_out {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 8 ≤ n) : ∀ z ∈ shA R n, R / 2 ≤ ‖z‖ := fun z hz => (shA_sub hR hn hz).1

/-- The jet of `P`: form in terms of `Ug`. -/
theorem Ug_jets {F : FM} {s : ℝ} (hs : 3 / 2 < s) {n k : ℕ} {M : Fin k → Matrix (WI n) (WI n) ℂ} (hMs : ∀ j, (M j)ᵀ = M j) (AR Ab : Set E3) {β lam : ℝ} (hβ : 0 < β)
    (Kt : XR F.R →L[ℂ] XR F.R) (ξ : Xsp s Ab n) (γ : shell s AR → Fin k → ℝ) (v₀ f : shell s AR)
    (hKs : ∀ p q, pair (muR F.R) (F.KV hs n AR Ab Kt ξ v₀ p) q = pair (muR F.R) p (F.KV hs n AR Ab Kt ξ v₀ q)) (hK : F.CG * ‖F.KV hs n AR Ab Kt ξ v₀‖ ≤ 1 / 4)
    (h1 : ∀ x, ContDiffAt ℝ 2 (F.HX hs n M AR Ab β lam Kt ξ γ x) v₀) (h2 : ∀ j, ContDiffAt ℝ 2 (fun v => γ v j) v₀) {Kp ρ : ℝ} (hKp : 0 ≤ Kp) (hρ : 0 ≤ ρ)
    (h3 : ∀ x, |fderiv ℝ (F.HX hs n M AR Ab β lam Kt ξ γ x) v₀ f| ≤ Kp * ‖x‖ * ρ ∧
      |(1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (F.HX hs n M AR Ab β lam Kt ξ γ x)) v₀ f f| ≤ Kp * ‖x‖ * ρ ^ 2)
    {u0 u1 u2 c0 c1 c2 : Matrix (WI n) (WI n) ℂ} {K D : XR F.R →L[ℂ] XR F.R} (hKe : K = F.KV hs n AR Ab Kt ξ v₀) (hDe : D = mulS hs F.R AR f)
    (e0 : u0 = pm F n (F.hb' n) (F.Psi n K)) (e1 : u1 = pm F n (F.hb' n) (F.ps1 n K D)) (e2 : u2 = pm F n (F.hb' n) (F.ps2 n K D))
    (g0 : c0 = ∑ j, (γ v₀ j : ℂ) • M j) (g1 : c1 = ∑ j, ((fderiv ℝ (fun v => γ v j) v₀ f : ℝ) : ℂ) • M j)
    (g2 : c2 = ∑ j, (((1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ fun v => γ v j) v₀ f f : ℝ) : ℂ) • M j) :
    ‖reM (tr1 u0 u1 c0 c1)‖ ≤ β⁻¹ * Kp * ρ ∧ ‖reM (tr2 u0 u1 u2 c0 c1 c2)‖ ≤ β⁻¹ * Kp * ρ ^ 2 := by
  rw [← hKe] at hKs hK
  have hKl : ∀ τ : ℝ, F.KV hs n AR Ab Kt ξ (v₀ + τ • f) = K + τ • D := fun τ => by rw [KV_line, hKe, hDe]
  -- jets of the entries
  have ju : ∀ a b, Jt2 (fun τ : ℝ => pm F n (F.hb' n) (F.Psi n (K + τ • D)) a b) (u0 a b) (u1 a b) (u2 a b) := by
    intro a b; rw [e0, e1, e2]; exact Jt2.pairR (F.hb' n a) (Psi_jet hK D b)
  have jc : ∀ a b, Jt2 (fun τ : ℝ => (∑ j, (γ (v₀ + τ • f) j : ℂ) • M j) a b) (c0 a b) (c1 a b) (c2 a b) := by
    intro a b
    have h := Jt2.sum Finset.univ fun j => Jt2.clm ((Complex.ofRealCLM).smulRight (M j a b)) (line_jet (h2 j) f).1
    rw [g0, g1, g2]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Jt2.congr h fun τ => ?_
    exact Finset.sum_congr rfl fun j _ => by simp
  have jt := trip_jet ju jc
  have near := small_near (F := F) hK D
  have sym : ∀ τ : ℝ, ∀ p q, pair (muR F.R) ((K + τ • D) p) q = pair (muR F.R) p ((K + τ • D) q) := by
    intro τ p q
    have hD : pair (muR F.R) (D p) q = pair (muR F.R) p (D q) := by rw [hDe]; exact mulS_symm hs AR f p q
    have ht : ((τ • D : XR F.R →L[ℂ] XR F.R)) = (τ : ℂ) • D := rfl
    rw [ht]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add, map_smul]
    rw [hKs, hD]
  have key : ∀ Y : SymF n, |∑ a, ∑ b, Y.1 (a, b) * (reM (tr1 u0 u1 c0 c1)) a b| ≤ β⁻¹ * Kp * ρ * ‖Y‖ ∧
      |∑ a, ∑ b, Y.1 (a, b) * (reM (tr2 u0 u1 u2 c0 c1 c2)) a b| ≤ β⁻¹ * Kp * ρ ^ 2 * ‖Y‖ := by
    intro Y
    obtain ⟨x, hx⟩ : ∃ x : EE (Xsp s Ab n) k, x = WithLp.toLp 2 (WithLp.toLp 2 (0, Y), 0) := ⟨_, rfl⟩
    have hxn : ‖x‖ = ‖Y‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      have a1 : x.fst = WithLp.toLp 2 (0, Y) := by rw [hx] <;> rfl
      have a2 : x.snd = 0 := by rw [hx] <;> rfl
      rw [WithLp.prod_norm_sq_eq_of_L2, a1, a2, WithLp.prod_norm_sq_eq_of_L2]; simp
    have jH := (line_jet (h1 x) f).1
    have jR := Jt2.clm (β • ContinuousLinearMap.id ℝ ℝ) (Jt2.sum Finset.univ fun a => Jt2.sum Finset.univ fun b =>
      Jt2.clm ((Y.1 (a, b)) • Complex.reCLM) (jt a b))
    have jR' := Jt2.congr' (h := fun τ : ℝ => F.HX hs n M AR Ab β lam Kt ξ γ x (v₀ + τ • f)) jR (by
      filter_upwards [near] with τ hτ
      rw [hx, HX_Y hs hMs AR Ab β lam Kt ξ γ Y (v₀ + τ • f) (by rw [hKl]; exact sym τ) (by rw [hKl]; exact hτ), hKl]
      rfl)
    obtain ⟨-, q1, q2⟩ := Jt2.uniq jH jR'
    obtain ⟨b1, b2⟩ := h3 x
    rw [q1, hxn] at b1
    rw [q2, hxn] at b2
    have fin : ∀ {T : Matrix (WI n) (WI n) ℂ} {B : ℝ}, |(β • ContinuousLinearMap.id ℝ ℝ) (∑ a, ∑ b, (Y.1 (a, b) • Complex.reCLM) (T a b))| ≤ B →
        |∑ a, ∑ b, Y.1 (a, b) * reM T a b| ≤ β⁻¹ * B := by
      intro T B h
      have e : (β • ContinuousLinearMap.id ℝ ℝ) (∑ a, ∑ b, (Y.1 (a, b) • Complex.reCLM) (T a b)) = β * ∑ a, ∑ b, Y.1 (a, b) * reM T a b := rfl
      rw [e, abs_mul, abs_of_pos hβ] at h
      rw [le_inv_mul_iff₀ hβ]; exact h
    exact ⟨(fin b1).trans (le_of_eq (by ring)), (fin b2).trans (le_of_eq (by ring))⟩
  -- symmetry
  have cs : ∀ {w : Fin k → ℝ}, (∑ j, (w j : ℂ) • M j)ᵀ = ∑ j, (w j : ℂ) • M j := fun {w} => by
    rw [Matrix.transpose_sum]; exact Finset.sum_congr rfl fun j _ => by rw [Matrix.transpose_smul, hMs]
  have s0 : c0ᵀ = c0 := by rw [g0]; exact cs (w := γ v₀)
  have s1 : c1ᵀ = c1 := by rw [g1]; exact cs (w := fun j => fderiv ℝ (fun v => γ v j) v₀ f)
  have s2 : c2ᵀ = c2 := by rw [g2]; exact cs (w := fun j => (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ fun v => γ v j) v₀ f f)
  have T1 : (tr1 u0 u1 c0 c1)ᵀ = tr1 u0 u1 c0 c1 := by
    simp only [tr1, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, s0, s1, Matrix.mul_assoc]; abel
  have T2 : (tr2 u0 u1 u2 c0 c1 c2)ᵀ = tr2 u0 u1 u2 c0 c1 c2 := by
    simp only [tr2, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, s0, s1, s2, Matrix.mul_assoc]; abel
  have symR : ∀ {T : Matrix (WI n) (WI n) ℂ}, Tᵀ = T → ∀ a b, reM T a b = reM T b a := fun {T} h a b => by
    have := congrFun (congrFun h b) a
    rw [Matrix.transpose_apply] at this
    simp only [reM, Matrix.map_apply, this]
  constructor
  · refine fro_of_test (symR T1) (by positivity) fun y hy => ?_
    exact (key ⟨y, hy⟩).1
  · refine fro_of_test (symR T2) (by positivity) fun y hy => ?_
    exact (key ⟨y, hy⟩).2

theorem num_move {n : ℕ} (hn : 1 ≤ n) {A B C₁ CM c₀ β : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC₁ : 0 ≤ C₁) (hCM : 0 ≤ CM) (hc : c₀ ≤ 4) (hβ : 0 < β) (hβ1 : β ≤ 1)
    {k : ℕ} (hk : k ≤ 2 * n ^ 4) :
    9 / 4 * (β⁻¹ * (C₁ * (n : ℝ) ^ 40) + 36 * (16 * (n : ℝ) ^ 4) ^ 3 * ((B * (n : ℝ) ^ 4 * (1 / 4) ^ n) *
      (k * ((Real.exp (-(c₀ * n / 4)))⁻¹ * (C₁ * (n : ℝ) ^ 40) * CM)) * (A + B * (n : ℝ) ^ 4))) ≤
      (9 / 4 * (C₁ + 36 * 16 ^ 3 * (B * (2 * (C₁ * CM)) * (A + B)))) * (n : ℝ) ^ 64 * β⁻¹ := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (k : ℝ) ≤ 2 * (n : ℝ) ^ 4 := by exact_mod_cast hk
  have hb : 1 ≤ β⁻¹ := (one_le_inv₀ hβ).mpr hβ1
  have hexp : (1 / 4 : ℝ) ^ n * (Real.exp (-(c₀ * n / 4)))⁻¹ ≤ 1 := by
    rw [← Real.exp_neg, neg_neg]
    have h1 : Real.exp (c₀ * n / 4) ≤ (4 : ℝ) ^ n := by
      calc Real.exp (c₀ * n / 4) ≤ Real.exp ((n : ℝ) * 1) := by apply Real.exp_le_exp.mpr; nlinarith
        _ = Real.exp 1 ^ n := by rw [Real.exp_nat_mul]
        _ ≤ 4 ^ n := by gcongr; have := Real.exp_one_lt_d9; linarith
    calc _ ≤ (1 / 4 : ℝ) ^ n * 4 ^ n := by gcongr
      _ = 1 := by rw [← mul_pow]; norm_num
  obtain ⟨x, hx⟩ : ∃ x, x = (1 / 4 : ℝ) ^ n * (Real.exp (-(c₀ * n / 4)))⁻¹ := ⟨_, rfl⟩
  rw [← hx] at hexp
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have e : 36 * (16 * (n : ℝ) ^ 4) ^ 3 * ((B * (n : ℝ) ^ 4 * (1 / 4) ^ n) * (k * ((Real.exp (-(c₀ * n / 4)))⁻¹ * (C₁ * (n : ℝ) ^ 40) * CM)) * (A + B * (n : ℝ) ^ 4)) =
      36 * 16 ^ 3 * (B * (k * (C₁ * CM)) * (A + B * (n : ℝ) ^ 4)) * (n : ℝ) ^ 56 * x := by rw [hx]; ring
  rw [e]
  have h2 : 36 * 16 ^ 3 * (B * (k * (C₁ * CM)) * (A + B * (n : ℝ) ^ 4)) * (n : ℝ) ^ 56 * x ≤
      36 * 16 ^ 3 * (B * ((2 * (n : ℝ) ^ 4) * (C₁ * CM)) * ((A + B) * (n : ℝ) ^ 4)) * (n : ℝ) ^ 56 * 1 := by
    have : A + B * (n : ℝ) ^ 4 ≤ (A + B) * (n : ℝ) ^ 4 := by
      have : A ≤ A * (n : ℝ) ^ 4 := le_mul_of_one_le_right hA (one_le_pow₀ hn1)
      linarith
    gcongr
  have h3 : (n : ℝ) ^ 40 ≤ (n : ℝ) ^ 64 := pow_le_pow_right₀ hn1 (by norm_num)
  have h4 : β⁻¹ * (C₁ * (n : ℝ) ^ 40) ≤ β⁻¹ * (C₁ * (n : ℝ) ^ 64) := by gcongr
  have h5 : 36 * 16 ^ 3 * (B * ((2 * (n : ℝ) ^ 4) * (C₁ * CM)) * ((A + B) * (n : ℝ) ^ 4)) * (n : ℝ) ^ 56 * 1 = 36 * 16 ^ 3 * (B * (2 * (C₁ * CM)) * (A + B)) * (n : ℝ) ^ 64 := by ring
  have h6 : 36 * 16 ^ 3 * (B * (2 * (C₁ * CM)) * (A + B)) * (n : ℝ) ^ 64 ≤ β⁻¹ * (36 * 16 ^ 3 * (B * (2 * (C₁ * CM)) * (A + B)) * (n : ℝ) ^ 64) :=
    le_mul_of_one_le_left (by positivity) hb
  rw [h5] at h2
  calc _ ≤ 9 / 4 * (β⁻¹ * (C₁ * (n : ℝ) ^ 64) + β⁻¹ * (36 * 16 ^ 3 * (B * (2 * (C₁ * CM)) * (A + B)) * (n : ℝ) ^ 64)) := by
          have h7 := h2.trans h6
          linarith [h4, h7]
    _ = _ := by ring

/-- **`move_bd`**. -/
theorem move_bd (F : FM) (hbR : F.b ≤ F.R / 100) {s : ℝ} (hs : 3 / 2 < s) {CM c₀ : ℝ} (hCM : 0 ≤ CM) (hc : 0 ≤ c₀) (hc4 : c₀ ≤ 4) :
    ∃ (C' : ℝ) (n₀ : ℕ), 0 ≤ C' ∧ ∀ n ≥ n₀, ∀ k ≤ 2 * n ^ 4,
    ∀ (M : Fin k → Matrix (WI n) (WI n) ℂ), (∀ j, (M j)ᵀ = M j) → (∀ j a b, ‖M j a b‖ ≤ CM) → ∀ (Ab : Set E3) (β lam : ℝ), 0 < β → β ≤ 1 →
      lam = Real.exp (-(c₀ * n / 4)) → ∀ (Kt : XR F.R →L[ℂ] XR F.R) (Rv Rx RY : ℝ),
      (‖Kt‖ + Cs s * Rv + Cs s * Rx + RY) * F.CG ≤ 1 / 4 → 0 < Rv → Rv ≤ 1 / 2 →
      ∀ (v₀ : shell s (shA F.R n)) (ξ : Xsp s Ab n), WithLp.toLp 2 (v₀, ξ) ∈ Bset n (shA F.R n) Ab Rv Rx RY →
      sSup ((fun p => Vol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam (Kt + F.emP n hs (shA F.R n) Ab p)) '' Bset n (shA F.R n) Ab Rv Rx RY) ≤
        4 * Vol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam (F.KV hs n (shA F.R n) Ab Kt ξ v₀) →
      ∀ c : Fin k → ℝ, ‖∑ j, c j • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam (F.KV hs n (shA F.R n) Ab Kt ξ v₀) j‖ = 1 →
      ∀ K Kb : XR F.R →L[ℂ] XR F.R, K = F.KV hs n (shA F.R n) Ab Kt ξ v₀ → KB F Kb → OutK (K - Kb) →
      (∀ p q, pair (muR F.R) (K p) q = pair (muR F.R) p (K q)) → (∀ p, K (star p) = star (K p)) →
      ∃ c1 c2 : shell s (shA F.R n) → Fin k → ℝ, ∀ (f : shell s (shA F.R n)) (A0 A1 A2 : Matrix (WI n) (WI n) ℂ),
        A0 = ZM F n K * (∑ j, (c j : ℂ) • M j) * (ZM F n K)ᵀ → A1 = ZM F n K * (∑ j, (c1 f j : ℂ) • M j) * (ZM F n K)ᵀ →
        A2 = ZM F n K * (∑ j, (c2 f j : ℂ) • M j) * (ZM F n K)ᵀ →
        ‖p1 (SM F n K Kb) (reM A0) (imM A0) (reM (Q1 F n K Kb (mulS hs F.R _ f))) (imM (Q1 F n K Kb (mulS hs F.R _ f))) (reM A1)‖ ≤
          C' * (n : ℝ) ^ 64 * β⁻¹ * (‖f‖ / Rv) ∧
        ‖p2 (SM F n K Kb) (reM A0) (imM A0) (reM (Q1 F n K Kb (mulS hs F.R _ f))) (imM (Q1 F n K Kb (mulS hs F.R _ f))) (reM A1) (imM A1)
          (reM (Q2 F n K Kb (mulS hs F.R _ f))) (imM (Q2 F n K Kb (mulS hs F.R _ f))) (reM A2)‖ ≤ C' * (n : ℝ) ^ 64 * β⁻¹ * (‖f‖ / Rv) ^ 2 := by
  classical
  obtain ⟨C₁, n₁, hC₁, H₁⟩ := F.mov_fm hs hCM hc
  obtain ⟨Ct, hCt, HT⟩ := F.tail_jets hbR
  have hCs := Cs_nonneg s
  have hCG := F.CG_nonneg
  obtain ⟨A, hA⟩ : ∃ A, A = 2 + 4 * F.CG * Cs s + 8 * F.CG ^ 2 * Cs s ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 16 * Ct * (1 + Cs s + Cs s ^ 2) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨9 / 4 * (C₁ + 36 * 16 ^ 3 * (B * (2 * (C₁ * CM)) * (A + B))), max n₁ 8, by positivity, ?_⟩
  intro n hn k hk M hMs hM Ab β lam hβ hβ1 hlam Kt Rv Rx RY hsm hRv hRv1 v₀ ξ hp hvol c hcn K Kb hKe hKb hO hKs hKr
  have hn8 : 8 ≤ n := (le_max_right _ _).trans hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨γ, hγ0, h1, h2, h3⟩ := H₁ n ((le_max_left _ _).trans hn) k hk M hM (shA F.R n) Ab β lam hβ.le hβ1 hlam Kt Rv Rx RY hsm hRv hRv1 v₀ ξ hp hvol c hcn
  have hK4 : F.CG * ‖K‖ ≤ 1 / 4 := by rw [hKe]; exact F.KV_small hs hsm hp
  have hK2 : F.CG * ‖K‖ ≤ 1 / 2 := hK4.trans (by norm_num)
  have hl0 : 0 < lam := by rw [hlam]; exact Real.exp_pos _
  refine ⟨fun f j => fderiv ℝ (fun v => γ v j) v₀ f, fun f j => (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ fun v => γ v j) v₀ f f, fun f A0 A1 A2 hA0' hA1' hA2' => ?_⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ‖f‖ / Rv := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hfρ : ‖f‖ ≤ ρ := by rw [hρ, le_div_iff₀ hRv]; nlinarith [norm_nonneg f]
  obtain ⟨D, hD⟩ : ∃ D, D = mulS hs F.R (shA F.R n) f := ⟨_, rfl⟩
  have hDn : ‖D‖ ≤ Cs s * ρ := by
    rw [hD]; exact ((mulS hs F.R _).le_of_opNorm_le (mulS_norm hs F.R _) f).trans (by gcongr)
  have hDO : OutK D := by rw [hD]; exact mulS_out hs (shA_out F.hR hn8) f
  rw [← hD, ← hρ]
  obtain ⟨c0', hc0'⟩ : ∃ c0' : Matrix (WI n) (WI n) ℂ, c0' = ∑ j, (γ v₀ j : ℂ) • M j := ⟨_, rfl⟩
  obtain ⟨c1', hc1'⟩ : ∃ c1' : Matrix (WI n) (WI n) ℂ, c1' = ∑ j, ((fderiv ℝ (fun v => γ v j) v₀ f : ℝ) : ℂ) • M j := ⟨_, rfl⟩
  obtain ⟨c2', hc2'⟩ : ∃ c2' : Matrix (WI n) (WI n) ℂ, c2' = ∑ j, (((1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ fun v => γ v j) v₀ f f : ℝ) : ℂ) • M j := ⟨_, rfl⟩
  rw [← hγ0, ← hc0'] at hA0'
  rw [← hc1'] at hA1'
  rw [← hc2'] at hA2'
  obtain ⟨Kp, hKp⟩ : ∃ Kp, Kp = C₁ * (n : ℝ) ^ 40 := ⟨_, rfl⟩
  have hKp0 : 0 ≤ Kp := by rw [hKp]; positivity
  rw [← hKp] at h3
  obtain ⟨P1, P2⟩ := Ug_jets hs hMs (shA F.R n) Ab hβ Kt ξ γ v₀ f (by rw [← hKe]; exact hKs) (by rw [← hKe]; exact hK4) h1 h2 hKp0 hρ0 (fun x => by have h3x := (h3 x).2 f; rw [← hρ] at h3x; exact h3x)
    hKe hD rfl rfl rfl hc0' hc1' hc2'
  -- bounds for the coefficients
  have hγb : ∀ j, |γ v₀ j| ≤ lam⁻¹ * Kp ∧ |fderiv ℝ (fun v => γ v j) v₀ f| ≤ lam⁻¹ * Kp * ρ ∧ |(1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ fun v => γ v j) v₀ f f| ≤ lam⁻¹ * Kp * ρ ^ 2 := by
    intro j
    obtain ⟨x, hx⟩ : ∃ x : EE (Xsp s Ab n) k, x = WithLp.toLp 2 (0, EuclideanSpace.single j 1) := ⟨_, rfl⟩
    have hxn : ‖x‖ = 1 := by
      have : ‖x‖ ^ 2 = 1 := by rw [WithLp.prod_norm_sq_eq_of_L2, hx]; simp
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this
    obtain ⟨q0, q1⟩ := h3 x
    have hHx : F.HX hs n M (shA F.R n) Ab β lam Kt ξ γ x = fun v => lam * γ v j := by rw [hx]; exact HX_c hs M _ Ab β lam Kt ξ γ j
    obtain ⟨q2, q3⟩ := q1 f
    rw [← hρ] at q2 q3
    rw [hxn, mul_one] at q0 q2 q3
    have hev : ∀ᶠ v in nhds v₀, DifferentiableAt ℝ (fun v => γ v j) v := by
      filter_upwards [(h2 j).eventually (by simp)] with v hv
      exact hv.differentiableAt (by norm_num)
    have hf1 : fderiv ℝ (F.HX hs n M (shA F.R n) Ab β lam Kt ξ γ x) =ᶠ[nhds v₀] fun v => lam • fderiv ℝ (fun v => γ v j) v := by
      rw [hHx]
      filter_upwards [hev] with v hv
      exact fderiv_const_smul hv lam
    have hg' : DifferentiableAt ℝ (fderiv ℝ fun v => γ v j) v₀ := ((h2 j).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hf2 : fderiv ℝ (fderiv ℝ (F.HX hs n M (shA F.R n) Ab β lam Kt ξ γ x)) v₀ = lam • fderiv ℝ (fderiv ℝ fun v => γ v j) v₀ := by
      rw [hf1.fderiv_eq]; exact fderiv_const_smul (𝕜 := ℝ) (f := fderiv ℝ fun v => γ v j) (x := v₀) (by exact hg') lam
    rw [hHx] at q0
    rw [hf1.self_of_nhds, ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hl0] at q2
    erw [hf2, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_comm, smul_eq_mul (a := lam), abs_mul, abs_of_pos hl0] at q3
    have q0' : lam * |γ v₀ j| ≤ Kp := by
      have q0'' := q0
      rw [abs_mul, abs_of_pos hl0] at q0''
      exact q0''
    refine ⟨by rw [le_inv_mul_iff₀ hl0]; exact q0', ?_, ?_⟩
    · rw [mul_assoc, le_inv_mul_iff₀ hl0]; exact q2
    · rw [mul_assoc, le_inv_mul_iff₀ hl0]; exact q3
  have hsumb : ∀ (w : Fin k → ℝ) (x : ℝ), 0 ≤ x → (∀ j, |w j| ≤ lam⁻¹ * Kp * x) → ∀ a b, ‖(∑ j, (w j : ℂ) • M j) a b‖ ≤ k * (lam⁻¹ * Kp * CM) * x := by
    intro w x hx h a b
    rw [Matrix.sum_apply]
    calc _ ≤ ∑ _j : Fin k, lam⁻¹ * Kp * x * CM := norm_sum_le_of_le _ fun j _ => by
          rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real]
          exact mul_le_mul (h j) (hM j a b) (norm_nonneg _) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have G0 : ∀ a b, ‖c0' a b‖ ≤ k * (lam⁻¹ * Kp * CM) := fun a b => by
    have := hsumb (γ v₀) 1 zero_le_one (fun j => by rw [mul_one]; exact (hγb j).1) a b
    rw [mul_one] at this; rw [hc0']; exact this
  have G1 : ∀ a b, ‖c1' a b‖ ≤ k * (lam⁻¹ * Kp * CM) * ρ := fun a b => by rw [hc1']; exact hsumb _ ρ hρ0 (fun j => (hγb j).2.1) a b
  have G2 : ∀ a b, ‖c2' a b‖ ≤ k * (lam⁻¹ * Kp * CM) * ρ ^ 2 := fun a b => by rw [hc2']; exact hsumb _ (ρ ^ 2) (by positivity) (fun j => (hγb j).2.2) a b
  -- bounds for `u`
  have hbn : ∀ a : WI n, ‖F.hb' n a‖ = 1 := (F.hb_on n).1
  have hD2 : ‖D‖ ^ 2 ≤ Cs s ^ 2 * ρ ^ 2 := by rw [← mul_pow]; gcongr
  have hn4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn1
  have hAB : A ≤ A + B * (n : ℝ) ^ 4 := le_add_of_nonneg_right (by positivity)
  have U0 : ∀ a b, ‖pm F n (F.hb' n) (F.Psi n K) a b‖ ≤ A + B * (n : ℝ) ^ 4 := fun a b => by
    refine (pair_le _ _ _).trans ?_
    rw [hbn, one_mul]
    refine (Psi_norm hK2 b).trans (le_trans ?_ hAB)
    rw [hA]; have : 0 ≤ 4 * F.CG * Cs s + 8 * F.CG ^ 2 * Cs s ^ 2 := by positivity
    linarith
  have U1 : ∀ a b, ‖pm F n (F.hb' n) (F.ps1 n K D) a b‖ ≤ (A + B * (n : ℝ) ^ 4) * ρ := fun a b => by
    refine (pair_le _ _ _).trans ?_
    rw [hbn, one_mul]
    calc _ ≤ 4 * F.CG * ‖D‖ := (ps_norm hK2 b).1
      _ ≤ 4 * F.CG * (Cs s * ρ) := by gcongr
      _ = 4 * F.CG * Cs s * ρ := by ring
      _ ≤ _ := by
        gcongr; refine le_trans ?_ hAB
        rw [hA]; have : 0 ≤ 8 * F.CG ^ 2 * Cs s ^ 2 := by positivity
        linarith
  have U2 : ∀ a b, ‖pm F n (F.hb' n) (F.ps2 n K D) a b‖ ≤ (A + B * (n : ℝ) ^ 4) * ρ ^ 2 := fun a b => by
    refine (pair_le _ _ _).trans ?_
    rw [hbn, one_mul]
    calc _ ≤ 8 * F.CG ^ 2 * ‖D‖ ^ 2 := (ps_norm hK2 b).2
      _ ≤ 8 * F.CG ^ 2 * (Cs s ^ 2 * ρ ^ 2) := by gcongr
      _ = 8 * F.CG ^ 2 * Cs s ^ 2 * ρ ^ 2 := by ring
      _ ≤ _ := by
        gcongr; refine le_trans ?_ hAB
        rw [hA]; have : 0 ≤ 4 * F.CG * Cs s := by positivity
        linarith
  -- tail
  have hT := HT n K Kb D hKb hK4 hO hDO
  have hq : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hBt : Ct * ((n : ℝ) + 1) ^ 4 * (1 / 4) ^ n * (1 + Cs s + Cs s ^ 2) ≤ B * (n : ℝ) ^ 4 * (1 / 4) ^ n := by
    have : ((n : ℝ) + 1) ^ 4 ≤ 16 * (n : ℝ) ^ 4 := by
      calc ((n : ℝ) + 1) ^ 4 ≤ (2 * (n : ℝ)) ^ 4 := by gcongr; linarith
        _ = _ := by ring
    calc _ ≤ Ct * (16 * (n : ℝ) ^ 4) * (1 / 4) ^ n * (1 + Cs s + Cs s ^ 2) := by gcongr
      _ = _ := by rw [hB]; ring
  have hw : 0 ≤ Ct * ((n : ℝ) + 1) ^ 4 * (1 / 4) ^ n := by positivity
  have V0 : ∀ a b, ‖(Matrix.of fun a b => pair (muR F.R) (F.qp n Kb a) (F.Psi n K b - Vre F.k F.R (Kb (F.Psi n K b))) : Matrix (WI n) (WI n) ℂ) a b‖ ≤
      B * (n : ℝ) ^ 4 * (1 / 4) ^ n := fun a b => by
    refine (hT a b).1.trans (le_trans ?_ hBt)
    exact le_mul_of_one_le_right hw (by have := sq_nonneg (Cs s); linarith)
  have V1 : ∀ a b, ‖(Matrix.of fun a b => pair (muR F.R) (F.qp n Kb a) (F.ps1 n K D b - Vre F.k F.R (Kb (F.ps1 n K D b))) : Matrix (WI n) (WI n) ℂ) a b‖ ≤
      B * (n : ℝ) ^ 4 * (1 / 4) ^ n * ρ := fun a b => by
    refine (hT a b).2.1.trans ?_
    calc _ ≤ Ct * ((n : ℝ) + 1) ^ 4 * (1 / 4) ^ n * (Cs s * ρ) := by gcongr
      _ = Ct * ((n : ℝ) + 1) ^ 4 * (1 / 4) ^ n * Cs s * ρ := by ring
      _ ≤ Ct * ((n : ℝ) + 1) ^ 4 * (1 / 4) ^ n * (1 + Cs s + Cs s ^ 2) * ρ := by gcongr; have := sq_nonneg (Cs s); linarith
      _ ≤ _ := by gcongr
  have V2 : ∀ a b, ‖(Matrix.of fun a b => pair (muR F.R) (F.qp n Kb a) (F.ps2 n K D b - Vre F.k F.R (Kb (F.ps2 n K D b))) : Matrix (WI n) (WI n) ℂ) a b‖ ≤
      B * (n : ℝ) ^ 4 * (1 / 4) ^ n * ρ ^ 2 := fun a b => by
    refine (hT a b).2.2.trans ?_
    calc _ ≤ Ct * ((n : ℝ) + 1) ^ 4 * (1 / 4) ^ n * (Cs s ^ 2 * ρ ^ 2) := by gcongr
      _ = Ct * ((n : ℝ) + 1) ^ 4 * (1 / 4) ^ n * Cs s ^ 2 * ρ ^ 2 := by ring
      _ ≤ Ct * ((n : ℝ) + 1) ^ 4 * (1 / 4) ^ n * (1 + Cs s + Cs s ^ 2) * ρ ^ 2 := by gcongr; linarith
      _ ≤ _ := by gcongr
  have hεN : B * (n : ℝ) ^ 4 * (1 / 4) ^ n ≤ A + B * (n : ℝ) ^ 4 := by
    calc _ ≤ B * (n : ℝ) ^ 4 * 1 := by gcongr
      _ ≤ _ := by linarith
  have fin := strip_L (Lb_low (n := n) hKb) (u_split hKb (F.Psi n K)) (u_split hKb (F.ps1 n K D)) (u_split hKb (F.ps2 n K D))
    (card_WI (by omega)) (by positivity) (by positivity) hεN (by positivity : 0 ≤ k * (lam⁻¹ * Kp * CM)) hρ0 U0 U1 U2 V0 V1 V2 G0 G1 G2 P1 P2
  have hnum := num_move (n := n) (by omega) hA0 hB0 hC₁ hCM hc4 hβ hβ1 hk
  rw [← hlam, ← hKp] at hnum
  -- pass to `𝒮`
  obtain ⟨sq1, sq2⟩ := s_eq (Kb := Kb) (D := D) hKs hK2 (n := n)
  have sq0 : pm F n (F.Dd n Kb) (F.Psi n K) = (SM F n K Kb).map Complex.ofReal * ZM F n K := SgM_eq hKb hK2 hKr
  obtain ⟨-, r1, r2⟩ := tr_map' (ZM F n K) ((SM F n K Kb).map Complex.ofReal) (Q1 F n K Kb D) (Q2 F n K Kb D) c0' c1' c2'
  rw [sq0, sq1, sq2, r1, r2, ← hA0', ← hA1', ← hA2'] at fin
  obtain ⟨-, z1, z2⟩ := re_p (SM F n K Kb) (Q1 F n K Kb D) (Q2 F n K Kb D) A0 A1 A2
  rw [z1, z2] at fin
  exact ⟨fin.1.trans (by gcongr), fin.2.trans (by gcongr)⟩

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.Ug_jets
#print axioms PaperVerify.IM8.FM.move_bd
