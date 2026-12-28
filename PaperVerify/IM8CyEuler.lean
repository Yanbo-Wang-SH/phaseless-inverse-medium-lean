import PaperVerify.IM8CyCyl

/-!
# The path of prop:matrix: (physical) and the stepwise construction

Difference from the paper: instead of solving the differential equation `x' = -A_x^t w`, use a polygonal path with
`N` steps (each step takes the minimum-norm correction at the current point), with second-order error `C/N`,
`N → ∞`; only boundedness and an explicit second-order remainder are needed.
* `phys`: (physical); `corr`: the minimum-norm correction `ζ = (ξ, η)`, `‖ζ‖ ≤ 2B`;
* `euler`: an abstract lemma on polygonal paths; **`path_end`**: `‖F(1,x₁) - F(0,x̄)‖ ≤ 3λB`, `‖x₁ - x̄‖ ≤ 2B`.
-/

open MeasureTheory Metric Set Matrix Filter Topology

namespace PaperVerify.IM8

theorem euler {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] {Φ : ℝ → E → H} {xb : E} {S E₀ C ε : ℝ} (hS : 0 ≤ S) (hE : 0 ≤ E₀) (hC : 0 ≤ C) (hε : 0 < ε)
    (step : ∀ t : ℝ, 0 ≤ t → ∀ x : E, ‖x - xb‖ ≤ S → ∃ ξ : E, ‖ξ‖ ≤ S ∧ ∀ h : ℝ, 0 ≤ h → t + h ≤ 1 → ‖Φ (t + h) (x + h • ξ) - Φ t x‖ ≤ h * E₀ + C * h ^ 2) :
    ∃ x₁ : E, ‖x₁ - xb‖ ≤ S ∧ ‖Φ 1 x₁ - Φ 0 xb‖ ≤ E₀ + ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 1 / N := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; positivity
  have hNh : (N : ℝ) * h = 1 := by rw [hh]; field_simp
  have key : ∀ i : ℕ, i ≤ N → ∃ x : E, ‖x - xb‖ ≤ (i * h) * S ∧ ‖Φ (i * h) x - Φ 0 xb‖ ≤ (i * h) * E₀ + i * (C * h ^ 2) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨xb, by simp, by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨x, h1, h2⟩ := ih (by omega)
      have hiN : ((i : ℝ) + 1) * h ≤ 1 := by
        have : ((i : ℝ) + 1) * h ≤ (N : ℝ) * h := by gcongr; exact_mod_cast hi
        linarith
      have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
      have h3 : (i : ℝ) * h ≤ 1 := by linarith
      have hxS : ‖x - xb‖ ≤ S := h1.trans (mul_le_of_le_one_left hS h3)
      obtain ⟨ξ, h4, h5⟩ := step (i * h) (by positivity) x hxS
      have h6 := h5 h hh0.le (by linarith)
      have e1 : ((i + 1 : ℕ) : ℝ) * h = i * h + h := by push_cast; ring
      refine ⟨x + h • ξ, ?_, ?_⟩
      · have e2 : x + h • ξ - xb = (x - xb) + h • ξ := by abel
        rw [e2, e1]; refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hh0.le]
        have : h * ‖ξ‖ ≤ h * S := by gcongr
        linarith
      · rw [e1]
        have := norm_add_le (Φ (i * h + h) (x + h • ξ) - Φ (i * h) x) (Φ (i * h) x - Φ 0 xb)
        rw [sub_add_sub_cancel] at this
        push_cast; linarith
  obtain ⟨x, h1, h2⟩ := key N le_rfl
  rw [hNh, one_mul] at h1
  rw [hNh, one_mul] at h2
  refine ⟨x, h1, h2.trans ?_⟩
  have h3 : (N : ℝ) * (C * h ^ 2) = C * h := by
    calc _ = C * h * (N * h) := by ring
      _ = _ := by rw [hNh, mul_one]
  have h4 : C * h ≤ ε := by
    rw [hh, mul_one_div, div_le_iff₀ hN0]
    rw [div_lt_iff₀ hε] at hN; linarith
  linarith

section hil
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Minimum-norm correction**. -/
theorem corr {k : ℕ} (a : Fin k → E) (hd : (Matrix.gram ℝ a).det ≠ 0) (b : Fin k → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ c : Fin k → ℝ, |∑ j, c j * b j| ≤ B * ‖∑ j, c j • a j‖) : ∃ ζ : E, (∀ j, inner ℝ (a j) ζ = -b j) ∧ ‖ζ‖ ≤ B := by
  classical
  obtain ⟨w, hw⟩ : ∃ w : Fin k → ℝ, Matrix.gram ℝ a *ᵥ w = -b :=
    ⟨(Matrix.gram ℝ a)⁻¹ *ᵥ (-b), by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hd), Matrix.one_mulVec]⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = ∑ j, w j • a j := ⟨_, rfl⟩
  have h1 : ∀ j, inner ℝ (a j) ζ = -b j := by
    intro j
    have := congrFun hw j
    rw [Matrix.mulVec, dotProduct] at this
    rw [hζ, inner_sum]
    simp only [Matrix.gram_apply] at this
    rw [show (-b) j = -b j from rfl] at this
    rw [← this]
    exact Finset.sum_congr rfl fun l _ => by rw [real_inner_smul_right, mul_comm]
  refine ⟨ζ, h1, ?_⟩
  have h2 : ‖ζ‖ ^ 2 = -∑ j, w j * b j := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; rw [hζ]
    rw [sum_inner, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_left, h1]; ring
  have h3 := h w
  rw [← hζ] at h3
  have h4 : ‖ζ‖ ^ 2 ≤ B * ‖ζ‖ := by rw [h2]; exact (neg_le_abs _).trans h3
  rcases eq_or_lt_of_le (norm_nonneg ζ) with h0 | h0
  · rw [← h0]; exact hB
  · rw [pow_two] at h4; exact le_of_mul_le_mul_right h4 h0

end hil

section alg
variable {𝔄 : Type*} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] [CompleteSpace 𝔄] [NormOneClass 𝔄]

/-- `T(K) = K(1-GK)^{-1}`. -/
noncomputable def TK (G K : 𝔄) : 𝔄 := K * Ring.inverse (1 - G * K)

theorem push_K {G K : 𝔄} (h : ‖K‖ * ‖G‖ ≤ 1 / 2) : K * Ring.inverse (1 - G * K) = Ring.inverse (1 - K * G) * K := by
  have h1 := Ring.mul_inverse_cancel _ (unit_sub (KG_le h).2)
  have h2 := Ring.inverse_mul_cancel _ (unit_sub (KG_le h).1)
  calc K * Ring.inverse (1 - G * K) = Ring.inverse (1 - K * G) * (1 - K * G) * (K * Ring.inverse (1 - G * K)) := by rw [h2, one_mul]
    _ = Ring.inverse (1 - K * G) * K * ((1 - G * K) * Ring.inverse (1 - G * K)) := by noncomm_ring
    _ = _ := by rw [h1, mul_one]

/-- Increment formula and second-order remainder. -/
theorem TK_incr {G K K' : 𝔄} (h : ‖K‖ * ‖G‖ ≤ 1 / 2) (h' : ‖K'‖ * ‖G‖ ≤ 1 / 2) : ‖TK G K' - TK G K - dTn G K (K' - K)‖ ≤ 8 * ‖G‖ * ‖K' - K‖ ^ 2 := by
  obtain ⟨A, hA⟩ : ∃ A, A = Ring.inverse (1 - K * G) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Ring.inverse (1 - G * K) := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B', B' = Ring.inverse (1 - G * K') := ⟨_, rfl⟩
  have a1 : A * (1 - K * G) = 1 := by rw [hA]; exact Ring.inverse_mul_cancel _ (unit_sub (KG_le h).1)
  have a2 : (1 - G * K') * B' = 1 := by rw [hB']; exact Ring.mul_inverse_cancel _ (unit_sub (KG_le h').2)
  have a3 : B * (1 - G * K) = 1 := by rw [hB]; exact Ring.inverse_mul_cancel _ (unit_sub (KG_le h).2)
  have e1 : TK G K' - TK G K = A * (K' - K) * B' := by
    rw [TK, TK, push_K h, ← hA, ← hB']
    calc K' * B' - A * K = A * (1 - K * G) * (K' * B') - A * K * ((1 - G * K') * B') := by rw [a1, a2, one_mul, mul_one]
      _ = _ := by noncomm_ring
  have e2 : B' - B = B * (G * (K' - K)) * B' := by
    calc B' - B = B * (1 - G * K) * B' - B * ((1 - G * K') * B') := by rw [a3, a2, one_mul, mul_one]
      _ = _ := by noncomm_ring
  have e3 : TK G K' - TK G K - dTn G K (K' - K) = A * (K' - K) * (B * (G * (K' - K)) * B') := by
    rw [e1, dTn, ← hA, ← hB, ← e2]; noncomm_ring
  have n1 : ‖A‖ ≤ 2 := by rw [hA]; exact inv_sub_le (KG_le h).1
  have n2 : ‖B‖ ≤ 2 := by rw [hB]; exact inv_sub_le (KG_le h).2
  have n3 : ‖B'‖ ≤ 2 := by rw [hB']; exact inv_sub_le (KG_le h').2
  rw [e3]
  calc _ ≤ (‖A‖ * ‖K' - K‖) * ((‖B‖ * (‖G‖ * ‖K' - K‖)) * ‖B'‖) := by
        refine (norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) ?_ (norm_nonneg _) (by positivity))
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (2 * ‖K' - K‖) * ((2 * (‖G‖ * ‖K' - K‖)) * 2) := by gcongr
    _ = _ := by ring

theorem dTn_add (G K f f' : 𝔄) : dTn G K (f + f') = dTn G K f + dTn G K f' := by simp only [dTn, mul_add, add_mul]

theorem dTn_smulR (G K f : 𝔄) (c : ℝ) : dTn G K (c • f) = c • dTn G K f := by simp only [dTn, mul_smul_comm, smul_mul_assoc]
end alg

namespace FM
variable (F : FM) {s : ℝ} (hs : 3 / 2 < s)

/-- The data map `F(K)`. -/
noncomputable def Dat {n k : ℕ} (M : Fin k → Matrix (WI n) (WI n) ℂ) (K : XR F.R →L[ℂ] XR F.R) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun j => (F.LamM n (M j) (TK (F.Gn n) K)).re

/-- **(physical)**. -/
theorem phys {n k : ℕ} (M : Fin k → Matrix (WI n) (WI n) ℂ) (Ab : Set E3) {β lam B : ℝ} (hβ : 0 ≤ β) (K : XR F.R →L[ℂ] XR F.R) (c : Fin k → ℝ) (hB : β * B ≤ 1 / 2)
    (h : ∀ Y : SymF n, |∑ j, c j * (F.LamM n (M j) (dTn (F.Gn n) K (F.hYh n Y))).re| ≤
      B * ‖Y‖ * ‖∑ j, c j • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam K j‖) :
    ‖∑ j, c j • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam K j‖ ≤ 2 * ‖∑ j, c j • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs 0 Ab) lam K j‖ := by
  haveI := F.XR_nontrivial
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j, c j • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam K j := ⟨_, rfl⟩
  obtain ⟨S', hS'⟩ : ∃ S', S' = ∑ j, c j • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs 0 Ab) lam K j := ⟨_, rfl⟩
  rw [← hS, ← hS']
  rw [← hS] at h
  have h1 : inner ℝ S S = inner ℝ S' S + β * ∑ j, c j * (F.LamM n (M j) (dTn (F.Gn n) K (F.hYh n S.fst.snd))).re := by
    conv_lhs => lhs; rw [hS]
    conv_rhs => lhs; lhs; rw [hS']
    rw [sum_inner, sum_inner, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hk1 : F.kap n hs β Ab S.fst = mulS hs F.R Ab S.fst.fst + β • F.hYh n S.fst.snd := rfl
    have hk2 : F.kap n hs 0 Ab S.fst = mulS hs F.R Ab S.fst.fst := by
      show mulS hs F.R Ab S.fst.fst + (0 : ℝ) • F.hYh n S.fst.snd = _
      rw [show (0 : ℝ) • F.hYh n S.fst.snd = (0 : XR F.R →L[ℂ] XR F.R) by ext1 f; simp, add_zero]
    rw [real_inner_smul_left (Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam K j) S (c j),
      real_inner_smul_left (Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs 0 Ab) lam K j) S (c j),
      Acol_inner (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam K j S,
      Acol_inner (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs 0 Ab) lam K j S]
    erw [hk1, hk2]
    rw [dTn_add, show dTn (F.Gn n) K (β • F.hYh n S.fst.snd) = β • dTn (F.Gn n) K (F.hYh n S.fst.snd) from dTn_smulR _ _ _ _,
      map_add, Complex.add_re]
    have : (F.LamM n (M j) (β • dTn (F.Gn n) K (F.hYh n S.fst.snd))).re = β * (F.LamM n (M j) (dTn (F.Gn n) K (F.hYh n S.fst.snd))).re := by
      rw [ContinuousLinearMap.map_smul_of_tower, Complex.smul_re, smul_eq_mul]
    rw [this]; ring
  rw [real_inner_self_eq_norm_sq] at h1
  have h2 := h S.fst.snd
  have h3 : ‖S.fst.snd‖ ≤ ‖S‖ := (two_le _).2.trans (fst_le S)
  have h4 : β * ∑ j, c j * (F.LamM n (M j) (dTn (F.Gn n) K (F.hYh n S.fst.snd))).re ≤ 1 / 2 * ‖S‖ ^ 2 := by
    rcases eq_or_lt_of_le (norm_nonneg S) with h0 | h0
    · have : ‖S.fst.snd‖ = 0 := le_antisymm (by rw [h0]; exact h3) (norm_nonneg _)
      rw [this, mul_zero, zero_mul] at h2
      have := abs_nonpos_iff.mp h2
      rw [this, mul_zero, ← h0]; norm_num
    calc _ ≤ β * |∑ j, c j * (F.LamM n (M j) (dTn (F.Gn n) K (F.hYh n S.fst.snd))).re| := by gcongr; exact le_abs_self _
      _ ≤ β * (B * ‖S.fst.snd‖ * ‖S‖) := by gcongr
      _ = (β * B) * (‖S.fst.snd‖ * ‖S‖) := by ring
      _ ≤ 1 / 2 * (‖S.fst.snd‖ * ‖S‖) := by gcongr
      _ ≤ 1 / 2 * (‖S‖ * ‖S‖) := by gcongr
      _ = _ := by ring
  have h5 := real_inner_le_norm S' S
  rcases eq_or_lt_of_le (norm_nonneg S) with h0 | h0
  · rw [← h0]; positivity
  · have : ‖S‖ * ‖S‖ ≤ (2 * ‖S'‖) * ‖S‖ := by nlinarith
    exact le_of_mul_le_mul_right this h0

set_option maxHeartbeats 1000000 in
/-- **Endpoint of the path**. -/
theorem path_end {n k : ℕ} (M : Fin k → Matrix (WI n) (WI n) ℂ) (AR Ab : Set E3) {β lam B BY : ℝ} (hβ : 0 ≤ β) (hl0 : 0 < lam) (hB : 0 < B) (hBY : β * BY ≤ 1 / 2)
    (Kt Kt' : ℝ → XR F.R →L[ℂ] XR F.R) (v : shell s AR) (xb : shell s Ab) {CK : ℝ} (hCK : 0 ≤ CK)
    (hK2 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, ‖Kt t' - Kt t - (t' - t) • Kt' t‖ ≤ CK * (t' - t) ^ 2) (hK1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖Kt' t‖ ≤ 1)
    {KK : ℝ → shell s Ab → XR F.R →L[ℂ] XR F.R} (hKK : KK = fun t x => Kt t + F.emP n hs AR Ab (WithLp.toLp 2 (v, WithLp.toLp 2 (x, 0))))
    (hsm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : shell s Ab, ‖x - xb‖ ≤ 4 * B → ‖KK t x‖ * ‖F.Gn n‖ ≤ 1 / 2)
    (hdual : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : shell s Ab, ‖x - xb‖ ≤ 4 * B → ∀ c : Fin k → ℝ,
        |∑ j, c j * (F.LamM n (M j) (dTn (F.Gn n) (KK t x) (Kt' t))).re| ≤ B * ‖∑ j, c j • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam (KK t x) j‖ ∧
        ∀ Y : SymF n, |∑ j, c j * (F.LamM n (M j) (dTn (F.Gn n) (KK t x) (F.hYh n Y))).re| ≤
          BY * ‖Y‖ * ‖∑ j, c j • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam (KK t x) j‖) :
    ∃ x₁ : shell s Ab, ‖x₁ - xb‖ ≤ 2 * B ∧ ‖F.Dat M (KK 1 x₁) - F.Dat M (KK 0 xb)‖ ≤ 3 * lam * B := by
  classical
  haveI := F.XR_nontrivial
  have hCs := Cs_nonneg s
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Fin k → (XR F.R →L[ℂ] XR F.R) →L[ℂ] ℂ, Λ = fun j => F.LamM n (M j) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 1 + Cs s * (2 * B) + CK := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  obtain ⟨CΛ, hCΛ⟩ : ∃ CΛ : ℝ, CΛ = ∑ j, ‖Λ j‖ := ⟨_, rfl⟩
  have hCΛ0 : 0 ≤ CΛ := by rw [hCΛ]; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = k * (CΛ * (8 * ‖F.Gn n‖ * L ^ 2 + 4 * CK)) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have key := euler (E := shell s Ab) (Φ := fun t x => F.Dat M (KK t x)) (xb := xb) (S := 2 * B) (E₀ := 2 * lam * B) (C := C) (ε := lam * B) (by positivity) (by positivity) hC0 (by positivity) (by
    intro t ht0 x hx
    by_cases ht1 : t ≤ 1
    swap
    · exact ⟨0, by rw [norm_zero]; positivity, fun h hh ht => absurd (by linarith) ht1⟩
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨ht0, ht1⟩
    have hx' : ‖x - xb‖ ≤ 4 * B := hx.trans (by linarith)
    obtain ⟨K, hKd⟩ : ∃ K, K = KK t x := ⟨_, rfl⟩
    have hKs := hsm t ht x hx'
    obtain ⟨a, ha⟩ : ∃ a : Fin k → EE (Xsp s Ab n) k, a = Acol (F.Gn n) Λ (F.kap n hs 0 Ab) lam K := ⟨_, rfl⟩
    have hd : (Matrix.gram ℝ a).det ≠ 0 := by
      have h3 := (pow_pos hl0 k).trans_le (Vol_ge (F.Gn n) Λ (F.kap n hs 0 Ab) hl0 K)
      rw [ha]; exact (Real.sqrt_pos.mp h3).ne'
    obtain ⟨ζ, hζ, hζn⟩ := corr a hd (fun j => (Λ j (dTn (F.Gn n) K (Kt' t))).re) (B := 2 * B) (by positivity) (fun c => by
      obtain ⟨h1, h2⟩ := hdual t ht x hx' c
      have h3 := F.phys hs M Ab hβ (KK t x) c hBY h2
      rw [ha, hΛ, hKd]
      calc _ ≤ _ := h1
        _ ≤ B * (2 * _) := mul_le_mul_of_nonneg_left h3 hB.le
        _ = _ := by ring)
    have hξn : ‖ζ.fst.fst‖ ≤ 2 * B := (two_le _).1.trans ((fst_le ζ).trans hζn)
    refine ⟨ζ.fst.fst, hξn, fun h hh hth => ?_⟩
    have ht' : t + h ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hth⟩
    have hh1 : h ≤ 1 := by linarith
    have hx1 : ‖x + h • ζ.fst.fst - xb‖ ≤ 4 * B := by
      have e2 : x + h • ζ.fst.fst - xb = (x - xb) + h • ζ.fst.fst := by abel
      rw [e2]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hh]
      have : h * ‖ζ.fst.fst‖ ≤ 1 * (2 * B) := by gcongr
      linarith
    obtain ⟨K', hK'd⟩ : ∃ K', K' = KK (t + h) (x + h • ζ.fst.fst) := ⟨_, rfl⟩
    have hKs' := hsm (t + h) ht' _ hx1
    rw [← hKd] at hKs
    rw [← hK'd] at hKs'
    obtain ⟨m, hm⟩ : ∃ m, m = mulS hs F.R Ab ζ.fst.fst := ⟨_, rfl⟩
    have hmn : ‖m‖ ≤ Cs s * (2 * B) := by
      rw [hm]; refine ((mulS hs F.R Ab).le_of_opNorm_le (mulS_norm hs F.R Ab) _).trans ?_; gcongr
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Kt (t + h) - Kt t - h • Kt' t := ⟨_, rfl⟩
    have hρn : ‖ρ‖ ≤ CK * h ^ 2 := by
      have := hK2 t ht (t + h) ht'
      rwa [add_sub_cancel_left, ← hρ] at this
    have hinc : K' - K = h • (Kt' t + m) + ρ := by
      rw [hK'd, hKd, hKK]; dsimp only
      rw [emP_apply, emP_apply]
      change Kt (t + h) + (mulS hs F.R AR v + (mulS hs F.R Ab (x + h • ζ.fst.fst) + _)) - (Kt t + (mulS hs F.R AR v + (mulS hs F.R Ab x + _))) = _
      erw [map_add, map_smul, ← hm, hρ, smul_add]
      change Kt (t + h) + (mulS hs F.R AR v + (mulS hs F.R Ab x + h • m + (1 : ℝ) • F.hYh n 0)) - (Kt t + (mulS hs F.R AR v + (mulS hs F.R Ab x + (1 : ℝ) • F.hYh n 0))) = _
      abel
    have hincn : ‖K' - K‖ ≤ L * h := by
      rw [hinc]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hh]
      have h1 : ‖Kt' t + m‖ ≤ 1 + Cs s * (2 * B) := (norm_add_le _ _).trans (add_le_add (hK1 t ht) hmn)
      have h2 : CK * h ^ 2 ≤ CK * h := mul_le_mul_of_nonneg_left (by nlinarith) hCK
      calc _ ≤ h * (1 + Cs s * (2 * B)) + CK * h := add_le_add (by gcongr) (hρn.trans h2)
        _ = _ := by rw [hL]; ring
    have hrem := TK_incr (G := F.Gn n) hKs hKs'
    -- components
    have hcomp : ∀ j, |(F.Dat M K' - F.Dat M K) j + h * (lam * ζ.snd j)| ≤ CΛ * (8 * ‖F.Gn n‖ * L ^ 2 + 4 * CK) * h ^ 2 := by
      intro j
      have e1 : (F.Dat M K' - F.Dat M K) j = (Λ j (TK (F.Gn n) K')).re - (Λ j (TK (F.Gn n) K)).re := by rw [hΛ]; rfl
      have e2 : inner ℝ (a j) ζ = (Λ j (dTn (F.Gn n) K m)).re + lam * ζ.snd j := by
        have hk0 : F.kap n hs 0 Ab ζ.fst = m := by
          rw [hm]
          show mulS hs F.R Ab ζ.fst.fst + (0 : ℝ) • F.hYh n ζ.fst.snd = _
          rw [show (0 : ℝ) • F.hYh n ζ.fst.snd = (0 : XR F.R →L[ℂ] XR F.R) by ext1 f; simp, add_zero]
        rw [ha, Acol_inner (F.Gn n) Λ (F.kap n hs 0 Ab) lam K j ζ]
        erw [hk0]
      have e3 := hζ j
      rw [e2] at e3
      dsimp only at e3
      have e4 : (Λ j (dTn (F.Gn n) K (K' - K))).re = h * ((Λ j (dTn (F.Gn n) K (Kt' t))).re + (Λ j (dTn (F.Gn n) K m)).re) + (Λ j (dTn (F.Gn n) K ρ)).re := by
        rw [hinc, dTn_add, show dTn (F.Gn n) K (h • (Kt' t + m)) = h • dTn (F.Gn n) K (Kt' t + m) from dTn_smulR _ _ _ _, dTn_add, map_add, Complex.add_re,
          show h • (dTn (F.Gn n) K (Kt' t) + dTn (F.Gn n) K m) = (h : ℂ) • (dTn (F.Gn n) K (Kt' t) + dTn (F.Gn n) K m) by ext1 f; simp [Complex.real_smul]; rfl, map_smul, smul_eq_mul, Complex.re_ofReal_mul, map_add, Complex.add_re]
      have e5 : (F.Dat M K' - F.Dat M K) j + h * (lam * ζ.snd j) = (Λ j (TK (F.Gn n) K' - TK (F.Gn n) K - dTn (F.Gn n) K (K' - K))).re + (Λ j (dTn (F.Gn n) K ρ)).re := by
        rw [map_sub, map_sub, Complex.sub_re, Complex.sub_re, e4, e1]
        linear_combination h * e3
      rw [e5]
      have hj : ‖Λ j‖ ≤ CΛ := by rw [hCΛ]; exact Finset.single_le_sum (f := fun j => ‖Λ j‖) (fun j _ => norm_nonneg (Λ j)) (Finset.mem_univ j)
      have b1 : |(Λ j (TK (F.Gn n) K' - TK (F.Gn n) K - dTn (F.Gn n) K (K' - K))).re| ≤ CΛ * (8 * ‖F.Gn n‖ * (L * h) ^ 2) :=
        (Complex.abs_re_le_norm _).trans (((Λ j).le_opNorm _).trans (mul_le_mul hj (hrem.trans (by gcongr)) (by positivity) hCΛ0))
      have b2 : |(Λ j (dTn (F.Gn n) K ρ)).re| ≤ CΛ * (4 * (CK * h ^ 2)) :=
        (Complex.abs_re_le_norm _).trans (((Λ j).le_opNorm _).trans (mul_le_mul hj ((dTn_norm hKs ρ).trans (by gcongr)) (by positivity) hCΛ0))
      calc _ ≤ CΛ * (8 * ‖F.Gn n‖ * (L * h) ^ 2) + CΛ * (4 * (CK * h ^ 2)) := (abs_add_le _ _).trans (add_le_add b1 b2)
        _ = _ := by ring
    change ‖F.Dat M (KK (t + h) (x + h • ζ.fst.fst)) - F.Dat M (KK t x)‖ ≤ _
    rw [← hK'd, ← hKd]
    obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin k), u = (F.Dat M K' - F.Dat M K) + (h * lam) • ζ.snd := ⟨_, rfl⟩
    have hun : ‖u‖ ≤ C * h ^ 2 := by
      have h1 : ‖u‖ ≤ ∑ j, ‖u j‖ := by
        rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg _
      refine h1.trans ?_
      calc _ ≤ ∑ _j : Fin k, CΛ * (8 * ‖F.Gn n‖ * L ^ 2 + 4 * CK) * h ^ 2 := Finset.sum_le_sum fun j _ => by
            rw [Real.norm_eq_abs]
            have : u j = (F.Dat M K' - F.Dat M K) j + h * (lam * ζ.snd j) := by
              first
                | (simp only [hu, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
                | (rw [hu]; change _ + (h * lam) * ζ.snd j = _; ring_nf)
            rw [this]; exact hcomp j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hC]; ring
    have e6 : F.Dat M K' - F.Dat M K = u - (h * lam) • ζ.snd := by rw [hu]; abel
    rw [e6]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ h * lam)]
    have h9 : (h * lam) * ‖ζ.snd‖ ≤ (h * lam) * (2 * B) := by gcongr; exact (snd_le ζ).trans hζn
    calc _ ≤ C * h ^ 2 + (h * lam) * (2 * B) := add_le_add hun h9
      _ = _ := by ring)
  obtain ⟨x₁, h1, h2⟩ := key
  exact ⟨x₁, h1, h2.trans (le_of_eq (by ring))⟩

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.phys
#print axioms PaperVerify.IM8.FM.path_end
