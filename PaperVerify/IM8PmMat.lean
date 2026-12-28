import PaperVerify.IM8PmShell
import PaperVerify.IM8PmScale
import PaperVerify.IM8PmNet

/-!
# prop:matrix

**`mat_core`**: for `S : Setup` (`s` a natural number, `0 ∈ int K_*`, `M > 0`) and fixed `0 ≤ t < s` there is
`c_t > 0` such that for every `η > 0` there are `δ, n₀` with the following property. If `n ≥ n₀` and
`m (log n)^8 ≤ δn^4`, then for any `2m` complex symmetric matrix tests (entries `≤ C_M`) there are `1 ≤ J ≤ ηn`
and `q_± ∈ 𝒦`, supported in `B_R`, with supremum `≤ ε`, `‖F(q_+) - F(q_-)‖ ≤ e^{-n}` and
`‖q_+ - q_-‖_{H^t} ≥ c_tJ^{-(s-t)}`.
-/

open MeasureTheory Metric Set Filter Topology Matrix
open scoped Real ENNReal ContDiff SchwartzMap BoundedContinuousFunction

namespace PaperVerify.IM8

theorem mul_ex (R : ℝ) {q : E3 → ℝ} (hq : Measurable q) {Q : ℝ} (hQ : 0 ≤ Q) (hb : ∀ x, |q x| ≤ Q) : ∃ T : XR R →L[ℂ] XR R, MulBy T q ∧ ‖T‖ ≤ Q := by
  have hm : StronglyMeasurable fun x => (q x : ℂ) := (Complex.measurable_ofReal.comp hq).stronglyMeasurable
  have hC : ∀ x, ‖(q x : ℂ)‖ ≤ Q := fun x => by rw [Complex.norm_real]; exact hb x
  have h : MulBy (mulOp (muR R) hm hC) q := fun f => mulOp_ae (muR R) hm hC f
  exact ⟨_, h, mul_norm hQ h hb⟩

/-- A scale `p ≥ A(1+log n)` absorbs polynomials. -/
theorem absorb {X θ : ℝ} (hX : 0 < X) (hθ : 0 < θ) (a : ℕ) : ∃ A₁ : ℝ, 0 ≤ A₁ ∧ ∀ A ≥ A₁, ∀ n : ℕ, 1 ≤ n → ∀ p : ℝ, A * (1 + Real.log n) ≤ p → X * (n : ℝ) ^ a ≤ Real.exp (θ * p) := by
  refine ⟨(|Real.log X| + a) / θ, by positivity, fun A hA n hn p hp => poly_exp hn hX ?_⟩
  have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have h1 : (|Real.log X| + a) / θ * (1 + Real.log n) ≤ p := le_trans (by gcongr) hp
  have h2 : (|Real.log X| + a) * (1 + Real.log n) ≤ θ * p := by
    calc _ = θ * ((|Real.log X| + a) / θ * (1 + Real.log n)) := by field_simp
      _ ≤ _ := by gcongr
  have h3 := le_abs_self (Real.log X)
  have h4 : 0 ≤ |Real.log X| * Real.log n := by positivity
  have h5 : (0 : ℝ) ≤ a := a.cast_nonneg
  nlinarith

theorem nuP_small {s : ℝ} (hs : 3 / 2 < s) : 0 < nuP s ∧ 3 * nuP s ≤ 1 / 2 ∧ nuP s * (s + 3 / 2) ≤ 1 / 2 ∧ nuP s ≤ 1 := by
  have h : 0 < s + 3 := by linarith
  unfold nuP
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  · rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith

/-- Size of the sum of bumps (exponent `p`). -/
theorem us_small (Φ : Prof) {s : ℝ} (hs : 3 / 2 < s) : ∃ Cu : ℝ, 0 < Cu ∧ ∀ (N : Finset E3) (p : ℝ), 0 ≤ p →
    (∀ x, |Φ.us N (Real.exp (-p)) (Real.exp (-(nuP s * p))) x| ≤ N.card * (Cu * Real.exp (-(p / 2)))) ∧
    ∃ G : HsSp s, (∀ x, iF G x = (Φ.us N (Real.exp (-p)) (Real.exp (-(nuP s * p))) x : ℂ)) ∧ ‖G‖ ≤ N.card * (Cu * Real.exp (-(p / 2))) := by
  obtain ⟨Cφ, hCφ, H⟩ := us_bd Φ
  obtain ⟨n0, n1, n2, n3⟩ := nuP_small hs
  have hCp : 0 ≤ Φ.Cp s := Real.sqrt_nonneg _
  refine ⟨Cφ + Φ.Cp s + 1, by positivity, fun N p hp => ⟨fun x => ?_, ?_⟩⟩
  · refine (H N _ _ (Real.exp_pos _).le (Real.exp_pos _) x).trans ?_
    have e1 : ((Real.exp (-(nuP s * p))) ^ 3)⁻¹ = Real.exp (3 * nuP s * p) := by rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
    have e2 : Real.exp (-p) * Real.exp (3 * nuP s * p) ≤ Real.exp (-(p / 2)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have : 3 * nuP s * p ≤ 1 / 2 * p := by gcongr
      linarith
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc Real.exp (-p) * (Real.exp (3 * nuP s * p) * Cφ) = Cφ * (Real.exp (-p) * Real.exp (3 * nuP s * p)) := by ring
      _ ≤ (Cφ + Φ.Cp s + 1) * Real.exp (-(p / 2)) := by gcongr; linarith
  · have hr1 : Real.exp (-(nuP s * p)) ≤ 1 := Real.exp_le_one_iff.mpr (by have : 0 ≤ nuP s * p := (by positivity); linarith)
    obtain ⟨G, h1, h2⟩ := us_shell Φ hs N (μ := Real.exp (-p)) (Real.exp_pos _).le (Real.exp_pos _) hr1
    refine ⟨G, h1, h2.trans ?_⟩
    have e1 : (Real.exp (-(nuP s * p))) ^ (-(s + 3 / 2)) = Real.exp (nuP s * (s + 3 / 2) * p) := by rw [← Real.exp_mul]; congr 1; ring
    have e2 : Real.exp (-p) * Real.exp (nuP s * (s + 3 / 2) * p) ≤ Real.exp (-(p / 2)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have : nuP s * (s + 3 / 2) * p ≤ 1 / 2 * p := by gcongr
      linarith
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc Real.exp (-p) * (Φ.Cp s * Real.exp (nuP s * (s + 3 / 2) * p)) = Φ.Cp s * (Real.exp (-p) * Real.exp (nuP s * (s + 3 / 2) * p)) := by ring
      _ ≤ (Cφ + Φ.Cp s + 1) * Real.exp (-(p / 2)) := by gcongr; linarith

/-- The fixed balls and model. -/
structure Geo (S : Setup) (F : FM) (d₀ B : ℝ) : Prop where
  hk : F.k = S.k
  hb : F.b = F.R / 100
  hR1 : F.R ≤ 1
  hK : closedBall (0 : E3) F.R ⊆ S.K
  hd : 0 < d₀
  hRd : F.R ≤ d₀ / 100
  hΓ : ∀ y ∈ S.Γ, d₀ ≤ ‖y‖ ∧ ‖y‖ ≤ B

theorem geo_ex (S : Setup) (h0 : (0 : E3) ∈ interior S.K) : ∃ (F : FM) (d₀ B : ℝ), Geo S F d₀ B := by
  obtain ⟨r1, hr1, hr1K⟩ := Metric.isOpen_iff.mp isOpen_interior _ h0
  have hrK : ball (0 : E3) r1 ⊆ S.K := hr1K.trans interior_subset
  obtain ⟨B, hB⟩ := S.hΓ.compact.isBounded.exists_norm_le
  have hk := S.hk
  obtain ⟨R, hR⟩ : ∃ R, R = min (min 1 (1 / (2 * S.k))) (r1 / 100) := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; exact lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hRr : R ≤ r1 / 100 := by rw [hR]; exact min_le_right _ _
  have hRk : S.k * R ≤ 1 / 2 := by
    have : R ≤ 1 / (2 * S.k) := by rw [hR]; exact (min_le_left _ _).trans (min_le_right _ _)
    calc S.k * R ≤ S.k * (1 / (2 * S.k)) := by gcongr
      _ = 1 / 2 := by field_simp
  refine ⟨⟨S.k, R, R / 100, hk, by positivity, by linarith, hRk⟩, r1, B, rfl, rfl, by show R ≤ 1; rw [hR]; exact (min_le_left _ _).trans (min_le_left _ _),
    (closedBall_subset_ball (by linarith)).trans hrK, hr1, hRr, fun y hy => ⟨?_, hB y hy⟩⟩
  by_contra hc
  have h1 : y ∈ ball (0 : E3) r1 := by rw [mem_ball_zero_iff]; exact not_le.mp hc
  exact Set.disjoint_left.mp S.hΓD hy (subset_closure (S.hKD (hrK h1)))

/-- The core potential. -/
theorem core_ex (S : Setup) {σ : ℕ} (hσ : S.s = σ) (hM : 0 < S.M) {rc : ℝ} (hrc : 0 < rc) : ∃ (qp : ℕ → 𝓢(E3, ℂ)) (Ch : ℝ), 0 < Ch ∧ (∀ J x, (qp J x).im = 0) ∧ (∀ J, ∀ x ∉ ball (0 : E3) rc, qp J x = 0) ∧
    (∀ J, 1 ≤ J → ∀ x, (qp J (rotZ (Real.pi / J) x)).re = -(qp J x).re) ∧ (∀ J, 1 ≤ J → ∀ x, |(qp J x).re| ≤ Ch / J) ∧ (∀ J, 1 ≤ J → hsr S.s (qp J) ≤ (S.M / 2) ^ 2) ∧
    ∀ t : ℝ, 0 ≤ t → ∃ ct : ℝ, 0 < ct ∧ ∀ J : ℕ, 1 ≤ J → ct * (J : ℝ) ^ (t - S.s) ≤ Real.sqrt (hsr t (qp J - -qp J)) := by
  obtain ⟨ψ, c, hψ, hψs, hc, hax, hsupp, hne, hψr⟩ := ring_fun hrc
  obtain ⟨γ, hγ, qp, qm, h1, h2, -, h4, -, h6⟩ := lem_size hψ hψs hc hax hsupp hne σ S.hk (half_pos hM)
  obtain ⟨Cψ, hCψ⟩ := hψs.exists_bound_of_continuous hψ.continuous
  have hσ2 : 1 ≤ σ := by have := S.hs; rw [hσ] at this; exact_mod_cast (by linarith : (1 : ℝ) ≤ σ)
  have hre : ∀ J x, (qp J x).re = γ * (J : ℝ) ^ (-(σ : ℝ)) * (ENf ψ c J x).re := fun J x => by rw [h1, Complex.ofReal_re]
  refine ⟨qp, γ * (|Cψ| + 1), by positivity, fun J x => by rw [h1, Complex.ofReal_im], fun J x hx => ?_, fun J hJ x => ?_, fun J hJ x => ?_, fun J hJ => ?_, fun t ht => ?_⟩
  · have hz : ψ x = 0 := by by_contra h; exact hx (mem_ball_zero_iff.mpr (hψr x h))
    rw [h1, ENf, hz]; simp
  · have hJ0 : (J : ℝ) ≠ 0 := by exact_mod_cast (by omega : J ≠ 0)
    rw [hre, hre, rotZ_apply, EN_rot hax]
    have : (((J : ℝ) * (Real.pi / J) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by rw [mul_div_cancel₀ _ hJ0]
    rw [this, Complex.exp_pi_mul_I]; simp
  · have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    have a1 : |(ENf ψ c J x).re| ≤ |Cψ| + 1 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [ENf, norm_mul, norm_pow, Complex.norm_real]
      have b1 : ‖om c x‖ ^ J ≤ 1 := pow_le_one₀ (norm_nonneg _) (om_norm_le hc x)
      calc _ ≤ (|Cψ| + 1) * 1 := mul_le_mul ((hCψ x).trans ((le_abs_self _).trans (by linarith))) b1 (by positivity) (by positivity)
        _ = _ := mul_one _
    have a2 : (J : ℝ) ^ (-(σ : ℝ)) ≤ (J : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one]; apply Real.rpow_le_rpow_of_exponent_le hJ1
      have : (1 : ℝ) ≤ σ := by exact_mod_cast hσ2
      linarith
    rw [hre, abs_mul, abs_of_nonneg (by positivity : 0 ≤ γ * (J : ℝ) ^ (-(σ : ℝ)))]
    calc _ ≤ γ * (J : ℝ)⁻¹ * (|Cψ| + 1) := by gcongr
      _ = _ := by rw [div_eq_mul_inv]; ring
  · rw [hσ]; exact (h4 J hJ).1
  · obtain ⟨ct, hct, h⟩ := h6 t ht
    refine ⟨ct, hct, fun J hJ => ?_⟩
    have := h J hJ
    rw [h2] at this; rw [hσ]; exact this

theorem end_small {W : ℕ} (hW : 1 ≤ W) (σ : ℕ) {c : ℝ} (hc : 0 < c) : ∃ n₀ : ℕ, ∀ n ≥ n₀, 2 * Real.exp (-((n : ℝ) / (32 * W))) ≤ c * ((n : ℝ) ^ σ)⁻¹ := by
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 1 / (32 * W) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero σ).comp (tendsto_id.const_mul_atTop hb0)
  have h2 := h1.eventually (gt_mem_nhds (by positivity : 0 < c * b ^ σ / 2))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually h2)
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  have h3 := hn₀ n ((le_max_left _ _).trans hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (le_max_right _ _).trans hn
  simp only [Function.comp, id] at h3
  rw [mul_pow] at h3
  have e1 : (n : ℝ) / (32 * W) = b * n := by rw [hb]; ring
  have hbσ : 0 < b ^ σ := by positivity
  rw [e1, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h4 : b ^ σ * ((n : ℝ) ^ σ * Real.exp (-(b * n))) < b ^ σ * (c / 2) := by calc _ = b ^ σ * (n : ℝ) ^ σ * Real.exp (-(b * n)) := by ring
                                                                                  _ < c * b ^ σ / 2 := h3
                                                                                  _ = _ := by ring
  have h5 := lt_of_mul_lt_mul_left h4 hbσ.le
  linarith

set_option maxHeartbeats 1000000 in
/-- **prop:matrix**. -/
theorem mat_core (S : Setup) {σ : ℕ} (hσ : S.s = σ) (hM : 0 < S.M) {F : FM} {d₀ B : ℝ} (hg : Geo S F d₀ B) {t : ℝ} (ht0 : 0 ≤ t) (hts : t < S.s) :
    ∃ ct : ℝ, 0 < ct ∧ ∀ CM ε η : ℝ, 0 ≤ CM → 0 < ε → 0 < η → ∃ (δ : ℝ) (n₀ : ℕ), 0 < δ ∧ ∀ n ≥ n₀, ∀ m : ℕ, 1 ≤ m → (m : ℝ) * Real.log n ^ 8 ≤ δ * (n : ℝ) ^ 4 →
      ∀ M : Fin (2 * m) → Matrix (WI n) (WI n) ℂ, (∀ j, (M j)ᵀ = M j) → (∀ j a b, ‖M j a b‖ ≤ CM) →
      ∃ (J : ℕ) (qp qm : S.KK) (Kp Km : XR F.R →L[ℂ] XR F.R), 1 ≤ J ∧ (J : ℝ) ≤ η * n ∧ qp ∈ S.KP ∧ qm ∈ S.KP ∧ ‖qp.1‖ ≤ ε ∧ ‖qm.1‖ ≤ ε ∧
        (∀ z ∉ ball (0 : E3) F.R, qp.1 z = 0 ∧ qm.1 z = 0) ∧ MulBy Kp (fun z => (qp.1 z).re) ∧ MulBy Km (fun z => (qm.1 z).re) ∧
        ‖F.Dat M Kp - F.Dat M Km‖ ≤ Real.exp (-n) ∧ ct * (J : ℝ) ^ (-(S.s - t)) ≤ hsN t (fun x => qp.1 x - qm.1 x) := by
  classical
  obtain ⟨Φ⟩ := prof_ex
  have hs : 3 / 2 < S.s := by have := S.hs; linarith
  have hs0 : 0 ≤ S.s := by linarith
  have hR := F.hR
  have hb := F.hb
  have hCs := FM.Cs_nonneg S.s
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = F.b / 100 := ⟨_, rfl⟩
  have h0 : 0 < rc := by rw [hrc]; positivity
  have h1 : rc ≤ F.b / 100 := hrc.le
  have h1' : rc ≤ F.b := by linarith
  obtain ⟨qh, Ch, hCh, q1, q2, q3, q4, q5, q6⟩ := core_ex S hσ hM h0
  obtain ⟨ct, hct, q6⟩ := q6 t ht0
  obtain ⟨Cu, hCu, Hu⟩ := us_small Φ hs
  refine ⟨ct / 2, by positivity, fun CM ε η hCM hε hη => ?_⟩
  obtain ⟨K₁, K₂, κ, ε₀, C, na, hK₁, hK₂, hκ, hε₀, hC, hna, HP⟩ := F.path_main (by rw [hg.hb]) hg.hR1 Φ hs 343 30 (by norm_num) (by norm_num) rc h0 h1 h1' hCM (c₀ := 4) (by norm_num) le_rfl
  obtain ⟨A₀, hA₀, HR⟩ := radii C K₂ (Cs S.s) hC hK₂ hCs
  have hCG := F.CG_nonneg
  have hCGi := (F.inn rc h0 h1').CG_nonneg
  -- the small quantity `τ`
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = min (min (1 / (48 * (F.CG + (F.inn rc h0 h1').CG + 1))) (ε₀ / 4)) (min (1 / 16) (min (ε / 10) (S.M / 10))) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have τ1 : (F.CG + (F.inn rc h0 h1').CG) * (6 * τ) ≤ 1 / 8 := by
    have : τ ≤ 1 / (48 * (F.CG + (F.inn rc h0 h1').CG + 1)) := by rw [hτ]; exact (min_le_left _ _).trans (min_le_left _ _)
    calc _ ≤ (F.CG + (F.inn rc h0 h1').CG + 1) * (6 * (1 / (48 * (F.CG + (F.inn rc h0 h1').CG + 1)))) := by
          have a := F.CG_pos; have b := (F.inn rc h0 h1').CG_pos
          exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      _ = 1 / 8 := by field_simp; norm_num
  have τ2 : τ ≤ ε₀ / 4 := by rw [hτ]; exact (min_le_left _ _).trans (min_le_right _ _)
  have τ3 : τ ≤ 1 / 16 := by rw [hτ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have τ4 : τ ≤ ε / 10 := by rw [hτ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have τ5 : τ ≤ S.M / 10 := by rw [hτ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ν0, -, -, -⟩ := nuP_small hs
  obtain ⟨A1, hA1, Hb1⟩ := absorb (X := 686 * Cu / τ) (θ := 1 / 2) (by positivity) (by norm_num) 30
  obtain ⟨A2, hA2, Hb2⟩ := absorb (X := (Cs S.s + 1) / τ) (θ := 1) (by positivity) (by norm_num) 0
  obtain ⟨A3, hA3, Hb3⟩ := absorb (X := 8 / F.b) (θ := nuP S.s) (by positivity) ν0 1
  obtain ⟨A4, hA4, Hb4⟩ := absorb (X := 8 / F.R) (θ := nuP S.s) (by positivity) ν0 1
  obtain ⟨A, hA⟩ : ∃ A, A = A₀ + A1 + A2 + A3 + A4 := ⟨_, rfl⟩
  obtain ⟨W₀, HW⟩ := chain_pm K₁ K₂ κ A hκ
  obtain ⟨W₁, hW₁⟩ := exists_nat_ge (2 / η)
  obtain ⟨W, hW⟩ : ∃ W, W = max (max W₀ W₁) 2 := ⟨_, rfl⟩
  have hW2 : 2 ≤ W := by rw [hW]; exact le_max_right _ _
  have hWη : 2 / η ≤ W := hW₁.trans (by exact_mod_cast (by rw [hW]; exact (le_max_right _ _).trans (le_max_left _ _) : W₁ ≤ W))
  obtain ⟨δ, nb, hδ, hnb, Hch⟩ := HW W (by rw [hW]; exact (le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨nc, hnc⟩ := exists_nat_ge (W * (4 * Ch / τ + 1))
  obtain ⟨nd, hnd⟩ := end_small (W := W) (by omega) σ (c := ct / 2) (by positivity)
  refine ⟨min δ 1, max (max na nb) (max nc (max nd W)), lt_min hδ one_pos, fun n hn m hm hmδ M hMs hMb => ?_⟩
  have hn4 : (0 : ℝ) ≤ (n : ℝ) ^ 4 := by positivity
  have n1 : na ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have n2 : nb ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have n3 : nc ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have n4 : nd ≤ n := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
  have n5 : W ≤ n := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
  have hn8 : 8 ≤ n := hna.trans n1
  have hn1' : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1'
  have hW0 : (0 : ℝ) < W := by exact_mod_cast (by omega : 0 < W)
  obtain ⟨l0, p1, p2, p23, p28, p4, p5, p6, N, J0, Kk, g, p, p₁, p₂, hc⟩ := Hch n n2 m (hmδ.trans (by gcongr; exact min_le_left _ _))
  have hL1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    have h8 : (8 : ℝ) ≤ n := by exact_mod_cast hn8
    have := Real.exp_one_lt_d9; linarith
  have hAle : ∀ a : ℝ, a ≤ A → ∀ y : ℝ, A * (1 + Real.log n) ≤ y → a * (1 + Real.log n) ≤ y := fun a ha y hy => le_trans (by gcongr) hy
  -- `J`
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = n / W + 1 := ⟨_, rfl⟩
  have hJ1 : 1 ≤ J := by rw [hJ]; exact Nat.le_add_left 1 _
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
  have hJl : (n : ℝ) / W ≤ J := by
    rw [div_le_iff₀ hW0]
    have h2 : n < (n / W + 1) * W := by
      have q1 := Nat.div_add_mod n W; have q2 := Nat.mod_lt n (show 0 < W by exact_mod_cast hW0); nlinarith
    rw [hJ]; exact_mod_cast h2.le
  have hJu : (J : ℝ) ≤ 2 * (n / W) := by
    have h2 : ((n / W : ℕ) : ℝ) ≤ n / W := Nat.cast_div_le
    have h3 : (1 : ℝ) ≤ n / W := by rw [le_div_iff₀ hW0, one_mul]; exact_mod_cast n5
    rw [hJ]; push_cast; linarith
  have hJη : (J : ℝ) ≤ η * n := by
    refine hJu.trans ?_
    rw [div_le_iff₀ hη] at hWη
    rw [← mul_div_assoc, div_le_iff₀ hW0]; nlinarith
  have hJn : (J : ℝ) ≤ n := by
    refine hJu.trans ?_
    have hW2r : (2 : ℝ) ≤ W := by exact_mod_cast hW2
    rw [← mul_div_assoc, div_le_iff₀ hW0]; nlinarith
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ, m' = (J - 1) / 2 := ⟨_, rfl⟩
  -- the core potential
  obtain ⟨h, hh⟩ : ∃ h : E3 → ℝ, h = fun x => (qh J x).re := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Ch / J := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; positivity
  have he4 : 4 * e ≤ τ := by
    have h2 : 4 * Ch / τ ≤ J := by
      have h3 : W * (4 * Ch / τ + 1) ≤ n := hnc.trans (by exact_mod_cast n3)
      have h4 : 4 * Ch / τ + 1 ≤ n / W := by rw [le_div_iff₀ hW0]; linarith
      linarith
    rw [div_le_iff₀ hτ0] at h2
    rw [he, ← mul_div_assoc, div_le_iff₀ hJ0]; linarith
  have hhm : Measurable h := by rw [hh]; exact Complex.measurable_re.comp (qh J).continuous.measurable
  have hhb : ∀ x, |h x| ≤ e := fun x => by rw [hh, he]; exact q4 J hJ1 x
  obtain ⟨Mh, hMh, hMhn⟩ := mul_ex F.b hhm he0 hhb
  -- the nets
  obtain ⟨N₁, N₂, hNet⟩ := Net_ex hR hg.hR1 hn8
  have h2n : (2 : ℝ) / n ≤ 1 / 4 := by rw [div_le_iff₀ hn0]; have h8 : (8 : ℝ) ≤ n := by exact_mod_cast hn8
                                       linarith
  have h2n0 : 0 < (2 : ℝ) / n := by positivity
  obtain ⟨𝒩, x1, x2, x3, x4⟩ := net_ex (n := n) (r := F.b * (1 - 2 / n)) hn1' (mul_nonneg hb.le (by linarith)) (mul_le_one₀ (F.hbR.trans hg.hR1) (by linarith) (by linarith))
  obtain ⟨N12, hN12⟩ : ∃ N12 : Finset E3, N12 = (by classical exact N₁ ∪ N₂ : Finset E3) := ⟨_, rfl⟩
  have hN12c : (N12.card : ℝ) ≤ 686 * (n : ℝ) ^ 30 := by
    have a1 : N12.card ≤ N₁.card + N₂.card := by rw [hN12]; convert Finset.card_union_le N₁ N₂
    have a2 : (N12.card : ℝ) ≤ N₁.card + N₂.card := by exact_mod_cast a1
    have := hNet.c1; have := hNet.c2; linarith
  have hA0' : 0 ≤ A := by rw [hA]; positivity
  have hp4 : 0 ≤ p4 := le_trans (by positivity) hc.b4
  have hp0 : 0 ≤ p := le_trans (by positivity) hc.bp
  have hp6 : 0 ≤ p6 := hp4.trans hc.b6
  -- small quantities: bumps
  have hexpb : ∀ y : ℝ, A * (1 + Real.log n) ≤ y → ∀ c : ℝ, 0 ≤ c → c ≤ 686 * (n : ℝ) ^ 30 → c * (Cu * Real.exp (-(y / 2))) ≤ τ := fun y hy c hc0 hc1 => by
    have a1 := Hb1 A1 le_rfl n hn1' y (hAle _ (by rw [hA]; linarith) y hy)
    have a2 : 686 * (n : ℝ) ^ 30 * Cu ≤ τ * Real.exp (1 / 2 * y) := by
      calc _ = τ * (686 * Cu / τ * (n : ℝ) ^ 30) := by field_simp
        _ ≤ _ := by gcongr
    have a3 : Real.exp (1 / 2 * y) * Real.exp (-(y / 2)) = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc _ ≤ 686 * (n : ℝ) ^ 30 * (Cu * Real.exp (-(y / 2))) := by gcongr
      _ = (686 * (n : ℝ) ^ 30 * Cu) * Real.exp (-(y / 2)) := by ring
      _ ≤ (τ * Real.exp (1 / 2 * y)) * Real.exp (-(y / 2)) := by gcongr
      _ = τ := by rw [mul_assoc, a3, mul_one]
  obtain ⟨ui1, Gi, ui2, ui3⟩ := Hu 𝒩 p hp0
  obtain ⟨uo1, Go, uo2, uo3⟩ := Hu N12 p4 hp4
  have hmi := hexpb p hc.bp 𝒩.card (Nat.cast_nonneg _) (x4.trans (by have : 0 ≤ (n : ℝ) ^ 30 := (by positivity); linarith))
  have hmo := hexpb p4 hc.b4 N12.card (Nat.cast_nonneg _) hN12c
  obtain ⟨Mi, hMi, hMin⟩ := mul_ex F.b (us_meas Φ 𝒩 _ _) hτ0.le (fun x => (ui1 x).trans hmi)
  obtain ⟨Mo, hMo, hMon⟩ := mul_ex F.R (us_meas Φ N12 _ _) hτ0.le (fun x => (uo1 x).trans hmo)
  -- radii
  obtain ⟨β, Rv, Rx, RY, Θ, Q, Bt, BY, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28⟩ :=
    HR A (by rw [hA]; linarith) W n (by omega) hn8 p4 p6 g p₂ hc.b4 hc.b6 hc.bg hc.bpp hc.btop J m' hJl (by omega) e he0 (by linarith)
  have hexp6 : (Cs S.s + 1) * Real.exp (-p6) ≤ τ := by
    have a1 := Hb2 A2 le_rfl n hn1' p6 (hAle _ (by rw [hA]; linarith) p6 (hc.b4.trans hc.b6))
    rw [pow_zero, mul_one, one_mul, div_le_iff₀ hτ0] at a1
    calc _ ≤ (Real.exp p6 * τ) * Real.exp (-p6) := by gcongr
      _ = τ * (Real.exp p6 * Real.exp (-p6)) := by ring
      _ = τ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hE6 : 0 < Real.exp (-p6) := Real.exp_pos _
  have r1 : Cs S.s * Rv ≤ τ := (mul_le_mul_of_nonneg_left s5 hCs).trans (by linarith)
  have r2 : Cs S.s * Rx ≤ τ := (mul_le_mul_of_nonneg_left s15 hCs).trans (by linarith)
  have hCsE : 0 ≤ Cs S.s * Real.exp (-p6) := by positivity
  have r3 : RY ≤ τ := s18.trans (by linarith)
  have r4 : Rv ≤ τ := s5.trans (by linarith)
  have r5 : Rx ≤ τ := s15.trans (by linarith)
  have hri : Real.exp (-(nuP S.s * p)) ≤ F.b / 8 / n := by
    have a1 := Hb3 A3 le_rfl n hn1' p (hAle _ (by rw [hA]; linarith) p hc.bp)
    rw [pow_one] at a1
    rw [Real.exp_neg, div_div]
    rw [show F.b / (8 * n) = (8 / F.b * n)⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) a1
  have hro : Real.exp (-(nuP S.s * p4)) ≤ F.R / 8 / n := by
    have a1 := Hb4 A4 le_rfl n hn1' p4 (hAle _ (by rw [hA]; linarith) p4 hc.b4)
    rw [pow_one] at a1
    rw [Real.exp_neg, div_div]
    rw [show F.R / (8 * n) = (8 / F.R * n)⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) a1
  have hMd : FM.Mdl F Φ S.s rc n N₁ N₂ 𝒩 p4 p J h Mh Mi Mo e τ τ := by
    refine ⟨hMh, fun x hx => by rw [hh]; simp only [q2 J x hx, Complex.zero_re], fun x => by rw [hh]; exact q3 J hJ1 x, hMhn, hMi, hMin, ?_, hMon, hri⟩
    rw [← hN12]; exact hMo
  have hmn : (m : ℝ) ≤ (n : ℝ) ^ 4 := by
    have a1 : (1 : ℝ) ≤ Real.log n ^ 8 := one_le_pow₀ hL1
    calc (m : ℝ) ≤ m * Real.log n ^ 8 := le_mul_of_one_le_right (Nat.cast_nonneg _) a1
      _ ≤ min δ 1 * (n : ℝ) ^ 4 := hmδ
      _ ≤ 1 * (n : ℝ) ^ 4 := by gcongr; exact min_le_right _ _
      _ = _ := one_mul _
  have hk2 : 2 * m ≤ 2 * n ^ 4 := by have : m ≤ n ^ 4 := by exact_mod_cast hmn
                                     omega
  have hcount : 24 * (2 * m) < Fintype.card (FM.JJ n l0) ^ 2 := by
    have a1 := JJ_card hc.l0n
    have a2 := hc.cnt
    have a3 : (50 : ℝ) * m < (Fintype.card (FM.JJ n l0) : ℝ) ^ 2 := by linarith
    have a4 : 50 * m < Fintype.card (FM.JJ n l0) ^ 2 := by exact_mod_cast a3
    omega
  obtain ⟨v, x₀, x₁, K₀, K₁', y1, y2, y3, y4, y5, y6, y7⟩ := HP n n1 l0 p1 p2 p23 p28 p4 p5 p6 hc.scl N₁ N₂ hNet N J0 Kk g p p₁ p₂ Θ Q ⟨hc.ins, hc.a1, hc.a2, hc.a3, s11, s12⟩ 𝒩 x1 x2 x3 x4
    (2 * m) hk2 hcount M hMs hMb β (Real.exp (-n)) s1 s2 (by congr 1; ring) Rv Rx RY s3 s4 s6 s7 s8 s9 s10 s13 s14 s16 s17 J m' h Mh Mi Mo e τ τ (by omega) hMd (by linarith) (by linarith)
    (le_trans (by gcongr; linarith) τ1) Bt BY s19 s20 s21 s22 s23 s24 s25 s26 s27
  have hBt0 : 0 < Bt := (Real.exp_pos _).trans_le s20
  -- endpoint potentials
  have us0i : ∀ z ∉ ball (0 : E3) F.R, Φ.us 𝒩 (Real.exp (-p)) (Real.exp (-(nuP S.s * p))) z = 0 := by
    intro z hz
    refine us_zero Φ (Real.exp_pos _) fun w hw hzw => hz ?_
    rw [mem_ball_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hzw
    have a1 := norm_add_le (z - w) w
    rw [sub_add_cancel, x1 w hw] at a1
    have a3 : F.b * (1 - 2 / (n : ℝ)) = F.b - 2 * (F.b / n) := by ring
    have a4 : F.b / 8 / (n : ℝ) = (F.b / n) / 8 := by ring
    have a5 : 0 < F.b / (n : ℝ) := by positivity
    rw [a3] at a1
    rw [a4] at hri
    have := F.hbR; linarith
  have us0o : ∀ z ∉ ball (0 : E3) F.R, Φ.us N12 (Real.exp (-p4)) (Real.exp (-(nuP S.s * p4))) z = 0 := by
    intro z hz
    refine us_zero Φ (Real.exp_pos _) fun w hw hzw => hz ?_
    rw [mem_ball_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hzw
    have a1 := norm_add_le (z - w) w
    rw [sub_add_cancel] at a1
    have a3 : F.R * (1 - 2 / (n : ℝ)) = F.R - 2 * (F.R / n) := by ring
    have a4 : F.R / 8 / (n : ℝ) = (F.R / n) / 8 := by ring
    have a5 : 0 < F.R / (n : ℝ) := by positivity
    have a6 : ‖w‖ ≤ F.R * (1 - 2 / n) := by
      rw [hN12, Finset.mem_union] at hw
      rcases hw with h | h
      · exact (hNet.s1 w h).le
      · rw [hNet.s2 w h]; have : 0 ≤ ((n : ℝ) ^ 5)⁻¹ := by positivity
        first | exact mul_le_mul_of_nonneg_left (by linarith) F.hR.le | (gcongr; linarith)
    rw [a3] at a6
    rw [a4] at hro
    linarith
  have sh0 : ∀ x : shell S.s (shA F.b n), ∀ z ∉ ball (0 : E3) F.R, iF x.1 z = 0 := fun x z hz => by
    have h2 := shA_ball hb hn8 x z (fun h => hz (ball_subset_ball F.hbR h))
    exact Complex.ext h2 (x.2.1 z)
  have sv0 : ∀ z ∉ ball (0 : E3) F.R, iF v.1 z = 0 := fun z hz => Complex.ext (shA_ball hR hn8 v z hz) (v.2.1 z)
  have qh0 : ∀ z ∉ ball (0 : E3) F.R, qh J z = 0 := fun z hz => q2 J z fun h => hz (ball_subset_ball (h1'.trans F.hbR) h)
  have hbK : ball (0 : E3) F.R ⊆ S.K := ball_subset_closedBall.trans hg.hK
  -- construction
  have build : ∀ (f : 𝓢(E3, ℂ)) (ς : ℝ), (∀ z, f z = ((ς * h z : ℝ) : ℂ)) → |ς| = 1 → (∀ z ∉ ball (0 : E3) F.R, f z = 0) → hsr S.s f ≤ (S.M / 2) ^ 2 → ∀ x : shell S.s (shA F.b n), ‖x‖ ≤ Rx →
      ∃ q : S.KK, q ∈ S.KP ∧ ‖q.1‖ ≤ ε ∧ (∀ z ∉ ball (0 : E3) F.R, q.1 z = 0) ∧ (∀ z, q.1 z = (FM.endq Φ S.s N₁ N₂ 𝒩 p4 p ς h v x z : ℂ)) ∧
        ∀ z, q.1 z = f z + iF (((x : HsSp S.s) + (v : HsSp S.s)) + (Gi + Go)) z := by
    intro f ς hf hς hf0 hfs x hx
    obtain ⟨G, hG⟩ : ∃ G : HsSp S.s, G = ((x : HsSp S.s) + (v : HsSp S.s)) + (Gi + Go) := ⟨_, rfl⟩
    have hGv : ∀ z, iF G z = iF x.1 z + iF v.1 z + ((Φ.us 𝒩 (Real.exp (-p)) (Real.exp (-(nuP S.s * p))) z : ℂ) + (Φ.us N12 (Real.exp (-p4)) (Real.exp (-(nuP S.s * p4))) z : ℂ)) := fun z => by
      rw [hG, iF_add, iF_add, iF_add, ui2, uo2]
    have hG0 : ∀ z ∉ ball (0 : E3) F.R, iF G z = 0 := fun z hz => by rw [hGv, sh0 x z hz, sv0 z hz, us0i z hz, us0o z hz]; simp
    have hGn : ‖G‖ ≤ 4 * τ := by
      have b1 : ‖(x : HsSp S.s)‖ ≤ τ := le_trans hx r5
      have b2 : ‖(v : HsSp S.s)‖ ≤ τ := le_trans y1 r4
      rw [hG]
      refine (norm_add_le _ _).trans ?_
      have := norm_add_le (x : HsSp S.s) (v : HsSp S.s); have := norm_add_le Gi Go
      have := ui3.trans hmi; have := uo3.trans hmo; linarith
    obtain ⟨hAd, hcomb⟩ := hs_comb hs f G S.hK (fun z hz => hf0 z fun h => hz (hbK h)) (fun z hz => hG0 z fun h => hz (hbK h))
    obtain ⟨c1, c2, -⟩ := hcomb S.s le_rfl
    have hval : ∀ z, f z + iF G z = (FM.endq Φ S.s N₁ N₂ 𝒩 p4 p ς h v x z : ℂ) := fun z => by
      have e1 : iF x.1 z = ((iF x.1 z).re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact x.2.1 z)
      have e2 : iF v.1 z = ((iF v.1 z).re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact v.2.1 z)
      rw [hf, hGv, FM.endq, ← hN12, e1, e2]; push_cast; simp only [Complex.ofReal_re]; ring
    have hbd : ∀ z, ‖f z + iF G z‖ ≤ ε := fun z => by
      have b0 : ∀ y : HsSp S.s, ‖iF y z‖ ≤ Cs S.s * ‖y‖ := fun y => iF_bd hs y z
      have b1 : ‖f z‖ ≤ τ := by rw [hf, Complex.norm_real, Real.norm_eq_abs, abs_mul, hς, one_mul]; have := hhb z; linarith
      have b2 : ‖iF x.1 z‖ ≤ τ := (b0 _).trans ((mul_le_mul_of_nonneg_left hx hCs).trans r2)
      have b3 : ‖iF v.1 z‖ ≤ τ := (b0 _).trans ((mul_le_mul_of_nonneg_left y1 hCs).trans r1)
      have b4 : ‖(Φ.us 𝒩 (Real.exp (-p)) (Real.exp (-(nuP S.s * p))) z : ℂ)‖ ≤ τ := by rw [Complex.norm_real]; exact (ui1 z).trans hmi
      have b5 : ‖(Φ.us N12 (Real.exp (-p4)) (Real.exp (-(nuP S.s * p4))) z : ℂ)‖ ≤ τ := by rw [Complex.norm_real]; exact (uo1 z).trans hmo
      rw [hGv]
      have c1 := norm_add_le (f z) (iF x.1 z + iF v.1 z + ((Φ.us 𝒩 (Real.exp (-p)) (Real.exp (-(nuP S.s * p))) z : ℂ) + (Φ.us N12 (Real.exp (-p4)) (Real.exp (-(nuP S.s * p4))) z : ℂ)))
      have c2 := norm_add_le (iF x.1 z + iF v.1 z) ((Φ.us 𝒩 (Real.exp (-p)) (Real.exp (-(nuP S.s * p))) z : ℂ) + (Φ.us N12 (Real.exp (-p4)) (Real.exp (-(nuP S.s * p4))) z : ℂ))
      have c3 := norm_add_le (iF x.1 z) (iF v.1 z)
      have c4 := norm_add_le (Φ.us 𝒩 (Real.exp (-p)) (Real.exp (-(nuP S.s * p))) z : ℂ) (Φ.us N12 (Real.exp (-p4)) (Real.exp (-(nuP S.s * p4))) z : ℂ)
      linarith
    obtain ⟨qb, hqb⟩ : ∃ qb : E3 →ᵇ ℂ, ∀ z, qb z = f z + iF G z := ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun z => f z + iF G z) hAd.cont ε hbd, fun z => rfl⟩
    have hqbf : (qb : E3 → ℂ) = fun z => f z + iF G z := funext hqb
    have hmem := (S.mem_KP_iff qb).mpr ⟨fun z hz => by rw [hqb]; exact hAd.supp z hz, fun z => by rw [hqb, hval, Complex.ofReal_im], by
      rw [hqbf]
      have d1 : Real.sqrt (hsr S.s f) ≤ S.M / 2 := by rw [← Real.sqrt_sq (half_pos hM).le]; exact Real.sqrt_le_sqrt hfs
      have d2 : hsN S.s (fun z => f z + iF G z) ≤ S.M := by linarith
      rw [hsN, Real.sqrt_le_left hM.le] at d2
      rw [← ENNReal.ofReal_toReal c1]; exact ENNReal.ofReal_le_ofReal d2⟩
    obtain ⟨hq1, hq2⟩ := hmem
    refine ⟨⟨qb, hq1⟩, hq2, ?_, fun z hz => ?_, fun z => ?_, fun z => ?_⟩
    · exact (BoundedContinuousFunction.norm_le hε.le).mpr fun z => by rw [hqb]; exact hbd z
    · change qb z = 0; rw [hqb, hf0 z hz, hG0 z hz, add_zero]
    · change qb z = _; rw [hqb]; exact hval z
    · change qb z = _; rw [hqb, hG]
  have hqhv : ∀ z, qh J z = ((h z : ℝ) : ℂ) := fun z => by rw [hh]; exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact q1 J z)
  obtain ⟨qp, P1, P2, P3, P4, P5⟩ := build (qh J) 1 (fun z => by rw [one_mul]; exact hqhv z) abs_one qh0 (q5 J hJ1) x₁ y3
  obtain ⟨qm, Q1, Q2, Q3, Q4, Q5⟩ := build (-qh J) (-1) (fun z => by change -(qh J z) = _; rw [hqhv]; push_cast; ring) (by rw [abs_neg, abs_one])
    (fun z hz => by change -(qh J z) = 0; rw [qh0 z hz, neg_zero]) (by
      have : hsr S.s (-qh J) = hsr S.s (qh J) := by
        have h2 := hsr_smul S.s (-1) (qh J)
        have h3 : (((-1 : ℝ) : ℂ) • qh J : 𝓢(E3, ℂ)) = -qh J := by push_cast; exact neg_one_smul ℂ _
        rw [h3] at h2; rw [h2]; ring
      rw [this]; exact q5 J hJ1) x₀ y2
  refine ⟨J, qp, qm, K₁', K₀, hJ1, hJη, P1, Q1, P2, Q2, fun z hz => ⟨P3 z hz, Q3 z hz⟩, ?_, ?_, ?_, ?_⟩
  · have e1 : (fun z => (qp.1 z).re) = FM.endq Φ S.s N₁ N₂ 𝒩 p4 p 1 h v x₁ := by funext z; rw [P4, Complex.ofReal_re]
    rw [e1]; exact y6
  · have e1 : (fun z => (qm.1 z).re) = FM.endq Φ S.s N₁ N₂ 𝒩 p4 p (-1) h v x₀ := by funext z; rw [Q4, Complex.ofReal_re]
    rw [e1]; exact y5
  · refine y7.trans ?_
    have : 3 * Bt ≤ 1 := by linarith
    have h3 := Real.exp_pos (-(n : ℝ))
    calc 3 * Real.exp (-(n : ℝ)) * Bt = Real.exp (-(n : ℝ)) * (3 * Bt) := by ring
      _ ≤ Real.exp (-(n : ℝ)) * 1 := by gcongr
      _ = _ := mul_one _
  · obtain ⟨Gd, hGd⟩ : ∃ Gd : HsSp S.s, Gd = (x₁ : HsSp S.s) - (x₀ : HsSp S.s) := ⟨_, rfl⟩
    have hGdv : ∀ z, iF Gd z = iF x₁.1 z - iF x₀.1 z := fun z => by rw [hGd]; exact inner_sub_right _ _ _
    have hdiff : (fun z => qp.1 z - qm.1 z) = fun z => (qh J - -qh J) z + iF Gd z := by
      funext z
      rw [P5, Q5, hGdv]
      simp only [iF_add, Pi.sub_apply, Pi.neg_apply, sub_apply, neg_apply]
      ring
    obtain ⟨-, hcomb⟩ := hs_comb hs (qh J - -qh J) Gd S.hK (fun z hz => by
        have h2 := qh0 z fun h => hz (hbK h)
        change qh J z - -(qh J z) = 0; rw [h2]; simp) (fun z hz => by
        have h2 : z ∉ ball (0 : E3) F.R := fun h => hz (hbK h)
        rw [hGdv, sh0 x₁ z h2, sh0 x₀ z h2, sub_zero])
    obtain ⟨-, -, c3⟩ := hcomb t hts.le
    rw [hdiff]
    have c4 := q6 J hJ1
    have c5 : ‖Gd‖ ≤ 2 * Real.exp (-((n : ℝ) / (32 * W))) := by
      have : ‖Gd‖ ≤ 2 * Bt := by rw [hGd]; exact y4
      linarith
    have c6 := hnd n n4
    have c7 : ((n : ℝ) ^ σ)⁻¹ ≤ (J : ℝ) ^ (t - S.s) := by
      have d1 : (J : ℝ) ^ (-S.s) ≤ (J : ℝ) ^ (t - S.s) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hJ1) (by linarith)
      refine le_trans ?_ d1
      rw [Real.rpow_neg hJ0.le, hσ, Real.rpow_natCast]
      apply inv_anti₀ (by positivity); gcongr
    have e1 : -(S.s - t) = t - S.s := by ring
    rw [e1]
    have c8 : ct / 2 * ((n : ℝ) ^ σ)⁻¹ ≤ ct / 2 * (J : ℝ) ^ (t - S.s) := by gcongr
    linarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.geo_ex
#print axioms PaperVerify.IM8.core_ex
#print axioms PaperVerify.IM8.mat_core
