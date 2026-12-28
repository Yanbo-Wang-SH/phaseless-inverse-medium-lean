import PaperVerify.IM8V11Mat
import PaperVerify.IM8V12PmPath

/-!
# prop:matrix with source structure (sums `Ξ_j = ∑_i sym(h_i w_iᵀ)`)

`mat_core_src2`: same as `mat_core2`, except that the number `k` of measurement matrices need not equal `2m`.
The counting hypothesis is one of two: `k ≤ 2m` (which recovers `mat_core2`), or the source structure
`M_j = ∑_{i<𝔰} sym(u_i w_{j,i}ᵀ)`, `2304𝔰² ≤ m`
(in the paper `D_n = max{𝔰^{1/2}, log n}`: take `m = 2304𝔰²`, so that `m^{1/4} ≍ 𝔰^{1/2}`).
-/

open MeasureTheory Metric Set Filter Topology Matrix
open scoped Real ENNReal ContDiff SchwartzMap BoundedContinuousFunction

namespace PaperVerify.IM8

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **prop:matrix** (including the source structure): any number `k ≤ 2n⁴` of measurement matrices; either
`k ≤ 2m`, or `M_j = ∑_{i<𝔰} sym(u_i w_iᵀ)` (`2304𝔰² ≤ m`). `m` enters only through the scales. -/
theorem mat_core_src2 (S : Setup) {σ : ℕ} (hσ : S.s = σ) (hM : 0 < S.M) {F : FM} {d₀ B : ℝ} (hg : Geo S F d₀ B) {t : ℝ} (ht0 : 0 ≤ t) (hts : t < S.s) :
    ∃ ct : ℝ, 0 < ct ∧ ∀ CM ε η : ℝ, 0 ≤ CM → 0 < ε → 0 < η → ∃ (δ CJ : ℝ) (n₀ : ℕ), 0 < δ ∧ 0 ≤ CJ ∧ ∀ n ≥ n₀, ∀ m : ℕ, 1 ≤ m → (m : ℝ) * Real.log n ^ 8 ≤ δ * (n : ℝ) ^ 4 →
      ∀ k ≤ 2 * n ^ 4, ∀ M : Fin k → Matrix (WI n) (WI n) ℂ, (∀ j, (M j)ᵀ = M j) → (∀ j a b, ‖M j a b‖ ≤ CM) →
      (k ≤ 2 * m ∨ ∃ (𝔰 : ℕ) (u : Fin 𝔰 → WI n → ℂ), 2304 * 𝔰 ^ 2 ≤ m ∧ ∀ j, ∃ w : Fin 𝔰 → WI n → ℂ, M j = ∑ i, symOut (u i) (w i)) →
      ∃ (J : ℕ) (qp qm : S.KK) (Kp Km : XR F.R →L[ℂ] XR F.R), 1 ≤ J ∧ (J : ℝ) ≤ η * n ∧ (J : ℝ) ≤ CJ * (((m : ℝ) ^ (1 / 4 : ℝ) + Real.log n) * Real.log n ^ 2) ∧ qp ∈ S.KP ∧ qm ∈ S.KP ∧ ‖qp.1‖ ≤ ε ∧ ‖qm.1‖ ≤ ε ∧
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
  obtain ⟨K₁, K₂, κ, ε₀, C, na, hK₁, hK₂, hκ, hε₀, hC, hna, HP⟩ := F.path_main_s2 (by rw [hg.hb]) hg.hR1 Φ hs 343 30 (by norm_num) (by norm_num) rc h0 h1 h1' hCM (c₀ := 4) (by norm_num) le_rfl
  obtain ⟨A₀, hA₀, HR⟩ := radiiX C K₂ (Cs S.s) hC hK₂ hCs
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
  obtain ⟨A, hA⟩ : ∃ A, A = A₀ + A1 + A2 + A3 + A4 + 1 := ⟨_, rfl⟩
  obtain ⟨W₀, HW⟩ := chain_pm2 K₁ K₂ κ A hκ
  obtain ⟨W₁, hW₁⟩ := exists_nat_ge (2 / η)
  obtain ⟨W, hW⟩ : ∃ W, W = max (max W₀ W₁) 2 := ⟨_, rfl⟩
  have hW2 : 2 ≤ W := by rw [hW]; exact le_max_right _ _
  have hWη : 2 / η ≤ W := hW₁.trans (by exact_mod_cast (by rw [hW]; exact (le_max_right _ _).trans (le_max_left _ _) : W₁ ≤ W))
  obtain ⟨δ, nb, hδ, hnb, Hch⟩ := HW W (by rw [hW]; exact (le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨nc, hnc⟩ := exists_nat_ge (W * (4 * Ch / τ + 1))
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℕ, Kc = ⌈4 * Ch / τ⌉₊ + 1 := ⟨_, rfl⟩
  have hA0p : 0 < A := by rw [hA]; positivity
  obtain ⟨nd, hnd⟩ := end_smallX σ (c := ct / 2) (by positivity) (K := (Kc : ℝ) + 1) (by positivity) hA0p
  obtain ⟨ne, hne⟩ := exists_nat_ge (2 * ((Kc : ℝ) + 2) / η + 2 * ((Kc : ℝ) + 2))
  obtain ⟨CJ, hCJ⟩ : ∃ CJ : ℝ, CJ = 3072 * (W : ℝ) ^ 14 + Kc + 1 := ⟨_, rfl⟩
  have hCJ0 : 0 ≤ CJ := by rw [hCJ]; positivity
  refine ⟨min δ 1, CJ, max (max na nb) (max nc (max nd (max W ne))), lt_min hδ one_pos, hCJ0, fun n hn m hm hmδ k hk2 M hMs hMb hstr => ?_⟩
  have hn4 : (0 : ℝ) ≤ (n : ℝ) ^ 4 := by positivity
  have n1 : na ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have n2 : nb ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have n3 : nc ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have n4 : nd ≤ n := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
  have n5 : W ≤ n := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
  have n6 : ne ≤ n := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
  have hn8 : 8 ≤ n := hna.trans n1
  have hn1' : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1'
  have hW0 : (0 : ℝ) < W := by exact_mod_cast (by omega : 0 < W)
  obtain ⟨l0, p1, p2, p23, p28, p4, p5, p6, N, J0, Kk, g, p, p₁, p₂, hc, hp₂b⟩ := Hch n n2 m (hmδ.trans (by gcongr; exact min_le_left _ _))
  have hL1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    have h8 : (8 : ℝ) ≤ n := by exact_mod_cast hn8
    have := Real.exp_one_lt_d9; linarith
  have hAle : ∀ a : ℝ, a ≤ A → ∀ y : ℝ, A * (1 + Real.log n) ≤ y → a * (1 + Real.log n) ≤ y := fun a ha y hy => le_trans (by gcongr) hy
  -- `J` (here `J ≍ p₂`, not `n/W`)
  have hp₂0 : 0 ≤ p₂ := by
    have := hc.b4; have := hc.b6; have := hc.bpp
    have : 0 ≤ A * (1 + Real.log n) := by positivity
    linarith
  set X : ℝ := 64 * p₂ with hXdef
  have hX0 : 0 ≤ X := by positivity
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌈X⌉₊ + Kc := ⟨_, rfl⟩
  have hJ1 : 1 ≤ J := by rw [hJ, hKc]; omega
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
  have hXJ : X ≤ J := by
    rw [hJ]; push_cast
    have := Nat.le_ceil X; have : (0 : ℝ) ≤ Kc := Nat.cast_nonneg _; linarith
  have hJup : (J : ℝ) ≤ X + Kc + 1 := by
    rw [hJ]; push_cast
    have := Nat.ceil_lt_add_one hX0; linarith
  have hKcJ : 4 * Ch / τ ≤ J := by
    have h1 : 4 * Ch / τ ≤ (⌈4 * Ch / τ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈4 * Ch / τ⌉₊ : ℕ) : ℝ) ≤ J := by rw [hJ, hKc]; push_cast; have := Nat.cast_nonneg (α := ℝ) ⌈X⌉₊; linarith
    linarith
  have hW2r : (2 : ℝ) ≤ W := by exact_mod_cast hW2
  have hXn2 : X ≤ n / W := by
    rw [le_div_iff₀ hW0]; have := hc.btop; rw [hXdef]; nlinarith
  have hne' : 2 * ((Kc : ℝ) + 2) / η + 2 * ((Kc : ℝ) + 2) ≤ n := hne.trans (by exact_mod_cast n6)
  have hKn : (Kc : ℝ) + 1 ≤ n / 2 := by
    have : 0 ≤ 2 * ((Kc : ℝ) + 2) / η := by positivity
    linarith
  have hXn : X ≤ n := by
    have : (n : ℝ) / W ≤ n := div_le_self hn0.le (by linarith)
    linarith
  have hJη : (J : ℝ) ≤ η * n := by
    have a1 : X ≤ η * n / 2 := by
      refine hXn2.trans ?_
      rw [div_le_iff₀ hW0]
      rw [div_le_iff₀ hη] at hWη
      nlinarith
    have a2 : (Kc : ℝ) + 1 ≤ η * n / 2 := by
      have : 2 * ((Kc : ℝ) + 2) / η ≤ n := by have : 0 ≤ 2 * ((Kc : ℝ) + 2) := by positivity
                                              linarith
      rw [div_le_iff₀ hη] at this
      linarith
    linarith
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ, m' = (J - 1) / 2 := ⟨_, rfl⟩
  -- the core potential
  obtain ⟨h, hh⟩ : ∃ h : E3 → ℝ, h = fun x => (qh J x).re := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Ch / J := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; positivity
  have he4 : 4 * e ≤ τ := by
    have h2 : 4 * Ch / τ ≤ J := hKcJ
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
    HR A (by rw [hA]; linarith) n X hn8 hX0 hXn p4 p6 g p₂ hc.b4 hc.b6 hc.bg hc.bpp le_rfl J m' hXJ (by omega) e he0 (by linarith)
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
  have hcount : 24 * k < Fintype.card (FM.JJ n l0) ^ 2 ∨ ∃ (𝔰 : ℕ) (u : Fin 𝔰 → WI n → ℂ),
      24 * (2 * 𝔰 * Fintype.card (FM.JJ n l0)) < Fintype.card (FM.JJ n l0) ^ 2 ∧ ∀ j, ∃ w : Fin 𝔰 → WI n → ℂ, M j = ∑ i, symOut (u i) (w i) := by
    have a1 := JJ_card hc.l0n
    have a2 := hc.cnt
    have a3 : (50 : ℝ) * m < (Fintype.card (FM.JJ n l0) : ℝ) ^ 2 := by linarith
    have a4 : 50 * m < Fintype.card (FM.JJ n l0) ^ 2 := by exact_mod_cast a3
    rcases hstr with h | ⟨𝔰, u, h𝔰, hu⟩
    · left; omega
    · right
      refine ⟨𝔰, u, ?_, hu⟩
      obtain ⟨c, hcdef⟩ : ∃ c, c = Fintype.card (FM.JJ n l0) := ⟨_, rfl⟩
      rw [← hcdef] at a4 ⊢
      have hc48 : 48 * 𝔰 < c := by
        by_contra hh
        push_neg at hh
        have : c ^ 2 ≤ (48 * 𝔰) ^ 2 := Nat.pow_le_pow_left hh 2
        nlinarith
      have hc0 : 0 < c := by omega
      calc 24 * (2 * 𝔰 * c) = (48 * 𝔰) * c := by ring
        _ < c * c := Nat.mul_lt_mul_of_pos_right hc48 hc0
        _ = c ^ 2 := by ring
  obtain ⟨v, x₀, x₁, K₀, K₁', y1, y2, y3, y4, y5, y6, y7⟩ := HP n n1 l0 p1 p2 p23 p28 p4 p5 p6 hc.scl N₁ N₂ hNet N J0 Kk g p p₁ p₂ Θ Q ⟨hc.ins, hc.a1, hc.a2, hc.a3, s11, s12⟩ 𝒩 x1 x2 x3 x4
    k hk2 M hMs hMb hcount β (Real.exp (-n)) s1 s2 (by congr 1; ring) Rv Rx RY s3 s4 s6 s7 s8 s9 s10 s13 s14 s16 s17 J m' h Mh Mi Mo e τ τ (by omega) hMd (by linarith) (by linarith)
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
  have hJC : (J : ℝ) ≤ CJ * (((m : ℝ) ^ (1 / 4 : ℝ) + Real.log n) * Real.log n ^ 2) := by
    rw [hCJ]; exact jc_bound hL1 hJup hXdef hp₂b
  refine ⟨J, qp, qm, K₁', K₀, hJ1, hJη, hJC, P1, Q1, P2, Q2, fun z hz => ⟨P3 z hz, Q3 z hz⟩, ?_, ?_, ?_, ?_⟩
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
    have c5 : ‖Gd‖ ≤ 2 * Real.exp (-(X / 32)) := by
      have : ‖Gd‖ ≤ 2 * Bt := by rw [hGd]; exact y4
      linarith
    have hXA : A * (1 + Real.log n) ≤ X := by
      have := hc.b4; have := hc.b6; have := hc.bpp; rw [hXdef]; linarith
    have c6 := hnd n n4 X hXA
    have c7 : ((X + ((Kc : ℝ) + 1)) ^ σ)⁻¹ ≤ (J : ℝ) ^ (t - S.s) := by
      have d1 : (J : ℝ) ^ (-S.s) ≤ (J : ℝ) ^ (t - S.s) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hJ1) (by linarith)
      refine le_trans ?_ d1
      rw [Real.rpow_neg hJ0.le, hσ, Real.rpow_natCast]
      apply inv_anti₀ (by positivity); gcongr; linarith
    have e1 : -(S.s - t) = t - S.s := by ring
    rw [e1]
    have c8 : ct / 2 * ((X + ((Kc : ℝ) + 1)) ^ σ)⁻¹ ≤ ct / 2 * (J : ℝ) ^ (t - S.s) := by gcongr
    linarith


end PaperVerify.IM8

#print axioms PaperVerify.IM8.mat_core_src2
