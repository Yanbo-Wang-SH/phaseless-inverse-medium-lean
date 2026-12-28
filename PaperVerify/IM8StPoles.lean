import PaperVerify.IM8StPack
import PaperVerify.IM8StLowA

/-!
# steerlem, Step 4: the hypotheses of lem:poles from the data of the fields

`shA R n = {||z| - R(1-2/n)| ≤ R/n}`; the net points lie on the spheres of radius `R(1-2/n)` and
`R(1-2/n-n^{-5})`, and are `n^{-10}`-separated within each sphere.
-/

open MeasureTheory Metric Set

namespace PaperVerify.IM8

def shA (R : ℝ) (n : ℕ) : Set E3 := {z | |‖z‖ - R * (1 - 2 / n)| ≤ R / n}

theorem sc_ball {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 8 ≤ n) {w : E3} (hw : ‖w‖ = R * (1 - 2 / n) ∨ ‖w‖ = R * (1 - 2 / n - ((n : ℝ) ^ 5)⁻¹)) {τ : ℝ}
    (hτ : τ ≤ R / 8 / n) : closedBall w τ ⊆ Sc R := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 / n := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx1 : x ≤ 1 / 8 := by rw [hx]; exact one_div_le_one_div_of_le (by norm_num) hn'
  have h2 : (2 : ℝ) / n = 2 * x := by rw [hx]; ring
  have h5 : ((n : ℝ) ^ 5)⁻¹ ≤ x := by
    rw [hx, one_div]; exact inv_anti₀ hn0 (by calc (n : ℝ) = n ^ 1 := (pow_one _).symm
                                                _ ≤ n ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num))
  have h50 : 0 < ((n : ℝ) ^ 5)⁻¹ := by positivity
  have hτ' : τ ≤ R / 8 * x := by rw [hx]; convert hτ using 1; ring
  rw [h2] at hw
  intro z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  have a1 := norm_sub_norm_le z w
  have a2 := norm_sub_norm_le w z
  rw [norm_sub_rev] at a2
  have e1 : R * x ≤ R * (1 / 8) := by gcongr
  have e2 : R * ((n : ℝ) ^ 5)⁻¹ ≤ R * x := by gcongr
  have e3 : 0 < R * x := by positivity
  have e4 : 0 < R * ((n : ℝ) ^ 5)⁻¹ := by positivity
  rcases hw with hw | hw <;> exact ⟨by linarith, by linarith⟩

set_option maxHeartbeats 800000 in
theorem poles_of_pk (Φ : Prof) (s k : ℝ) {R δ C : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hC : 1 ≤ C) (a : ℕ) : ∃ (C₀ c₀ c₁ : ℝ) (a' n₀ : ℕ),
    1 ≤ C₀ ∧ 0 < c₀ ∧ 0 < c₁ ∧ ∀ n ≥ n₀, ∀ (ι : Type) [Fintype ι] (N : ι → ι → ℝ) (T0 : ι → E3 → ℝ) (φ0 : ι → E3 → ℂ) (ρ : ι → E3 → E3 → ℂ) (M : ℝ),
      Pk (Sc R) δ (135 * n / R) M T0 φ0 ρ → 1 ≤ M → M ≤ C * (n : ℝ) ^ a → (Fintype.card ι : ℝ) ≤ C * (n : ℝ) ^ a → (∀ i j, |N i j| ≤ 1) →
      ∀ 𝒩 : Finset E3, (𝒩.card : ℝ) ≤ C * (n : ℝ) ^ a → (∀ w ∈ 𝒩, ‖w‖ = R * (1 - 2 / n) ∨ ‖w‖ = R * (1 - 2 / n - ((n : ℝ) ^ 5)⁻¹)) →
      (∀ w ∈ 𝒩, ∀ w' ∈ 𝒩, w' ≠ w → ‖w‖ = ‖w'‖ → (n : ℝ) ^ (-10 : ℤ) ≤ dist w w') →
      ∀ (p p₂ : ℝ) (Dsh : E3 → ℝ), Measurable Dsh → (∃ Cb : ℝ, ∀ z, |Dsh z| ≤ Cb) →
      (∀ z ∈ Sc R, |Dsh z - (D00 N T0 z + ∫ x, Φ.us 𝒩 (Real.exp (-p)) (Real.exp (-(nuP s * p))) x * (kk k z x * PPs N T0 z x + HH N T0 φ0 ρ z x))| ≤
        C * (n : ℝ) ^ a * (Real.exp (-((2 - 6 * nuP s) * p)) + Real.exp (-p₂))) →
      (∀ F : shell s (shA R n), |∫ z, (iF F.1 z).re * Dsh z| ≤ Real.exp (-p₂) * ‖F‖) →
      ∃ Pt : E3 → E3 → ℂ → ℂ, PolesHyp Φ s k C₀ c₀ c₁ δ R a' n ((n : ℝ) ^ (-10 : ℤ)) ((n : ℝ) ^ (-20 : ℤ)) 0 p p₂ (shA R n) 𝒩 Dsh (D00 N T0) (PPs N T0)
          (HH N T0 φ0 ρ) Pt (C₀ * (n : ℝ) ^ a' * Real.exp 0) ∧
        ∀ w ∈ 𝒩, ∀ e : E3, ‖e‖ = 1 → ∀ t : ℝ, |t| < δ → w + t • e ∈ Sc R → Pt w e t = PPs N T0 (w + t • e) w := by
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = min (R / 4) (δ / 4) := ⟨_, rfl⟩
  have hc0 : 0 < c₀ := by rw [hc₀]; positivity
  have hcR : c₀ ≤ R / 4 := by rw [hc₀]; exact min_le_left _ _
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp 405 + Real.exp (405 / R) := ⟨_, rfl⟩
  have hE1 : Real.exp 405 ≤ E := by rw [hE]; have := Real.exp_pos (405 / R); linarith
  have hE2 : Real.exp (405 / R) ≤ E := by rw [hE]; have := Real.exp_pos (405 : ℝ); linarith
  have hE0 : 0 < E := (Real.exp_pos _).trans_le hE1
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = 2 * C ^ 5 * E * (1 / (2 * c₀) + 1) + C + 405 / R := ⟨_, rfl⟩
  have hCC : C ≤ C₀ := by rw [hC₀]; have : 0 ≤ 2 * C ^ 5 * E * (1 / (2 * c₀) + 1) := by positivity
                          have : 0 ≤ 405 / R := by positivity
                          linarith
  have hC1 : 2 * C ^ 5 * E * (1 / (2 * c₀) + 1) ≤ C₀ := by rw [hC₀]; have : 0 ≤ 405 / R := by positivity
                                                           linarith
  have hC2 : 405 / R ≤ C₀ := by rw [hC₀]; have : 0 ≤ 2 * C ^ 5 * E * (1 / (2 * c₀) + 1) := by positivity
                                linarith
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (6 / R)
  refine ⟨C₀, c₀, min 1 R, 5 * a + 10, max n₁ 8, hC.trans hCC, hc0, by positivity, ?_⟩
  intro n hn ι _ N T0 φ0 ρ M HP hM hMC hcard hN 𝒩 h𝒩c h𝒩n h𝒩s p p₂ Dsh mD bD hexp hdual
  have hn8 : 8 ≤ n := (le_max_right _ _).trans hn
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hnR : 6 ≤ R * n := by
    have h1 : 6 / R ≤ (n : ℝ) := hn₁.trans (by exact_mod_cast (le_max_left _ _).trans hn)
    rw [div_le_iff₀ hR] at h1; linarith
  obtain ⟨dn, hdn⟩ : ∃ dn : ℝ, dn = (n : ℝ) ^ (-10 : ℤ) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = (n : ℝ) ^ (-20 : ℤ) := ⟨_, rfl⟩
  have hdn0 : 0 < dn := by rw [hdn]; positivity
  have hdnn : dn * (n : ℝ) ^ 10 = 1 := by rw [hdn, _root_.zpow_neg, ← zpow_natCast]; exact inv_mul_cancel₀ (by positivity)
  have hhn : h * (n : ℝ) ^ 20 = 1 := by rw [hh, _root_.zpow_neg, ← zpow_natCast]; exact inv_mul_cancel₀ (by positivity)
  have hh0 : 0 < h := by rw [hh]; positivity
  obtain ⟨β, hβ⟩ : ∃ β, β = 135 * (n : ℝ) / R := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  rw [← hβ] at HP
  obtain ⟨t1, t2, t3⟩ := num_loc (n := n) (by omega) hc₀ hR hδ hβ hdn
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = c₀ * dn := ⟨_, rfl⟩
  rw [← hτ] at t1 t2 t3
  have hm0 : 0 ≤ C * (n : ℝ) ^ a := by positivity
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := pk_hext HP hN hM hβ0 hcard
  obtain ⟨M', hM'⟩ : ∃ M', M' = (C * (n : ℝ) ^ a) ^ 2 * (2 * M ^ 3) := ⟨_, rfl⟩
  rw [← hM'] at k1 k2 k3 k4 k5 k6
  have hM'0 : 0 ≤ M' := by rw [hM']; positivity
  have hM'1 : M' ≤ 2 * C ^ 5 * (n : ℝ) ^ (5 * a) := by
    rw [hM']
    calc _ ≤ (C * (n : ℝ) ^ a) ^ 2 * (2 * (C * (n : ℝ) ^ a) ^ 3) := by gcongr
      _ = _ := by ring
  obtain ⟨B, hB⟩ : ∃ B, B = C₀ * (n : ℝ) ^ (5 * a + 10) * Real.exp 0 := ⟨_, rfl⟩
  have hn10 : (1 : ℝ) ≤ (n : ℝ) ^ 10 := one_le_pow₀ hn1
  -- `B` controls all quantities
  have hBm : 2 * (M' * E) / (4 * τ) + M' * E ≤ B := by
    have e1 : 2 * (M' * E) / (4 * τ) = M' * E * (1 / (2 * c₀)) * (n : ℝ) ^ 10 := by
      have : dn⁻¹ = (n : ℝ) ^ 10 := inv_eq_of_mul_eq_one_right hdnn
      rw [hτ, ← this]; field_simp
      try ring
    have e2 : M' * E ≤ M' * E * (n : ℝ) ^ 10 := le_mul_of_one_le_right (by positivity) hn10
    rw [e1, hB, Real.exp_zero, mul_one]
    calc _ ≤ M' * E * (1 / (2 * c₀)) * (n : ℝ) ^ 10 + M' * E * (n : ℝ) ^ 10 := by linarith
      _ = M' * (E * (1 / (2 * c₀) + 1) * (n : ℝ) ^ 10) := by ring
      _ ≤ (2 * C ^ 5 * (n : ℝ) ^ (5 * a)) * (E * (1 / (2 * c₀) + 1) * (n : ℝ) ^ 10) := by gcongr
      _ = 2 * C ^ 5 * E * (1 / (2 * c₀) + 1) * (n : ℝ) ^ (5 * a + 10) := by ring
      _ ≤ _ := by gcongr
  have hBL : 2 * (M' * Real.exp (3 * β * (4 * τ))) / (4 * τ) ≤ B := by
    refine le_trans ?_ hBm
    have : Real.exp (3 * β * (4 * τ)) ≤ E := (Real.exp_le_exp.mpr t3).trans hE1
    have a1 : 2 * (M' * Real.exp (3 * β * (4 * τ))) / (4 * τ) ≤ 2 * (M' * E) / (4 * τ) := by gcongr
    have : 0 ≤ M' * E := by positivity
    linarith
  have hBE : M' * E ≤ B := by refine le_trans ?_ hBm; have : 0 ≤ 2 * (M' * E) / (4 * τ) := by positivity
                              linarith
  have hBM : M' ≤ B := by
    refine le_trans ?_ hBE
    have : 1 ≤ E := le_trans (Real.one_le_exp (by norm_num)) hE1
    exact le_mul_of_one_le_right hM'0 this
  have hBC : C * (n : ℝ) ^ a ≤ B := by
    rw [hB, Real.exp_zero, mul_one]
    have : (n : ℝ) ^ a ≤ (n : ℝ) ^ (5 * a + 10) := pow_le_pow_right₀ hn1 (by omega)
    have hC0 : 0 ≤ C := by linarith
    calc C * (n : ℝ) ^ a ≤ C * (n : ℝ) ^ (5 * a + 10) := mul_le_mul_of_nonneg_left this hC0
      _ ≤ C₀ * (n : ℝ) ^ (5 * a + 10) := by gcongr <;> first | assumption | linarith
  have hB0 : 0 ≤ B := hM'0.trans hBM
  have hτδ : τ ≤ δ := by linarith
  have hτE : Real.exp (3 * β * τ) ≤ E := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hE1
    have : 0 ≤ 3 * β * τ := by positivity
    linarith
  have hdn9 : dn * n ≤ 1 := by
    have : (n : ℝ) ≤ (n : ℝ) ^ 10 := by calc (n : ℝ) = n ^ 1 := (pow_one _).symm
                                          _ ≤ _ := pow_le_pow_right₀ hn1 (by norm_num)
    calc dn * n ≤ dn * (n : ℝ) ^ 10 := by gcongr
      _ = 1 := hdnn
  have hdn8 : dn * n * 8 ≤ 1 := by
    have : 8 * (n : ℝ) ≤ (n : ℝ) ^ 10 := by
      calc 8 * (n : ℝ) ≤ n * n := by gcongr
        _ = n ^ 2 := by ring
        _ ≤ _ := pow_le_pow_right₀ hn1 (by norm_num)
    calc dn * n * 8 = dn * (8 * n) := by ring
      _ ≤ dn * (n : ℝ) ^ 10 := by gcongr
      _ = 1 := hdnn
  have hτR : τ ≤ R / 8 / n := by
    rw [le_div_iff₀ hn0, hτ]
    calc c₀ * dn * n = c₀ * (dn * n * 8) / 8 := by ring
      _ ≤ R / 4 * 1 / 8 := by gcongr
      _ ≤ _ := by linarith
  have hball : ∀ w ∈ 𝒩, closedBall w τ ⊆ Sc R := fun w hw => sc_ball hR hn8 (h𝒩n w hw) hτR
  have hwS : ∀ w ∈ 𝒩, w ∈ Sc R := fun w hw => hball w hw (mem_closedBall_self t1.le)
  have hd4 : 0 < 4 * τ := by linarith
  have hdist : ∀ {w z z' : E3}, z ∈ closedBall w τ → z' ∈ closedBall w τ → dist z z' < 4 * τ := fun {w z z'} hz hz' => by
    rw [mem_closedBall] at hz hz'
    have := dist_triangle_right z z' w; linarith
  have hreal : ∀ {w e : E3} {t : ℝ}, w ∈ 𝒩 → ‖e‖ = 1 → |t| < τ → w + t • e ∈ Sc R := fun {w e t} hw he ht => by
    refine hball w hw ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs]; exact ht.le
  -- extension along lines
  have hline : ∀ {f : E3 → ℂ} {F : (Fin 3 → ℂ) → ℂ}, HExt (Sc R) δ (3 * β) M' f F → ∀ w ∈ 𝒩, ∀ e : E3, ‖e‖ = 1 →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 τ) ∧ (∀ z ∈ Metric.ball (0 : ℂ) τ, ‖g z‖ ≤ B) ∧ ∀ t : ℝ, |t| < τ → g t = f (w + t • e) := by
    intro f F hF w hw e he
    obtain ⟨l1, l2, l3⟩ := hF.line (hwS w hw) he.le
    refine ⟨_, l1.mono (ball_subset_ball hτδ), fun z hz => ?_, fun t ht => l3 t (hreal hw he ht)⟩
    refine (l2 τ hτδ z (by simpa using hz)).trans (le_trans ?_ hBE)
    gcongr
  -- `Pt`
  choose! FP hFP using k2
  refine ⟨fun w e t => FP w (embC w + t • embC e), ?_, fun w hw e he t ht hS => ((hFP w (hwS w hw)).line (hwS w hw) he.le).2.2 t hS⟩
  rw [← hdn, ← hh, ← hB]
  refine { hdn := hdn, hh := hh, hB := hB, card := ?_, ball := ?_, sep := ?_, clear := ?_, meas := mD, bdd := bD, expn := ?_, lipD := ?_,
           bP := ?_, lipP := ?_, lipH := ?_, holD := ?_, holP := ?_, holH := ?_, ext := ?_, dual := hdual }
  · have := h𝒩c.trans hBC
    rwa [hB, Real.exp_zero, mul_one] at this
  · exact fun w hw => (hwS w hw).2
  · intro w hw w' hw' hne
    have hd1 : dn ≤ 1 := by nlinarith
    by_cases hnn : ‖w‖ = ‖w'‖
    · refine le_trans ?_ (h𝒩s w hw w' hw' hne hnn)
      rw [← hdn]
      calc min 1 R * dn ≤ 1 * dn := by gcongr; exact min_le_left _ _
        _ = dn := one_mul _
    · have h1 : R * ((n : ℝ) ^ 5)⁻¹ ≤ |‖w‖ - ‖w'‖| := by
        have h0 : 0 ≤ R * ((n : ℝ) ^ 5)⁻¹ := by positivity
        rcases h𝒩n w hw with a1 | a1 <;> rcases h𝒩n w' hw' with a2 | a2
        · exact absurd (a1.trans a2.symm) hnn
        · rw [a1, a2]; refine le_trans (le_of_eq ?_) (le_abs_self _); ring
        · rw [a1, a2, abs_sub_comm]; refine le_trans (le_of_eq ?_) (le_abs_self _); ring
        · exact absurd (a1.trans a2.symm) hnn
      have h2 := h1.trans (abs_norm_sub_norm_le w w')
      rw [dist_eq_norm]
      refine le_trans ?_ h2
      have h3 : dn ≤ ((n : ℝ) ^ 5)⁻¹ := by
        have : dn = ((n : ℝ) ^ 10)⁻¹ := eq_inv_of_mul_eq_one_left hdnn
        rw [this]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hn1 (by norm_num))
      calc min 1 R * dn ≤ R * dn := by gcongr; exact min_le_right _ _
        _ ≤ _ := by gcongr
  · intro w hw z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 : |‖w‖ - R * (1 - 2 / n)| ≤ R * ((n : ℝ) ^ 5)⁻¹ := by
      rcases h𝒩n w hw with a1 | a1
      · rw [a1, sub_self, abs_zero]; positivity
      · rw [a1]
        have e : R * (1 - 2 / (n : ℝ) - ((n : ℝ) ^ 5)⁻¹) - R * (1 - 2 / n) = -(R * ((n : ℝ) ^ 5)⁻¹) := by ring
        rw [e, abs_neg, abs_of_nonneg (by positivity)]
    have h2 : 3 * h ≤ R / 2 / n := by
      rw [le_div_iff₀ hn0]
      have h20 : (n : ℝ) * n ≤ (n : ℝ) ^ 20 := by calc (n : ℝ) * n = n ^ 2 := by ring
                                                    _ ≤ _ := pow_le_pow_right₀ hn1 (by norm_num)
      have h21 : h * (n * n) ≤ 1 := by calc h * (n * n) ≤ h * (n : ℝ) ^ 20 := by gcongr
                                         _ = 1 := hhn
      have h22 : 6 * (h * n) ≤ R * n * (h * n) := by gcongr
      have h23 : R * n * (h * n) = R * (h * (n * n)) := by ring
      have h24 : R * (h * (n * n)) ≤ R * 1 := by gcongr
      linarith
    have h3 : R * ((n : ℝ) ^ 5)⁻¹ ≤ R / 2 / n := by
      rw [div_div, div_eq_mul_inv R]
      gcongr
      calc 2 * (n : ℝ) ≤ n * n := by gcongr; linarith
        _ = n ^ 2 := by ring
        _ ≤ _ := pow_le_pow_right₀ hn1 (by norm_num)
    have h4 := (abs_norm_sub_norm_le z w).trans hz
    have h5 := abs_add_le (‖z‖ - ‖w‖) (‖w‖ - R * (1 - 2 / n))
    rw [sub_add_sub_cancel] at h5
    show |‖z‖ - R * (1 - 2 / n)| ≤ R / n
    have e : R / n = R / 2 / n + R / 2 / n := by ring
    rw [e]; linarith
  · intro w hw z hz
    rw [← hτ] at hz
    refine (hexp z (hball w hw hz)).trans ?_
    gcongr
  · intro w hw z hz z' hz'
    rw [← hτ] at hz hz'
    obtain ⟨F, hF⟩ := k1
    have := hF.lip hM'0 hd4 t2 (hball w hw hz') (hball w hw hz) (hdist hz hz')
    simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
    exact this.trans (by gcongr)
  · intro w hw w' hw' z hz x hx
    rw [← hτ] at hz hx
    exact (k6 z (hball w hw hz) x (hball w' hw' hx)).trans hBM
  · intro w hw w' hw' z hz z' hz' x hx x' hx'
    rw [← hτ] at hz hz' hx hx'
    refine (joint_lip (fun x hx => ⟨_, hFP x hx⟩) k3 hM'0 hd4 t2 (hball w hw hz) (hball w hw hz') (hball w' hw' hx) (hball w' hw' hx') (hdist hz hz')
      (hdist hx hx')).trans ?_
    have := add_nonneg (dist_nonneg (x := z) (y := z')) (dist_nonneg (x := x) (y := x')); gcongr
  · intro w hw w' hw' z hz z' hz' x hx x' hx'
    rw [← hτ] at hz hz' hx hx'
    refine (joint_lip k4 k5 hM'0 hd4 t2 (hball w hw hz) (hball w hw hz') (hball w' hw' hx) (hball w' hw' hx') (hdist hz hz')
      (hdist hx hx')).trans ?_
    have := add_nonneg (dist_nonneg (x := z) (y := z')) (dist_nonneg (x := x) (y := x')); gcongr
  · intro w hw e he
    rw [← hτ]
    obtain ⟨F, hF⟩ := k1
    exact hline hF w hw e he
  · intro w hw w' hw' e he
    rw [← hτ]
    exact hline (hFP w' (hwS w' hw')) w hw e he
  · intro w hw w' hw' e he
    rw [← hτ]
    obtain ⟨F, hF⟩ := k4 w' (hwS w' hw')
    exact hline hF w hw e he
  · intro w hw e he
    obtain ⟨l1, l2, l3⟩ := (hFP w (hwS w hw)).line (hwS w hw) he.le
    refine ⟨l1, fun d' hd' t ht => ?_, fun t _ ht => l3 t (hreal hw he (by rw [hτ]; exact ht))⟩
    have hd'0 : 0 ≤ d' := (norm_nonneg _).trans ht
    have hx0 : 0 < 1 / (n : ℝ) := by positivity
    refine (l2 (min δ (d' + 1 / n)) (min_le_left _ _) t (lt_min (ht.trans_lt hd') (by linarith))).trans ?_
    have e1 : 3 * β * min δ (d' + 1 / n) ≤ 405 / R + C₀ * n * d' := by
      calc _ ≤ 3 * β * (d' + 1 / n) := by gcongr; exact min_le_right _ _
        _ = 405 / R + 405 / R * n * d' := by rw [hβ]; field_simp; ring
        _ ≤ _ := by gcongr
    calc M' * Real.exp (3 * β * min δ (d' + 1 / n)) ≤ M' * Real.exp (405 / R + C₀ * n * d') := by gcongr
      _ = M' * Real.exp (405 / R) * Real.exp (C₀ * n * d') := by rw [Real.exp_add]; ring
      _ ≤ M' * E * Real.exp (C₀ * n * d') := by gcongr
      _ ≤ _ := by gcongr

end PaperVerify.IM8

#print axioms PaperVerify.IM8.poles_of_pk
