import PaperVerify.IM8StTr

/-!
# steerlem: the family `[U₀O, Θ₀ | U₀O^⊥]` satisfies the hypotheses of lem:trace
-/

open MeasureTheory Metric Set Matrix
open PaperVerify.IM3 PaperVerify.PDE

namespace PaperVerify.IM8
namespace FM

/-- The outer net: finite `n^{-10}`-nets on the two spheres. -/
structure Net (R C₀ : ℝ) (a n : ℕ) (N₁ N₂ : Finset E3) : Prop where
  s1 : ∀ w ∈ N₁, ‖w‖ = R * (1 - 2 / n)
  s2 : ∀ w ∈ N₂, ‖w‖ = R * (1 - 2 / n - ((n : ℝ) ^ 5)⁻¹)
  sep1 : ∀ w ∈ N₁, ∀ w' ∈ N₁, w' ≠ w → (n : ℝ) ^ (-10 : ℤ) ≤ dist w w'
  sep2 : ∀ w ∈ N₂, ∀ w' ∈ N₂, w' ≠ w → (n : ℝ) ^ (-10 : ℤ) ≤ dist w w'
  v1 : ∀ x : E3, ‖x‖ = R * (1 - 2 / n) → ∃ w ∈ N₁, dist w x ≤ (n : ℝ) ^ (-10 : ℤ)
  v2 : ∀ x : E3, ‖x‖ = R * (1 - 2 / n - ((n : ℝ) ^ 5)⁻¹) → ∃ w ∈ N₂, dist w x ≤ (n : ℝ) ^ (-10 : ℤ)
  c1 : (N₁.card : ℝ) ≤ C₀ * (n : ℝ) ^ a
  c2 : (N₂.card : ℝ) ≤ C₀ * (n : ℝ) ^ a

theorem log_absorb {X c : ℝ} {m n l0 : ℕ} (hn : 1 ≤ n) (hX : 1 ≤ X) (hc : 0 ≤ c) : X * (n : ℝ) ^ m * Real.exp (c * (1 + l0 + Real.log n)) ≤
    Real.exp ((Real.log X + m + c) * (1 + l0 + Real.log n)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hl0 : (0 : ℝ) ≤ l0 := l0.cast_nonneg
  have e : X * (n : ℝ) ^ m = Real.exp (Real.log X + m * Real.log n) := by
    rw [Real.exp_add, Real.exp_log (by linarith), Real.exp_nat_mul, Real.exp_log (by linarith)]
  rw [e, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : 0 ≤ Real.log X * (l0 + Real.log n) := by positivity
  have h2 : 0 ≤ (m : ℝ) * (1 + l0) := by positivity
  have e2 : (Real.log X + m + c) * (1 + l0 + Real.log n) = Real.log X + Real.log X * (l0 + Real.log n) + (m * Real.log n + m * (1 + l0)) + c * (1 + l0 + Real.log n) := by ring
  rw [e2]; linarith

set_option maxHeartbeats 1000000 in
theorem trace_hyp (F : FM) (hbR : F.b ≤ F.R / 100) (hR1 : F.R ≤ 1) : ∃ δ K₁ : ℝ, 0 < δ ∧ 1 ≤ K₁ ∧ ∀ (C₀ : ℝ) (a : ℕ), 32 ≤ C₀ → 4 ≤ a → ∀ (n l0 : ℕ), 8 ≤ n →
    ∀ K Kb : XR F.R →L[ℂ] XR F.R, KB F Kb → F.CG * ‖K‖ ≤ 1 / 2 → ‖K - Kb‖ ≤ Real.exp (-(K₁ * LL n l0)) →
    ∀ p₁ : ℝ, K₁ * (1 + l0 + Real.log n) ≤ p₁ → ∀ N₁ N₂ : Finset E3, Net F.R C₀ a n N₁ N₂ →
    ∀ (f g : ℕ) (Q : Matrix (WI n ⊕ JJ n l0) ((Fin f ⊕ JJ n l0) ⊕ Fin g) ℝ), f + g = Fintype.card (WI n) → Qᵀ * Q = 1 →
      (∀ i, ∃ o ∈ ranB (l0 := l0) K Kb, ‖o‖ = 1 ∧ (∀ a, Q (Sum.inl a) (Sum.inl (Sum.inl i)) = o a) ∧ ∀ j, Q (Sum.inr j) (Sum.inl (Sum.inl i)) = 0) →
      (∀ j, (∀ a, Q (Sum.inl a) (Sum.inl (Sum.inr j)) = 0) ∧ ∀ j', Q (Sum.inr j') (Sum.inl (Sum.inr j)) = if j' = j then 1 else 0) →
      ∃ Fc : ℝ → (Fin f ⊕ JJ n l0) → (Fin 3 → ℂ) → ℂ,
        TraceHyp F.R δ C₀ a n p₁ (F.R * (1 - 2 / n)) (F.R * (1 - 2 / n - ((n : ℝ) ^ 5)⁻¹)) N₁ N₂ (fun z => Qᵀ *ᵥ F.TT n Kb Kb z) Fc := by
  obtain ⟨Ca, δa, hCa, -, -, HA⟩ := all_bds F hbR
  obtain ⟨δ, C2, hδ, hδR, hC2, H2⟩ := F.fld_hext hbR
  obtain ⟨CB, hCB, HB⟩ := F.B_low
  obtain ⟨CL, qL, hCL, hqL, HL⟩ := low_trace F hbR
  have hR := F.hR
  have hCW := F.CW_nonneg
  have hCG := F.CG_pos
  have hcR : 0 ≤ cRR F.R := Real.sqrt_nonneg _
  obtain ⟨c, hc⟩ : ∃ c, c = 12 + 3 * |Real.log F.k| + 3 * |Real.log F.R| := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨C₁, hC₁, HR⟩ := row_abs (c := c) (C₀ := CB) (e := 135 / F.R * δ) hc0 hCB (by positivity)
  obtain ⟨X, hX⟩ : ∃ X, X = 64 * (4 * F.CW + 1) * cRR F.R + C2 * (16 * (2 * F.CG)⁻¹ + 4) + 32 * Ca + CL + 1 := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [hX]; have : 0 ≤ 64 * (4 * F.CW + 1) * cRR F.R + C2 * (16 * (2 * F.CG)⁻¹ + 4) := by positivity
                         linarith
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hlq : 0 ≤ Real.log qL := Real.log_nonneg hqL
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = (Real.log X + ((16 : ℕ) : ℝ) + (C₁ + Real.log qL)) + CB := ⟨_, rfl⟩
  refine ⟨δ, K₁, hδ, by rw [hK₁]; push_cast; linarith, fun C₀ a hC₀ ha n l0 hn K Kb hKb hK hQ p₁ hp₁ N₁ N₂ HN f g Q hfg hQ1 hO hJ => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hl0 : (0 : ℝ) ≤ l0 := l0.cast_nonneg
  obtain ⟨r1, r2, r3, r4, r5, -⟩ := rho_facts hn hR rfl rfl
  have hS1 : 0 ≤ 1 + (l0 : ℝ) + Real.log n := by linarith
  -- total bound
  have big : ∀ (Y : ℝ) (m : ℕ), Y ≤ X → m ≤ 16 → 0 ≤ Y → ∀ c', 0 ≤ c' → c' ≤ C₁ + Real.log qL → Y * (n : ℝ) ^ m * Real.exp (c' * (1 + l0 + Real.log n)) ≤ Real.exp p₁ := by
    intro Y m hY hm hY0 c' hc'0 hc'
    calc _ ≤ X * (n : ℝ) ^ 16 * Real.exp ((C₁ + Real.log qL) * (1 + l0 + Real.log n)) := by gcongr <;> first | exact hn1 | assumption | linarith
      _ ≤ Real.exp ((Real.log X + ((16 : ℕ) : ℝ) + (C₁ + Real.log qL)) * (1 + l0 + Real.log n)) := log_absorb (by omega) hX1 (by positivity)
      _ ≤ _ := Real.exp_le_exp.mpr (le_trans (by gcongr; rw [hK₁]; linarith) hp₁)
  obtain ⟨-, -, HP⟩ := HA n l0 (by omega) Kb hKb
  have hcard := card_WI (n := n) (by omega)
  have hcardJ : (Fintype.card (JJ n l0) : ℝ) ≤ 16 * (n : ℝ) ^ 4 := le_trans (by exact_mod_cast Fintype.card_subtype_le _) hcard
  have hQe : ∀ x y, |Q x y| ≤ 1 := by
    intro x y
    have h1 : ∑ x, Q x y * Q x y = 1 := by
      have := congrFun (congrFun hQ1 y) y
      rwa [Matrix.mul_apply, Matrix.one_apply_eq] at this
    have h2 : Q x y * Q x y ≤ 1 := by
      rw [← h1]; exact Finset.single_le_sum (f := fun x => Q x y * Q x y) (fun x _ => mul_self_nonneg _) (Finset.mem_univ x)
    exact abs_le_one_iff_mul_self_le_one.mpr h2
  have hsp : ∀ z : E3, ‖z‖ = F.R * (1 - 2 / n) ∨ ‖z‖ = F.R * (1 - 2 / n - ((n : ℝ) ^ 5)⁻¹) → z ∈ Sc F.R := by
    rintro z (h | h)
    · exact ⟨by rw [h]; linarith, by rw [h]; exact r3.le⟩
    · exact ⟨by rw [h]; exact r4, by rw [h]; linarith⟩
  have hρ : ∀ ρ, ρ = F.R * (1 - 2 / n) ∨ ρ = F.R * (1 - 2 / n - ((n : ℝ) ^ 5)⁻¹) → F.R / 2 ≤ ρ ∧ ρ ≤ F.R := by
    rintro ρ (rfl | rfl); exacts [⟨by linarith, r3.le⟩, ⟨r4, by linarith⟩]
  have hΓ0 := Real.exp_pos (C₁ * (1 + l0 + Real.log n))
  have hΩ : ∀ a : WI n, F.Om a.1 ≤ Real.exp (-2 * ((a.1 : ℕ) : ℝ) * Real.log (((a.1 : ℕ) : ℝ) + 1) + c * (((a.1 : ℕ) : ℝ) + 1)) := by
    intro a
    have h1 := (omega_decay a.1 F.hk hR F.hkR).2
    rw [← hc] at h1
    exact (Real.log_le_iff_le_exp (F.Om_pos _)).mp h1
  have hBl := HB n l0 (by omega) K Kb hKb hK (hQ.trans (Real.exp_le_exp.mpr (by
    have h1 : 0 ≤ LL n l0 := by have := (LL_facts (l0 := l0) (show 2 ≤ n by omega)).1; linarith
    have h2 : CB * LL n l0 ≤ K₁ * LL n l0 := by gcongr; rw [hK₁]; push_cast; linarith
    linarith)))
  have hexe : ∀ a : WI n, 135 * ((a.1 : ℕ) : ℝ) / F.R * δ = 135 / F.R * δ * ((a.1 : ℕ) : ℝ) := fun a => by ring
  have hc2n : cRR F.R * ((n : ℝ) + 1) ^ 2 ≤ 4 * cRR F.R * (n : ℝ) ^ 2 := by
    calc _ ≤ cRR F.R * (2 * (n : ℝ)) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  -- the selected columns
  have hcol : ∀ i : Fin f ⊕ JJ n l0, ∃ E : (Fin 3 → ℂ) → ℂ, HExt (Sc F.R) δ 0 (Real.exp p₁) (fun z => (((Qᵀ *ᵥ F.TT n Kb Kb z) (Sum.inl i) : ℝ) : ℂ)) E := by
    -- shared: the second item of `fld_hext`
    have gen : ∀ (ω s : WI n → ℂ) (g : XR F.R), SupB F.b F.R g → ‖g‖ ≤ (16 * (2 * F.CG)⁻¹ + 4) * (n : ℝ) ^ 4 →
        (∀ a : WI n, ‖F.cf n ω s g a‖ ≤ 4 * F.CW + 1) → (∀ a : WI n, ‖F.cf n ω s g a‖ ≤ (4 * F.CW + 1) * (64 * (n : ℝ) ^ 4 * F.Om a.1 * Real.exp (CB * LL n l0))) →
        ∃ E, HExt (Sc F.R) δ 0 (Real.exp p₁) (fun z => ((F.fld n ω s g z).re : ℂ)) E := by
      intro ω s g hg hgn h1 h2
      have h3 := (H2 n ω s g hg).2 ((4 * F.CW + 1) * Real.exp (C₁ * (1 + l0 + Real.log n))) (fun a => by
        have h4 := HR n l0 a.1 (by omega) (‖F.cf n ω s g a‖ / (4 * F.CW + 1)) (F.Om a.1) (by positivity) ((div_le_one (by positivity)).mpr (h1 a)) (hΩ a)
          (by rw [div_le_iff₀ (by positivity)]; have := h2 a; linarith)
        rw [hexe]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h4; linarith)
      refine ⟨_, (h3.mono (by have := norm_nonneg g; positivity) ?_ le_rfl).real⟩
      refine le_trans ?_ (big (64 * (4 * F.CW + 1) * cRR F.R + C2 * (16 * (2 * F.CG)⁻¹ + 4)) 6 (by rw [hX]; linarith) (by norm_num) (by positivity) C₁ hC₁ (by linarith))
      have h5 : 1 ≤ Real.exp (C₁ * (1 + l0 + Real.log n)) := Real.one_le_exp (by positivity)
      have h46 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ hn1 (by norm_num)
      calc _ ≤ 16 * (n : ℝ) ^ 4 * ((4 * F.CW + 1) * Real.exp (C₁ * (1 + l0 + Real.log n)) * (4 * cRR F.R * (n : ℝ) ^ 2)) +
            C2 * ((16 * (2 * F.CG)⁻¹ + 4) * (n : ℝ) ^ 6) * Real.exp (C₁ * (1 + l0 + Real.log n)) := by
            refine add_le_add (by gcongr) ?_
            calc C2 * ‖g‖ ≤ C2 * ((16 * (2 * F.CG)⁻¹ + 4) * (n : ℝ) ^ 6) * 1 := by rw [mul_one]; gcongr; exact hgn.trans (by gcongr)
              _ ≤ _ := by gcongr
        _ = _ := by ring
    have hsm : ∀ a : WI n, F.Om a.1 ≤ F.CW := fun a => (le_abs_self _).trans (F.Om_abs _)
    have hee : 1 ≤ Real.exp (CB * LL n l0) := Real.one_le_exp (by
      have := (LL_facts (l0 := l0) (show 2 ≤ n by omega)).1; have : 0 ≤ LL n l0 := by linarith
      positivity)
    have hn4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn1
    rintro (i | j)
    · obtain ⟨o, ho, ho1, hoQ, hoJ⟩ := hO i
      have hrow := ranB_row (l0 := l0) (by omega) hK hKb.half (Real.exp_pos _) hBl ho ho1
      have hcf : ∀ a, F.cf n (fun _ => 0) (fun a => (o a : ℂ)) (∑ a, (o a : ℂ) • Kb (F.Uc n Kb a)) a = (o a : ℂ) := fun a => by rw [cf, zero_mul, add_zero]
      obtain ⟨E, hE⟩ := gen (fun _ => 0) (fun a => (o a : ℂ)) (∑ a, (o a : ℂ) • Kb (F.Uc n Kb a)) (SupB.sum _ fun a => (hKb.sup _).smul _) (by
          refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ((2 * F.CG)⁻¹) fun a _ => ?_).trans ?_)
          · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            calc _ ≤ 1 * (‖Kb‖ * ‖F.Uc n Kb a‖) := mul_le_mul (hrow a).1 (Kb.le_opNorm _) (norm_nonneg _) zero_le_one
              _ ≤ 1 * ((4 * F.CG)⁻¹ * 2) := by have := Kb_le hKb; have := Uc_norm hKb.half a; gcongr
              _ = _ := by field_simp; norm_num
          · rw [nsmul_eq_mul, Finset.card_univ]
            calc _ ≤ 16 * (n : ℝ) ^ 4 * (2 * F.CG)⁻¹ := by gcongr
              _ ≤ _ := by have : 0 ≤ 4 * (n : ℝ) ^ 4 := (by positivity); linarith)
        (fun a => by rw [hcf, Complex.norm_real, Real.norm_eq_abs]; have := (hrow a).1; linarith)
        (fun a => by
          rw [hcf, Complex.norm_real, Real.norm_eq_abs]
          have h1 := (hrow a).2
          rw [Real.exp_neg, inv_inv] at h1
          have := (F.Om_pos (a.1 : ℕ)).le
          refine h1.trans (le_mul_of_one_le_left (by positivity) (by linarith)))
      refine ⟨E, hE.congr fun z _ => ?_⟩
      congr 1
      rw [mulVec, dotProduct, Fintype.sum_sum_type]
      simp only [transpose_apply, hoQ, hoJ, zero_mul, Finset.sum_const_zero, add_zero]
      have e1 : F.fld n (fun _ => 0) (fun a => (o a : ℂ)) (∑ a, (o a : ℂ) • Kb (F.Uc n Kb a)) z = ∑ a, (o a : ℂ) * F.Ut n Kb a z := by
        rw [fld_cf]
        simp_rw [hcf, Ut0_eq, mul_add, Finset.sum_add_distrib, map_sum, map_smul, smul_eq_mul]
      rw [e1, Complex.re_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [Complex.re_ofReal_mul]; rfl
    · have hcf : ∀ a, F.cf n (F.iO n) 0 (Kb (F.yc n Kb Kb j) + F.Dj n Kb j) a = tc Kb Kb j a := fun a => by rw [cf, tc, Pi.zero_apply, zero_add]
      obtain ⟨E, hE⟩ := gen (F.iO n) 0 (Kb (F.yc n Kb Kb j) + F.Dj n Kb j) ((hKb.sup _).add (Dj_supB hKb j)) (by
          refine (src_norm hKb.half hKb.half j).trans ?_
          have : 0 ≤ 16 * (2 * F.CG)⁻¹ := by positivity
          calc (4 : ℝ) ≤ (16 * (2 * F.CG)⁻¹ + 4) * 1 := by linarith
            _ ≤ _ := by gcongr)
        (fun a => by rw [hcf]; refine (tc_norm hKb.half hKb.half j a).trans ?_; have := F.Om_abs a.1; linarith)
        (fun a => by
          rw [hcf]; refine (tc_norm hKb.half hKb.half j a).trans ?_
          have h1 := (F.Om_pos (a.1 : ℕ)).le
          rw [abs_of_nonneg h1]
          calc 4 * F.Om a.1 ≤ 1 * (64 * 1 * F.Om a.1 * 1) := by linarith
            _ ≤ _ := by gcongr; linarith)
      refine ⟨E, hE.congr fun z _ => ?_⟩
      congr 1
      rw [mulVec, dotProduct, Fintype.sum_sum_type]
      simp only [transpose_apply, (hJ j).1, (hJ j).2, zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single j (fun j' _ h => by rw [ite_eq_right h, zero_mul]) (by simp), ite_eq_left rfl, one_mul]
      rfl
  choose E hE using hcol
  refine ⟨fun _ i => E i, { r1 := ⟨by linarith, r3.le⟩, r2 := ⟨r4, by linarith⟩, r12 := ?_, card := ?_, c1 := HN.c1, c2 := HN.c2, s1 := HN.s1, s2 := HN.s2, v1 := HN.v1, v2 := HN.v2,
                             cont := ?_, bd := ?_, low := ?_, tube := ?_ }⟩
  · have e : F.R * (1 - 2 / (n : ℝ)) - F.R * (1 - 2 / n - ((n : ℝ) ^ 5)⁻¹) = F.R * ((n : ℝ) ^ 5)⁻¹ := by ring
    rw [e, abs_of_nonneg (by positivity), _root_.zpow_neg]
    calc F.R * ((n : ℝ) ^ 5)⁻¹ ≤ 1 * ((n : ℝ) ^ 5)⁻¹ := by gcongr
      _ = ((n : ℝ) ^ 5)⁻¹ := one_mul _
      _ ≤ _ := inv_anti₀ (by positivity) (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ hn1 (by norm_num))
  · have e : (Fintype.card ((Fin f ⊕ JJ n l0) ⊕ Fin g) : ℝ) = (Fintype.card (WI n) : ℝ) + Fintype.card (JJ n l0) := by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ← hfg]; push_cast; ring
    rw [e]
    calc _ ≤ 32 * (n : ℝ) ^ 4 := by linarith
      _ ≤ _ := by gcongr <;> first | exact hn1 | assumption | linarith
  · intro ρ hρ' y
    simp only [mulVec, dotProduct]
    exact continuous_finsetSum _ fun x _ => continuous_const.mul (TT_cont hbR hKb (hρ ρ hρ').1 (hρ ρ hρ').2 x)
  · intro z hz y
    simp only [mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (Ca * (n : ℝ) ^ 12) fun x _ => ?_).trans ?_)
    · rw [abs_mul, transpose_apply]
      calc _ ≤ 1 * (Ca * (n : ℝ) ^ 12) := mul_le_mul (hQe x y) (HP.bt x z (hsp z hz)) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_sum]
      refine le_trans ?_ (big (32 * Ca) 16 (by rw [hX]; have : 0 ≤ 64 * (4 * F.CW + 1) * cRR F.R + C2 * (16 * (2 * F.CG)⁻¹ + 4) := by positivity
                                               linarith) le_rfl (by positivity) 0 le_rfl (by linarith))
      rw [zero_mul, Real.exp_zero, mul_one]; push_cast
      calc _ ≤ 32 * (n : ℝ) ^ 4 * (Ca * (n : ℝ) ^ 12) := by gcongr; linarith
        _ = _ := by ring
  · intro b
    have h1 : (Q *ᵥ b) ⬝ᵥ (Q *ᵥ b) = b ⬝ᵥ b := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ1, one_mulVec]
    have h2 := HL n l0 hn Kb hKb _ _ rfl rfl (Q *ᵥ b)
    rw [h1] at h2
    have h3 : ∀ z, (Qᵀ *ᵥ F.TT n Kb Kb z) ⬝ᵥ b = F.TT n Kb Kb z ⬝ᵥ (Q *ᵥ b) := fun z => by
      rw [dotProduct_mulVec, mulVec_transpose]
    simp only [h3]
    obtain ⟨I, hI⟩ : ∃ I, I = ∫ η : S2, ((F.TT n Kb Kb ((F.R * (1 - 2 / n)) • (η : E3)) ⬝ᵥ (Q *ᵥ b)) ^ 2 +
      (F.TT n Kb Kb ((F.R * (1 - 2 / n - ((n : ℝ) ^ 5)⁻¹)) • (η : E3)) ⬝ᵥ (Q *ᵥ b)) ^ 2) ∂sigma2 := ⟨_, rfl⟩
    rw [← hI] at h2 ⊢
    have hI0 : 0 ≤ I := by rw [hI]; exact integral_nonneg fun η => by positivity
    have h4 : CL * (n : ℝ) ^ 15 * qL ^ (l0 + 1) ≤ Real.exp p₁ := by
      refine le_trans ?_ (big CL 15 (by rw [hX]; have : 0 ≤ 64 * (4 * F.CW + 1) * cRR F.R + C2 * (16 * (2 * F.CG)⁻¹ + 4) := by positivity
                                        linarith) (by norm_num) hCL.le (Real.log qL) hlq (by linarith))
      have : qL ^ (l0 + 1) = Real.exp (((l0 + 1 : ℕ) : ℝ) * Real.log qL) := by rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
      rw [this]
      gcongr ?_ * _ * Real.exp ?_
      all_goals first
        | (push_cast
           have : 0 ≤ Real.log qL * Real.log n := by positivity
           nlinarith)
        | (rw [hX]
           have : 0 ≤ 64 * (4 * F.CW + 1) * cRR F.R + C2 * (16 * (2 * F.CG)⁻¹ + 4) := by positivity
           linarith)
    have h5 : b ⬝ᵥ b ≤ Real.exp (2 * p₁) * I := by
      refine h2.trans ?_
      have : (CL * (n : ℝ) ^ 15 * qL ^ (l0 + 1)) ^ 2 ≤ Real.exp p₁ ^ 2 := by gcongr
      rw [← Real.exp_nat_mul] at this
      push_cast at this; gcongr
    calc Real.exp (-(2 * p₁)) * (b ⬝ᵥ b) ≤ Real.exp (-(2 * p₁)) * (Real.exp (2 * p₁) * I) := by gcongr
      _ = I := by rw [← mul_assoc, ← Real.exp_add]; simp
  · intro ρ hρ' i
    refine ⟨(hE i).tube (hρ ρ hρ').1 (hρ ρ hρ').2, fun x hx => ?_⟩
    have hxS : x ∈ Sc F.R := ⟨by rw [hx]; exact (hρ ρ hρ').1, by rw [hx]; exact (hρ ρ hρ').2⟩
    exact (hE i).re x hxS

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.trace_hyp
