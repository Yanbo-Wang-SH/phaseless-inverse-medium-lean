import PaperVerify.IM8BnThm

/-!
# th:born, combined statement

For `𝒜 = Ċ_U` (`bwZ`, `bwU`) and `𝒜 = Ṁ_U` (`bmZ`, `bmU`):
1. for any list of `m` points and `0 ≤ ε ≤ e^{-1}`: `ℜ_t(Z,ε) ≥ c max{m^{-(s-t)/3}, L_ε^{-(s-t)}}`
   (the term in `m` uses Borsuk–Ulam);
2. for every `U` (`|U| ≥ μ₀`, `U ⊆ Γ²∖Δ`), `m ≥ 1` and `ε`: one list of `m` distinct points of `U` serves both
   maps, with `ℜ_t(Z,ε) ≤ C max{m^{-(s-t)/3}, L_ε^{-(s-t)}}`;
3. `L²(U)` data: `c L_ε^{-(s-t)} ≤ ℜ_t(ε) ≤ C L_ε^{-(s-t)}` (`0 < ε ≤ e^{-1}`);
4. both maps are injective on `𝒦`.
-/

open MeasureTheory Metric Set Filter
open scoped Real Topology ENNReal BoundedContinuousFunction

namespace PaperVerify.IM8

theorem ofReal_max_le {c c1 c2 A B : ℝ} {r : ℝ≥0∞} (hc1 : c ≤ c1) (hc2 : c ≤ c2) (hc : 0 ≤ c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (h1 : ENNReal.ofReal (c1 * A) ≤ r) (h2 : ENNReal.ofReal (c2 * B) ≤ r) :
    ENNReal.ofReal (c * max A B) ≤ r := by
  rcases le_total A B with h | h
  · rw [max_eq_right h]; exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc2 hB)).trans h2
  · rw [max_eq_left h]; exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc1 hA)).trans h1

namespace Setup
variable {S : Setup} {σ : Measure S.Γ}

/-- **th:born**. -/
theorem th_born (hBU : BorsukUlam) (X : S.ExtR) (hσ : SurfDens σ) {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hne : S.KP.Nonempty) (h0 : (0 : E3) ∈ interior S.K) {n : ℕ} (hn : S.s = n) (hM : 0 < S.M)
    {t : ℝ} (ht : 0 ≤ t) (hts : t < S.s) :
    haveI : IsFiniteMeasure σ := dens_finite S.hΓ hσ
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ m : ℕ, 1 ≤ m → ∀ (z : Fin m → S.Γ × S.Γ) (ε : ℝ), 0 ≤ ε → ε ≤ Real.exp (-1) →
        ENNReal.ofReal (c * max ((m : ℝ) ^ (-(S.s - t) / 3)) (Real.log (1 / ε) ^ (-(S.s - t)))) ≤
          minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (bwZ z) 0) (Real.sqrt m * ε) ∧
        ENNReal.ofReal (c * max ((m : ℝ) ^ (-(S.s - t) / 3)) (Real.log (1 / ε) ^ (-(S.s - t)))) ≤
          minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (bmZ z) 0) (Real.sqrt m * ε)) ∧
      (∀ U : Set (S.Γ × S.Γ), MeasurableSet U → U ⊆ OffDiag S.Γ → ENNReal.ofReal μ₀ ≤ (σ.prod σ) U →
        (∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 ≤ ε → ε ≤ Real.exp (-1) →
          ∃ z : Fin m → S.Γ × S.Γ, Function.Injective z ∧ (∀ i, z i ∈ U) ∧
            minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (bwZ z) 0) (Real.sqrt m * ε) ≤
              ENNReal.ofReal (C * max ((m : ℝ) ^ (-(S.s - t) / 3)) (Real.log (1 / ε) ^ (-(S.s - t)))) ∧
            minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (bmZ z) 0) (Real.sqrt m * ε) ≤
              ENNReal.ofReal (C * max ((m : ℝ) ^ (-(S.s - t) / 3)) (Real.log (1 / ε) ^ (-(S.s - t))))) ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ Real.exp (-1) →
          (ENNReal.ofReal (c * Real.log (1 / ε) ^ (-(S.s - t))) ≤
              minimaxRisk (emb hts.le '' S.KP)
                (Function.extend (emb hts.le) (S.bwU ((σ.prod σ).restrict U)) 0) ε ∧
            minimaxRisk (emb hts.le '' S.KP)
                (Function.extend (emb hts.le) (S.bwU ((σ.prod σ).restrict U)) 0) ε ≤
              ENNReal.ofReal (C * Real.log (1 / ε) ^ (-(S.s - t)))) ∧
          (ENNReal.ofReal (c * Real.log (1 / ε) ^ (-(S.s - t))) ≤
              minimaxRisk (emb hts.le '' S.KP)
                (Function.extend (emb hts.le) (S.bmU ((σ.prod σ).restrict U)) 0) ε ∧
            minimaxRisk (emb hts.le '' S.KP)
                (Function.extend (emb hts.le) (S.bmU ((σ.prod σ).restrict U)) 0) ε ≤
              ENNReal.ofReal (C * Real.log (1 / ε) ^ (-(S.s - t))))) ∧
        (∀ q1 q2 : S.KK, S.bwU ((σ.prod σ).restrict U) q1 = S.bwU ((σ.prod σ).restrict U) q2 → q1 = q2) ∧
        (∀ q1 q2 : S.KK, S.bmU ((σ.prod σ).restrict U) q1 = S.bmU ((σ.prod σ).restrict U) q2 → q1 = q2)) := by
  haveI : IsFiniteMeasure σ := dens_finite S.hΓ hσ
  obtain ⟨c1, hc1, hsp⟩ := born_space hBU h0 hn hM ht hts
  obtain ⟨c2, hc2, hno⟩ := born_noise_risk h0 hn hM ht hts
  obtain ⟨C1, hC1, hup⟩ := born_upper X hσ hμ₀ hne ht hts
  obtain ⟨c3, C3, hc3, hC3, hco⟩ := born_cont X hσ hμ₀ hne h0 hn hM ht hts
  set a := S.s - t
  have ha : 0 < a := by simp only [a]; linarith
  refine ⟨min (min c1 c2) c3, max C1 C3, lt_min (lt_min hc1 hc2) hc3, lt_max_of_lt_left hC1,
    fun m hm z ε hε hε1 => ?_, fun U hU hUX hμ => ⟨fun m hm ε hε hε1 => ?_, fun ε hε hε1 => ?_, ?_⟩⟩
  · have hmr : (0 : ℝ) < m := by exact_mod_cast hm
    have hA : 0 ≤ (m : ℝ) ^ (-a / 3) := (Real.rpow_pos_of_pos hmr _).le
    have hB : 0 ≤ Real.log (1 / ε) ^ (-a) := by
      rcases hε.eq_or_lt with e | e
      · rw [← e, div_zero, Real.log_zero, Real.zero_rpow (by linarith)]
      · refine Real.rpow_nonneg ?_ _
        rw [one_div, Real.log_inv, neg_nonneg]
        exact Real.log_nonpos e.le (hε1.trans (Real.exp_le_one_iff.mpr (by norm_num)))
    have hc : min (min c1 c2) c3 ≤ c1 := (min_le_left _ _).trans (min_le_left _ _)
    have hc' : min (min c1 c2) c3 ≤ c2 := (min_le_left _ _).trans (min_le_right _ _)
    have hc0 : 0 ≤ min (min c1 c2) c3 := (lt_min (lt_min hc1 hc2) hc3).le
    obtain ⟨s1, s2⟩ := hsp m hm z (Real.sqrt m * ε) (by positivity)
    rcases hε.eq_or_lt with e | e
    · have hB0 : Real.log (1 / ε) ^ (-a) = 0 := by
        rw [← e, div_zero, Real.log_zero, Real.zero_rpow (by linarith)]
      constructor
      · exact ofReal_max_le hc hc' hc0 hA hB s1 (by rw [hB0, mul_zero, ENNReal.ofReal_zero]; exact zero_le)
      · exact ofReal_max_le hc hc' hc0 hA hB s2 (by rw [hB0, mul_zero, ENNReal.ofReal_zero]; exact zero_le)
    · obtain ⟨n1, n2⟩ := hno m z ε e hε1
      exact ⟨ofReal_max_le hc hc' hc0 hA hB s1 n1, ofReal_max_le hc hc' hc0 hA hB s2 n2⟩
  · obtain ⟨z, hzi, hzU, h1, h2⟩ := hup U hU hUX hμ m hm ε hε hε1
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm
    have hmax : 0 ≤ max ((m : ℝ) ^ (-a / 3)) (Real.log (1 / ε) ^ (-a)) :=
      le_max_of_le_left (Real.rpow_pos_of_pos hmr _).le
    have hle : ENNReal.ofReal (C1 * max ((m : ℝ) ^ (-a / 3)) (Real.log (1 / ε) ^ (-a))) ≤
        ENNReal.ofReal (max C1 C3 * max ((m : ℝ) ^ (-a / 3)) (Real.log (1 / ε) ^ (-a))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hmax)
    exact ⟨z, hzi, hzU, h1.trans hle, h2.trans hle⟩
  · obtain ⟨⟨l1, u1⟩, ⟨l2, u2⟩⟩ := hco U hU hUX hμ ε hε hε1
    have hL0 : 0 ≤ Real.log (1 / ε) ^ (-a) := by
      refine Real.rpow_nonneg ?_ _
      rw [one_div, Real.log_inv, neg_nonneg]
      exact Real.log_nonpos hε.le (hε1.trans (Real.exp_le_one_iff.mpr (by norm_num)))
    have hl : ENNReal.ofReal (min (min c1 c2) c3 * Real.log (1 / ε) ^ (-a)) ≤
        ENNReal.ofReal (c3 * Real.log (1 / ε) ^ (-a)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) hL0)
    have hu : ENNReal.ofReal (C3 * Real.log (1 / ε) ^ (-a)) ≤
        ENNReal.ofReal (max C1 C3 * Real.log (1 / ε) ^ (-a)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hL0)
    exact ⟨⟨hl.trans l1, u1.trans hu⟩, ⟨hl.trans l2, u2.trans hu⟩⟩
  · have hUpos : 0 < (σ.prod σ) U := (ENNReal.ofReal_pos.mpr hμ₀).trans_le hμ
    obtain ⟨i1, i2⟩ := born_inj X hσ hU hUpos
    exact ⟨i1, i2 hUX⟩

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.th_born
