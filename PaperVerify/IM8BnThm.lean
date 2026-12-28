import PaperVerify.IM8BnCont

/-!
# th:born: `L²(U)` data, injectivity and the combined statement
-/

open MeasureTheory Metric Set Filter
open scoped Real Topology ENNReal BoundedContinuousFunction

namespace PaperVerify.IM8

namespace Setup
variable {S : Setup} {σ : Measure S.Γ}

theorem del_le [IsFiniteMeasure σ] (U : Set (S.Γ × S.Γ)) (f : S.Γ × S.Γ → ℝ) {F : ℝ} (hF : 0 ≤ F)
    (hf : ∀ x, |f x| ≤ F) :
    Real.sqrt (∫⁻ x in U, ENNReal.ofReal (f x ^ 2) ∂(σ.prod σ)).toReal ≤
      Real.sqrt ((σ.prod σ) univ).toReal * F := by
  set Γm := ((σ.prod σ) univ).toReal
  have h1 : ∫⁻ x in U, ENNReal.ofReal (f x ^ 2) ∂(σ.prod σ) ≤ ENNReal.ofReal (F ^ 2 * Γm) := by
    calc ∫⁻ x in U, ENNReal.ofReal (f x ^ 2) ∂(σ.prod σ) ≤ ∫⁻ _ in U, ENNReal.ofReal (F ^ 2) ∂(σ.prod σ) :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf x) 2)
      _ = ENNReal.ofReal (F ^ 2) * (σ.prod σ) U := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (F ^ 2) * ENNReal.ofReal Γm := by
          gcongr
          rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
          exact measure_mono (subset_univ _)
      _ = _ := (ENNReal.ofReal_mul (sq_nonneg _)).symm
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal (by positivity)] at h2
  calc _ ≤ Real.sqrt (F ^ 2 * Γm) := Real.sqrt_le_sqrt h2
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hF, mul_comm]

/-- **Injectivity**: `Ċ_U` and `Ṁ_U` are injective on `𝒦` (`|U| > 0`; for `Ṁ_U` also `U ⊆ Γ²∖Δ`). -/
theorem born_inj (X : S.ExtR) (hσ : SurfDens σ) {U : Set (S.Γ × S.Γ)} (hU : MeasurableSet U)
    (hUpos : 0 < (σ.prod σ) U) :
    haveI : IsFiniteMeasure σ := dens_finite S.hΓ hσ
    (∀ q1 q2 : S.KK, S.bwU ((σ.prod σ).restrict U) q1 = S.bwU ((σ.prod σ).restrict U) q2 → q1 = q2) ∧
    (U ⊆ OffDiag S.Γ →
      ∀ q1 q2 : S.KK, S.bmU ((σ.prod σ).restrict U) q1 = S.bmU ((σ.prod σ).restrict U) q2 → q1 = q2) := by
  haveI : IsFiniteMeasure σ := dens_finite S.hΓ hσ
  set μ₀ := ((σ.prod σ) U).toReal
  have hμ₀ : 0 < μ₀ := ENNReal.toReal_pos hUpos.ne' (measure_ne_top _ _)
  have hμ : ENNReal.ofReal μ₀ ≤ (σ.prod σ) U := by rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hs0 : (0 : ℝ) < S.s := by linarith [S.hs]
  obtain ⟨_, _, hC⟩ := born_stab_C X hσ hμ₀ le_rfl hs0
  obtain ⟨_, _, hM⟩ := born_stab_M X hσ hμ₀ le_rfl hs0
  refine ⟨fun q1 q2 h => (hC q1 q2 U hU hμ).1 ?_, fun hUX q1 q2 h => (hM q1 q2 U hU hUX hμ).1 ?_⟩
  · have e := S.bwU_sub ((σ.prod σ).restrict U) q1 q2
    rw [h, sub_self, norm_zero] at e
    exact e.symm
  · have e := S.bmU_sub ((σ.prod σ).restrict U) q1 q2
    rw [h, sub_self, norm_zero] at e
    exact e.symm

/-- **Rate for `L²(U)` data** `c L_ε^{-(s-t)} ≤ ℜ_t(ε) ≤ C L_ε^{-(s-t)}`. -/
theorem born_cont (X : S.ExtR) (hσ : SurfDens σ) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hne : S.KP.Nonempty)
    (h0 : (0 : E3) ∈ interior S.K) {n : ℕ} (hn : S.s = n) (hM : 0 < S.M) {t : ℝ} (ht : 0 ≤ t)
    (hts : t < S.s) :
    haveI : IsFiniteMeasure σ := dens_finite S.hΓ hσ
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ U : Set (S.Γ × S.Γ), MeasurableSet U → U ⊆ OffDiag S.Γ →
      ENNReal.ofReal μ₀ ≤ (σ.prod σ) U → ∀ ε : ℝ, 0 < ε → ε ≤ Real.exp (-1) →
      (ENNReal.ofReal (c * Real.log (1 / ε) ^ (-(S.s - t))) ≤
          minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (S.bwU ((σ.prod σ).restrict U)) 0) ε ∧
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (S.bwU ((σ.prod σ).restrict U)) 0) ε ≤
          ENNReal.ofReal (C * Real.log (1 / ε) ^ (-(S.s - t)))) ∧
      (ENNReal.ofReal (c * Real.log (1 / ε) ^ (-(S.s - t))) ≤
          minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (S.bmU ((σ.prod σ).restrict U)) 0) ε ∧
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (S.bmU ((σ.prod σ).restrict U)) 0) ε ≤
          ENNReal.ofReal (C * Real.log (1 / ε) ^ (-(S.s - t)))) := by
  haveI : IsFiniteMeasure σ := dens_finite S.hΓ hσ
  obtain ⟨CtC, hCtC, hstC⟩ := born_stab_C X hσ hμ₀ ht hts
  obtain ⟨CtM, hCtM, hstM⟩ := born_stab_M X hσ hμ₀ ht hts
  obtain ⟨c, hc, hnoise⟩ := born_noise h0 hn hM ht hts
  set a := S.s - t
  have ha : 0 < a := by simp only [a]; linarith
  set Γm := ((σ.prod σ) univ).toReal
  have hΓm : 0 ≤ Γm := ENNReal.toReal_nonneg
  set l := Real.log (Real.sqrt Γm + 1)
  have hl : 0 ≤ l := Real.log_nonneg (by linarith [Real.sqrt_nonneg Γm])
  set Ct := max CtC CtM
  refine ⟨c * (1 + l) ^ (-a), Ct * 4 ^ a, by positivity, mul_pos (lt_max_of_lt_left hCtC) (by positivity),
    fun U hU hUX hμ ε hε hε1 => ?_⟩
  set L := Real.log (1 / ε)
  have hL : 1 ≤ L := by
    simp only [L]; rw [one_div, Real.log_inv, le_neg]
    calc Real.log ε ≤ Real.log (Real.exp (-1)) := Real.log_le_log hε hε1
      _ = -1 := Real.log_exp _
  -- upper bound
  have hup : ∀ (δ h : ℝ) (Ct' : ℝ), 0 < Ct' → Ct' ≤ Ct → 0 ≤ δ → δ ≤ 2 * ε → (δ = 0 → h = 0) →
      (0 < δ → h ≤ Ct' * Real.log (3 + δ⁻¹) ^ (-a)) → h ≤ Ct * 4 ^ a * L ^ (-a) := by
    intro δ h Ct' hCt' hle hδ0 hδ h0' h1
    rcases hδ0.eq_or_lt with e | e
    · rw [h0' e.symm]; positivity
    · refine (h1 e).trans ?_
      have hl4 : L / 4 ≤ Real.log (3 + δ⁻¹) := by
        have h2 : (2 * ε)⁻¹ ≤ δ⁻¹ := inv_anti₀ e hδ
        have h3 : Real.log ((2 * ε)⁻¹) ≤ Real.log (3 + δ⁻¹) :=
          Real.log_le_log (by positivity) (by linarith)
        have h4 : Real.log ((2 * ε)⁻¹) = L - Real.log 2 := by
          simp only [L]; rw [Real.log_inv, Real.log_mul (by norm_num) hε.ne', one_div, Real.log_inv]; ring
        have h5 : Real.log 2 < 3 / 4 := by
          have := Real.log_two_lt_d9; linarith
        linarith
      have h6 : Real.log (3 + δ⁻¹) ^ (-a) ≤ (L / 4) ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hl4 (by linarith)
      have h7 : (L / 4) ^ (-a) = 4 ^ a * L ^ (-a) := by
        rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
          div_inv_eq_mul]; ring
      calc Ct' * Real.log (3 + δ⁻¹) ^ (-a) ≤ Ct * (4 ^ a * L ^ (-a)) := by
            rw [← h7]; exact mul_le_mul hle h6 (Real.rpow_nonneg (by linarith) _) (hCt'.le.trans hle)
        _ = _ := by ring
  -- the two potentials for the lower bound
  set ε' := ε / (Real.sqrt Γm + 1)
  have hε' : 0 < ε' := by positivity
  have hε'1 : ε' ≤ Real.exp (-1) := (div_le_self hε.le (by linarith [Real.sqrt_nonneg Γm])).trans hε1
  obtain ⟨q1, q2, k1, k2, hsep, hd⟩ := hnoise ε' hε' hε'1
  have hsup : ∀ x : S.Γ × S.Γ, ‖S.Wd (q1.1 - q2.1) (embC x.1) (embC x.2)‖ ≤ ε' := fun x =>
    hd _ x.1.2 _ x.2.2
  have hsm : Real.sqrt Γm * ε' ≤ ε := by
    show Real.sqrt Γm * (ε / (Real.sqrt Γm + 1)) ≤ ε
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [Real.sqrt_nonneg Γm]
  have eL' : Real.log (1 / ε') = L + l := by
    show Real.log (1 / (ε / (Real.sqrt Γm + 1))) = Real.log (1 / ε) + Real.log (Real.sqrt Γm + 1)
    rw [one_div_div, Real.log_div (by positivity) hε.ne', one_div, Real.log_inv]; ring
  have hL' : Real.log (1 / ε') ≤ (1 + l) * L := by rw [eL']; nlinarith
  have hsep' : 2 * (c * (1 + l) ^ (-a) * L ^ (-a)) ≤ hsN t (fun y => q1.1 y - q2.1 y) := by
    refine le_trans ?_ hsep
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    rw [← Real.mul_rpow (by linarith) (by linarith)]
    exact Real.rpow_le_rpow_of_nonpos (by rw [eL']; linarith) hL' (by linarith)
  have hδC : ‖S.bwU ((σ.prod σ).restrict U) q1 - S.bwU ((σ.prod σ).restrict U) q2‖ ≤ 2 * ε := by
    rw [S.bwU_sub]
    refine (del_le U (fun x => ‖S.Wd (q1.1 - q2.1) (embC x.1) (embC x.2)‖) hε'.le fun x => by
      rw [abs_of_nonneg (norm_nonneg _)]; exact hsup x).trans ?_
    linarith
  have hδM : ‖S.bmU ((σ.prod σ).restrict U) q1 - S.bmU ((σ.prod σ).restrict U) q2‖ ≤ 2 * ε := by
    rw [S.bmU_sub]
    refine (del_le U (S.Mfun q1 q2) hε'.le fun x => (Mfun_le q1 q2 x).trans (hsup x)).trans ?_
    linarith
  refine ⟨⟨risk_of_close hts.le ht k1 k2 hδC hsep', ?_⟩, ⟨risk_of_close hts.le ht k1 k2 hδM hsep', ?_⟩⟩
  · refine risk_le hts.le ht hne (S.bwU_cont _) fun p1 p2 hd => ?_
    have e := (S.bwU_sub ((σ.prod σ).restrict U) p1 p2).symm
    obtain ⟨h0', h1⟩ := hstC p1 p2 U hU hμ
    refine hup (S.delW σ U p1 p2) _ CtC hCtC (le_max_left _ _) (Real.sqrt_nonneg _) ?_
      (fun z => by rw [← emb_sub hts.le, h0' z, sub_self, norm_zero]) h1
    rw [show S.delW σ U p1 p2 = ‖S.bwU ((σ.prod σ).restrict U) p1 - S.bwU ((σ.prod σ).restrict U) p2‖ from e]
    exact hd
  · refine risk_le hts.le ht hne (S.bmU_cont _) fun p1 p2 hd => ?_
    have e := (S.bmU_sub ((σ.prod σ).restrict U) p1 p2).symm
    obtain ⟨h0', h1⟩ := hstM p1 p2 U hU hUX hμ
    refine hup (S.delM σ U p1 p2) _ CtM hCtM (le_max_right _ _) (Real.sqrt_nonneg _) ?_
      (fun z => by rw [← emb_sub hts.le, h0' z, sub_self, norm_zero]) h1
    rw [show S.delM σ U p1 p2 = ‖S.bmU ((σ.prod σ).restrict U) p1 - S.bmU ((σ.prod σ).restrict U) p2‖ from e]
    exact hd

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.born_inj
#print axioms PaperVerify.IM8.Setup.born_cont
