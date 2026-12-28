import PaperVerify.IM8BnUpper

/-!
# Upper bound of th:born (discrete data)

In the paper: `p = ⌊c₄ min{m^{1/3}, L_ε}⌋`, `C₂c₄³ ≤ 1`; for `p = 0` use the zero rule (a priori bound);
otherwise take the list of lem:born-sample, with error `≤ Cp^{-(s-t)} ≤ C' max{m^{-(s-t)/3}, L_ε^{-(s-t)}}`.

**`Setup.born_upper`**: for every `U` (`|U| ≥ μ₀`), `m ≥ 1` and `0 ≤ ε ≤ e^{-1}` there is a list of `m` distinct
points of `U` that works for both `Ċ_Z` and `Ṁ_Z`. The noise is written as `‖e‖₂ ≤ √m ε` (i.e. `‖e‖_m ≤ ε`),
`L_ε = log(1/ε)` (for `ε = 0`, `log(1/0) = 0` and `0^{-(s-t)} = 0`, consistent with the convention `L₀ = ∞` of
the paper).
-/

open MeasureTheory Metric Set Filter
open scoped Real Topology ENNReal BoundedContinuousFunction

namespace PaperVerify.IM8

namespace Setup
variable {S : Setup} {σ : Measure S.Γ}

/-- `m` distinct points of `U`. -/
theorem exists_inj_list (hσ : SurfDens σ) {U : Set (S.Γ × S.Γ)} (hUpos : 0 < (σ.prod σ) U) (m : ℕ) :
    ∃ z : Fin m → S.Γ × S.Γ, Function.Injective z ∧ ∀ i, z i ∈ U := by
  classical
  haveI : IsFiniteMeasure σ := dens_finite S.hΓ hσ
  haveI := S.surf_noAtoms hσ
  have hUinf : U.Infinite := fun hfin => hUpos.ne' (hfin.measure_zero _)
  obtain ⟨Z, hZU, hZc⟩ := hUinf.exists_subset_card_eq m
  let eZ : Fin m ≃ Z := (Finset.equivFinOfCardEq hZc).symm
  exact ⟨fun i => (eZ i : S.Γ × S.Γ), fun i j h => eZ.injective (Subtype.ext h), fun i => hZU (eZ i).2⟩

/-- **th:born, upper bound for discrete data**. -/
theorem born_upper (X : S.ExtR) (hσ : SurfDens σ) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hne : S.KP.Nonempty)
    {t : ℝ} (ht : 0 ≤ t) (hts : t < S.s) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : Set (S.Γ × S.Γ), MeasurableSet U → U ⊆ OffDiag S.Γ →
      ENNReal.ofReal μ₀ ≤ (σ.prod σ) U → ∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 ≤ ε → ε ≤ Real.exp (-1) →
      ∃ z : Fin m → S.Γ × S.Γ, Function.Injective z ∧ (∀ i, z i ∈ U) ∧
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (bwZ z) 0) (Real.sqrt m * ε) ≤
          ENNReal.ofReal (C * max ((m : ℝ) ^ (-(S.s - t) / 3)) (Real.log (1 / ε) ^ (-(S.s - t)))) ∧
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (bmZ z) 0) (Real.sqrt m * ε) ≤
          ENNReal.ofReal (C * max ((m : ℝ) ^ (-(S.s - t) / 3)) (Real.log (1 / ε) ^ (-(S.s - t)))) := by
  obtain ⟨C2, C, hC2, hC, hcore⟩ := born_core X hσ hμ₀ ht hts
  obtain ⟨B, hB, hBd⟩ := hs_bd S
  set a := S.s - t
  have ha : 0 < a := by simp only [a]; linarith
  set c4 := (C2 + 1) ^ (-(1 / 3 : ℝ))
  have hc4 : 0 < c4 := by positivity
  have hc43 : (C2 + 1) * c4 ^ 3 = 1 := by
    simp only [c4]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [Real.rpow_neg_one]; field_simp
  have hc41 : c4 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  set C' := B * c4 ^ (-a) + C * (c4 / 2) ^ (-a) + 1
  have hC' : 0 < C' := by positivity
  refine ⟨C', hC', fun U hU hUX hμ m hm ε hε hε1 => ?_⟩
  have hUpos : 0 < (σ.prod σ) U := (ENNReal.ofReal_pos.mpr hμ₀).trans_le hμ
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set m3 := (m : ℝ) ^ (1 / 3 : ℝ)
  have hm3 : 1 ≤ m3 := Real.one_le_rpow hmr (by norm_num)
  set L := Real.log (1 / ε)
  -- `x`: take `m^{1/3}` when `ε = 0`
  obtain ⟨x, hx0, hxm, hxL, hxmax⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ m3 ∧ (0 < ε → x ≤ L ∧ ε ≤ Real.exp (-x)) ∧
      x ^ (-a) ≤ max ((m : ℝ) ^ (-a / 3)) (L ^ (-a)) := by
    have hm3a : m3 ^ (-a) = (m : ℝ) ^ (-a / 3) := by
      simp only [m3]; rw [← Real.rpow_mul hm0.le]; ring_nf
    rcases hε.eq_or_lt with h0 | h0
    · refine ⟨m3, by linarith, le_rfl, fun h => absurd h0.symm h.ne', ?_⟩
      rw [hm3a]; exact le_max_left _ _
    · have hL : 1 ≤ L := by
        simp only [L]; rw [one_div, Real.log_inv, le_neg]
        calc Real.log ε ≤ Real.log (Real.exp (-1)) := Real.log_le_log h0 hε1
          _ = -1 := Real.log_exp _
      have hεL : ε = Real.exp (-L) := by simp only [L]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log h0]
      refine ⟨min m3 L, lt_min (by linarith) (by linarith), min_le_left _ _,
        fun _ => ⟨min_le_right _ _, hεL.le.trans (Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _)))⟩, ?_⟩
      rw [min_rpow_neg (by linarith) (by linarith) ha.le, hm3a]
  have hxa : 0 < x ^ (-a) := Real.rpow_pos_of_pos hx0 _
  set y := c4 * x
  have hy0 : 0 < y := by positivity
  set p := ⌊y⌋₊
  -- a priori bound
  have hprior : ∀ q1 q2 : S.KK, hsN t (fun x => q1.1 x - q2.1 x) ≤ B :=
    fun q1 q2 => (hsN_le_s hts.le q1 q2).trans (hBd q1 q2).2
  have reduce : ∀ z : Fin m → S.Γ × S.Γ, (∀ q1 q2 : S.KK,
      (‖bwZ z q1 - bwZ z q2‖ ≤ 2 * (Real.sqrt m * ε) → hsN t (fun x => q1.1 x - q2.1 x) ≤
        C' * max ((m : ℝ) ^ (-a / 3)) (L ^ (-a))) ∧
      (‖bmZ z q1 - bmZ z q2‖ ≤ 2 * (Real.sqrt m * ε) → hsN t (fun x => q1.1 x - q2.1 x) ≤
        C' * max ((m : ℝ) ^ (-a / 3)) (L ^ (-a)))) →
      minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (bwZ z) 0) (Real.sqrt m * ε) ≤
          ENNReal.ofReal (C' * max ((m : ℝ) ^ (-a / 3)) (L ^ (-a))) ∧
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (bmZ z) 0) (Real.sqrt m * ε) ≤
          ENNReal.ofReal (C' * max ((m : ℝ) ^ (-a / 3)) (L ^ (-a))) := fun z h =>
    ⟨risk_le hts.le ht hne (bwZ_cont z) fun q1 q2 hd => (h q1 q2).1 hd,
      risk_le hts.le ht hne (bmZ_cont z) fun q1 q2 hd => (h q1 q2).2 hd⟩
  have hmax0 : 0 < max ((m : ℝ) ^ (-a / 3)) (L ^ (-a)) := lt_max_of_lt_left (Real.rpow_pos_of_pos hm0 _)
  have hCB : B * c4 ^ (-a) ≤ C' := by
    have : 0 ≤ C * (c4 / 2) ^ (-a) := by positivity
    show _ ≤ B * c4 ^ (-a) + C * (c4 / 2) ^ (-a) + 1; linarith
  have hCC : C * (c4 / 2) ^ (-a) ≤ C' := by
    have : 0 ≤ B * c4 ^ (-a) := by positivity
    show _ ≤ B * c4 ^ (-a) + C * (c4 / 2) ^ (-a) + 1; linarith
  rcases Nat.eq_zero_or_pos p with hp0 | hp1
  · -- `p = 0`: the zero rule
    have hy1 : y < 1 := by
      have h := Nat.lt_floor_add_one y
      have h' : ((⌊y⌋₊ : ℕ) : ℝ) = 0 := by exact_mod_cast hp0
      rw [h'] at h; simpa using h
    have hy2 : 1 ≤ c4 ^ (-a) * x ^ (-a) := by
      rw [← Real.mul_rpow hc4.le hx0.le]
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy0 hy1.le (by linarith)
    obtain ⟨z, hzi, hzU⟩ := exists_inj_list hσ hUpos m
    refine ⟨z, hzi, hzU, reduce z fun q1 q2 => ⟨fun _ => ?_, fun _ => ?_⟩⟩
    all_goals
      calc hsN t (fun x => q1.1 x - q2.1 x) ≤ B := hprior q1 q2
          _ ≤ B * (c4 ^ (-a) * x ^ (-a)) := le_mul_of_one_le_right hB hy2
          _ = B * c4 ^ (-a) * x ^ (-a) := by ring
          _ ≤ C' * max ((m : ℝ) ^ (-a / 3)) (L ^ (-a)) :=
              mul_le_mul hCB hxmax hxa.le hC'.le
  · -- `p ≥ 1`
    have hp1' : 1 ≤ p := hp1
    have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hp1'
    have hpy : (p : ℝ) ≤ y := Nat.floor_le hy0.le
    have hyp : y / 2 ≤ p := by have := Nat.lt_floor_add_one y; linarith
    have hpx : (p : ℝ) ≤ x := hpy.trans (show c4 * x ≤ x by nlinarith)
    have hmC2 : C2 * (p : ℝ) ^ 3 ≤ m := by
      have h1 : (p : ℝ) ^ 3 ≤ c4 ^ 3 * m := by
        have h2 : (p : ℝ) ≤ c4 * m3 := hpy.trans (mul_le_mul_of_nonneg_left hxm hc4.le)
        have h3 := pow_le_pow_left₀ (by linarith) h2 3
        have e : (c4 * m3) ^ 3 = c4 ^ 3 * m := by
          rw [mul_pow]; congr 1
          simp only [m3]; rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]; norm_num
        linarith
      have h4 : C2 * (p : ℝ) ^ 3 ≤ C2 * (c4 ^ 3 * m) := mul_le_mul_of_nonneg_left h1 hC2
      have h5 : C2 * (c4 ^ 3 * m) ≤ m := by
        have : (C2 + 1) * c4 ^ 3 * m = m := by rw [hc43, one_mul]
        nlinarith [pow_pos hc4 3]
      linarith
    have hεp : ε ≤ (1 / 2) ^ p := by
      rcases hε.eq_or_lt with h0 | h0
      · rw [← h0]; positivity
      · obtain ⟨-, h1⟩ := hxL h0
        refine h1.trans ?_
        have h2 : Real.exp (-x) ≤ Real.exp (-(p : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        have h3 : Real.exp (-(p : ℝ)) = Real.exp (-1) ^ p := by
          rw [← Real.exp_nat_mul]; ring_nf
        have h4 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
        rw [h3] at h2
        exact h2.trans (pow_le_pow_left₀ (Real.exp_pos _).le h4 p)
    obtain ⟨z, hzi, hzU, hz⟩ := hcore U hU hUX hμ p hp1' m hmC2
    have hrate : C * (p : ℝ) ^ (-a) ≤ C' * max ((m : ℝ) ^ (-a / 3)) (L ^ (-a)) := by
      have h1 : (p : ℝ) ^ (-a) ≤ (c4 / 2) ^ (-a) * x ^ (-a) := by
        rw [← Real.mul_rpow (by positivity) hx0.le]
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
        rw [show c4 / 2 * x = c4 * x / 2 by ring]; exact hyp
      calc C * (p : ℝ) ^ (-a) ≤ C * ((c4 / 2) ^ (-a) * x ^ (-a)) := mul_le_mul_of_nonneg_left h1 hC.le
        _ = C * (c4 / 2) ^ (-a) * x ^ (-a) := by ring
        _ ≤ _ := mul_le_mul hCC hxmax hxa.le hC'.le
    refine ⟨z, hzi, hzU, reduce z fun q1 q2 => ⟨fun hd => ?_, fun hd => ?_⟩⟩
    · exact ((hz ε hε hεp q1 q2).1 hd).trans hrate
    · exact ((hz ε hε hεp q1 q2).2 hd).trans hrate

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.born_upper
