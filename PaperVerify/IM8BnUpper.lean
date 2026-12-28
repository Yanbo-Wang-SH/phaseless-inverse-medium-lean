import PaperVerify.IM8BnMaps

/-!
# Core of the upper bound of th:born (discrete data)

In the paper: take the list of lem:born-sample; the difference `v` of the reconstruction and the true potential
satisfies `‖𝒜_Z(v)‖_m ≤ 2ε`, `ε ≤ 2^{-p}`, so `δ ≤ |Γ|Cp³2^{-p} ≤ Ce^{-p/4}`, and lem:born-stab gives
`Cp^{-(s-t)}`.

* `p3_exp`: `p³2^{-p} ≤ 1728 e^{-p/4}`;
* `stab_to_rate`: the two conclusions of lem:born-stab and `δ ≤ Ke^{-p/4}` give `‖v‖_{H^t} ≤ C p^{-(s-t)}`;
* **`Setup.born_core`**.
-/

open MeasureTheory Metric Set Filter
open scoped Real Topology ENNReal BoundedContinuousFunction

namespace PaperVerify.IM8

theorem p3_exp (p : ℕ) : (p : ℝ) ^ 3 * (1 / 2) ^ p ≤ 1728 * Real.exp (-((p : ℝ) / 2 / 2)) := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have h1 : (p : ℝ) ≤ 12 * Real.exp ((p : ℝ) / 12) := by
    have := Real.add_one_le_exp ((p : ℝ) / 12); linarith
  have h2 : (p : ℝ) ^ 3 ≤ 1728 * Real.exp ((p : ℝ) / 4) := by
    have h3 := pow_le_pow_left₀ hp0 h1 3
    have e : (12 * Real.exp ((p : ℝ) / 12)) ^ 3 = 1728 * Real.exp ((p : ℝ) / 4) := by
      rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf
    linarith
  have h4 : (1 / 2 : ℝ) ^ p ≤ Real.exp (-((p : ℝ) / 2)) := by
    have e : (1 / 2 : ℝ) ^ p = Real.exp (-(p * Real.log 2)) := by
      rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    rw [e]
    refine Real.exp_le_exp.mpr ?_
    have := Real.log_two_gt_d9
    nlinarith
  calc (p : ℝ) ^ 3 * (1 / 2) ^ p ≤ 1728 * Real.exp ((p : ℝ) / 4) * Real.exp (-((p : ℝ) / 2)) :=
        mul_le_mul h2 h4 (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem stab_to_rate {Ct K a δ h : ℝ} (hCt : 0 ≤ Ct) (hK : 1 ≤ K) (ha : 0 < a) {p : ℕ} (hp : 1 ≤ p)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ K * Real.exp (-((p : ℝ) / 2 / 2)))
    (h0 : δ = 0 → h = 0) (h1 : 0 < δ → h ≤ Ct * Real.log (3 + δ⁻¹) ^ (-a)) :
    h ≤ Ct * ((2 * (1 + Real.log K))⁻¹ / 2) ^ (-a) * (p : ℝ) ^ (-a) := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hκ : 0 < (2 * (1 + Real.log K))⁻¹ / 2 := by have := Real.log_nonneg hK; positivity
  rcases hδ0.eq_or_lt with e | e
  · rw [h0 e.symm]; positivity
  · refine (h1 e).trans ?_
    have hl := log_low hK e (by positivity : (0 : ℝ) ≤ (p : ℝ) / 2) hδ
    rw [show (2 * (1 + Real.log K))⁻¹ * ((p : ℝ) / 2) = (2 * (1 + Real.log K))⁻¹ / 2 * p by ring] at hl
    rw [mul_assoc, ← Real.mul_rpow hκ.le hpr.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hl (by linarith)) hCt

namespace Setup
variable {S : Setup} {σ : Measure S.Γ}

/-- **Core of the upper bound of th:born**: the same list serves both maps. -/
theorem born_core (X : S.ExtR) (hσ : SurfDens σ) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {t : ℝ} (ht : 0 ≤ t)
    (hts : t < S.s) :
    ∃ C2 C : ℝ, 0 ≤ C2 ∧ 0 < C ∧ ∀ U : Set (S.Γ × S.Γ), MeasurableSet U → U ⊆ OffDiag S.Γ →
      ENNReal.ofReal μ₀ ≤ (σ.prod σ) U → ∀ p : ℕ, 1 ≤ p → ∀ m : ℕ, C2 * (p : ℝ) ^ 3 ≤ m →
      ∃ z : Fin m → S.Γ × S.Γ, Function.Injective z ∧ (∀ i, z i ∈ U) ∧
        ∀ ε : ℝ, 0 ≤ ε → ε ≤ (1 / 2) ^ p → ∀ q1 q2 : S.KK,
          (‖bwZ z q1 - bwZ z q2‖ ≤ 2 * (Real.sqrt m * ε) →
            hsN t (fun x => q1.1 x - q2.1 x) ≤ C * (p : ℝ) ^ (-(S.s - t))) ∧
          (‖bmZ z q1 - bmZ z q2‖ ≤ 2 * (Real.sqrt m * ε) →
            hsN t (fun x => q1.1 x - q2.1 x) ≤ C * (p : ℝ) ^ (-(S.s - t))) := by
  haveI : IsFiniteMeasure σ := dens_finite S.hΓ hσ
  obtain ⟨C2, Cs, hC2, hCs, hsmp⟩ := S.born_sample hσ
  obtain ⟨I, hI, hIb⟩ := S.int_bd
  obtain ⟨CtC, hCtC, hstC⟩ := born_stab_C X hσ hμ₀ ht hts
  obtain ⟨CtM, hCtM, hstM⟩ := born_stab_M X hσ hμ₀ ht hts
  set a := S.s - t
  have ha : 0 < a := by simp only [a]; linarith
  set Γm := ((σ.prod σ) univ).toReal
  have hΓm : 0 ≤ Γm := ENNReal.toReal_nonneg
  set K := 1728 * (Real.sqrt Γm * Cs * (1 + I)) + 1
  have hK : 1 ≤ K := by
    have : 0 ≤ Real.sqrt Γm * Cs * (1 + I) := by positivity
    show 1 ≤ 1728 * (Real.sqrt Γm * Cs * (1 + I)) + 1; linarith
  set κ := (2 * (1 + Real.log K))⁻¹ / 2
  set Ct := max CtC CtM
  have hκ : 0 < κ := by have := Real.log_nonneg hK; positivity
  refine ⟨C2, Ct * κ ^ (-a), hC2, mul_pos (lt_max_of_lt_left hCtC) (Real.rpow_pos_of_pos hκ _),
    fun U hU hUX hμ p hp m hm => ?_⟩
  have hUpos : 0 < (σ.prod σ) U := (ENNReal.ofReal_pos.mpr hμ₀).trans_le hμ
  obtain ⟨z, hzi, hzU, hz⟩ := hsmp p hp m hm U hU hUpos
  refine ⟨z, hzi, hzU, fun ε hε hεp q1 q2 => ?_⟩
  obtain ⟨hvi, hvI⟩ := hIb q1 q2
  -- general: `∫_U f² ≤ A₀²|U|` implies `δ ≤ K e^{-p/4}`
  set A0 := Cs * (p : ℝ) ^ 3 * (ε + (1 / 2) ^ p * ∫ z, |(q1.1 z - q2.1 z).re| ∂S.μK)
  have hA0 : A0 ≤ Cs * (1 + I) * ((p : ℝ) ^ 3 * (1 / 2) ^ p) := by
    have h1 : ε + (1 / 2) ^ p * ∫ z, |(q1.1 z - q2.1 z).re| ∂S.μK ≤ (1 + I) * (1 / 2) ^ p := by
      have : (1 / 2 : ℝ) ^ p * ∫ z, |(q1.1 z - q2.1 z).re| ∂S.μK ≤ (1 / 2) ^ p * I :=
        mul_le_mul_of_nonneg_left hvI (by positivity)
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) p]
    calc A0 ≤ Cs * (p : ℝ) ^ 3 * ((1 + I) * (1 / 2) ^ p) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hA00 : 0 ≤ A0 := by
    have : 0 ≤ ∫ z, |(q1.1 z - q2.1 z).re| ∂S.μK := integral_nonneg fun _ => abs_nonneg _
    positivity
  have hdel : ∀ (f : S.Γ × S.Γ → ℝ) (δ : ℝ), 0 ≤ δ →
      ∫⁻ x in U, ENNReal.ofReal (f x ^ 2) ∂(σ.prod σ) = ENNReal.ofReal (δ ^ 2) →
      (∀ᵐ x ∂(σ.prod σ).restrict U, |f x| ≤ A0) → δ ≤ K * Real.exp (-((p : ℝ) / 2 / 2)) := by
    intro f δ hδ0 hint hae
    have h1 : ∫⁻ x in U, ENNReal.ofReal (f x ^ 2) ∂(σ.prod σ) ≤ ENNReal.ofReal (A0 ^ 2 * Γm) := by
      calc ∫⁻ x in U, ENNReal.ofReal (f x ^ 2) ∂(σ.prod σ) ≤ ∫⁻ _ in U, ENNReal.ofReal (A0 ^ 2) ∂(σ.prod σ) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hae] with x hx
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
        _ = ENNReal.ofReal (A0 ^ 2) * (σ.prod σ) U := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (A0 ^ 2) * ENNReal.ofReal Γm := by
            gcongr
            rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
            exact measure_mono (subset_univ _)
        _ = _ := (ENNReal.ofReal_mul (sq_nonneg _)).symm
    rw [hint] at h1
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have h3 : δ ≤ A0 * Real.sqrt Γm := by
      have h4 : δ ^ 2 ≤ (A0 * Real.sqrt Γm) ^ 2 := by rw [mul_pow, Real.sq_sqrt hΓm]; exact h2
      exact (pow_le_pow_iff_left₀ hδ0 (by positivity) two_ne_zero).mp h4
    have h5 := p3_exp p
    calc δ ≤ A0 * Real.sqrt Γm := h3
      _ ≤ Cs * (1 + I) * ((p : ℝ) ^ 3 * (1 / 2) ^ p) * Real.sqrt Γm :=
          mul_le_mul_of_nonneg_right hA0 (Real.sqrt_nonneg _)
      _ ≤ Cs * (1 + I) * (1728 * Real.exp (-((p : ℝ) / 2 / 2))) * Real.sqrt Γm := by gcongr
      _ = 1728 * (Real.sqrt Γm * Cs * (1 + I)) * Real.exp (-((p : ℝ) / 2 / 2)) := by ring
      _ ≤ K * Real.exp (-((p : ℝ) / 2 / 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          show _ ≤ 1728 * (Real.sqrt Γm * Cs * (1 + I)) + 1; linarith
  have hfin : ∀ {Ct' : ℝ}, 0 < Ct' → Ct' ≤ Ct → ∀ δ : ℝ, 0 ≤ δ → δ ≤ K * Real.exp (-((p : ℝ) / 2 / 2)) →
      (δ = 0 → q1 = q2) → (0 < δ → hsN t (fun x => q1.1 x - q2.1 x) ≤ Ct' * Real.log (3 + δ⁻¹) ^ (-a)) →
      hsN t (fun x => q1.1 x - q2.1 x) ≤ Ct * κ ^ (-a) * (p : ℝ) ^ (-a) := by
    intro Ct' hCt' hle δ hδ0 hδ h0 h1
    have r := stab_to_rate (Ct := Ct') (h := hsN t (fun x => q1.1 x - q2.1 x)) hCt'.le hK ha hp hδ0 hδ
      (fun e => by rw [← emb_sub hts.le, h0 e, sub_self, norm_zero]) h1
    refine r.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Real.rpow_pos_of_pos hκ _).le)
      (by positivity))
  have hsq : ∀ s : ℝ, s ≤ 2 * (Real.sqrt m * ε) → 0 ≤ s → s ^ 2 ≤ 4 * m * ε ^ 2 := by
    intro s hs hs0
    have := pow_le_pow_left₀ hs0 hs 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at this; linarith
  constructor
  · intro hd
    have hs := hsq _ hd (norm_nonneg _)
    rw [bwZ_sq] at hs
    have hs' : ∑ j, ‖S.bW (fun z => (q1.1 z - q2.1 z).re) (z j).1 (z j).2‖ ^ 2 ≤ 4 * m * ε ^ 2 := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hs
      rw [S.Wd_bW q1 q2 (z j).1.2 (z j).2.2]
    have hae := (hz (fun z => (q1.1 z - q2.1 z).re) hvi ε hε).1 hs'
    have hδ := hdel (fun x => ‖S.Wd (q1.1 - q2.1) (embC x.1) (embC x.2)‖) (S.delW σ U q1 q2)
      (Real.sqrt_nonneg _) (delW_int hσ U q1 q2) (by
        filter_upwards [hae] with x hx
        rw [abs_of_nonneg (norm_nonneg _), ← S.Wd_bW q1 q2 x.1.2 x.2.2]; exact hx)
    obtain ⟨h0, h1⟩ := hstC q1 q2 U hU hμ
    exact hfin hCtC (le_max_left _ _) _ (Real.sqrt_nonneg _) hδ h0 h1
  · intro hd
    have hs := hsq _ hd (norm_nonneg _)
    rw [bmZ_sq] at hs
    have hs' : ∑ j, (S.bM (fun z => (q1.1 z - q2.1 z).re) (z j).1 (z j).2) ^ 2 ≤ 4 * m * ε ^ 2 := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hs
      rw [S.Mfun_bM q1 q2 (z j).1.2 (z j).2.2]
    have hae := (hz (fun z => (q1.1 z - q2.1 z).re) hvi ε hε).2 hs'
    have hδ := hdel (S.Mfun q1 q2) (S.delM σ U q1 q2) (Real.sqrt_nonneg _) (delM_int hσ U q1 q2) (by
        filter_upwards [hae] with x hx
        calc |S.Mfun q1 q2 x| = |S.bM (fun z => (q1.1 z - q2.1 z).re) x.1 x.2| := by
              rw [S.Mfun_bM q1 q2 x.1.2 x.2.2]
          _ ≤ _ := hx)
    obtain ⟨h0, h1⟩ := hstM q1 q2 U hU hUX hμ
    exact hfin hCtM (le_max_right _ _) _ (Real.sqrt_nonneg _) hδ h0 h1

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.born_core
