import PaperVerify.IM8SmpDesign
import PaperVerify.IM8ModFull
import PaperVerify.IM8RateMin

/-!
# th:sample: upper bound for the discrete risk (Step 1) and the noise lower bound (first half of Step 3)

* `Setup.dMZ`, `Setup.dCZ`: observations at `m` points, with values in `𝔽^m` (Euclidean norm;
  `‖e‖_m = ‖e‖/√m`); the risk is `ℜ_t(Z,ε) = minimaxRisk 𝒦 A_Z (√m·ε)`;
* `pair_rate`: the `m`-point data of two potentials differ by `≤ 2ε` ⇒ `‖q₁−q₂‖_{H^t} ≤ C x^{−(s−t)}`,
  `e^{−x} ≥ max{ε, 2^{−N}}`.
  This is reduced to th:upper by `(‖G₁‖−‖G₂‖)² ≤ |H|`, without repeating lem:patch;
* **`Setup.smp_upper`**, **`Setup.smp_noise`**.
`log(1/0) = 0` and `0^{−p} = 0`, in agreement with the convention `∞^{−a} = 0` of the paper.
-/

open MeasureTheory Metric Set Filter
open scoped Real Topology ENNReal

namespace PaperVerify.IM8

theorem log_low {C δ x : ℝ} (hC : 1 ≤ C) (hδ : 0 < δ) (hx : 0 ≤ x) (h : δ ≤ C * Real.exp (-(x / 2))) :
    (2 * (1 + Real.log C))⁻¹ * x ≤ Real.log (3 + δ⁻¹) := by
  set a := Real.log C
  have ha : 0 ≤ a := Real.log_nonneg hC
  have hC0 : 0 < C := by linarith
  have h1 : 1 ≤ Real.log (3 + δ⁻¹) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_three; have := inv_pos.mpr hδ; linarith
  have h2 : x / 2 - a ≤ Real.log (3 + δ⁻¹) := by
    have e : x / 2 - a = Real.log (C * Real.exp (-(x / 2)))⁻¹ := by
      rw [Real.log_inv, Real.log_mul hC0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    rw [e]
    refine Real.log_le_log (by positivity) ?_
    have := inv_anti₀ hδ h; linarith
  rw [inv_mul_le_iff₀ (by positivity)]
  rcases le_or_gt (x / 2) (1 + a) with h3 | h3
  · nlinarith
  · have h4 : x / 2 ≤ (1 + a) * (x / 2 - a) := by nlinarith
    nlinarith

theorem sq_diff_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a - b) ^ 2 ≤ |a ^ 2 - b ^ 2| := by
  have e : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a + b), ← sq_abs, sq]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_le]; constructor <;> linarith

namespace Setup
variable {S : Setup} {σ : Measure S.Γ}

/-- Modulus observations at `m` points. -/
noncomputable def dMZ {m : ℕ} (z : Fin m → S.Γ × S.Γ) (q : S.KK) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => S.MΓ q (z i)
/-- Complex observations at `m` points. -/
noncomputable def dCZ {m : ℕ} (z : Fin m → S.Γ × S.Γ) (q : S.KK) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 fun i => S.WΓ q (z i)

theorem WΓ_eval_cont (x : S.Γ × S.Γ) : Continuous fun q : S.KK => S.WΓ q x := by
  rw [continuous_iff_continuousAt]
  intro q0
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [S.WΓ_unif q0 (half_pos hε)] with q hq
  rw [dist_eq_norm]; exact (hq x).trans_lt (by linarith)

theorem dCZ_cont {m : ℕ} (z : Fin m → S.Γ × S.Γ) : Continuous (dCZ (S := S) z) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => WΓ_eval_cont (z i))

theorem dMZ_cont {m : ℕ} (z : Fin m → S.Γ × S.Γ) : Continuous (dMZ (S := S) z) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    ((continuous_const.add (WΓ_eval_cont (z i))).norm).sub continuous_const)

theorem dMZ_sq {m : ℕ} (z : Fin m → S.Γ × S.Γ) (q1 q2 : S.KK) :
    ‖dMZ z q1 - dMZ z q2‖ ^ 2 = ∑ i, (‖S.GΓ q1 (z i)‖ - ‖S.GΓ q2 (z i)‖) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  show (S.MΓ q1 (z i) - S.MΓ q2 (z i)) ^ 2 = _
  unfold MΓ; ring

theorem dCZ_sq {m : ℕ} (z : Fin m → S.Γ × S.Γ) (q1 q2 : S.KK) :
    ‖dCZ z q1 - dCZ z q2‖ ^ 2 = ∑ i, ‖S.WΓ q1 (z i) - S.WΓ q2 (z i)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; rfl

theorem GW (q1 q2 : S.KK) (x : S.Γ × S.Γ) : S.GΓ q1 x - S.GΓ q2 x = S.WΓ q1 x - S.WΓ q2 x := by
  unfold GΓ; ring

theorem dM_le_dC {m : ℕ} (z : Fin m → S.Γ × S.Γ) (q1 q2 : S.KK) :
    ‖dMZ z q1 - dMZ z q2‖ ≤ ‖dCZ z q1 - dCZ z q2‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [dMZ_sq, dCZ_sq]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sq_abs, ← GW]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2

theorem dC_le {m : ℕ} (z : Fin m → S.Γ × S.Γ) (q1 q2 : S.KK) {F : ℝ} (hF : 0 ≤ F)
    (h : ∀ x, ‖S.WΓ q1 x - S.WΓ q2 x‖ ≤ F) : ‖dCZ z q1 - dCZ z q2‖ ≤ Real.sqrt m * F := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [dCZ_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  calc _ ≤ ∑ _i : Fin m, F ^ 2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h _) 2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem hsN_le_s {t : ℝ} (hts : t ≤ S.s) (q1 q2 : S.KK) :
    hsN t (fun x => q1.1 x - q2.1 x) ≤ hsN S.s (fun x => q1.1 x - q2.1 x) := by
  obtain ⟨_, _, hb⟩ := hs_bd S
  refine Real.sqrt_le_sqrt (ENNReal.toReal_mono (hb q1 q2).1 (lintegral_mono fun ξ => ?_))
  gcongr
  exact wt_ge ξ

/-- The risk is controlled by the distance between two points whose data differ by `≤ 2e`. -/
theorem risk_le {t : ℝ} (hts : t ≤ S.s) (ht : 0 ≤ t) (hne : S.KP.Nonempty) {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {A : S.KK → Y} (hA : Continuous A) {e X : ℝ}
    (h : ∀ q1 q2 : S.KK, ‖A q1 - A q2‖ ≤ 2 * e → hsN t (fun x => q1.1 x - q2.1 x) ≤ X) :
    minimaxRisk (emb hts '' S.KP) (Function.extend (emb hts) A 0) e ≤ ENNReal.ofReal X := by
  haveI : CompactSpace S.KK := isCompact_iff_compactSpace.mp (KsetR_compact S.hK S.hs)
  have hinj := emb_inj (S := S) hts ht
  refine (cor_minimax_cond _ _ e fun y => ?_).2.trans ?_
  · obtain ⟨p, hpK, hp⟩ := S.KP_closed.isCompact.exists_isMinOn hne
      ((hA.sub continuous_const).norm.continuousOn (s := S.KP) : ContinuousOn (fun p => ‖A p - y‖) S.KP)
    refine ⟨emb hts p, mem_image_of_mem _ hpK, ?_⟩
    rintro _ ⟨p', hp', rfl⟩
    rw [hinj.extend_apply, hinj.extend_apply]
    exact hp hp'
  · refine iSup₂_le fun _ h1 => iSup₂_le fun _ h2 => iSup_le fun hd => ?_
    obtain ⟨q1, -, rfl⟩ := h1
    obtain ⟨q2, -, rfl⟩ := h2
    rw [hinj.extend_apply, hinj.extend_apply] at hd
    rw [emb_sub]; exact ENNReal.ofReal_le_ofReal (h q1 q2 hd)

/-- **Rate from a quadrature inequality**: `z` consists of `m` points of `K_U` with
`∫_{K_U}H² ≤ C₀(m⁻¹ΣH² + 4^{−N})`. -/
theorem pair_core (X : S.ExtR) (hσ : SurfDens σ) {KU : Set (S.Γ × S.Γ)} (hKUm : MeasurableSet KU)
    (hKUX : KU ⊆ OffDiag S.Γ) (hKUp : 0 < (σ.prod σ) KU) {C0 B : ℝ} (hC0 : 0 ≤ C0) (hB : 0 ≤ B)
    (hGB : ∀ q : S.KK, ∀ x ∈ KU, ‖S.GΓ q x‖ ≤ B) {t : ℝ} (ht : 0 ≤ t) (hts : t < S.s) :
    ∃ C : ℝ, 0 < C ∧ ∀ N m : ℕ, 0 < m → ∀ z : Fin m → S.Γ × S.Γ, (∀ i, z i ∈ KU) →
      (∀ q1 q2 : S.KK, ∫⁻ x in KU, ENNReal.ofReal (S.Hfun q1 q2 x ^ 2) ∂(σ.prod σ) ≤
          ENNReal.ofReal (C0 * ((m : ℝ)⁻¹ * ∑ i, S.Hfun q1 q2 (z i) ^ 2 + (1 / 4) ^ N))) →
      ∀ (ε x : ℝ), 0 ≤ ε → 0 < x → ε ≤ Real.exp (-x) → (1 / 2 : ℝ) ^ N ≤ Real.exp (-x) →
        ∀ q1 q2 : S.KK, ‖dMZ z q1 - dMZ z q2‖ ≤ 2 * (Real.sqrt m * ε) →
          hsN t (fun x => q1.1 x - q2.1 x) ≤ C * x ^ (-(S.s - t)) := by
  haveI hσf : IsFiniteMeasure σ := dens_finite S.hΓ hσ
  obtain ⟨Ct, hCt, hup⟩ := th_upper_full X hσ hKUm hKUX hKUp ht hts
  set mm := σ.prod σ
  set μ := (mm KU).toReal
  have hμT : mm KU ≠ ⊤ := measure_ne_top _ _
  have hμ : 0 ≤ μ := ENNReal.toReal_nonneg
  set c2 := Real.sqrt (C0 + 1) * (4 * B + 1)
  have hc2 : 0 ≤ c2 := by positivity
  set C3 := Real.sqrt ((μ + 1) * c2) + 1
  have hC3 : 1 ≤ C3 := by simp only [C3]; linarith [Real.sqrt_nonneg ((μ + 1) * c2)]
  set κ := (2 * (1 + Real.log C3))⁻¹
  have hκ : 0 < κ := by have := Real.log_nonneg hC3; positivity
  have hp : 0 < S.s - t := by linarith
  refine ⟨Ct * κ ^ (-(S.s - t)), by positivity, fun N m hm0 z hzK z3 ε x hε hx h1 h2 q1 q2 hd => ?_⟩
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  have hxp : 0 ≤ x ^ (-(S.s - t)) := (Real.rpow_pos_of_pos hx _).le
  -- the discrete mean
  have hsum : (m : ℝ)⁻¹ * ∑ i, S.Hfun q1 q2 (z i) ^ 2 ≤ (4 * B * ε) ^ 2 := by
    have e2 : ∀ i, S.Hfun q1 q2 (z i) ^ 2 ≤
        (2 * B) ^ 2 * (‖S.GΓ q1 (z i)‖ - ‖S.GΓ q2 (z i)‖) ^ 2 := fun i => by
      have b1 := hGB q1 _ (hzK i)
      have b2 := hGB q2 _ (hzK i)
      have b3 := norm_nonneg (S.GΓ q1 (z i))
      have b4 := norm_nonneg (S.GΓ q2 (z i))
      have e : S.Hfun q1 q2 (z i) = (‖S.GΓ q1 (z i)‖ + ‖S.GΓ q2 (z i)‖) *
          (‖S.GΓ q1 (z i)‖ - ‖S.GΓ q2 (z i)‖) := by unfold Hfun; ring
      rw [e, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2) (sq_nonneg _)
    have e3 := pow_le_pow_left₀ (norm_nonneg _) hd 2
    rw [dMZ_sq, mul_pow, mul_pow, Real.sq_sqrt hmr.le] at e3
    rw [inv_mul_le_iff₀ hmr]
    calc _ ≤ ∑ i, (2 * B) ^ 2 * (‖S.GΓ q1 (z i)‖ - ‖S.GΓ q2 (z i)‖) ^ 2 :=
          Finset.sum_le_sum fun i _ => e2 i
      _ = (2 * B) ^ 2 * ∑ i, (‖S.GΓ q1 (z i)‖ - ‖S.GΓ q2 (z i)‖) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (2 * B) ^ 2 * (2 ^ 2 * (m * ε ^ 2)) := mul_le_mul_of_nonneg_left e3 (sq_nonneg _)
      _ = _ := by ring
  set y := Real.exp (-x)
  have hy : 0 < y := Real.exp_pos _
  -- `√E ≤ c₂ y`
  set E := (C0 + 1) * ((4 * B * ε) ^ 2 + (1 / 4) ^ N)
  have hE : 0 < E := by positivity
  have hEy : E ≤ (c2 * y) ^ 2 := by
    have q1 : (1 / 4 : ℝ) ^ N = ((1 / 2) ^ N) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have q2 : (4 * B * ε) ^ 2 ≤ (4 * B * y) ^ 2 := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left h1 (by positivity)) 2
    have q3 : (1 / 4 : ℝ) ^ N ≤ y ^ 2 := by rw [q1]; exact pow_le_pow_left₀ (by positivity) h2 2
    have q4 : (c2 * y) ^ 2 = (C0 + 1) * ((4 * B + 1) ^ 2 * y ^ 2) := by
      simp only [c2]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [q4]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [mul_nonneg hB (sq_nonneg y)]
  set τ := Real.sqrt E
  have hτ : 0 < τ := Real.sqrt_pos.mpr hE
  have hτy : τ ≤ c2 * y := Real.sqrt_le_iff.mpr ⟨by positivity, hEy⟩
  have hHm : Measurable (S.Hfun q1 q2) := ((S.GΓ_meas q1).norm.pow_const 2).sub ((S.GΓ_meas q2).norm.pow_const 2)
  have hI : ∫⁻ x in KU, ENNReal.ofReal ((‖S.GΓ q1 x‖ - ‖S.GΓ q2 x‖) ^ 2) ∂mm ≤ ENNReal.ofReal ((μ + 1) * τ) := by
    have hpt : ∀ x, ENNReal.ofReal ((‖S.GΓ q1 x‖ - ‖S.GΓ q2 x‖) ^ 2) ≤
        ENNReal.ofReal τ + ENNReal.ofReal τ⁻¹ * ENNReal.ofReal (S.Hfun q1 q2 x ^ 2) := by
      intro x
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hτ.le (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((sq_diff_le _ _ (norm_nonneg _) (norm_nonneg _)).trans ?_)
      show |S.Hfun q1 q2 x| ≤ _
      set H := S.Hfun q1 q2 x
      have h3 : |H| * τ ≤ τ * τ + H ^ 2 := by
        rw [← sq_abs H]; nlinarith [sq_nonneg (|H| - τ), abs_nonneg H]
      have h4 : τ + τ⁻¹ * H ^ 2 = (τ * τ + H ^ 2) / τ := by field_simp
      rw [h4, le_div_iff₀ hτ]; exact h3
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_const_mul _ (hHm.pow_const 2).ennreal_ofReal]
    have h5 : ∫⁻ x in KU, ENNReal.ofReal (S.Hfun q1 q2 x ^ 2) ∂mm ≤ ENNReal.ofReal E := by
      refine (z3 q1 q2).trans (ENNReal.ofReal_le_ofReal ?_)
      have : 0 ≤ (4 * B * ε) ^ 2 + (1 / 4 : ℝ) ^ N := by positivity
      calc _ ≤ C0 * ((4 * B * ε) ^ 2 + (1 / 4) ^ N) := mul_le_mul_of_nonneg_left (by linarith) hC0
        _ ≤ E := mul_le_mul_of_nonneg_right (by linarith) this
    have h6 : τ⁻¹ * E = τ := by
      rw [inv_mul_eq_div, div_eq_iff hτ.ne']; exact (Real.mul_self_sqrt hE.le).symm
    calc _ ≤ ENNReal.ofReal τ * ENNReal.ofReal μ + ENNReal.ofReal τ⁻¹ * ENNReal.ofReal E := by
          rw [ENNReal.ofReal_toReal hμT]; gcongr
      _ = ENNReal.ofReal ((μ + 1) * τ) := by
          rw [← ENNReal.ofReal_mul hτ.le, ← ENNReal.ofReal_mul (by positivity), h6, ← ENNReal.ofReal_add (by positivity) hτ.le]
          congr 1; ring
  -- `δ`
  set δ := S.del σ KU q1 q2
  have hδ : δ ≤ C3 * Real.exp (-(x / 2)) := by
    have h3 : δ ≤ Real.sqrt ((μ + 1) * τ) := by
      refine Real.sqrt_le_sqrt ?_
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have h4 : Real.sqrt ((μ + 1) * τ) ≤ Real.sqrt ((μ + 1) * c2) * Real.exp (-(x / 2)) := by
      have e : Real.exp (-(x / 2)) = Real.sqrt y := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
      rw [e, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hτy (by positivity)
    refine h3.trans (h4.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le))
    simp only [C3]; linarith
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  rcases hδ0.eq_or_lt with h0 | h0
  · have h3 := (hup q1 q2).1 h0.symm
    have h4 : hsN t (fun x => q1.1 x - q2.1 x) = 0 := by rw [← emb_sub hts.le, h3, sub_self, norm_zero]
    rw [h4]; positivity
  · refine ((hup q1 q2).2 h0).trans ?_
    have h3 := log_low hC3 h0 hx.le hδ
    rw [mul_assoc, ← Real.mul_rpow hκ.le hx.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)) hCt.le

/-- **Rate on a design**. -/
theorem pair_rate (X : S.ExtR) (hσ : SurfDens σ) {U : Set (S.Γ × S.Γ)} (hU : MeasurableSet U)
    (hUX : U ⊆ OffDiag S.Γ) (hUpos : 0 < (σ.prod σ) U) {t : ℝ} (ht : 0 ≤ t) (hts : t < S.s) :
    ∃ C : ℝ, 0 < C ∧ ∀ N m : ℕ, 2 * (2 * N ^ 4 + 1) ≤ m → ∃ z : Fin m → S.Γ × S.Γ, Function.Injective z ∧
      (∀ i, z i ∈ U) ∧ ∀ (ε x : ℝ), 0 ≤ ε → 0 < x → ε ≤ Real.exp (-x) → (1 / 2 : ℝ) ^ N ≤ Real.exp (-x) →
        ∀ q1 q2 : S.KK, ‖dMZ z q1 - dMZ z q2‖ ≤ 2 * (Real.sqrt m * ε) →
          hsN t (fun x => q1.1 x - q2.1 x) ≤ C * x ^ (-(S.s - t)) := by
  obtain ⟨KU, hKUc, hKU, hKUp, C0, B, hC0, hB, hGB, hdes⟩ := design hσ hU hUX hUpos
  obtain ⟨C, hC, h⟩ := pair_core X hσ hKUc.measurableSet (hKU.trans hUX) hKUp hC0 hB hGB ht hts
  refine ⟨C, hC, fun N m hNm => ?_⟩
  obtain ⟨Z, z1, z2, z3⟩ := hdes N m hNm
  set eZ := (Z.equivFinOfCardEq z1).symm
  refine ⟨fun i => (eZ i : S.Γ × S.Γ), fun i j h => eZ.injective (Subtype.ext h), fun i => hKU (z2 (eZ i).2),
    h N m (by omega) _ (fun i => z2 (eZ i).2) fun q1 q2 => ?_⟩
  have e1 : ∑ z ∈ Z, S.Hfun q1 q2 z ^ 2 = ∑ i, S.Hfun q1 q2 (eZ i : S.Γ × S.Γ) ^ 2 := by
    rw [← Finset.sum_coe_sort Z, ← eZ.sum_comp]
  rw [← e1]; exact z3 q1 q2

/-- **Upper bound**: every observation set `U` of positive measure contains `m` distinct points for which the
bound holds for both observations. -/
theorem smp_upper (X : S.ExtR) (hσ : SurfDens σ) {U : Set (S.Γ × S.Γ)} (hU : MeasurableSet U)
    (hUX : U ⊆ OffDiag S.Γ) (hUpos : 0 < (σ.prod σ) U) (hne : S.KP.Nonempty) {t : ℝ} (ht : 0 ≤ t) (hts : t < S.s) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∃ z : Fin m → S.Γ × S.Γ, Function.Injective z ∧ (∀ i, z i ∈ U) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ Real.exp (-1) →
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dMZ z) 0) (Real.sqrt m * ε) ≤
          ENNReal.ofReal (C * max ((m : ℝ) ^ (-(S.s - t) / 4)) (Real.log (1 / ε) ^ (-(S.s - t)))) ∧
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dCZ z) 0) (Real.sqrt m * ε) ≤
          ENNReal.ofReal (C * max ((m : ℝ) ^ (-(S.s - t) / 4)) (Real.log (1 / ε) ^ (-(S.s - t)))) := by
  obtain ⟨C, hC, hrate⟩ := pair_rate X hσ hU hUX hUpos ht hts
  obtain ⟨B, hB, hBd⟩ := hs_bd S
  set p := S.s - t
  have hp : 0 < p := by simp only [p]; linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := Real.log 2 * (1 / 4)
  have hc : 0 < c := by positivity
  set C1 := B * 6 ^ (p / 4) + C * c ^ (-p) + C + 1
  have hC1 : 0 < C1 := by positivity
  -- reduction to a two-point estimate
  have reduce : ∀ {m : ℕ} (z : Fin m → S.Γ × S.Γ) (ε : ℝ),
      (∀ q1 q2 : S.KK, ‖dMZ z q1 - dMZ z q2‖ ≤ 2 * (Real.sqrt m * ε) → hsN t (fun x => q1.1 x - q2.1 x) ≤
        C1 * max ((m : ℝ) ^ (-p / 4)) (Real.log (1 / ε) ^ (-p))) →
      minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dMZ z) 0) (Real.sqrt m * ε) ≤
          ENNReal.ofReal (C1 * max ((m : ℝ) ^ (-p / 4)) (Real.log (1 / ε) ^ (-p))) ∧
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dCZ z) 0) (Real.sqrt m * ε) ≤
          ENNReal.ofReal (C1 * max ((m : ℝ) ^ (-p / 4)) (Real.log (1 / ε) ^ (-p))) := fun z ε h =>
    ⟨risk_le hts.le ht hne (dMZ_cont z) h, risk_le hts.le ht hne (dCZ_cont z) fun q1 q2 hd =>
      h q1 q2 ((dM_le_dC z q1 q2).trans hd)⟩
  refine ⟨C1, hC1, fun m hm => ?_⟩
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hmp : 0 < (m : ℝ) ^ (-p / 4) := Real.rpow_pos_of_pos hm0 _
  rcases lt_or_ge m 6 with h6 | h6
  · -- small `m`: the a priori bound
    obtain ⟨z, z1, z2, -⟩ := hrate 0 6 (by norm_num)
    refine ⟨fun i => z (Fin.castLE h6.le i), fun i j h => Fin.castLE_injective h6.le (z1 h), fun i => z2 _,
      fun ε hε hε1 => reduce _ ε fun q1 q2 _ => ?_⟩
    have h1 : hsN t (fun x => q1.1 x - q2.1 x) ≤ B := (hsN_le_s hts.le q1 q2).trans (hBd q1 q2).2
    have h2 : 1 ≤ 6 ^ (p / 4) * (m : ℝ) ^ (-p / 4) := by
      have h3 : (6 : ℝ) ^ (-p / 4) ≤ (m : ℝ) ^ (-p / 4) :=
        Real.rpow_le_rpow_of_nonpos hm0 (by exact_mod_cast h6.le) (by linarith)
      have h4 : (6 : ℝ) ^ (p / 4) * 6 ^ (-p / 4) = 1 := by
        rw [← Real.rpow_add (by norm_num)]; rw [show p / 4 + -p / 4 = 0 by ring, Real.rpow_zero]
      calc (1 : ℝ) = 6 ^ (p / 4) * 6 ^ (-p / 4) := h4.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    calc _ ≤ B * (6 ^ (p / 4) * (m : ℝ) ^ (-p / 4)) := h1.trans (le_mul_of_one_le_right hB h2)
      _ = B * 6 ^ (p / 4) * (m : ℝ) ^ (-p / 4) := by ring
      _ ≤ C1 * (m : ℝ) ^ (-p / 4) := by
          refine mul_le_mul_of_nonneg_right ?_ hmp.le
          have : 0 ≤ C * c ^ (-p) := by positivity
          simp only [C1]; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hC1.le
  · -- take `N ≍ m^{1/4}`
    set y := ((m : ℝ) / 6) ^ (1 / 4 : ℝ)
    have hy1 : 1 ≤ y := Real.one_le_rpow (by rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 1 * 6 ≤ m)) (by norm_num)
    set N := ⌊y⌋₊
    have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hy1)
    have hNy : (N : ℝ) ≤ y := Nat.floor_le (by linarith)
    have hNy2 : y / 2 ≤ N := by
      have h1 := Nat.lt_floor_add_one y
      have h2 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      linarith
    have hN4 : (N : ℝ) ^ 4 ≤ m / 6 := by
      calc (N : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hNy 4
        _ = m / 6 := by
            simp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hNm : 2 * (2 * N ^ 4 + 1) ≤ m := by
      have h1 : 6 * (N : ℝ) ^ 4 ≤ m := by linarith
      have h2 : 6 * N ^ 4 ≤ m := by exact_mod_cast h1
      have h3 : 1 ≤ N ^ 4 := Nat.one_le_pow _ _ hN1
      omega
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
    have hNc : c * (m : ℝ) ^ (1 / 4 : ℝ) ≤ N * Real.log 2 := by
      have h6r : (6 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        calc (6 : ℝ) ^ (1 / 4 : ℝ) ≤ 16 ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
          _ = 2 := by rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      have h1 : (m : ℝ) ^ (1 / 4 : ℝ) = 6 ^ (1 / 4 : ℝ) * y := by
        simp only [y]; rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; field_simp
      have h2 : (m : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * y := by rw [h1]; exact mul_le_mul_of_nonneg_right h6r (by linarith)
      simp only [c]; nlinarith
    obtain ⟨z, z1, z2, z3⟩ := hrate N m hNm
    refine ⟨z, z1, z2, fun ε hε hε1 => reduce z ε fun q1 q2 hd => ?_⟩
    have hNl : 0 < N * Real.log 2 := by positivity
    have h2N : (1 / 2 : ℝ) ^ N = Real.exp (-(N * Real.log 2)) := by
      rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    have hNpow : (N * Real.log 2) ^ (-p) ≤ c ^ (-p) * (m : ℝ) ^ (-p / 4) := n_rpow_le hc hm0 hp.le hNc
    have hfin : ∀ v : ℝ, 0 ≤ v → C * ((N * Real.log 2) ^ (-p) + v) ≤
        C1 * max ((m : ℝ) ^ (-p / 4)) v := by
      intro v hv
      have k1 := le_max_left ((m : ℝ) ^ (-p / 4)) v
      have k2 := le_max_right ((m : ℝ) ^ (-p / 4)) v
      set W := max ((m : ℝ) ^ (-p / 4)) v
      have hW : 0 ≤ W := hmp.le.trans k1
      have hcp : 0 ≤ c ^ (-p) := by positivity
      calc _ ≤ C * (c ^ (-p) * W + W) := mul_le_mul_of_nonneg_left
            (add_le_add (hNpow.trans (mul_le_mul_of_nonneg_left k1 hcp)) k2) hC.le
        _ = (C * c ^ (-p) + C) * W := by ring
        _ ≤ C1 * W := by
            refine mul_le_mul_of_nonneg_right ?_ hW
            have : 0 ≤ B * 6 ^ (p / 4) := by positivity
            simp only [C1]; linarith
    rcases hε.eq_or_lt with h0 | h0
    · subst h0
      have h1 := z3 0 (N * Real.log 2) le_rfl hNl (Real.exp_pos _).le h2N.le q1 q2 hd
      have e : Real.log (1 / 0) ^ (-p) = 0 := by
        rw [div_zero, Real.log_zero, Real.zero_rpow (by linarith)]
      rw [e]
      have := hfin 0 le_rfl
      rw [add_zero] at this; exact h1.trans this
    · set L := Real.log (1 / ε)
      have hL : 1 ≤ L := by
        simp only [L]; rw [one_div, Real.log_inv, le_neg]
        calc Real.log ε ≤ Real.log (Real.exp (-1)) := Real.log_le_log h0 hε1
          _ = -1 := Real.log_exp _
      have hεL : ε = Real.exp (-L) := by simp only [L]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log h0]
      have hx : 0 < min L (N * Real.log 2) := lt_min (by linarith) hNl
      have h1 := z3 ε (min L (N * Real.log 2)) hε hx
        (hεL.le.trans (Real.exp_le_exp.mpr (neg_le_neg (min_le_left _ _))))
        (by rw [h2N]; exact Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _))) q1 q2 hd
      rw [min_rpow_neg (by linarith) hNl hp.le] at h1
      refine h1.trans (le_trans (mul_le_mul_of_nonneg_left ?_ hC.le) (hfin (L ^ (-p)) (by positivity)))
      have a1 : 0 ≤ L ^ (-p) := by positivity
      have a2 : 0 ≤ (N * Real.log 2) ^ (-p) := by positivity
      exact max_le (by linarith) (by linarith)

/-- **Noise lower bound**, for any list of `m` points. -/
theorem smp_noise (h0 : (0 : E3) ∈ interior S.K) {n : ℕ} (hn : S.s = n) (hM : 0 < S.M) {t : ℝ} (ht : 0 ≤ t)
    (hts : t < S.s) : ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (z : Fin m → S.Γ × S.Γ) (ε : ℝ), 0 < ε → ε ≤ Real.exp (-1) →
      ENNReal.ofReal (c * Real.log (1 / ε) ^ (-(S.s - t))) ≤
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dMZ z) 0) (Real.sqrt m * ε) ∧
      ENNReal.ofReal (c * Real.log (1 / ε) ^ (-(S.s - t))) ≤
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dCZ z) 0) (Real.sqrt m * ε) := by
  obtain ⟨qp, qm, e1, e2, b, C, hb, hC, e3⟩ := examples_KP h0 hn hM
  obtain ⟨ct, hct, e4⟩ := e2 t ht
  have hinj := emb_inj (S := S) hts.le ht
  set p := S.s - t
  have hp : 0 < p := by simp only [p]; linarith
  set a := Real.log (C + 1)
  have ha : 0 ≤ a := Real.log_nonneg (by linarith)
  set κ := (a + 1) / b + 1
  have hκ : 0 < κ := by positivity
  refine ⟨ct * κ ^ (-p) / 2, by positivity, fun m z ε hε hε1 => ?_⟩
  set L := Real.log (1 / ε)
  have hL : 1 ≤ L := by
    simp only [L]; rw [one_div, Real.log_inv, le_neg]
    calc Real.log ε ≤ Real.log (Real.exp (-1)) := Real.log_le_log hε hε1
      _ = -1 := Real.log_exp _
  have hεL : ε = Real.exp (-L) := by simp only [L]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε]
  set N := ⌈(a + L) / b⌉₊
  have hNx : (a + L) / b ≤ N := Nat.le_ceil _
  have hpos : 0 < (a + L) / b := by positivity
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 hpos))
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNκ : (N : ℝ) ≤ κ * L := by
    have h1 := (Nat.ceil_lt_add_one hpos.le).le
    have h2 : (a + L) / b ≤ (a + 1) / b * L := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hb]; nlinarith
    calc (N : ℝ) ≤ (a + L) / b + 1 := h1
      _ ≤ (a + 1) / b * L + 1 * L := by linarith
      _ = κ * L := by simp only [κ]; ring
  have hdat : C * Real.exp (-(b * N)) ≤ ε := by
    have h1 : a + L ≤ b * N := by rw [div_le_iff₀ hb] at hNx; linarith
    have h2 : Real.exp (-(b * N)) ≤ Real.exp (-a) * Real.exp (-L) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (-a) = (C + 1)⁻¹ := by simp only [a]; rw [Real.exp_neg, Real.exp_log (by linarith)]
    rw [h3, ← hεL] at h2
    calc C * Real.exp (-(b * N)) ≤ C * ((C + 1)⁻¹ * ε) := mul_le_mul_of_nonneg_left h2 hC
      _ = C / (C + 1) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) hε.le
      _ = ε := one_mul _
  have hsep : ct * κ ^ (-p) * L ^ (-p) ≤ hsN t (fun x => (qp N).1 x - (qm N).1 x) := by
    refine le_trans ?_ (e4 N hN1)
    rw [mul_assoc, ← Real.mul_rpow hκ.le (by linarith)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hNr hNκ (by linarith)) hct.le
  have hdC : ‖dCZ z (qp N) - dCZ z (qm N)‖ ≤ 2 * (Real.sqrt m * ε) := by
    have h1 := dC_le z (qp N) (qm N) hε.le fun x => (e3 N x).trans hdat
    have : 0 ≤ Real.sqrt m * ε := by positivity
    linarith
  have hdM := (dM_le_dC z (qp N) (qm N)).trans hdC
  have key : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : S.KK → Y),
      ‖A (qp N) - A (qm N)‖ ≤ 2 * (Real.sqrt m * ε) → ENNReal.ofReal (ct * κ ^ (-p) / 2 * L ^ (-p)) ≤
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) A 0) (Real.sqrt m * ε) := by
    intro Y _ _ A hA
    refine le_trans ?_ (half_invMod_le_risk _ _ _)
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    refine le_trans ?_ (le_invMod (mem_image_of_mem _ (e1 N).1) (mem_image_of_mem _ (e1 N).2)
      (by rw [hinj.extend_apply, hinj.extend_apply]; exact hA))
    have e2 : ∀ A : ℝ, ENNReal.ofReal A * 2 = ENNReal.ofReal (A * 2) := fun A => by
      rw [ENNReal.ofReal_mul' (by norm_num)]; norm_num
    rw [emb_sub, e2]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (by ring)) hsep)
  exact ⟨key _ hdM, key _ hdC⟩

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.smp_upper
#print axioms PaperVerify.IM8.Setup.smp_noise
