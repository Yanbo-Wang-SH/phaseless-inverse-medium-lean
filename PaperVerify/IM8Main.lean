import PaperVerify.IM8ExtJ
import PaperVerify.IM8TruncC
import PaperVerify.IM8UpperFull
import PaperVerify.IM8Size

/-!
# th:unique and th:upper (no additional hypotheses)

`nW t f = ∫⁻(1+|2πξ|²)^t|𝓕f|²`, `hsN t f = nW^{1/2}`: equal to the paper's `H^t` norm.
The class `S.KK`: supported in `K`, real-valued, `∫(1+|ξ|²)^s|𝓕q|² ≤ M²`; it contains the paper's `𝒦(M)`
(the paper's weight is larger).
* **`Setup.th_unique_full`**: `|G₁| = |G₂|` almost everywhere on `U` ⇒ `q₁ = q₂`;
* **`Setup.th_upper_full`**: `‖q₁−q₂‖_{H^t} ≤ C_t[log(3+δ⁻¹)]^{−(s−t)}`, `0 ≤ t < s`.
-/

open MeasureTheory Metric Set Filter FourierTransform
open scoped Real ENNReal Topology BoundedContinuousFunction

namespace PaperVerify.IM8

/-- `‖f‖²_{H^t}` (in the paper's normalization). -/
noncomputable def nW (t : ℝ) (f : E3 → ℂ) : ℝ≥0∞ := ∫⁻ ξ, ENNReal.ofReal (wt ξ ^ t) * ‖𝓕 f ξ‖ₑ ^ (2 : ℝ)
noncomputable def hsN (t : ℝ) (f : E3 → ℂ) : ℝ := Real.sqrt (nW t f).toReal
/-- The version with weight `1+|ξ|²`. -/
noncomputable def nE (t : ℝ) (f : E3 → ℂ) : ℝ≥0∞ := ∫⁻ ξ, ENNReal.ofReal (wg ξ ^ t) * ‖𝓕 f ξ‖ₑ ^ (2 : ℝ)

theorem wg_le_wt (ξ : E3) : wg ξ ≤ wt ξ := by
  unfold wg wt
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  nlinarith [Real.pi_gt_three, sq_nonneg ‖ξ‖, mul_nonneg (sq_nonneg ‖ξ‖) (by nlinarith [Real.pi_gt_three] : 0 ≤ (2 * π) ^ 2 - 1)]

theorem wt_le_wg (ξ : E3) : wt ξ ≤ (2 * π) ^ 2 * wg ξ := by
  unfold wg wt
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  nlinarith [Real.pi_gt_three]

theorem nW_le {t : ℝ} (ht : 0 ≤ t) (f : E3 → ℂ) : nW t f ≤ ENNReal.ofReal (((2 * π) ^ 2) ^ t) * nE t f := by
  unfold nW nE
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (wg_pos ξ).le]
  gcongr
  · exact (wt_pos ξ).le
  · exact wt_le_wg ξ

theorem nE_le_nW {t : ℝ} (ht : 0 ≤ t) (f : E3 → ℂ) : nE t f ≤ nW t f := by
  unfold nW nE
  refine lintegral_mono fun ξ => ?_
  gcongr
  · exact (wg_pos ξ).le
  · exact wg_le_wt ξ

theorem wFun_eq (s : ℝ) (q : E3 →ᵇ ℂ) (ξ : E3) :
    wFun s q ξ = ENNReal.ofReal (wg ξ ^ s) * ‖𝓕 (q : E3 → ℂ) ξ‖ₑ ^ (2 : ℝ) := by
  unfold wFun
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm,
    ← ENNReal.rpow_natCast]
  rfl

theorem KsetR_nE {K : Set E3} {s M : ℝ} {q : E3 →ᵇ ℂ} (hq : q ∈ KsetR K s M) :
    nE s (q : E3 → ℂ) ≤ ENNReal.ofReal (M ^ 2) := by
  have := hq.1.2
  simp_rw [wFun_eq] at this; exact this

theorem KsetR_pot {K : Set E3} (hK : IsCompact K) {s M : ℝ} (hs : 2 ≤ s) {q : E3 →ᵇ ℂ} (hq : q ∈ KsetR K s M) :
    Pot K (ENNReal.ofReal (M ^ 2)) q := by
  have hF := fourier_cont_of_int (supp_integrable hK hq.1.1)
  obtain ⟨h1, h2⟩ := Kq_Hs hK hq.1
  obtain ⟨hI0, -⟩ := amgm_weight hF le_rfl (by rw [fr3]; push_cast; linarith) h1 h2
  have e0 : (fun ξ : E3 => (1 + ‖ξ‖ ^ 2) ^ ((0 : ℝ) / 2) * ‖𝓕 (q : E3 → ℂ) ξ‖) = fun ξ => ‖𝓕 (q : E3 → ℂ) ξ‖ := by
    funext ξ; simp
  rw [e0] at hI0
  refine ⟨⟨q.continuous, hq.1.1, (integrable_norm_iff hF.aestronglyMeasurable).mp hI0⟩, hq.2, ?_⟩
  refine le_trans (lintegral_mono fun ξ => ?_) (KsetR_nE hq)
  gcongr
  exact wg_ge ξ

theorem four_sub {K : Set E3} (hK : IsCompact K) {p1 p2 : E3 → ℂ} (h1 : Adm K p1) (h2 : Adm K p2) (ξ : E3) :
    𝓕 (fun x => p1 x - p2 x) ξ = 𝓕 p1 ξ - 𝓕 p2 ξ := (fourier_sub_eq (h1.int hK) (h2.int hK) ξ).symm

theorem Adm.sub {K : Set E3} (hK : IsCompact K) {p1 p2 : E3 → ℂ} (h1 : Adm K p1) (h2 : Adm K p2) :
    Adm K fun x => p1 x - p2 x := by
  refine ⟨h1.cont.sub h2.cont, fun x hx => by rw [h1.supp x hx, h2.supp x hx, sub_zero], ?_⟩
  exact (h1.four.sub h2.four).congr (Eventually.of_forall fun ξ => (four_sub hK h1 h2 ξ).symm)

theorem four_meas {K : Set E3} (hK : IsCompact K) {p : E3 → ℂ} (h : Adm K p) :
    Measurable fun ξ => ‖𝓕 p ξ‖ₑ ^ (2 : ℝ) :=
  ((fourier_cont_of_int (h.int hK)).measurable.enorm).pow_const _

theorem nE_sub {K : Set E3} (hK : IsCompact K) {s M : ℝ} (hs : 2 ≤ s) {q1 q2 : E3 →ᵇ ℂ} (h1 : q1 ∈ KsetR K s M)
    (h2 : q2 ∈ KsetR K s M) : nE s (fun x => q1 x - q2 x) ≤ 4 * ENNReal.ofReal (M ^ 2) := by
  have a1 := (KsetR_pot hK hs h1).adm
  have a2 := (KsetR_pot hK hs h2).adm
  have hpt : ∀ ξ, ENNReal.ofReal (wg ξ ^ s) * ‖𝓕 (fun x => q1 x - q2 x) ξ‖ₑ ^ (2 : ℝ) ≤
      2 * (ENNReal.ofReal (wg ξ ^ s) * ‖𝓕 (q1 : E3 → ℂ) ξ‖ₑ ^ (2 : ℝ)) +
      2 * (ENNReal.ofReal (wg ξ ^ s) * ‖𝓕 (q2 : E3 → ℂ) ξ‖ₑ ^ (2 : ℝ)) := by
    intro ξ
    rw [four_sub hK a1 a2]
    have h3 : ‖𝓕 (q1 : E3 → ℂ) ξ - 𝓕 (q2 : E3 → ℂ) ξ‖ₑ ^ (2 : ℝ) ≤
        2 * ‖𝓕 (q1 : E3 → ℂ) ξ‖ₑ ^ (2 : ℝ) + 2 * ‖𝓕 (q2 : E3 → ℂ) ξ‖ₑ ^ (2 : ℝ) := by
      refine (ENNReal.rpow_le_rpow (enorm_sub_le (E := ℂ)) zero_le_two).trans ?_
      refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by norm_num : (1 : ℝ) ≤ 2)).trans (le_of_eq ?_)
      norm_num [mul_add]
    calc _ ≤ ENNReal.ofReal (wg ξ ^ s) * (2 * ‖𝓕 (q1 : E3 → ℂ) ξ‖ₑ ^ (2 : ℝ) + 2 * ‖𝓕 (q2 : E3 → ℂ) ξ‖ₑ ^ (2 : ℝ)) :=
          by gcongr
      _ = _ := by ring
  have hwm : Measurable fun ξ : E3 => ENNReal.ofReal (wg ξ ^ s) :=
    (wg_cont.measurable.pow_const _).ennreal_ofReal
  have m1 : Measurable fun ξ => ENNReal.ofReal (wg ξ ^ s) * ‖𝓕 (q1 : E3 → ℂ) ξ‖ₑ ^ (2 : ℝ) := hwm.mul (four_meas hK a1)
  have m2 : Measurable fun ξ => ENNReal.ofReal (wg ξ ^ s) * ‖𝓕 (q2 : E3 → ℂ) ξ‖ₑ ^ (2 : ℝ) := hwm.mul (four_meas hK a2)
  calc nE s (fun x => q1 x - q2 x) ≤ _ := lintegral_mono hpt
    _ = 2 * nE s (q1 : E3 → ℂ) + 2 * nE s (q2 : E3 → ℂ) := by
        rw [lintegral_add_left (m1.const_mul 2), lintegral_const_mul 2 m1, lintegral_const_mul 2 m2]; rfl
    _ ≤ 2 * ENNReal.ofReal (M ^ 2) + 2 * ENNReal.ofReal (M ^ 2) := by
        gcongr
        · exact KsetR_nE h1
        · exact KsetR_nE h2
    _ = _ := by ring

theorem nW_zero {K : Set E3} (hK : IsCompact K) {p : E3 → ℂ} (h : Adm K p) :
    nW 0 p = ∫⁻ x, ‖p x‖ₑ ^ (2 : ℝ) := by
  rw [← planch h hK]; unfold nW; simp

theorem hsN_interp {K : Set E3} (hK : IsCompact K) {p : E3 → ℂ} (h : Adm K p) {t s : ℝ} (ht : 0 ≤ t) (hts : t < s)
    (hs : nW s p ≠ ⊤) : hsN t p ≤ hsN 0 p ^ (1 - t / s) * hsN s p ^ (t / s) := by
  have hs0 : 0 < s := ht.trans_lt hts
  rcases ht.eq_or_lt with h0 | ht0
  · subst h0; simp
  have hle : ∀ ξ : E3, ENNReal.ofReal (wt ξ) ^ t = ENNReal.ofReal (wt ξ ^ t) := fun ξ =>
    ENNReal.ofReal_rpow_of_pos (wt_pos ξ)
  have hle' : ∀ ξ : E3, ENNReal.ofReal (wt ξ) ^ s = ENNReal.ofReal (wt ξ ^ s) := fun ξ =>
    ENNReal.ofReal_rpow_of_pos (wt_pos ξ)
  have h1 := interp_Ht (volume : Measure E3) (w := fun ξ => ENNReal.ofReal (wt ξ))
    (g := fun ξ => ‖𝓕 p ξ‖ₑ ^ (2 : ℝ)) wt_cont.measurable.ennreal_ofReal.aemeasurable
    (four_meas hK h).aemeasurable ht0 hts
  simp_rw [hle, hle'] at h1
  have e0 : ∫⁻ ξ, ‖𝓕 p ξ‖ₑ ^ (2 : ℝ) = nW 0 p := by unfold nW; simp
  rw [e0] at h1
  have h2 : nW t p ≤ nW 0 p ^ (1 - t / s) * nW s p ^ (t / s) := h1
  have hf0 : nW 0 p ≠ ⊤ := by
    refine ne_top_of_le_ne_top hs (lintegral_mono fun ξ => ?_)
    gcongr
    exact wt_ge ξ
  have he1 : 0 < 1 - t / s := by rw [sub_pos, div_lt_one hs0]; exact hts
  have he2 : 0 < t / s := div_pos ht0 hs0
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg he1.le hf0)
    (ENNReal.rpow_ne_top_of_nonneg he2.le hs)) h2
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h3
  unfold hsN
  refine (Real.sqrt_le_sqrt h3).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by positivity)]
  congr 1
  · rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ENNReal.toReal_nonneg,
      ← Real.rpow_mul ENNReal.toReal_nonneg, mul_comm]
  · rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ENNReal.toReal_nonneg,
      ← Real.rpow_mul ENNReal.toReal_nonneg, mul_comm]

namespace Setup
variable {S : Setup} {σ : Measure S.Γ}

/-- `H^s` bound for the difference. -/
theorem hs_bd (S : Setup) : ∃ B : ℝ, 0 ≤ B ∧ ∀ q1 q2 : S.KK, nW S.s (fun x => q1.1 x - q2.1 x) ≠ ⊤ ∧
    hsN S.s (fun x => q1.1 x - q2.1 x) ≤ B := by
  set B0 : ℝ≥0∞ := ENNReal.ofReal (((2 * π) ^ 2) ^ S.s) * (4 * ENNReal.ofReal (S.M ^ 2))
  have hB0 : B0 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
  have hs0 : 0 ≤ S.s := by linarith [S.hs]
  refine ⟨Real.sqrt B0.toReal, Real.sqrt_nonneg _, fun q1 q2 => ?_⟩
  have h : nW S.s (fun x => q1.1 x - q2.1 x) ≤ B0 :=
    (nW_le hs0 _).trans (mul_le_mul_right (nE_sub S.hK S.hs q1.2 q2.2) _)
  exact ⟨ne_top_of_le_ne_top hB0 h, Real.sqrt_le_sqrt (ENNReal.toReal_mono hB0 h)⟩

/-- **(eq:trunc)**, with the data on `Γ²`. -/
theorem trunc_Γ (X : S.ExtR) : ∃ C C1 T1 : ℝ, 0 ≤ C ∧ 0 < C1 ∧ 0 < T1 ∧ ∀ q1 q2 : S.KK, ∀ F : ℝ, 0 ≤ F →
    (∀ x : S.Γ × S.Γ, ‖S.WΓ q1 x - S.WΓ q2 x‖ ≤ F) → ∀ T, T1 ≤ T →
      hsN 0 (fun x => q1.1 x - q2.1 x) ≤ C * Real.exp (C1 * T) * F + C * T ^ (-S.s) := by
  obtain ⟨R', Ct, hR', hCt, hD', htr⟩ := transfer X
  have hs0 : 0 ≤ S.s := by linarith [S.hs]
  obtain ⟨T1, C, C', hT1, hC, hC', h⟩ := trunc_fun S.hk S.hDm hR' hD' S.hK S.hKD
    (L := ENNReal.ofReal (S.M ^ 2)) ENNReal.ofReal_ne_top hs0
  set B0 : ℝ≥0∞ := 4 * ENNReal.ofReal (S.M ^ 2)
  have hB0 : B0 ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  set a := Real.sqrt C * Ct
  set b := Real.sqrt (C' * B0).toReal
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  refine ⟨a + b, C + 1, T1, by positivity, by positivity, by linarith, fun q1 q2 F hF hq T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have h1 := h q1.1 q2.1 (KsetR_pot S.hK S.hs q1.2) (KsetR_pot S.hK S.hs q2.2) (Ct * F) T hT (htr q1 q2 F hF hq)
  have hadm := (KsetR_pot S.hK S.hs q1.2).adm.sub S.hK (KsetR_pot S.hK S.hs q2.2).adm
  rw [← nW_zero S.hK hadm] at h1
  have h2 : nW 0 (fun x => q1.1 x - q2.1 x) ≤ ENNReal.ofReal (C * Real.exp (C * T) * (Ct * F) ^ 2) +
      C' * ENNReal.ofReal (T ^ (-(2 * S.s))) * B0 := h1.trans (by gcongr; exact nE_sub S.hK S.hs q1.2 q2.2)
  have e1 : C' * ENNReal.ofReal (T ^ (-(2 * S.s))) * B0 = (C' * B0) * ENNReal.ofReal (T ^ (-(2 * S.s))) := by ring
  rw [e1] at h2
  have hCB : C' * B0 ≠ ⊤ := ENNReal.mul_ne_top hC' hB0
  have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top hCB ENNReal.ofReal_ne_top⟩) h2
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hCB ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h3
  have hTs : T ^ (-(2 * S.s)) = (T ^ (-S.s)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; congr 1; push_cast; ring
  have he2 : Real.exp (C * T) ≤ Real.exp ((C + 1) * T) ^ 2 := by
    rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_; push_cast; nlinarith [mul_nonneg hC hT0.le]
  have hTp : 0 ≤ T ^ (-S.s) := by positivity
  have hE : 0 < Real.exp ((C + 1) * T) := Real.exp_pos _
  unfold hsN
  have h4 : (nW 0 fun x => q1.1 x - q2.1 x).toReal ≤ (a * Real.exp ((C + 1) * T) * F + b * T ^ (-S.s)) ^ 2 := by
    refine h3.trans ?_
    rw [hTs]
    have hb2 : (C' * B0).toReal = b ^ 2 := (Real.sq_sqrt ENNReal.toReal_nonneg).symm
    have ha2 : C * Real.exp (C * T) * (Ct * F) ^ 2 ≤ (a * Real.exp ((C + 1) * T) * F) ^ 2 := by
      have hs2 : a ^ 2 = C * Ct ^ 2 := by simp only [a]; rw [mul_pow, Real.sq_sqrt hC]
      calc _ = C * Ct ^ 2 * F ^ 2 * Real.exp (C * T) := by ring
        _ ≤ C * Ct ^ 2 * F ^ 2 * Real.exp ((C + 1) * T) ^ 2 := mul_le_mul_of_nonneg_left he2 (by positivity)
        _ = _ := by rw [← hs2]; ring
    rw [hb2]
    have h5 : 0 ≤ (a * Real.exp ((C + 1) * T) * F) * (b * T ^ (-S.s)) := by positivity
    nlinarith
  refine (Real.sqrt_le_sqrt h4).trans ?_
  rw [Real.sqrt_sq (by positivity)]
  have h6 : 0 ≤ Real.exp ((C + 1) * T) * F := by positivity
  nlinarith [mul_nonneg hb h6, mul_nonneg ha hTp]

/-- `δ = ‖|G₁|−|G₂|‖_{L²(U)}`. -/
noncomputable def del (S : Setup) (σ : Measure S.Γ) (U : Set (S.Γ × S.Γ)) (q1 q2 : S.KK) : ℝ :=
  Real.sqrt (∫⁻ x in U, ENNReal.ofReal ((‖S.GΓ q1 x‖ - ‖S.GΓ q2 x‖) ^ 2) ∂(σ.prod σ)).toReal

theorem eq_of_W (X : S.ExtR) {q1 q2 : S.KK} (h : ∀ x, S.WΓ q1 x = S.WΓ q2 x) : q1 = q2 := by
  obtain ⟨C, C1, T1, -, -, -, htr⟩ := trunc_Γ X
  have h1 := th_unique_cond (C := C) (T1 := T1) (s := S.s) (by linarith [S.hs]) (Real.sqrt_nonneg _) fun T hT => by
    have := htr q1 q2 0 le_rfl (fun x => by rw [h x, sub_self, norm_zero]) T hT
    rw [mul_zero, zero_add] at this; exact this
  have hadm := (KsetR_pot S.hK S.hs q1.2).adm.sub S.hK (KsetR_pot S.hK S.hs q2.2).adm
  have hfin : nW 0 (fun x => q1.1 x - q2.1 x) ≠ ⊤ := by
    obtain ⟨_, _, hb⟩ := hs_bd S
    refine ne_top_of_le_ne_top (hb q1 q2).1 (lintegral_mono fun ξ => ?_)
    gcongr
    · exact wt_ge ξ
    · linarith [S.hs]
  have h2 : nW 0 (fun x => q1.1 x - q2.1 x) = 0 := by
    have h3 := Real.sqrt_eq_zero'.mp h1
    exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm h3 ENNReal.toReal_nonneg) |>.resolve_right hfin
  rw [nW_zero S.hK hadm, lintegral_eq_zero_iff (hadm.cont.measurable.enorm.pow_const _)] at h2
  have h4 : (fun x => q1.1 x - q2.1 x) =ᵐ[volume] fun _ => (0 : ℂ) := by
    filter_upwards [h2] with x hx
    have hx' : ‖q1.1 x - q2.1 x‖ₑ ^ (2 : ℝ) = 0 := hx
    rwa [ENNReal.rpow_eq_zero_iff_of_pos two_pos, enorm_eq_zero] at hx'
  have h5 := (hadm.cont.ae_eq_iff_eq volume continuous_const).mp h4
  refine Subtype.ext (BoundedContinuousFunction.ext fun x => ?_)
  exact sub_eq_zero.mp (congrFun h5 x)

/-- **th:unique**. -/
theorem th_unique_full (X : S.ExtR) (hσ : SurfDens σ) {U : Set (S.Γ × S.Γ)} (hU : MeasurableSet U)
    (hUX : U ⊆ OffDiag S.Γ) (hUpos : 0 < (σ.prod σ) U) {q1 q2 : S.KK}
    (h : ∀ᵐ x ∂(σ.prod σ).restrict U, ‖S.GΓ q1 x‖ = ‖S.GΓ q2 x‖) : q1 = q2 := by
  obtain ⟨C, θ, hθ, -, hp⟩ := th_phase_full X.toExt hσ hU hUX hUpos
  refine eq_of_W X fun x => ?_
  have h1 := hp q1 q2 x
  have h2 : ∫⁻ x in U, ENNReal.ofReal ((‖S.GΓ q1 x‖ - ‖S.GΓ q2 x‖) ^ 2) ∂(σ.prod σ) = 0 := by
    have h3 : (fun x => ENNReal.ofReal ((‖S.GΓ q1 x‖ - ‖S.GΓ q2 x‖) ^ 2)) =ᵐ[(σ.prod σ).restrict U] fun _ => 0 := by
      filter_upwards [h] with x hx
      rw [hx]; simp
    rw [lintegral_congr_ae h3, lintegral_zero]
  rw [h2, ENNReal.toReal_zero, Real.sqrt_zero, Real.zero_rpow hθ.ne', mul_zero] at h1
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)

/-- **th:upper**. For `δ = 0`, `q₁ = q₂`. -/
theorem th_upper_full (X : S.ExtR) (hσ : SurfDens σ) {U : Set (S.Γ × S.Γ)} (hU : MeasurableSet U)
    (hUX : U ⊆ OffDiag S.Γ) (hUpos : 0 < (σ.prod σ) U) {t : ℝ} (ht : 0 ≤ t) (hts : t < S.s) :
    ∃ Ct : ℝ, 0 < Ct ∧ ∀ q1 q2 : S.KK, (S.del σ U q1 q2 = 0 → q1 = q2) ∧
      (0 < S.del σ U q1 q2 → hsN t (fun x => q1.1 x - q2.1 x) ≤
        Ct * Real.log (3 + (S.del σ U q1 q2)⁻¹) ^ (-(S.s - t))) := by
  obtain ⟨Cp, θ, hθ, -, hp⟩ := th_phase_full X.toExt hσ hU hUX hUpos
  obtain ⟨C, C1, T1, hC, hC1, hT1, htr⟩ := trunc_Γ X
  obtain ⟨B, hB, hBd⟩ := hs_bd S
  have hs0 : 0 < S.s := ht.trans_lt hts
  have hfin0 : ∀ q1 q2 : S.KK, hsN 0 (fun x => q1.1 x - q2.1 x) ≤ B := fun q1 q2 => by
    refine (Real.sqrt_le_sqrt (ENNReal.toReal_mono (hBd q1 q2).1 (lintegral_mono fun ξ => ?_))).trans (hBd q1 q2).2
    gcongr
    exact wt_ge ξ
  obtain ⟨Ct, hCt, hup⟩ := th_upper_cond (C := C) (C1 := C1) (T1 := T1) (θ := θ) (s := S.s) (Cd := max Cp 0)
    (Mp := B) (M := B) hC hC1 hT1 hθ hs0 (le_max_right _ _) hB hB ht hts
  -- the case `δ > 1`
  have hint : ∀ q1 q2 : S.KK, hsN t (fun x => q1.1 x - q2.1 x) ≤
      hsN 0 (fun x => q1.1 x - q2.1 x) ^ (1 - t / S.s) * hsN S.s (fun x => q1.1 x - q2.1 x) ^ (t / S.s) :=
    fun q1 q2 => hsN_interp S.hK ((KsetR_pot S.hK S.hs q1.2).adm.sub S.hK (KsetR_pot S.hK S.hs q2.2).adm) ht hts
      (hBd q1 q2).1
  have he1 : 0 ≤ 1 - t / S.s := by rw [sub_nonneg, div_le_one hs0]; exact hts.le
  have he2 : 0 ≤ t / S.s := div_nonneg ht hs0.le
  set Bt := B ^ (1 - t / S.s) * B ^ (t / S.s)
  have hBt : 0 ≤ Bt := by positivity
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨max Ct (Bt * Real.log 4 ^ (S.s - t)), lt_max_of_lt_left hCt, fun q1 q2 => ⟨fun h0 => ?_, fun hδ => ?_⟩⟩
  · refine eq_of_W X fun x => ?_
    have h1 := hp q1 q2 x
    have h2 : Real.sqrt (∫⁻ x in U, ENNReal.ofReal ((‖S.GΓ q1 x‖ - ‖S.GΓ q2 x‖) ^ 2) ∂(σ.prod σ)).toReal = 0 := h0
    rw [h2, Real.zero_rpow hθ.ne', mul_zero] at h1
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)
  · set δ := S.del σ U q1 q2
    have hLp : 0 < Real.log (3 + δ⁻¹) := Real.log_pos (by have := inv_pos.mpr hδ; linarith)
    have hRp : 0 ≤ Real.log (3 + δ⁻¹) ^ (-(S.s - t)) := (Real.rpow_pos_of_pos hLp _).le
    rcases le_or_gt δ 1 with h1 | h1
    · have hF : 0 ≤ max Cp 0 * δ ^ θ := by positivity
      have h2 := hup δ (hsN 0 fun x => q1.1 x - q2.1 x) (hsN S.s fun x => q1.1 x - q2.1 x)
        (hsN t fun x => q1.1 x - q2.1 x) (max Cp 0 * δ ^ θ) hδ h1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        ((hBd q1 q2).2.trans (by linarith)) (hint q1 q2)
        (htr q1 q2 _ hF fun x => (hp q1 q2 x).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ.le _))) le_rfl (hfin0 q1 q2)
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hRp)
    · have h2 : hsN t (fun x => q1.1 x - q2.1 x) ≤ Bt := (hint q1 q2).trans
        (mul_le_mul (Real.rpow_le_rpow (Real.sqrt_nonneg _) (hfin0 q1 q2) he1)
          (Real.rpow_le_rpow (Real.sqrt_nonneg _) (hBd q1 q2).2 he2) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
          (Real.rpow_nonneg hB _))
      have h3 : Real.log (3 + δ⁻¹) ≤ Real.log 4 := by
        refine Real.log_le_log (by positivity) ?_
        have := inv_lt_one_of_one_lt₀ h1; linarith
      have h4 : Real.log 4 ^ (-(S.s - t)) ≤ Real.log (3 + δ⁻¹) ^ (-(S.s - t)) :=
        Real.rpow_le_rpow_of_nonpos hLp h3 (by linarith)
      have h5 : Real.log 4 ^ (S.s - t) * Real.log 4 ^ (-(S.s - t)) = 1 := by
        rw [← Real.rpow_add hl4, add_neg_cancel, Real.rpow_zero]
      calc _ ≤ Bt := h2
        _ = Bt * Real.log 4 ^ (S.s - t) * Real.log 4 ^ (-(S.s - t)) := by rw [mul_assoc, h5, mul_one]
        _ ≤ Bt * Real.log 4 ^ (S.s - t) * Real.log (3 + δ⁻¹) ^ (-(S.s - t)) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hRp

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.trunc_Γ
#print axioms PaperVerify.IM8.Setup.th_unique_full
#print axioms PaperVerify.IM8.Setup.th_upper_full
