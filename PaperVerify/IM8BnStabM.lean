import PaperVerify.IM8BnMOpen
import PaperVerify.IM8BnStabC

/-!
# lem:born-stab, the case `𝒜 = Ṁ_U`

`δ = ‖Ṁ[v]‖_{L²(U)}`, `U ⊆ Γ²∖Δ`: step 1 is `m_holder` (`|Ẇ|² ≤ Cδ^β` on `Γ²`); the rest is as for `Ċ_U`.
-/

open MeasureTheory Metric Set Filter
open scoped Real Topology ENNReal BoundedContinuousFunction

namespace PaperVerify.IM8

namespace Setup
variable (S : Setup)

/-- `δ = ‖Ṁ[q₁−q₂]‖_{L²(U)}`. -/
noncomputable def delM (σ : Measure S.Γ) (U : Set (S.Γ × S.Γ)) (q1 q2 : S.KK) : ℝ :=
  Real.sqrt (∫⁻ x in U, ENNReal.ofReal (S.Mfun q1 q2 x ^ 2) ∂(σ.prod σ)).toReal

variable {S} {σ : Measure S.Γ}

theorem delM_int (hσ : SurfDens σ) (U : Set (S.Γ × S.Γ)) (q1 q2 : S.KK) :
    ∫⁻ x in U, ENNReal.ofReal (S.Mfun q1 q2 x ^ 2) ∂(σ.prod σ) =
      ENNReal.ofReal (S.delM σ U q1 q2 ^ 2) := by
  haveI : IsFiniteMeasure σ := dens_finite S.hΓ hσ
  obtain ⟨Λ, hΛ, hb⟩ := S.WdΓ_bound
  have hne : ∫⁻ x in U, ENNReal.ofReal (S.Mfun q1 q2 x ^ 2) ∂(σ.prod σ) ≠ ⊤ := by
    have hle : ∫⁻ x in U, ENNReal.ofReal (S.Mfun q1 q2 x ^ 2) ∂(σ.prod σ) ≤
        ∫⁻ _ in U, ENNReal.ofReal (Λ ^ 2) ∂(σ.prod σ) := by
      refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
      have h1 : |S.Mfun q1 q2 x| ≤ Λ := by
        unfold Mfun
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_exp]
        have : (-(Complex.I * S.k * (‖(x.1 : E3) - x.2‖ : ℂ))).re = 0 := by simp
        rw [this, Real.exp_zero, one_mul]; exact hb q1 q2 x
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [setLIntegral_const] at hle
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hle
  unfold delM
  rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hne]

/-- **lem:born-stab (`Ṁ_U`)**. -/
theorem born_stab_M (X : S.ExtR) (hσ : SurfDens σ) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {t : ℝ} (ht : 0 ≤ t)
    (hts : t < S.s) :
    ∃ Ct : ℝ, 0 < Ct ∧ ∀ (q1 q2 : S.KK) (U : Set (S.Γ × S.Γ)), MeasurableSet U → U ⊆ OffDiag S.Γ →
      ENNReal.ofReal μ₀ ≤ (σ.prod σ) U →
      (S.delM σ U q1 q2 = 0 → q1 = q2) ∧
      (0 < S.delM σ U q1 q2 → hsN t (fun x => q1.1 x - q2.1 x) ≤
        Ct * Real.log (3 + (S.delM σ U q1 q2)⁻¹) ^ (-(S.s - t))) := by
  obtain ⟨Cp, β, hβ, hp⟩ := m_holder (S := S) (σ := σ) hσ hμ₀
  obtain ⟨C, C1, T1, hC, hC1, hT1, htr⟩ := bn_trunc X
  obtain ⟨B, hB, hBd⟩ := hs_bd S
  have hs0 : 0 < S.s := ht.trans_lt hts
  -- Hölder bound
  have hW : ∀ (q1 q2 : S.KK) (U : Set (S.Γ × S.Γ)), MeasurableSet U → U ⊆ OffDiag S.Γ →
      ENNReal.ofReal μ₀ ≤ (σ.prod σ) U →
      S.delM σ U q1 q2 ≤ 1 → ∀ x ∈ S.Γ, ∀ y ∈ S.Γ,
        ‖S.Wd (q1.1 - q2.1) (embC x) (embC y)‖ ≤ Real.sqrt (max Cp 0) * S.delM σ U q1 q2 ^ (β / 2) := by
    intro q1 q2 U hU hUX hμ h1 x hx y hy
    set δ := S.delM σ U q1 q2
    have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
    let o : S.MObs σ μ₀ := ⟨q1, q2, U, hU, hUX, hμ, δ, hδ0, h1, (delM_int hσ U q1 q2).le⟩
    have h2 := hp o (⟨x, hx⟩, ⟨y, hy⟩)
    have h3 : ‖S.Wd (q1.1 - q2.1) (embC x) (embC y)‖ ^ 2 ≤ max Cp 0 * δ ^ β := by
      have e : S.Hd o.q1 o.q2 (⟨x, hx⟩, ⟨y, hy⟩) = ‖S.Wd (q1.1 - q2.1) (embC x) (embC y)‖ ^ 2 := rfl
      rw [e, abs_of_nonneg (sq_nonneg _)] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ0 _))
    have h4 : Real.sqrt (max Cp 0 * δ ^ β) = Real.sqrt (max Cp 0) * δ ^ (β / 2) := by
      rw [Real.sqrt_mul (le_max_right _ _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hδ0]
      ring_nf
    rw [← h4]
    exact (le_abs_self _).trans (Real.abs_le_sqrt h3)
  obtain ⟨Ct, hCt, hup⟩ := th_upper_cond (C := C) (C1 := C1) (T1 := T1) (θ := β / 2) (s := S.s)
    (Cd := Real.sqrt (max Cp 0)) (Mp := B) (M := B) hC hC1 hT1 (by positivity) hs0 (Real.sqrt_nonneg _)
    hB hB ht hts
  have hfin0 : ∀ q1 q2 : S.KK, hsN 0 (fun x => q1.1 x - q2.1 x) ≤ B := fun q1 q2 => by
    refine (Real.sqrt_le_sqrt (ENNReal.toReal_mono (hBd q1 q2).1 (lintegral_mono fun ξ => ?_))).trans (hBd q1 q2).2
    gcongr
    exact wt_ge ξ
  have hint : ∀ q1 q2 : S.KK, hsN t (fun x => q1.1 x - q2.1 x) ≤
      hsN 0 (fun x => q1.1 x - q2.1 x) ^ (1 - t / S.s) * hsN S.s (fun x => q1.1 x - q2.1 x) ^ (t / S.s) :=
    fun q1 q2 => hsN_interp S.hK ((KsetR_pot S.hK S.hs q1.2).adm.sub S.hK (KsetR_pot S.hK S.hs q2.2).adm) ht hts
      (hBd q1 q2).1
  have he1 : 0 ≤ 1 - t / S.s := by rw [sub_nonneg, div_le_one hs0]; exact hts.le
  have he2 : 0 ≤ t / S.s := div_nonneg ht hs0.le
  set Bt := B ^ (1 - t / S.s) * B ^ (t / S.s)
  have hBt : 0 ≤ Bt := by positivity
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨max Ct (Bt * Real.log 4 ^ (S.s - t)), lt_max_of_lt_left hCt,
    fun q1 q2 U hU hUX hμ => ⟨fun h0 => ?_, fun hδ => ?_⟩⟩
  · -- `δ = 0`
    have hz : ∀ x ∈ S.Γ, ∀ y ∈ S.Γ, ‖S.Wd (q1.1 - q2.1) (embC x) (embC y)‖ ≤ 0 := fun x hx y hy => by
      have := hW q1 q2 U hU hUX hμ (by rw [h0]; norm_num) x hx y hy
      rwa [h0, Real.zero_rpow (by positivity), mul_zero] at this
    have h1 := th_unique_cond (C := C) (T1 := T1) (s := S.s) hs0 (Real.sqrt_nonneg _) fun T hT => by
      have := htr q1 q2 0 le_rfl hz T hT
      rw [mul_zero, zero_add] at this; exact this
    have hadm := (KsetR_pot S.hK S.hs q1.2).adm.sub S.hK (KsetR_pot S.hK S.hs q2.2).adm
    have hfin : nW 0 (fun x => q1.1 x - q2.1 x) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (hBd q1 q2).1 (lintegral_mono fun ξ => ?_)
      gcongr <;> first | exact wt_ge ξ | linarith [S.hs]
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
  · set δ := S.delM σ U q1 q2
    have hLp : 0 < Real.log (3 + δ⁻¹) := Real.log_pos (by have := inv_pos.mpr hδ; linarith)
    have hRp : 0 ≤ Real.log (3 + δ⁻¹) ^ (-(S.s - t)) := (Real.rpow_pos_of_pos hLp _).le
    rcases le_or_gt δ 1 with h1 | h1
    · have hF : 0 ≤ Real.sqrt (max Cp 0) * δ ^ (β / 2) := by positivity
      have h2 := hup δ (hsN 0 fun x => q1.1 x - q2.1 x) (hsN S.s fun x => q1.1 x - q2.1 x)
        (hsN t fun x => q1.1 x - q2.1 x) (Real.sqrt (max Cp 0) * δ ^ (β / 2)) hδ h1 (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _) ((hBd q1 q2).2.trans (by linarith)) (hint q1 q2)
        (htr q1 q2 _ hF (hW q1 q2 U hU hUX hμ h1)) le_rfl (hfin0 q1 q2)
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

#print axioms PaperVerify.IM8.Setup.born_stab_M
