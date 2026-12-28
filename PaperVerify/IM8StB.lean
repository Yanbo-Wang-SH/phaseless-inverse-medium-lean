import PaperVerify.IM8StLowC
import PaperVerify.IM8OmegaDecay
import PaperVerify.IM8TrStep2

/-!
# steerlem, Step 1: upper and lower bounds for `B`

`B_{cj} = Im t_{cj} = Ω_c Re⟨h_c, Ky_j + D_j⟩` (`y_j = Θ_j + i(UB)_j`, see `yt_im`).
* `B_up`: `|B_{cj}| ≤ 4Ω_c`;
* `lin_low`: `x = Ω(d + Xy)`, `y = -ΩXx`, `X` symmetric ⇒ `ΣΩd² ≤ (2+2κ) x·d` (in place of the lower bound from
  `re(Z₀Ω) = Ω^{1/2}(I+M²)^{-1}Ω^{1/2}`);
* **`B_low`**: `|Bh| ≥ exp(-C₀((l₀+1)log(l₀+2) + log n))|h|`, also when the outer potential has operator norm
  `≤ exp(-2C₀(…))`.
-/

open MeasureTheory Metric Set Matrix
open PaperVerify.IM3 PaperVerify.PDE

namespace PaperVerify.IM8

theorem lin_low {ι : Type*} [Fintype ι] {Ω d x y : ι → ℝ} {X : ι → ι → ℝ} {m CW Cx : ℝ} (hΩ : ∀ c, 0 < Ω c) (hΩ1 : ∀ c, Ω c ≤ CW)
    (hX : ∀ c e, |X c e| ≤ Cx) (hXs : ∀ c e, X c e = X e c) (hm : (Fintype.card ι : ℝ) ≤ m)
    (h1 : ∀ c, x c = Ω c * (d c + ∑ e, y e * X c e)) (h2 : ∀ c, y c = -(Ω c * ∑ e, x e * X c e)) :
    ∑ c, Ω c * d c ^ 2 ≤ (2 + 2 * (m ^ 2 * CW ^ 2 * Cx ^ 2)) * ∑ c, x c * d c := by
  obtain ⟨u, hu⟩ : ∃ u : ι → ℝ, ∀ c, u c = ∑ e, x e * X c e := ⟨_, fun _ => rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ι → ℝ, ∀ c, v c = ∑ e, X c e * (Ω e * u e) := ⟨_, fun _ => rfl⟩
  have hd : ∀ c, d c = x c / Ω c + v c := by
    intro c
    have h3 : ∑ e, y e * X c e = -v c := by
      rw [hv, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [h2, ← hu]; ring
    have h4 := h1 c
    rw [h3] at h4
    rw [h4]; have := (hΩ c).ne'; field_simp; ring
  obtain ⟨F, hF⟩ : ∃ F, F = ∑ e, Ω e * u e ^ 2 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ c, x c ^ 2 / Ω c := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := by rw [hF]; exact Finset.sum_nonneg fun e _ => mul_nonneg (hΩ e).le (sq_nonneg _)
  have hA0 : 0 ≤ A := by rw [hA]; exact Finset.sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (hΩ e).le
  have hE : ∑ c, x c * d c = A + F := by
    have h3 : ∑ c, x c * v c = F := by
      simp_rw [hv, Finset.mul_sum]
      rw [Finset.sum_comm, hF]
      refine Finset.sum_congr rfl fun e _ => ?_
      have h4 : u e = ∑ c, x c * X c e := by rw [hu]; exact Finset.sum_congr rfl fun c _ => by rw [hXs]
      calc ∑ c, x c * (X c e * (Ω e * u e)) = (∑ c, x c * X c e) * (Ω e * u e) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ => by ring
        _ = _ := by rw [← h4]; ring
    rw [← h3, hA, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by rw [hd]; ring
  have hm0 : 0 ≤ m := (Nat.cast_nonneg _).trans hm
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
  · simp
  have hCW : 0 ≤ CW := (hΩ i0).le.trans (hΩ1 i0)
  have hCx : 0 ≤ Cx := (abs_nonneg _).trans (hX i0 i0)
  have hv2 : ∀ c, v c ^ 2 ≤ m * (Cx ^ 2 * CW) * F := by
    intro c
    have h3 : v c = ∑ e, (X c e * Real.sqrt (Ω e)) * (Real.sqrt (Ω e) * u e) := by
      rw [hv]; refine Finset.sum_congr rfl fun e _ => ?_
      have := Real.mul_self_sqrt (hΩ e).le
      calc _ = X c e * ((Real.sqrt (Ω e) * Real.sqrt (Ω e)) * u e) := by rw [this]
        _ = _ := by ring
    rw [h3]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    have h4 : ∑ e, (Real.sqrt (Ω e) * u e) ^ 2 = F := by
      rw [hF]; exact Finset.sum_congr rfl fun e _ => by rw [mul_pow, Real.sq_sqrt (hΩ e).le]
    rw [h4]
    refine mul_le_mul_of_nonneg_right ?_ hF0
    refine (Finset.sum_le_card_nsmul _ _ (Cx ^ 2 * CW) fun e _ => ?_).trans ?_
    · rw [mul_pow, Real.sq_sqrt (hΩ e).le, ← sq_abs]
      have := hX c e; have := hΩ1 e; have := (hΩ e).le
      gcongr
    · rw [nsmul_eq_mul, Finset.card_univ]; gcongr
  have hs : ∑ c, Ω c * v c ^ 2 ≤ m ^ 2 * CW ^ 2 * Cx ^ 2 * F := by
    refine (Finset.sum_le_card_nsmul _ _ (CW * (m * (Cx ^ 2 * CW) * F)) fun c _ => ?_).trans ?_
    · exact mul_le_mul (hΩ1 c) (hv2 c) (sq_nonneg _) hCW
    · rw [nsmul_eq_mul, Finset.card_univ]
      calc _ ≤ m * (CW * (m * (Cx ^ 2 * CW) * F)) := by gcongr
        _ = _ := by ring
  have h5 : ∑ c, Ω c * d c ^ 2 ≤ 2 * A + 2 * ∑ c, Ω c * v c ^ 2 := by
    rw [hA, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    have hc := hΩ c
    have e1 : 2 * (x c ^ 2 / Ω c) + 2 * (Ω c * v c ^ 2) - Ω c * d c ^ 2 = Ω c * (x c / Ω c - v c) ^ 2 := by
      rw [hd]; field_simp; ring
    have : 0 ≤ Ω c * (x c / Ω c - v c) ^ 2 := by positivity
    linarith
  rw [hE]
  have h6 : 0 ≤ m ^ 2 * CW ^ 2 * Cx ^ 2 * A := by positivity
  nlinarith

namespace FM
variable {F : FM} {n : ℕ} {K Kb : XR F.R →L[ℂ] XR F.R}

/-- `B`. -/
noncomputable def BB {l0 : ℕ} (K Kb : XR F.R →L[ℂ] XR F.R) : Matrix (WI n) (JJ n l0) ℝ := Matrix.of fun c j => (tc K Kb j c).im

theorem Om_pos (l : ℕ) : 0 < F.Om l := mul_pos F.hk (alSq_pos l F.hk F.hR F.hkR)

theorem B_up (hK : F.CG * ‖K‖ ≤ 1 / 2) (hKb : F.CG * ‖Kb‖ ≤ 1 / 2) {l0 : ℕ} (c : WI n) (j : JJ n l0) :
    |BB K Kb c j| ≤ 4 * F.Om c.1 := by
  have h := (Complex.abs_im_le_norm (tc K Kb j c)).trans (tc_norm hK hKb j c)
  rwa [abs_of_pos (F.Om_pos c.1)] at h

theorem h_hb (c a : WI n) : pair (muR F.R) (F.h n c) (F.hb' n a) =
    if c = a then ((Real.sqrt (alSq c.1 F.k F.b) / Real.sqrt (alSq c.1 F.k F.R) : ℝ) : ℂ) else 0 := by
  have h1 : pair (muR F.R) (F.h n c) (F.hb' n a) =
      ((Real.sqrt (alSq c.1 F.k F.b) / Real.sqrt (alSq c.1 F.k F.R) : ℝ) : ℂ) * pair (muR F.R) (F.hb' n c) (F.hb' n a) := by
    rw [pair_apply, pair_apply, ← integral_const_mul]
    refine integral_congr_ae ?_
    have hs : Real.sqrt (alSq c.1 F.k F.b) ≠ 0 := (Real.sqrt_pos.mpr (alSq_pos c.1 F.hk F.hb F.hkb)).ne'
    filter_upwards [F.h_ae n c, hv_ae F.k F.b F.R c, hv_supB F.k F.b F.R a] with w h1 h2 h3
    have h2' : (F.hb' n c : E3 → ℂ) w = (hfun F.k F.b c w : ℂ) := h2
    have h3' : w ∉ ball (0 : E3) F.b → (F.hb' n a : E3 → ℂ) w = 0 := h3
    by_cases hw : w ∈ ball (0 : E3) F.b
    · rw [h1, h2', hfun, indicator_of_mem hw, hx, ← mul_assoc]
      congr 1
      rw [← Complex.ofReal_mul]; congr 1
      field_simp
    · rw [h3' hw]; simp
  rw [h1, hb_pair]; split_ifs <;> simp

set_option maxHeartbeats 3000000 in
theorem X_symm (hKb : KB F Kb) (c e : WI n) : pair (muR F.R) (F.h n c) (Kb (F.Uc n Kb e)) = pair (muR F.R) (F.h n e) (Kb (F.Uc n Kb c)) := by
  have h : ∀ c, F.h n c = F.Uc n Kb c - Vre F.k F.R (Kb (F.Uc n Kb c)) := fun c => by
    rw [eq_sub_iff_add_eq]; exact (Uc_eq hKb.half c).symm
  have a1 : pair (muR F.R) (F.Uc n Kb c) (Kb (F.Uc n Kb e)) = pair (muR F.R) (F.Uc n Kb e) (Kb (F.Uc n Kb c)) := by
    rw [← hKb.symm, pair_symm]
  have a2 : pair (muR F.R) (Vre F.k F.R (Kb (F.Uc n Kb c))) (Kb (F.Uc n Kb e)) = pair (muR F.R) (Vre F.k F.R (Kb (F.Uc n Kb e))) (Kb (F.Uc n Kb c)) := by
    rw [Vre_symm, pair_symm]
  rw [h c, h e, map_sub, map_sub, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, a1, a2]

/-- Lower bound for `B` at zero outer potential (before inserting numerical values). -/
theorem B0_low (hKb : KB F Kb) {l0 : ℕ} {m Ωs rs : ℝ} (hm : (Fintype.card (WI n) : ℝ) ≤ m) (hΩs : 0 ≤ Ωs) (hrs : 0 ≤ rs)
    (h1 : ∀ j : JJ n l0, Ωs ≤ F.Om j.1.1) (h2 : ∀ j : JJ n l0, rs ≤ alSq j.1.1 F.k F.b / alSq j.1.1 F.k F.R) (h : JJ n l0 → ℝ) :
    Ωs * rs * nm h ≤ (2 + 2 * (m ^ 2 * F.CW ^ 2 * (2 * F.CG)⁻¹ ^ 2)) * nm (BB Kb Kb *ᵥ h) := by
  obtain ⟨r, hr⟩ : ∃ r : WI n → ℝ, ∀ c, r c = Real.sqrt (alSq c.1 F.k F.b) / Real.sqrt (alSq c.1 F.k F.R) := ⟨_, fun _ => rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : WI n → WI n → ℝ, ∀ c e, X c e = (pair (muR F.R) (F.h n c) (Kb (F.Uc n Kb e))).re := ⟨_, fun _ _ => rfl⟩
  have hXr : ∀ c e, pair (muR F.R) (F.h n c) (Kb (F.Uc n Kb e)) = (X c e : ℂ) := fun c e => by
    have h1 : star (Kb (F.Uc n Kb e)) = Kb (F.Uc n Kb e) := by rw [← hKb.real, Uc_star hKb.half hKb.real]
    rw [hX]; exact (pair_real (f := F.h n c) (by exact hv_star _ _ _ c) h1).symm
  have hXb : ∀ c e, |X c e| ≤ (2 * F.CG)⁻¹ := by
    intro c e
    rw [hX]
    refine (Complex.abs_re_le_norm _).trans ((pair_le _ _ _).trans ?_)
    have a1 : ‖F.h n c‖ = 1 := (F.h_on n).1 c
    rw [a1, one_mul]
    calc ‖Kb (F.Uc n Kb e)‖ ≤ ‖Kb‖ * ‖F.Uc n Kb e‖ := Kb.le_opNorm _
      _ ≤ (4 * F.CG)⁻¹ * 2 := by exact mul_le_mul (Kb_le hKb) (Uc_norm hKb.half e) (norm_nonneg _) (inv_nonneg.mpr (by have := F.CG_pos; linarith))
      _ = _ := by have := F.CG_pos; field_simp; norm_num
  have ht : ∀ (j : JJ n l0) c, tc Kb Kb j c = Complex.I * F.Om c.1 * ((if c = j.1 then (r c : ℂ) else 0) + ∑ e, tc Kb Kb j e * X c e) := by
    intro j c
    conv_lhs => rw [tc]
    rw [src0 hKb, iO, hp, map_add, map_sum, h_hb]
    simp_rw [map_smul, smul_eq_mul, hXr, hr]
  obtain ⟨T, hT⟩ : ∃ T : WI n → ℂ, ∀ c, T c = ∑ j, (h j : ℂ) * tc Kb Kb j c := ⟨_, fun _ => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : WI n → ℝ, ∀ c, d c = ∑ j : JJ n l0, h j * (if c = j.1 then r c else 0) := ⟨_, fun _ => rfl⟩
  have hTe : ∀ c, T c = Complex.I * F.Om c.1 * ((d c : ℂ) + ∑ e, T e * X c e) := by
    intro c
    have e1 : ∑ e, T e * (X c e : ℂ) = ∑ j, (h j : ℂ) * ∑ e, tc Kb Kb j e * X c e := by
      simp_rw [hT, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have e2 : (d c : ℂ) = ∑ j : JJ n l0, (h j : ℂ) * (if c = j.1 then (r c : ℂ) else 0) := by
      rw [hd, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> simp
    rw [e1, e2, ← Finset.sum_add_distrib, Finset.mul_sum, hT]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [ht j c]
    ring
  have hB : ∀ c, (BB Kb Kb *ᵥ h) c = (T c).im := by
    intro c
    rw [mulVec, dotProduct, hT, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.im_ofReal_mul, mul_comm]; rfl
  have hsre : ∀ c, (∑ e, T e * (X c e : ℂ)).re = ∑ e, (T e).re * X c e := fun c => by
    rw [Complex.re_sum]; exact Finset.sum_congr rfl fun e _ => Complex.re_mul_ofReal _ _
  have hsim : ∀ c, (∑ e, T e * (X c e : ℂ)).im = ∑ e, (T e).im * X c e := fun c => by
    rw [Complex.im_sum]; exact Finset.sum_congr rfl fun e _ => Complex.im_mul_ofReal _ _
  have key := lin_low (Ω := fun c : WI n => F.Om c.1) (d := d) (x := fun c => (T c).im) (y := fun c => (T c).re) (X := X) (m := m) (CW := F.CW)
    (Cx := (2 * F.CG)⁻¹) (fun c => F.Om_pos _) (fun c => (le_abs_self _).trans (F.Om_abs _)) hXb
    (fun c e => by rw [hX, hX, X_symm hKb]) hm
    (fun c => by
      have e := congrArg Complex.im (hTe c)
      rw [mul_assoc, Complex.I_mul_im, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, hsre] at e
      exact e)
    (fun c => by
      have e := congrArg Complex.re (hTe c)
      rw [mul_assoc, Complex.I_mul_re, Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im, zero_add, hsim] at e
      exact e)
  -- bound for d
  have hdj : ∀ j : JJ n l0, d j.1 = h j * r j.1 := by
    intro j
    rw [hd, Finset.sum_eq_single j (fun i _ hi => by rw [ite_eq_right (fun e => hi (Subtype.ext e.symm)), mul_zero]) (by simp)]
    rw [ite_eq_left rfl]
  have hdn : ∀ c : WI n, ¬ (c.1 : ℕ) ≤ l0 → d c = 0 := by
    intro c hc
    rw [hd]; refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right (fun e => hc (by rw [e]; exact j.2)), mul_zero]
  have hsub : ∀ f : WI n → ℝ, (∀ c, ¬ (c.1 : ℕ) ≤ l0 → f c = 0) → ∑ c, f c = ∑ j : JJ n l0, f j.1 := by
    intro f hf
    rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun c : WI n => (c.1 : ℕ) ≤ l0) (fun c _ hc => by
      by_contra h'; exact hc (hf c h'))]
    exact Finset.sum_subtype _ (by simp) f
  have hal : ∀ c : WI n, 0 < alSq c.1 F.k F.R := fun c => alSq_pos _ F.hk F.hR F.hkR
  have hr2 : ∀ c, r c ^ 2 = alSq c.1 F.k F.b / alSq c.1 F.k F.R := fun c => by
    rw [hr, div_pow, Real.sq_sqrt (alSq_pos _ F.hk F.hb F.hkb).le, Real.sq_sqrt (hal c).le]
  have hr1 : ∀ c, |r c| ≤ 1 := by
    intro c
    have a1 := h_hb (F := F) c c
    rw [ite_eq_left rfl, ← hr] at a1
    have a2 := pair_le F.R (F.h n c) (F.hb' n c)
    rw [a1, Complex.norm_real, show ‖F.h n c‖ = 1 from (F.h_on n).1 c, show ‖F.hb' n c‖ = 1 from (F.hb_on n).1 c, one_mul] at a2
    exact a2
  have k1 : Ωs * rs * (nm h) ^ 2 ≤ ∑ c : WI n, F.Om c.1 * d c ^ 2 := by
    rw [hsub _ (fun c hc => by rw [hdn c hc]; ring), nm_sq, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hdj, mul_pow, hr2]
    have a1 := h1 j; have a2 := h2 j
    have a3 := (F.Om_pos (j.1.1 : ℕ)).le
    calc Ωs * rs * (h j * h j) ≤ F.Om j.1.1 * (alSq j.1.1 F.k F.b / alSq j.1.1 F.k F.R) * (h j * h j) := by
          have := mul_self_nonneg (h j); gcongr
      _ = _ := by ring
  have k2 : nm d ≤ nm h := by
    refine le_of_sq_le_sq ?_ (nm_nonneg _)
    rw [nm_sq, nm_sq, dotProduct, dotProduct, hsub _ (fun c hc => by rw [hdn c hc]; ring)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hdj]
    have := sq_le_one_iff_abs_le_one (r j.1) |>.mpr (hr1 j.1)
    nlinarith [mul_self_nonneg (h j)]
  have k3 : ∑ c, (T c).im * d c ≤ nm (BB Kb Kb *ᵥ h) * nm h := by
    have a1 := (le_abs_self _).trans (dot_le (BB Kb Kb *ᵥ h) d)
    have a2 : (BB Kb Kb *ᵥ h) ⬝ᵥ d = ∑ c, (T c).im * d c := Finset.sum_congr rfl fun c _ => by rw [hB]
    rw [← a2]
    exact a1.trans (mul_le_mul_of_nonneg_left k2 (nm_nonneg _))
  have hcoef : 0 ≤ 2 + 2 * (m ^ 2 * F.CW ^ 2 * (2 * F.CG)⁻¹ ^ 2) := by positivity
  have k4 := k1.trans (key.trans (mul_le_mul_of_nonneg_left k3 hcoef))
  rcases (nm_nonneg h).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact mul_nonneg hcoef (nm_nonneg _)
  · refine le_of_mul_le_mul_right ?_ h0
    calc _ = Ωs * rs * nm h ^ 2 := by ring
      _ ≤ _ := k4
      _ = _ := by ring

/-- Perturbation caused by the outer potential. -/
theorem B_pert (hK : F.CG * ‖K‖ ≤ 1 / 2) (hKb : KB F Kb) {l0 : ℕ} (c : WI n) (j : JJ n l0) :
    |BB K Kb c j - BB Kb Kb c j| ≤ 8 * F.CG * F.CW * ‖K - Kb‖ := by
  have hCG := F.CG_nonneg
  obtain ⟨e, he⟩ : ∃ e, e = F.yc n K Kb j - F.yc n Kb Kb j := ⟨_, rfl⟩
  have h1 : e = F.Gn n ((K - Kb) (F.yc n K Kb j)) + ((F.Gn n).comp Kb) e := by
    have a1 := yc_eq (n := n) (Kb := Kb) hK j
    have a2 := yc_eq (n := n) (Kb := Kb) hKb.half j
    calc e = F.Gn n (K (F.yc n K Kb j) + F.Dj n Kb j) - F.Gn n (Kb (F.yc n Kb Kb j) + F.Dj n Kb j) := by rw [← a1, ← a2]; exact he
      _ = _ := by
        rw [ContinuousLinearMap.comp_apply, ← map_sub, ← map_add, he]
        congr 1
        rw [ContinuousLinearMap.sub_apply, map_sub]; abel
  have hy := yc_norm (n := n) hK hKb.half j
  have h2 : ‖(K - Kb) (F.yc n K Kb j)‖ ≤ ‖K - Kb‖ * (4 * F.CG) := ((K - Kb).le_opNorm _).trans (by gcongr)
  have h3 : ‖e‖ ≤ 2 * (F.CG * (‖K - Kb‖ * (4 * F.CG))) := by
    have a1 := (ivO_spec (GK_half (n := n) hKb.half)).2.2 (F.Gn n ((K - Kb) (F.yc n K Kb j)))
    rw [← ivO_uniq (GK_half hKb.half) h1] at a1
    refine a1.trans ?_
    have a2 := (F.Gn n).le_of_opNorm_le (F.Gn_norm n) ((K - Kb) (F.yc n K Kb j))
    gcongr; exact a2.trans (by gcongr)
  have h4 : ‖Kb e‖ ≤ ‖K - Kb‖ * (2 * F.CG) := by
    calc ‖Kb e‖ ≤ ‖Kb‖ * ‖e‖ := Kb.le_opNorm _
      _ ≤ ‖Kb‖ * (2 * (F.CG * (‖K - Kb‖ * (4 * F.CG)))) := by gcongr
      _ = (F.CG * ‖Kb‖) * (8 * F.CG * ‖K - Kb‖) := by ring
      _ ≤ 1 / 4 * (8 * F.CG * ‖K - Kb‖) := by have := hKb.small; gcongr
      _ = _ := by ring
  have h5 : tc K Kb j c - tc Kb Kb j c = F.iO n c * F.hp n c ((K - Kb) (F.yc n K Kb j) + Kb e) := by
    rw [tc, tc, ← mul_sub, ← map_sub, he]
    congr 2
    rw [ContinuousLinearMap.sub_apply, map_sub]; abel
  have h6 : BB K Kb c j - BB Kb Kb c j = (tc K Kb j c - tc Kb Kb j c).im := rfl
  rw [h6, h5]
  refine (Complex.abs_im_le_norm _).trans ?_
  have h7 : ‖F.iO n c‖ ≤ F.CW := by
    rw [iO, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]; exact F.Om_abs _
  rw [norm_mul]
  calc _ ≤ F.CW * ‖(K - Kb) (F.yc n K Kb j) + Kb e‖ := mul_le_mul h7 (F.hp_le n c _) (norm_nonneg _) F.CW_nonneg
    _ ≤ F.CW * (‖K - Kb‖ * (4 * F.CG) + ‖K - Kb‖ * (2 * F.CG)) := by have := F.CW_nonneg; gcongr; exact (norm_add_le _ _).trans (add_le_add h2 h4)
    _ ≤ _ := by
        have : 0 ≤ F.CW * (‖K - Kb‖ * F.CG) := by have := F.CW_nonneg; positivity
        linarith

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.lin_low
#print axioms PaperVerify.IM8.FM.B0_low
#print axioms PaperVerify.IM8.FM.B_pert
