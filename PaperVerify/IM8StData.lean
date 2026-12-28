import PaperVerify.IM8StExp
import PaperVerify.IM8StPack
import PaperVerify.IM8StB2

/-!
# steerlem, Step 4: uniform notation and bounds for the family of fields `[U, Θ+iUB]`

Index `i ∈ WI n ⊕ JJ n l₀`. `phf K i` is the pointwise complex field (`U_a` or `y_j`), `TT = Re phf`.
* `phf_bd`, `rh_bd`: polynomial bounds in the ball; **`pk_fm`**: the `Pk` at zero exterior potential;
  **`phf_expand`**: the first-order expansion identity; `Ck_bd`: `∫|Re Φ(z-·)|`.
-/

open MeasureTheory Metric Set

namespace PaperVerify.IM8
namespace FM
variable (F : FM) (n : ℕ) {l0 : ℕ}

noncomputable def om : WI n ⊕ JJ n l0 → WI n → ℂ := Sum.elim (fun _ _ => 0) fun _ => F.iO n
noncomputable def ss : WI n ⊕ JJ n l0 → WI n → ℂ := Sum.elim (fun a => Pi.single a 1) fun _ => 0
noncomputable def dd (Kb : XR F.R →L[ℂ] XR F.R) : WI n ⊕ JJ n l0 → XR F.R := Sum.elim (fun _ => 0) fun j => F.Dj n Kb j
noncomputable def fv (K Kb : XR F.R →L[ℂ] XR F.R) : WI n ⊕ JJ n l0 → XR F.R := Sum.elim (fun a => F.Uc n K a) fun j => F.yc n K Kb j
noncomputable def phf (K Kb : XR F.R →L[ℂ] XR F.R) (i : WI n ⊕ JJ n l0) (z : E3) : ℂ := F.fld n (F.om n i) (FM.ss n i) (K (F.fv n K Kb i) + F.dd n Kb i) z
/-- `T_ω = K_b(I - G_ωK_b)^{-1}`. -/
noncomputable def Tw (Kb : XR F.R →L[ℂ] XR F.R) (ω : WI n → ℂ) : XR F.R →L[ℂ] XR F.R := Kb.comp (ivO ((F.Gw n ω).comp Kb))
noncomputable def rh (Kb : XR F.R →L[ℂ] XR F.R) (i : WI n ⊕ JJ n l0) (z w : E3) : ℂ := F.rho n (F.om n i) (F.Tw n Kb (F.om n i)) z w

variable {F n} {K Kb : XR F.R →L[ℂ] XR F.R}

theorem TT_phf (z : E3) (i : WI n ⊕ JJ n l0) : F.TT n K Kb z i = (F.phf n K Kb i z).re := by
  cases i with
  | inl a => simp only [TT, phf, Sum.elim_inl, om, ss, fv, dd, Ut, add_zero]
  | inr j => simp only [TT, phf, Sum.elim_inr, om, ss, fv, dd, yt]

theorem om_le (i : WI n ⊕ JJ n l0) (a : WI n) : ‖F.om n i a‖ ≤ F.CW := by
  cases i with
  | inl b => simp only [om, Sum.elim_inl, norm_zero]; exact F.CW_nonneg
  | inr j => simp only [om, Sum.elim_inr, iO, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]; exact F.Om_abs _

theorem Gom_le (i : WI n ⊕ JJ n l0) : ‖F.Gw n (F.om n i)‖ ≤ F.CG := by
  cases i with
  | inl b => simp only [om, Sum.elim_inl]; rw [← F.V_eq n]; exact F.V_le_CG
  | inr j =>
      simp only [om, Sum.elim_inr]
      have h : F.Gw n (F.iO n) = F.Gn n := (F.Gn_eq n).symm
      rw [h]; exact F.Gn_norm n

theorem GomK_half (hK : F.CG * ‖K‖ ≤ 1 / 2) (i : WI n ⊕ JJ n l0) : ‖(F.Gw n (F.om n i)).comp K‖ ≤ 1 / 2 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_right (Gom_le i) (norm_nonneg _)).trans hK)

theorem ss_sum (i : WI n ⊕ JJ n l0) : ∑ a, ‖FM.ss n i a‖ ≤ 1 := by
  classical
  cases i with
  | inl b =>
      simp only [ss, Sum.elim_inl]
      rw [Finset.sum_eq_single b (fun c _ hc => by rw [Pi.single_eq_of_ne hc, norm_zero]) (by simp), Pi.single_eq_same, norm_one]
  | inr j => simp [ss]

/-- `G_c = 4 + C_G^{-1}`. -/
noncomputable def Gc (F : FM) : ℝ := 4 + F.CG⁻¹

theorem K_le (hK : F.CG * ‖K‖ ≤ 1 / 2) : ‖K‖ ≤ (2 * F.CG)⁻¹ := by
  have h1 := F.CG_pos
  rw [← one_div, le_div_iff₀ (by positivity)]; linarith

theorem gg_le (hK : F.CG * ‖K‖ ≤ 1 / 2) (hKb : F.CG * ‖Kb‖ ≤ 1 / 2) (i : WI n ⊕ JJ n l0) : ‖K (F.fv n K Kb i) + F.dd n Kb i‖ ≤ F.Gc := by
  have h1 := F.CG_pos
  have h2 : 0 < F.CG⁻¹ := inv_pos.mpr h1
  cases i with
  | inl a =>
      simp only [fv, dd, Sum.elim_inl, add_zero]
      calc ‖K (F.Uc n K a)‖ ≤ ‖K‖ * ‖F.Uc n K a‖ := K.le_opNorm _
        _ ≤ (2 * F.CG)⁻¹ * 2 := by have := K_le hK; have := Uc_norm hK a; gcongr
        _ = F.CG⁻¹ := by field_simp
        _ ≤ _ := by unfold Gc; linarith
  | inr j =>
      simp only [fv, dd, Sum.elim_inr]
      refine (src_norm hK hKb j).trans ?_
      unfold Gc; linarith

theorem fv_eq (hK : F.CG * ‖K‖ ≤ 1 / 2) (i : WI n ⊕ JJ n l0) :
    F.fv n K Kb i = ∑ c, FM.ss n i c • F.h n c + F.Gw n (F.om n i) (K (F.fv n K Kb i) + F.dd n Kb i) := by
  cases i with
  | inl a => simp only [fv, dd, om, ss, Sum.elim_inl, add_zero]; exact Uc_eqG hK a
  | inr j => simp only [fv, dd, om, ss, Sum.elim_inr]; exact yc_eqG hK j

theorem dd_supB (hKb : KB F Kb) (i : WI n ⊕ JJ n l0) : SupB F.b F.R (F.dd n Kb i) := by
  cases i with
  | inl a => simp only [dd, Sum.elim_inl]; exact SupB.zero
  | inr j => simp only [dd, Sum.elim_inr]; exact Dj_supB hKb j

set_option maxHeartbeats 800000 in
theorem Tw_symm (hKb : KB F Kb) (i : WI n ⊕ JJ n l0) (f g : XR F.R) :
    pair (muR F.R) (F.Tw n Kb (F.om n i) f) g = pair (muR F.R) f (F.Tw n Kb (F.om n i) g) :=
  T_symm hKb.symm (ivO_spec (GomK_half hKb.half i)).1 f g

theorem Tw_norm (hKb : KB F Kb) (i : WI n ⊕ JJ n l0) (f : XR F.R) : ‖F.Tw n Kb (F.om n i) f‖ ≤ (2 * F.CG)⁻¹ * ‖f‖ := by
  have h1 := F.CG_pos
  calc ‖F.Tw n Kb (F.om n i) f‖ ≤ ‖Kb‖ * ‖ivO ((F.Gw n (F.om n i)).comp Kb) f‖ := Kb.le_opNorm _
    _ ≤ (4 * F.CG)⁻¹ * (2 * ‖f‖) := by exact mul_le_mul (Kb_le hKb) ((ivO_spec (GomK_half hKb.half i)).2.2 f) (norm_nonneg _) (inv_nonneg.mpr (by have := F.CG_pos; linarith))
    _ = _ := by field_simp; norm_num

/-- **First-order expansion identity**. -/
theorem phf_expand (hKb : KB F Kb) (hK : F.CG * ‖K‖ ≤ 1 / 2) {q : E3 → ℝ}
    (hMq : ∀ f, ((K - Kb) f : E3 → ℂ) =ᵐ[muR F.R] fun x => (q x : ℂ) * (f : E3 → ℂ) x) (i : WI n ⊕ JJ n l0) (z : E3) :
    F.phf n K Kb i z - F.phf n Kb Kb i z = ∫ w, (Kre F.k (z, w) + F.rh n Kb i z w) * ((q w : ℂ) * F.phf n K Kb i w) ∂(muR F.R) := by
  have e : ∀ f, K f = Kb f + (K - Kb) f := fun f => by rw [ContinuousLinearMap.sub_apply]; abel
  have hS := ivO_spec (GomK_half (n := n) hKb.half i)
  have h1 := fv_eq (Kb := Kb) hK i
  have h0 := fv_eq (Kb := Kb) hKb.half i
  rw [e (F.fv n K Kb i)] at h1
  have := fld_expand (s := FM.ss n i) hKb.symm hMq hS.1 hS.2.1 h1 h0 z
  simp only [phf]
  rw [e (F.fv n K Kb i)]
  exact this

theorem card_WI {n : ℕ} (hn : 1 ≤ n) : (Fintype.card (WI n) : ℝ) ≤ 16 * (n : ℝ) ^ 4 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : (Fintype.card (WI n) : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := by exact_mod_cast WI_card n
  calc _ ≤ ((n : ℝ) + 1) ^ 4 := this
    _ ≤ (2 * (n : ℝ)) ^ 4 := by gcongr; linarith
    _ = _ := by ring

/-- Polynomial bounds in the ball and extensions on the annulus, with uniform constants. -/
theorem all_bds (F : FM) (hbR : F.b ≤ F.R / 100) : ∃ (C δ : ℝ), 1 ≤ C ∧ 0 < δ ∧ δ ≤ F.R / 200 ∧ ∀ (n l0 : ℕ), 1 ≤ n → ∀ Kb : XR F.R →L[ℂ] XR F.R, KB F Kb →
    (∀ K : XR F.R →L[ℂ] XR F.R, F.CG * ‖K‖ ≤ 1 / 2 → ∀ (i : WI n ⊕ JJ n l0) (z : E3), z ≠ 0 → ‖z‖ ≤ F.R → ‖F.phf n K Kb i z‖ ≤ C * (n : ℝ) ^ 12) ∧
    (∀ (i : WI n ⊕ JJ n l0) (z w : E3), z ≠ 0 → ‖z‖ ≤ F.R → w ≠ 0 → ‖w‖ ≤ F.R → ‖F.rh n Kb i z w‖ ≤ C * (n : ℝ) ^ 12) ∧
    Pk (Sc F.R) δ (135 * n / F.R) (C * (n : ℝ) ^ 12) (fun i z => F.TT n (l0 := l0) Kb Kb z i) (F.phf n Kb Kb) (F.rh n Kb) := by
  obtain ⟨C1, hC1, H1⟩ := F.poly_bds
  obtain ⟨δ, C2, hδ, hδR, hC2, H2⟩ := F.fld_hext hbR
  have hCG := F.CG_pos
  have hCW := F.CW_nonneg
  have hGc : 0 < F.Gc := by unfold Gc; positivity
  have hcR : 0 ≤ cRR F.R := Real.sqrt_nonneg _
  -- annulus
  obtain ⟨C3, hC3⟩ : ∃ C3, C3 = 4 * cRR F.R * (1 + 16 * F.CW) + C2 := ⟨_, rfl⟩
  have hC30 : 0 ≤ C3 := by rw [hC3]; positivity
  obtain ⟨Sr, hSr⟩ : ∃ Sr, Sr = 16 * F.CW * C1 + (2 * F.CG)⁻¹ * C1 := ⟨_, rfl⟩
  have hSr0 : 0 ≤ Sr := by rw [hSr]; positivity
  refine ⟨(1 + F.Gc + Sr) * (C1 + C3), δ, ?_, hδ, hδR, fun n l0 hn Kb hKb => ?_⟩
  · have a1 : 1 ≤ 1 + F.Gc + Sr := by linarith
    have a2 : 1 ≤ C1 + C3 := by linarith
    exact one_le_mul_of_one_le_of_one_le a1 a2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcard := card_WI hn
  have hn6 : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ hn1
  have hn612 : (n : ℝ) ^ 6 ≤ (n : ℝ) ^ 12 := pow_le_pow_right₀ hn1 (by norm_num)
  have hgh : ∀ (ω s : WI n → ℂ) (g : XR F.R) (S0 G0 : ℝ), (∀ a, ‖ω a‖ ≤ F.CW) → ∑ a, ‖s a‖ ≤ S0 → ‖g‖ ≤ G0 → SupB F.b F.R g →
      ∃ E, HExt (Sc F.R) δ (135 * n / F.R) ((S0 + G0) * (C3 * (n : ℝ) ^ 6)) (F.fld n ω s g) E := by
    intro ω s g S0 G0 hω hs hg hsup
    have hG0 : 0 ≤ G0 := (norm_nonneg _).trans hg
    have hS0 : 0 ≤ S0 := (Finset.sum_nonneg fun a _ => norm_nonneg _).trans hs
    refine ⟨_, (H2 n ω s g hsup).1.mono (by have := norm_nonneg g; positivity) ?_ le_rfl⟩
    have a1 : ∑ a, ‖F.cf n ω s g a‖ ≤ S0 + 16 * (n : ℝ) ^ 4 * (F.CW * G0) := by
      calc _ ≤ ∑ a, (‖s a‖ + F.CW * G0) := Finset.sum_le_sum fun a _ => (norm_add_le _ _).trans (add_le_add le_rfl (by
              rw [norm_mul]; exact mul_le_mul (hω a) ((F.hp_le n a g).trans hg) (norm_nonneg _) hCW))
        _ = ∑ a, ‖s a‖ + (Fintype.card (WI n) : ℝ) * (F.CW * G0) := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        _ ≤ _ := by gcongr
    have a2 : cRR F.R * ((n : ℝ) + 1) ^ 2 ≤ 4 * cRR F.R * (n : ℝ) ^ 2 := by
      calc _ ≤ cRR F.R * (2 * (n : ℝ)) ^ 2 := by gcongr; linarith
        _ = _ := by ring
    have a3 : S0 + 16 * (n : ℝ) ^ 4 * (F.CW * G0) ≤ (S0 + G0) * (1 + 16 * F.CW) * (n : ℝ) ^ 4 := by
      have h4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn1
      have h5 : S0 ≤ S0 * (n : ℝ) ^ 4 := le_mul_of_one_le_right hS0 h4
      have h6 : 0 ≤ (G0 + 16 * F.CW * S0) * (n : ℝ) ^ 4 := by positivity
      have e : (S0 + G0) * (1 + 16 * F.CW) * (n : ℝ) ^ 4 = S0 * (n : ℝ) ^ 4 + 16 * (n : ℝ) ^ 4 * (F.CW * G0) + (G0 + 16 * F.CW * S0) * (n : ℝ) ^ 4 := by ring
      rw [e]; linarith
    calc _ ≤ ((S0 + G0) * (1 + 16 * F.CW) * (n : ℝ) ^ 4) * (4 * cRR F.R * (n : ℝ) ^ 2) + C2 * (S0 + G0) * (n : ℝ) ^ 6 := by
          refine add_le_add (mul_le_mul (a1.trans a3) a2 (by positivity) (by positivity)) ?_
          calc C2 * ‖g‖ ≤ C2 * (S0 + G0) * 1 := by rw [mul_one]; gcongr; linarith
            _ ≤ _ := by gcongr
      _ = _ := by rw [hC3]; ring
  have hsr : ∀ (i : WI n ⊕ JJ n l0) (z : E3), z ≠ 0 → ‖z‖ ≤ F.R → ∑ a, ‖F.om n i a * (hx F.k F.R a z : ℂ)‖ ≤ 16 * F.CW * C1 * (n : ℝ) ^ 6 := by
    intro i z hz hzR
    refine (Finset.sum_le_card_nsmul _ _ (F.CW * (C1 * (n : ℝ) ^ 2)) fun a _ => ?_).trans ?_
    · rw [norm_mul, Complex.norm_real]; exact mul_le_mul (om_le i a) ((H1 n hn z hz hzR).1 a) (norm_nonneg _) hCW
    · rw [nsmul_eq_mul, Finset.card_univ]
      calc _ ≤ 16 * (n : ℝ) ^ 4 * (F.CW * (C1 * (n : ℝ) ^ 2)) := by gcongr
        _ = _ := by ring
  have hgr : ∀ (i : WI n ⊕ JJ n l0) (z : E3), z ≠ 0 → ‖z‖ ≤ F.R → ‖F.Tw n Kb (F.om n i) (F.gz n (F.om n i) z)‖ ≤ (2 * F.CG)⁻¹ * C1 * (n : ℝ) ^ 6 := by
    intro i z hz hzR
    refine (Tw_norm hKb i _).trans ?_
    have := (H1 n hn z hz hzR).2 (F.om n i) (om_le i)
    calc _ ≤ (2 * F.CG)⁻¹ * (C1 * (n : ℝ) ^ 6) := by gcongr
      _ = _ := by ring
  have hSe : 16 * F.CW * C1 * (n : ℝ) ^ 6 + (2 * F.CG)⁻¹ * C1 * (n : ℝ) ^ 6 = Sr * (n : ℝ) ^ 6 := by rw [hSr]; ring
  have hCC : ∀ X, X ≤ C1 + C3 → 0 ≤ X → (1 + F.Gc) * (X * (n : ℝ) ^ 6) ≤ (1 + F.Gc + Sr) * (C1 + C3) * (n : ℝ) ^ 12 := by
    intro X hX hX0
    have hGc0 : 0 ≤ F.Gc := by have := F.CG_pos; unfold FM.Gc; positivity
    have a1 : (1 + F.Gc) * X ≤ (1 + F.Gc + Sr) * (C1 + C3) := mul_le_mul (by linarith) hX hX0 (by linarith)
    have a2 : (n : ℝ) ^ 6 ≤ (n : ℝ) ^ 12 := pow_le_pow_right₀ hn1 (by norm_num)
    have a3 : 0 ≤ (1 + F.Gc + Sr) * (C1 + C3) := le_trans (by positivity) a1
    calc _ = (1 + F.Gc) * X * (n : ℝ) ^ 6 := by ring
      _ ≤ (1 + F.Gc + Sr) * (C1 + C3) * (n : ℝ) ^ 6 := by gcongr
      _ ≤ _ := by gcongr
  have hCC' : ∀ X, X ≤ C1 + C3 → 0 ≤ X → (Sr * (n : ℝ) ^ 6) * (X * (n : ℝ) ^ 6) ≤ (1 + F.Gc + Sr) * (C1 + C3) * (n : ℝ) ^ 12 := by
    intro X hX hX0
    calc _ = Sr * X * (n : ℝ) ^ 12 := by ring
      _ ≤ _ := by gcongr; linarith
  have b1 : ∀ K : XR F.R →L[ℂ] XR F.R, F.CG * ‖K‖ ≤ 1 / 2 → ∀ (i : WI n ⊕ JJ n l0) (z : E3), z ≠ 0 → ‖z‖ ≤ F.R →
      ‖F.phf n K Kb i z‖ ≤ (1 + F.Gc + Sr) * (C1 + C3) * (n : ℝ) ^ 12 := by
    intro K hK i z hz hzR
    obtain ⟨a1, a2⟩ := H1 n hn z hz hzR
    exact (F.fld_bd hC1 hn a1 (a2 _ (om_le i)) (ss_sum i) (gg_le hK hKb.half i)).trans (hCC C1 (by linarith) (by linarith))
  have hz0 : ∀ z ∈ Sc F.R, z ≠ 0 := fun z hz h => by have := hz.1; rw [h, norm_zero] at this; have := F.hR; linarith
  have h01 : ∀ i : WI n ⊕ JJ n l0, ∃ E, HExt (Sc F.R) δ (135 * n / F.R) ((1 + F.Gc + Sr) * (C1 + C3) * (n : ℝ) ^ 12) (F.phf n Kb Kb i) E := by
    intro i
    obtain ⟨E, hE⟩ := hgh (F.om n i) (FM.ss n i) (Kb (F.fv n Kb Kb i) + F.dd n Kb i) 1 F.Gc (om_le i) (ss_sum i) (gg_le hKb.half hKb.half i)
      ((hKb.sup _).add (dd_supB hKb i))
    exact ⟨E, hE.mono (by positivity) (hCC C3 (by linarith) hC30) le_rfl⟩
  have h02 : ∀ (i : WI n ⊕ JJ n l0), ∀ z ∈ Sc F.R, ∃ E, HExt (Sc F.R) δ (135 * n / F.R) ((1 + F.Gc + Sr) * (C1 + C3) * (n : ℝ) ^ 12) (fun x => F.rh n Kb i z x) E := by
    intro i z hz
    obtain ⟨E, hE⟩ := hgh (F.om n i) (fun a => F.om n i a * (hx F.k F.R a z : ℂ)) (F.Tw n Kb (F.om n i) (F.gz n (F.om n i) z)) _ _ (om_le i)
      (hsr i z (hz0 z hz) hz.2) (hgr i z (hz0 z hz) hz.2) (hKb.sup _)
    rw [hSe] at hE
    exact ⟨E, (hE.mono (by positivity) (hCC' C3 (by linarith) hC30) le_rfl).congr fun x _ => F.rho_fld n _ _ z x⟩
  refine ⟨b1, fun i z w hz hzR hw hwR => ?_, ⟨fun i => ?_, h01, fun i x hx => ?_, h02, fun i x hx => ?_, fun i x hx => ?_⟩⟩
  · rw [rh, rho_fld]
    obtain ⟨a1, a2⟩ := H1 n hn w hw hwR
    refine (F.fld_bd hC1 hn a1 (a2 _ (om_le i)) (hsr i z hz hzR) (hgr i z hz hzR)).trans ?_
    rw [hSe]; exact hCC' C1 (by linarith) (by linarith)
  · obtain ⟨E, hE⟩ := h01 i
    exact ⟨_, hE.real.congr fun x _ => by rw [TT_phf]⟩
  · obtain ⟨E, hE⟩ := h02 i x hx
    exact ⟨E, hE.congr fun z _ => F.rho_symm n _ (Tw_symm hKb i) z x⟩
  · rw [TT_phf]; exact (Complex.abs_re_le_norm _).trans (b1 Kb hKb.half i x (hz0 x hx) hx.2)
  · exact b1 Kb hKb.half i x (hz0 x hx) hx.2

/-- `∫|Re Φ(z-·)|`. -/
theorem Ck_bd (k R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, Integrable (fun w => Kre k (z, w)) (muR R) ∧ ∫ w, ‖Kre k (z, w)‖ ∂(muR R) ≤ C := by
  obtain ⟨CV, h0, hCV⟩ := Vz_norm k R
  refine ⟨(muR R).real univ + CV * CV, add_nonneg measureReal_nonneg (by positivity), fun z => ?_⟩
  have hm := Kre_row_memLp k R z
  have hi : Integrable (fun w => Kre k (z, w)) (muR R) := hm.integrable (by norm_num)
  refine ⟨hi, ?_⟩
  have h1 : (pair (muR R) (Vz k R z) (Vz k R z)).re = ∫ w, ‖Kre k (z, w)‖ ^ 2 ∂(muR R) := by
    rw [pair_apply]
    have e : ∫ x, (Vz k R z : E3 → ℂ) x * (Vz k R z : E3 → ℂ) x ∂(muR R) = ∫ w, ((‖Kre k (z, w)‖ ^ 2 : ℝ) : ℂ) ∂(muR R) := by
      refine integral_congr_ae ?_
      filter_upwards [Vz_ae k R z] with w hw
      rw [hw, Kre, Complex.norm_real, Real.norm_eq_abs, sq_abs]; push_cast; ring
    rw [e, integral_complex_ofReal, Complex.ofReal_re]
  have hsq : Integrable (fun w => ‖Kre k (z, w)‖ ^ 2) (muR R) := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  calc ∫ w, ‖Kre k (z, w)‖ ∂(muR R) ≤ ∫ w, (1 + ‖Kre k (z, w)‖ ^ 2) ∂(muR R) := by
        refine integral_mono hi.norm ((integrable_const _).add hsq) fun w => ?_
        simp only []
        nlinarith [sq_nonneg (‖Kre k (z, w)‖ - 1)]
    _ = (muR R).real univ + (pair (muR R) (Vz k R z) (Vz k R z)).re := by
        rw [integral_add (integrable_const _) hsq, h1]; simp
    _ ≤ _ := by
        gcongr
        exact (Complex.re_le_norm _).trans ((pair_le _ _ _).trans (mul_le_mul (hCV z) (hCV z) (norm_nonneg _) h0))

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.phf_expand
#print axioms PaperVerify.IM8.FM.all_bds
#print axioms PaperVerify.IM8.FM.Ck_bd
