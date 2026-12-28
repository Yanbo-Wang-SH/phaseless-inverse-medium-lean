import PaperVerify.IM8StMain
import PaperVerify.IM8StPoles

/-!
# lem:inner, Step 1: smallness near the diagonal (lem:poles, `j = 43`)

Stated for a general model `F = (k,R,b)`; it is applied to the inner model (`R := b`, `b := r_c`).
Only one net is used.
**`near_small`**: dual norm of the test density `≤ e^{-p₂}` ⇒ `|T₀(z)NT₀(w)ᵗ| ≤ e^{-cp}`, for `w` a net point
and `|z-w| ≤ 10n^{-3}`.
-/

open MeasureTheory Metric Set Matrix
open PaperVerify.IM3 PaperVerify.PDE

namespace PaperVerify.IM8
namespace FM

theorem dir_of (z w : E3) : ∃ e : E3, ‖e‖ = 1 ∧ ∃ t : ℝ, |t| = dist z w ∧ z = w + t • e := by
  by_cases hzw0 : z = w
  · refine ⟨EuclideanSpace.single 0 1, by simp, 0, by rw [hzw0]; simp, by rw [hzw0]; simp⟩
  · have hr : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw0)
    refine ⟨‖z - w‖⁻¹ • (z - w), by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne'], ‖z - w‖, by rw [abs_of_pos hr, dist_eq_norm], ?_⟩
    erw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; abel

set_option maxHeartbeats 1000000 in
theorem near_small (F : FM) (hbR : F.b ≤ F.R / 100) (Φ : Prof) {s : ℝ} (hs : 3 / 2 < s) (C₀ : ℝ) (a : ℕ) (hC₀ : 1 ≤ C₀) :
    ∃ (Km c : ℝ) (n₀ : ℕ), 1 ≤ Km ∧ 0 < c ∧ 8 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ p p₁ p₂ : ℝ, Km * (1 + Real.log n) ≤ p → Km * p ≤ p₁ → Km * p₁ ≤ p₂ →
      ∀ 𝒩 : Finset E3, (∀ w ∈ 𝒩, ‖w‖ = F.R * (1 - 2 / n)) → (∀ w ∈ 𝒩, ∀ w' ∈ 𝒩, w' ≠ w → (n : ℝ) ^ (-10 : ℤ) ≤ dist w w') → (𝒩.card : ℝ) ≤ C₀ * (n : ℝ) ^ a →
      ∀ (l0 : ℕ) (K Kb : XR F.R →L[ℂ] XR F.R) (v : E3 → ℝ), KB F Kb → F.CG * ‖K‖ ≤ 1 / 2 → Measurable v → (∀ x, |v x| ≤ Real.exp (-p₂)) →
      (∀ f, ((K - Kb) f : E3 → ℂ) =ᵐ[muR F.R] fun x => ((Φ.us 𝒩 (Real.exp (-p)) (Real.exp (-(nuP s * p))) x + v x : ℝ) : ℂ) * (f : E3 → ℂ) x) →
      ∀ N : WI n ⊕ JJ n l0 → WI n ⊕ JJ n l0 → ℝ, (∀ i j, N i j = N j i) → (∀ i j, |N i j| ≤ 1) →
      (∀ f : shell s (shA F.R n), |∫ z, (iF f.1 z).re * dens K Kb N z| ≤ Real.exp (-p₂) * ‖f‖) →
      ∀ w ∈ 𝒩, ∀ z ∈ Sc F.R, dist z w ≤ 10 * (n : ℝ) ^ (-3 : ℤ) → |∑ i, ∑ j, F.TT n Kb Kb z i * N i j * F.TT n Kb Kb w j| ≤ Real.exp (-(c * p)) := by
  classical
  have hR := F.hR
  obtain ⟨Cd, hCd, HD⟩ := dens_exp F hbR
  obtain ⟨Ca, δa, hCa, hδa, -, HA⟩ := all_bds F hbR
  obtain ⟨Cφ, hCφ, Hu⟩ := us_bd Φ
  have hν : 0 < nuP s := by unfold nuP; have : 0 < s + 3 := by linarith
                            positivity
  have hν1 : nuP s ≤ 1 / 100 := by
    unfold nuP; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  obtain ⟨ν, hνd⟩ : ∃ ν, ν = nuP s := ⟨_, rfl⟩
  rw [← hνd] at hν hν1
  obtain ⟨Cu, hCu⟩ : ∃ Cu, Cu = C₀ * Cφ + 1 := ⟨_, rfl⟩
  have hCu1 : 1 ≤ Cu := by rw [hCu]; have : 0 ≤ C₀ * Cφ := by positivity
                           linarith
  obtain ⟨C, hC⟩ : ∃ C, C = Cd * Cu ^ 2 + Ca + 32 + C₀ := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by rw [hC]; have : 0 ≤ Cd * Cu ^ 2 := by positivity
                         linarith
  obtain ⟨D₀, c₀, c₁, a', n₁, hD₀, hc₀, hc₁, HP⟩ := poles_of_pk Φ s F.k hR hδa hC1 (56 + 2 * a)
  obtain ⟨Kp, cp, n₂, hKp, hcp, HL⟩ := lem_poles Φ (R₀ := F.R) hs F.hk.le hD₀ hc₀ hc₁ hδa a'
  obtain ⟨Kr, hKr⟩ : ∃ Kr, Kr = (1 + |Real.log (F.R / 8)|) / ν := ⟨_, rfl⟩
  have hKr0 : 0 ≤ Kr := by rw [hKr]; positivity
  obtain ⟨n₄, hn₄⟩ := exists_nat_ge (10 / δa)
  refine ⟨Kp + Kr + 1, cp, max (max n₁ n₂) (max n₄ 8), by linarith, hcp, (le_max_right _ _).trans (le_max_right _ _), ?_⟩
  intro n hn p p₁ p₂ hp hp1 hp2 𝒩 hN1' hNs hNc l0 K Kb v hKb hK mv bv hO3 N hN hN1 hdual w hw z hzS hzw
  have hn1' : n₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn2' : n₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn4' : n₄ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn8 : 8 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn8' : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hL : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hL1 : 0 ≤ 1 + Real.log n := by linarith
  have hp0 : 0 ≤ p := le_trans (by positivity) hp
  have hp10 : 0 ≤ p₁ := le_trans (by positivity) hp1
  have hp20 : 0 ≤ p₂ := le_trans (by positivity) hp2
  have hO3' := hO3
  rw [← hνd] at hO3'
  obtain ⟨x, hx⟩ : ∃ x, x = Real.exp (-((1 - 3 * ν) * p)) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hr0 := Real.exp_pos (-(ν * p))
  have hus : ∀ w, |Φ.us 𝒩 (Real.exp (-p)) (Real.exp (-(ν * p))) w| ≤ Cu * (n : ℝ) ^ a * x := by
    intro w
    refine (Hu 𝒩 _ _ (Real.exp_pos _).le hr0 w).trans ?_
    have e1 : Real.exp (-p) * ((Real.exp (-(ν * p)) ^ 3)⁻¹ * Cφ) = Cφ * x := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg, ← mul_assoc, ← Real.exp_add, hx, mul_comm]; congr 2; push_cast; ring
    rw [e1]
    calc _ ≤ C₀ * (n : ℝ) ^ a * (Cφ * x) := by gcongr
      _ = C₀ * Cφ * (n : ℝ) ^ a * x := by ring
      _ ≤ _ := by gcongr; rw [hCu]; linarith
  have hy1 : Real.exp (-p₂) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  obtain ⟨T0, hT0⟩ : ∃ T0 : WI n ⊕ JJ n l0 → E3 → ℝ, T0 = fun i z => F.TT n Kb Kb z i := ⟨_, rfl⟩
  have hbK := (HA n l0 (by omega) Kb hKb).1 K hK
  have HPk := (HA n l0 (by omega) Kb hKb).2.2
  rw [← hT0] at HPk
  have hpow : ∀ (Y : ℝ) (m : ℕ), Y ≤ C → m ≤ 56 + 2 * a → 0 ≤ Y → Y * (n : ℝ) ^ m ≤ C * (n : ℝ) ^ (56 + 2 * a) := fun Y m hY hm hY0 => by
    have : (n : ℝ) ^ m ≤ (n : ℝ) ^ (56 + 2 * a) := pow_le_pow_right₀ hn1 hm
    gcongr
  have hCdu : 0 ≤ Cd * Cu ^ 2 := by positivity
  have hcardι : (Fintype.card (WI n ⊕ JJ n l0) : ℝ) ≤ 32 * (n : ℝ) ^ 4 := by
    have h1 := card_WI (n := n) (by omega)
    have h2 : (Fintype.card (JJ n l0) : ℝ) ≤ Fintype.card (WI n) := by exact_mod_cast Fintype.card_subtype_le _
    rw [Fintype.card_sum]; push_cast; linarith
  have hrR : Real.exp (-(ν * p)) ≤ F.R / 8 / n := by
    have h2 : (1 + |Real.log (F.R / 8)|) * (1 + Real.log n) ≤ ν * p := by
      have h1 : Kr * (1 + Real.log n) ≤ p := le_trans (by gcongr; linarith) hp
      have h3 := mul_le_mul_of_nonneg_left h1 hν.le
      have h4 : ν * (Kr * (1 + Real.log n)) = (1 + |Real.log (F.R / 8)|) * (1 + Real.log n) := by rw [hKr]; field_simp
      linarith
    have h5 : F.R / 8 / n = Real.exp (Real.log (F.R / 8) - Real.log n) := by rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log hn0]
    rw [h5]; apply Real.exp_le_exp.mpr
    have h6 := neg_abs_le (Real.log (F.R / 8))
    have h7 : 0 ≤ |Real.log (F.R / 8)| * Real.log n := by positivity
    linarith
  have husz : ∀ w, w ∉ ball (0 : E3) F.R → Φ.us 𝒩 (Real.exp (-p)) (Real.exp (-(ν * p))) w = 0 := by
    intro w hw
    refine us_zero Φ hr0 fun w' hw' hc => hw ?_
    rw [mem_closedBall, dist_eq_norm] at hc
    rw [mem_ball_zero_iff]
    have h1 := norm_sub_norm_le w w'
    have h2 := hN1' w' hw'
    have h3 : F.R * (1 - 2 / (n : ℝ)) + F.R / 8 / n < F.R := by
      have : 0 < F.R / n := by positivity
      have e : F.R * (1 - 2 / (n : ℝ)) + F.R / 8 / n = F.R - 15 / 8 * (F.R / n) := by ring
      rw [e]; linarith
    linarith
  have hexp : ∀ z ∈ Sc F.R, |dens K Kb N z - (D00 N T0 z + ∫ x, Φ.us 𝒩 (Real.exp (-p)) (Real.exp (-(nuP s * p))) x * (kk F.k z x * PPs N T0 z x + HH N T0 (F.phf n Kb Kb) (F.rh n Kb) z x))| ≤
      C * (n : ℝ) ^ (56 + 2 * a) * (Real.exp (-((2 - 6 * nuP s) * p)) + Real.exp (-p₂)) := by
    intro z hz
    have h1 := HD n l0 hn8 K Kb hKb hK _ v Cu x (Real.exp (-p₂)) a (us_meas Φ 𝒩 _ _) mv hCu1 hx0 (Real.exp_pos _).le hy1 hus bv hO3' N hN hN1 z hz
    rw [← hT0] at h1
    rw [← hνd]
    have e1 : ∫ w, Φ.us 𝒩 (Real.exp (-p)) (Real.exp (-(ν * p))) w * (kk F.k z w * PPs N T0 z w + HH N T0 (F.phf n Kb Kb) (F.rh n Kb) z w) ∂(muR F.R) =
        ∫ w, Φ.us 𝒩 (Real.exp (-p)) (Real.exp (-(ν * p))) w * (kk F.k z w * PPs N T0 z w + HH N T0 (F.phf n Kb Kb) (F.rh n Kb) z w) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by rw [husz w hw, zero_mul]
    rw [e1] at h1
    have e2 : x ^ 2 = Real.exp (-((2 - 6 * ν) * p)) := by rw [hx, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e2] at h1
    refine h1.trans ?_
    have := hpow (Cd * Cu ^ 2) (56 + 2 * a) (by rw [hC]; linarith) le_rfl hCdu
    gcongr
  obtain ⟨Pt, HPt, hPt⟩ := HP n hn1' _ N T0 (F.phf n Kb Kb) (F.rh n Kb) (Ca * (n : ℝ) ^ 12) HPk
    (one_le_mul_of_one_le_of_one_le hCa (one_le_pow₀ hn1)) (hpow Ca 12 (by rw [hC]; linarith) (by omega) (by linarith))
    (hcardι.trans (hpow 32 4 (by rw [hC]; linarith) (by omega) (by norm_num))) hN1 𝒩 (hNc.trans (hpow C₀ a (by rw [hC]; linarith) (by omega) (by linarith)))
    (fun w hw => Or.inl (hN1' w hw)) (fun w hw w' hw' hne _ => hNs w hw w' hw' hne)
    p p₂ (dens K Kb N) (dens_meas K Kb N) (by
      refine ⟨(32 * (n : ℝ) ^ 4) ^ 2 * (Ca * (n : ℝ) ^ 12) ^ 2, fun z => ?_⟩
      have hM0 : 0 ≤ Ca * (n : ℝ) ^ 12 := by positivity
      rw [dens]
      split_ifs with hz
      · have hz0 : z ≠ 0 := fun h => by have := hz.1; rw [h, norm_zero] at this; linarith
        have hb : ∀ i, |F.TT n (l0 := l0) K Kb z i| ≤ Ca * (n : ℝ) ^ 12 := fun i => by
          rw [TT_phf]; exact (Complex.abs_re_le_norm _).trans (hbK i z hz0 hz.2)
        calc _ ≤ ∑ _i : WI n ⊕ JJ n l0, ∑ _j : WI n ⊕ JJ n l0, (Ca * (n : ℝ) ^ 12) * 1 * (Ca * (n : ℝ) ^ 12) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
                rw [abs_mul, abs_mul]; have := hb i; have := hb j; have := hN1 i j; gcongr))
          _ = (Fintype.card (WI n ⊕ JJ n l0) : ℝ) * (Fintype.card (WI n ⊕ JJ n l0) : ℝ) * (Ca * (n : ℝ) ^ 12) ^ 2 := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring
          _ ≤ (32 * (n : ℝ) ^ 4) * (32 * (n : ℝ) ^ 4) * (Ca * (n : ℝ) ^ 12) ^ 2 := by gcongr
          _ = _ := by ring
      · rw [abs_zero]; positivity) hexp hdual
  have hKr1 : 0 ≤ Kr + 1 := by linarith
  have hpol := HL n hn2' 0 p p₁ p₂ le_rfl (by rw [add_zero]; exact le_trans (by gcongr; linarith) hp) (le_trans (by gcongr; linarith) hp1)
    (le_trans (by gcongr; linarith) hp2) _ _ _ _ _ _ _ _ _ _ HPt
  obtain ⟨e, he, t, ht, hzt⟩ := dir_of z w
  have h1 := hpol w hw e he t (by rw [ht]; exact hzw)
  have hδt : |t| < δa := by
    rw [ht]; refine hzw.trans_lt ?_
    have h2 : 10 / δa ≤ (n : ℝ) := hn₄.trans (by exact_mod_cast hn4')
    rw [div_le_iff₀ hδa] at h2
    have h3 : (n : ℝ) ^ (-3 : ℤ) * (n * n * n) = 1 := by
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      rw [_root_.zpow_neg, show (n : ℝ) ^ (3 : ℤ) = (n : ℝ) ^ (3 : ℕ) by norm_cast]
      field_simp
    have h4 : (0 : ℝ) < (n : ℝ) ^ (-3 : ℤ) := by positivity
    have h5 : (n : ℝ) ^ (-3 : ℤ) * n < 1 := by
      have : (1 : ℝ) < n * n := by nlinarith
      calc (n : ℝ) ^ (-3 : ℤ) * n = (n : ℝ) ^ (-3 : ℤ) * n * 1 := (mul_one _).symm
        _ < (n : ℝ) ^ (-3 : ℤ) * n * (n * n) := by gcongr
        _ = 1 := by rw [← h3]; ring
    calc 10 * (n : ℝ) ^ (-3 : ℤ) ≤ (n * δa) * (n : ℝ) ^ (-3 : ℤ) := by gcongr
      _ = δa * ((n : ℝ) ^ (-3 : ℤ) * n) := by ring
      _ < δa * 1 := by gcongr
      _ = δa := mul_one _
  rw [hPt w hw e he t hδt (by rw [← hzt]; exact hzS), ← hzt, Complex.norm_real, Real.norm_eq_abs, PPs, abs_mul, abs_two, hT0] at h1
  have := abs_nonneg (∑ i, ∑ j, F.TT n Kb Kb z i * N i j * F.TT n Kb Kb w j)
  linarith

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.near_small
