import PaperVerify.IM8InPoles
import PaperVerify.IM8TrStep1

/-!
# lem:inner, Step 1: from the net points to the whole sphere ((eq:grid))

**`near_sphere`**: `|K_*(z,w)| ≤ e^{-cp}` (`w` a net point, `|z-w| ≤ 10n^{-3}`) ⇒ `|K_*(z,w₀)| ≤ e^{-c′p}`
(`z, w₀` both on the sphere of radius `r = R(1-2/n)`, `|z-w₀| ≤ n^{-3}`).
-/

open MeasureTheory Metric Set Matrix
open PaperVerify.IM3 PaperVerify.PDE

namespace PaperVerify.IM8

theorem HExt.tubeN {R δ β M : ℝ} {f : E3 → ℂ} {F : (Fin 3 → ℂ) → ℂ} (h : HExt (Sc R) δ β M f F) {r d : ℝ} (h1 : R / 2 ≤ r) (h2 : r ≤ R) (hd : d ≤ δ) :
    Tube F r d (M * Real.exp (β * d)) := by
  rintro z ⟨x, hx, hz⟩
  have hxS : x ∈ Sc R := ⟨by rw [hx]; exact h1, by rw [hx]; exact h2⟩
  have hz' : ‖z - embC x‖ < d := hz
  refine ⟨(h.df z ?_).differentiableAt ((Eeta_open _ _).mem_nhds ?_), h.bd d hd x hxS z hz'⟩ <;>
  · simp only [Eeta, mem_iUnion, mem_ball, dist_eq_norm]
    exact ⟨x, hxS, hz'.trans_le hd⟩

theorem Zp_zero (n' e1 e2 : E3) {r : ℝ} (hr : 0 ≤ r) : Zp n' e1 e2 r 0 0 = fun i => (((r • n') i : ℝ) : ℂ) := by
  funext i
  have h : csq2 r ((0 : ℝ) : ℂ) ((0 : ℝ) : ℂ) = (Real.sqrt (r ^ 2 - 0 ^ 2 - 0 ^ 2) : ℂ) := csq2_real (by nlinarith [sq_nonneg r])
  have h2 : r ^ 2 - (0 : ℝ) ^ 2 - 0 ^ 2 = r ^ 2 := by ring
  rw [h2, Real.sqrt_sq hr, Complex.ofReal_zero] at h
  rw [Zp, h, zero_mul, zero_mul, zero_add, zero_add]; simp

theorem num_grid {n : ℕ} {C c K p X : ℝ} {m : ℕ} (hn : 3 ≤ n) (hC : 1 ≤ C) (hc : 0 < c) (hK : K = 4 / min c 1 * (Real.log (11 * C) + 32)) (hp : K * (1 + Real.log n) ≤ p)
    (hm : p / Real.log n ≤ (m : ℝ) + 1) (hX0 : 0 ≤ X) (hX : X ≤ (n : ℝ)⁻¹) :
    2 * Real.exp (-(c * p)) + 9 * (C * (n : ℝ) ^ 32) * X ^ (m + 1) ≤ Real.exp (-(min c 1 / 2 * p)) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hL1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]; have := Real.exp_one_lt_d9; linarith
  obtain ⟨q, hq⟩ : ∃ q, q = min c 1 := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hqc : q ≤ c := by rw [hq]; exact min_le_left _ _
  have hq1 : q ≤ 1 := by rw [hq]; exact min_le_right _ _
  rw [← hq] at hK ⊢
  have hlC : 0 ≤ Real.log (11 * C) := Real.log_nonneg (by linarith)
  have hp0 : 0 ≤ p := le_trans (by rw [hK]; positivity) hp
  have h1 : X ^ (m + 1) ≤ Real.exp (-p) := by
    calc X ^ (m + 1) ≤ ((n : ℝ)⁻¹) ^ (m + 1) := by gcongr
      _ = Real.exp (-(((m : ℝ) + 1) * Real.log n)) := by
          rw [Real.exp_neg, inv_pow]; congr 1
          rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul, Real.exp_log hn0]
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          rw [div_le_iff₀ (by linarith)] at hm; linarith
  have h2 : 11 * C * (n : ℝ) ^ 32 ≤ Real.exp (q / 2 * p) := by
    have e : 11 * C * (n : ℝ) ^ 32 = Real.exp (Real.log (11 * C) + 32 * Real.log n) := by
      rw [Real.exp_add, Real.exp_log (by linarith), show (32 : ℝ) * Real.log n = ((32 : ℕ) : ℝ) * Real.log n by norm_num, Real.exp_nat_mul, Real.exp_log hn0]
    rw [e]; apply Real.exp_le_exp.mpr
    have h3 : q / 2 * (K * (1 + Real.log n)) = 2 * (Real.log (11 * C) + 32) * (1 + Real.log n) := by rw [hK]; field_simp; ring
    have h4 : q / 2 * (K * (1 + Real.log n)) ≤ q / 2 * p := by gcongr
    rw [h3] at h4
    have : 0 ≤ Real.log (11 * C) * Real.log n := by positivity
    nlinarith
  have hn32 : (1 : ℝ) ≤ (n : ℝ) ^ 32 := one_le_pow₀ (by linarith)
  have hCn : 1 ≤ C * (n : ℝ) ^ 32 := one_le_mul_of_one_le_of_one_le hC hn32
  calc _ ≤ 2 * (C * (n : ℝ) ^ 32) * Real.exp (-(q * p)) + 9 * (C * (n : ℝ) ^ 32) * Real.exp (-(q * p)) := by
        have a1 : Real.exp (-(c * p)) ≤ Real.exp (-(q * p)) := by apply Real.exp_le_exp.mpr; have : q * p ≤ c * p := by gcongr
                                                                  linarith
        have a2 : Real.exp (-p) ≤ Real.exp (-(q * p)) := by apply Real.exp_le_exp.mpr; have : q * p ≤ 1 * p := by gcongr
                                                            linarith
        have a3 : 2 * Real.exp (-(c * p)) ≤ 2 * (C * (n : ℝ) ^ 32) * Real.exp (-(q * p)) := by
          calc _ ≤ 2 * Real.exp (-(q * p)) := by gcongr
            _ ≤ _ := by gcongr; linarith
        have a4 : 9 * (C * (n : ℝ) ^ 32) * X ^ (m + 1) ≤ 9 * (C * (n : ℝ) ^ 32) * Real.exp (-(q * p)) := by gcongr; exact h1.trans a2
        linarith
    _ = (11 * C * (n : ℝ) ^ 32) * Real.exp (-(q * p)) := by ring
    _ ≤ Real.exp (q / 2 * p) * Real.exp (-(q * p)) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

namespace FM

set_option maxHeartbeats 800000 in
theorem near_sphere (F : FM) (hbR : F.b ≤ F.R / 100) (hR1 : F.R ≤ 1) {c : ℝ} (hc : 0 < c) : ∃ (K : ℝ) (n₀ : ℕ), 1 ≤ K ∧ 8 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ p : ℝ, K * (1 + Real.log n) ≤ p → p ≤ n →
    ∀ 𝒩 : Set E3, (∀ w ∈ 𝒩, ‖w‖ = F.R * (1 - 2 / n)) → (∀ x : E3, ‖x‖ = F.R * (1 - 2 / n) → ∃ w ∈ 𝒩, dist w x ≤ (n : ℝ) ^ (-10 : ℤ)) →
    ∀ (l0 : ℕ) (Kb : XR F.R →L[ℂ] XR F.R), KB F Kb → ∀ N : WI n ⊕ JJ n l0 → WI n ⊕ JJ n l0 → ℝ, (∀ i j, |N i j| ≤ 1) →
      (∀ w ∈ 𝒩, ∀ z ∈ Sc F.R, dist z w ≤ 10 * (n : ℝ) ^ (-3 : ℤ) → |∑ i, ∑ j, F.TT n Kb Kb z i * N i j * F.TT n Kb Kb w j| ≤ Real.exp (-(c * p))) →
      ∀ z w0 : E3, ‖z‖ = F.R * (1 - 2 / n) → ‖w0‖ = F.R * (1 - 2 / n) → dist z w0 ≤ (n : ℝ) ^ (-3 : ℤ) →
        |∑ i, ∑ j, F.TT n Kb Kb z i * N i j * F.TT n Kb Kb w0 j| ≤ Real.exp (-(min c 1 / 2 * p)) := by
  classical
  have hR := F.hR
  obtain ⟨Ca, δ, hCa, hδ, hδR, HA⟩ := all_bds F hbR
  obtain ⟨C, hC⟩ : ∃ C, C = 32 ^ 2 * Ca ^ 2 * Real.exp 1 := ⟨_, rfl⟩
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hC1 : 1 ≤ C := by
    rw [hC]; have : (1 : ℝ) ≤ Ca ^ 2 := one_le_pow₀ hCa
    calc (1 : ℝ) ≤ 32 ^ 2 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  obtain ⟨K, hK⟩ : ∃ K, K = 4 / min c 1 * (Real.log (11 * C) + 32) := ⟨_, rfl⟩
  have hlC : 0 ≤ Real.log (11 * C) := Real.log_nonneg (by linarith)
  have hK1 : 1 ≤ K := by
    have h1 : 1 ≤ 4 / min c 1 := by
      rw [le_div_iff₀ (by positivity)]; have := min_le_right c 1; linarith
    rw [hK]; nlinarith
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (6400 / F.R + 1 / δ + 2)
  refine ⟨K, max n₁ 8, hK1, le_max_right _ _, fun n hn p hp hpn 𝒩 hN hcov l0 Kb hKb N hN1 hsm z w0 hz hw0 hzw => ?_⟩
  have hn8 : 8 ≤ n := (le_max_right _ _).trans hn
  have hn8' : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hn0 : (0 : ℝ) < n := by linarith
  have hnb : 6400 / F.R + 1 / δ + 2 ≤ (n : ℝ) := hn₁.trans (by exact_mod_cast (le_max_left _ _).trans hn)
  have hnR : 6400 ≤ F.R * n := by
    have h1 : 6400 / F.R ≤ (n : ℝ) := by have : 0 < 1 / δ := by positivity
                                         linarith
    rw [div_le_iff₀ hR] at h1; linarith
  have hnδ : 1 ≤ δ * n := by
    have h1 : 1 / δ ≤ (n : ℝ) := by have : 0 < 6400 / F.R := by positivity
                                    linarith
    rw [div_le_iff₀ hδ] at h1; linarith
  have hL1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]; have := Real.exp_one_lt_d9; linarith
  have hp0 : 0 < p := lt_of_lt_of_le (by have : 0 < 1 + Real.log n := by linarith
                                         positivity) hp
  have HPk := (HA n l0 (by omega) Kb hKb).2.2
  obtain ⟨r, hr⟩ : ∃ r, r = F.R * (1 - 2 / (n : ℝ)) := ⟨_, rfl⟩
  rw [← hr] at hN hcov hz hw0
  have hx : 2 / (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hn0 (by norm_num)]; linarith
  have hr1 : F.R / 2 ≤ r := by rw [hr]; nlinarith
  have hr2 : r ≤ F.R := by rw [hr]; have : 0 < 2 / (n : ℝ) := by positivity
                           nlinarith
  have hr0 : 0 < r := by linarith
  obtain ⟨d, hd⟩ : ∃ d, d = δ / n := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; positivity
  have hdδ : d ≤ δ := by rw [hd]; exact div_le_self hδ.le (by linarith)
  obtain ⟨M, hM⟩ : ∃ M, M = Ca * (n : ℝ) ^ 12 := ⟨_, rfl⟩
  rw [← hM] at HPk
  have hM1 : 1 ≤ M := by rw [hM]; exact one_le_mul_of_one_le_of_one_le hCa (one_le_pow₀ (by linarith))
  have hβd : 135 * (n : ℝ) / F.R * d ≤ 1 := by
    rw [hd]; have : 135 * (n : ℝ) / F.R * (δ / n) = 135 * δ / F.R := by field_simp
    rw [this, div_le_one hR]; linarith
  have hzS : z ∈ Sc F.R := ⟨by rw [hz]; exact hr1, by rw [hz]; exact hr2⟩
  have hwS : ∀ w : E3, ‖w‖ = r → w ∈ Sc F.R := fun w hw => ⟨by rw [hw]; exact hr1, by rw [hw]; exact hr2⟩
  choose Fj hFj using HPk.t
  obtain ⟨g, hg⟩ : ∃ g : WI n ⊕ JJ n l0 → ℝ, g = fun j => ∑ i, F.TT n Kb Kb z i * N i j := ⟨_, rfl⟩
  have hcard : (Fintype.card (WI n ⊕ JJ n l0) : ℝ) ≤ 32 * (n : ℝ) ^ 4 := by
    have h1 := card_WI (n := n) (by omega)
    have h2 : (Fintype.card (JJ n l0) : ℝ) ≤ Fintype.card (WI n) := by exact_mod_cast Fintype.card_subtype_le _
    rw [Fintype.card_sum]; push_cast; linarith
  have hgb : ∀ j, |g j| ≤ 32 * (n : ℝ) ^ 4 * M := fun j => by
    rw [hg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ M fun i _ => ?_).trans ?_)
    · rw [abs_mul]; have := hN1 i j; have := HPk.bt i z hzS
      calc _ ≤ M * 1 := by gcongr
        _ = M := mul_one _
    · rw [Finset.card_univ, nsmul_eq_mul]; gcongr
  have hsumg : ∀ w, ∑ i, ∑ j, F.TT n Kb Kb z i * N i j * F.TT n Kb Kb w j = ∑ j, g j * F.TT n Kb Kb w j := fun w => by
    rw [Finset.sum_comm, hg]; exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
  obtain ⟨Fz, hFz⟩ : ∃ Fz : (Fin 3 → ℂ) → ℂ, Fz = fun ζ => ∑ j, (g j : ℂ) * Fj j ζ := ⟨_, rfl⟩
  have hFzr : ∀ w ∈ Sc F.R, Fz (fun i => (w i : ℂ)) = ((∑ j, g j * F.TT n Kb Kb w j : ℝ) : ℂ) := fun w hw => by
    rw [hFz]; push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show Fj j (fun i => (w i : ℂ)) = _ from (hFj j).re w hw]
  have hTube : Tube Fz r d (Real.exp (Real.log (C * (n : ℝ) ^ 32))) := by
    rw [Real.exp_log (by positivity)]
    intro ζ hζ
    have h1 := fun j => ((hFj j).tubeN hr1 hr2 hdδ) ζ hζ
    refine ⟨by rw [hFz]; exact DifferentiableAt.fun_sum fun j _ => (h1 j).1.const_mul _, ?_⟩
    rw [hFz]
    have h2 : Real.exp (135 * (n : ℝ) / F.R * d) ≤ Real.exp 1 := Real.exp_le_exp.mpr hβd
    calc _ ≤ ∑ _j : WI n ⊕ JJ n l0, 32 * (n : ℝ) ^ 4 * M * (M * Real.exp 1) := norm_sum_le_of_le _ fun j _ => by
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul (hgb j) ((h1 j).2.trans (by gcongr)) (norm_nonneg _) (by positivity)
      _ = (Fintype.card (WI n ⊕ JJ n l0) : ℝ) * (32 * (n : ℝ) ^ 4 * M * (M * Real.exp 1)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ 32 * (n : ℝ) ^ 4 * (32 * (n : ℝ) ^ 4 * M * (M * Real.exp 1)) := by gcongr
      _ = _ := by rw [hM, hC]; ring
  -- frame
  obtain ⟨n', e1, e2, hFr, hwn, -⟩ := exists_frame3 hr0 hw0 hw0
  obtain ⟨v3, hv3⟩ : ∃ v3 : ℝ, v3 = (n : ℝ) ^ (-3 : ℤ) := ⟨_, rfl⟩
  obtain ⟨v10, hv10⟩ : ∃ v10 : ℝ, v10 = (n : ℝ) ^ (-10 : ℤ) := ⟨_, rfl⟩
  have hv3n : v3 * (n : ℝ) ^ 3 = 1 := by rw [hv3, _root_.zpow_neg, ← zpow_natCast]; exact inv_mul_cancel₀ (by positivity)
  have hv10n : v10 * (n : ℝ) ^ 10 = 1 := by rw [hv10, _root_.zpow_neg, ← zpow_natCast]; exact inv_mul_cancel₀ (by positivity)
  have hv30 : 0 < v3 := by rw [hv3]; positivity
  have hv100 : 0 < v10 := by rw [hv10]; positivity
  have hv31 : v3 ≤ 1 := by rw [hv3]; exact zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
  have hv310 : v10 * (n : ℝ) ^ 7 = v3 := by
    refine mul_right_cancel₀ (b := (n : ℝ) ^ 3) (by positivity) ?_
    rw [hv3n, mul_assoc, ← pow_add]; exact hv10n
  obtain ⟨s, hs⟩ : ∃ s, s = F.R * v3 / 100 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈p / Real.log n⌉₊ := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by rw [hm]; exact Nat.one_le_ceil_iff.mpr (by positivity)
  have hmn : (m : ℝ) ≤ 2 * n := by
    have h1 : (m : ℝ) < p / Real.log n + 1 := by rw [hm]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : p / Real.log n ≤ p := div_le_self hp0.le hL1
    linarith
  have hs0 : 0 < s := by rw [hs]; positivity
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by linarith)
  have hv10s : v10 * (12800 * n ^ 2) ≤ F.R * v3 := by
    rw [← hv310]
    have h1 : 12800 * (n : ℝ) ^ 2 ≤ F.R * (n : ℝ) ^ 7 := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) ^ 4 := by calc (2 : ℝ) ≤ 8 ^ 4 := by norm_num
                                              _ ≤ _ := by gcongr
      calc 12800 * (n : ℝ) ^ 2 = 6400 * 2 * (n : ℝ) ^ 2 := by ring
        _ ≤ (F.R * n) * (n : ℝ) ^ 4 * (n : ℝ) ^ 2 := by gcongr
        _ = _ := by ring
    calc v10 * (12800 * (n : ℝ) ^ 2) ≤ v10 * (F.R * (n : ℝ) ^ 7) := by gcongr
      _ = _ := by ring
  have h4s : 4 * s ≤ d / 8 := by
    rw [hs, hd]
    have h1 : v3 * (n : ℝ) ≤ δ / n := by
      rw [le_div_iff₀ hn0]
      have h2 : v3 * n * n * 1 ≤ v3 * n * n * (δ * n) := by gcongr
      have h3 : v3 * n * n * (δ * n) = δ * (v3 * (n : ℝ) ^ 3) := by ring
      rw [h3, hv3n] at h2; linarith
    have h4 : F.R * v3 * 8 ≤ 1 * v3 * n := by gcongr
    linarith
  have hd4 : d / 8 ≤ r / 4 := by linarith
  have hgrid := tr_grid (ϱ := d / 8) (s := s) (R := F.R) (v3 := v3) (v10 := v10) (mu := Real.exp (-(c * p))) (m := m) hTube hFr hr0 (by positivity) hd4 (by linarith) hs0 h4s hs hr1 hR hv30 hv31 hv100
    (by
      rw [hs]; have : v10 * 12800 ≤ v10 * (12800 * (n : ℝ) ^ 2) := by gcongr; linarith
      linarith) hm1 (by
      rw [hs]
      calc 16 * (m : ℝ) ^ 2 * (2 * (1 * v10)) ≤ 16 * (2 * (n : ℝ)) ^ 2 * (2 * (1 * v10)) := by gcongr
        _ = v10 * (12800 * (n : ℝ) ^ 2) / 100 := by ring
        _ ≤ F.R * v3 / 100 := by gcongr
        _ ≤ _ := by have : 0 < F.R * v3 := (by positivity); linarith) 𝒩 hN (fun x hx => by rw [hv10]; exact hcov x hx) (by
      intro w hw hwd
      rw [hFzr w (hwS w (hN w hw)), Complex.norm_real, Real.norm_eq_abs, ← hsumg]
      refine hsm w hw z hzS ?_
      rw [← hwn] at hwd
      rw [← hv3] at hzw ⊢
      have h1 := dist_triangle_right z w w0
      have h2 : F.R * v3 / 20 ≤ v3 := by nlinarith
      linarith) (fun z y => Fz (Zp n' e1 e2 r z y)) (fun _ _ => rfl) (0, 0) (by
      constructor <;> · rw [mem_Icc]; constructor <;> linarith)
  beta_reduce at hgrid
  simp only [Complex.ofReal_zero] at hgrid
  rw [Zp_zero n' e1 e2 hr0.le, ← hwn, hFzr w0 (hwS w0 hw0), Complex.norm_real, Real.norm_eq_abs, ← hsumg, Real.exp_log (by positivity)] at hgrid
  refine hgrid.trans (num_grid (by omega) hC1 hc hK hp ?_ (by positivity) ?_)
  · rw [hm]; have := Nat.le_ceil (p / Real.log n); linarith
  · -- `8s/ϱ ≤ 1/n`
    rw [hs, hd, div_le_iff₀ (by positivity), ← one_div, div_mul_div_comm, one_mul]
    have h2 : F.R * v3 / 100 * 8 * 8 ≤ v3 := by nlinarith
    have h3 : v3 ≤ δ / (n * n) := by
      rw [le_div_iff₀ (by positivity)]
      have h4 : v3 * (n * n) * 1 ≤ v3 * (n * n) * (δ * n) := by gcongr
      have h5 : v3 * (n * n) * (δ * n) = δ * (v3 * (n : ℝ) ^ 3) := by ring
      rw [h5, hv3n] at h4; linarith
    have h6 : δ / (n * n) = 8 * (δ / n / (n * 8)) := by field_simp
    have h7 : δ / n / 8 / n = δ / (n * n) / 8 := by field_simp
    have h8 : (1 : ℝ) * (δ / n / 8) / n = δ / (n * n) / 8 := by field_simp
    first
      | (rw [h7]; linarith)
      | (rw [h8]; linarith)
      | (have h9 : δ / (n : ℝ) / (n * 8) = δ / (n * n) / 8 := by field_simp
         rw [h9]; linarith)

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.near_sphere
