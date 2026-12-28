import PaperVerify.IM8StB

/-!
# steerlem, Step 1: numerical form of the lower bound for `B`

`LL n l₀ = (l₀+1)log(l₀+2) + log n`. **`B_low`**: `‖K - K_b‖ ≤ e^{-C₀LL}` ⇒ `|Bh| ≥ e^{-C₀LL}|h|`.
-/

open MeasureTheory Metric Set Matrix
open scoped Nat

namespace PaperVerify.IM8

noncomputable def LL (n l0 : ℕ) : ℝ := ((l0 : ℝ) + 1) * Real.log ((l0 : ℝ) + 2) + Real.log n

theorem LL_facts {n l0 : ℕ} (hn : 2 ≤ n) : 1 ≤ 2 * LL n l0 ∧ (l0 : ℝ) + 1 ≤ 2 * LL n l0 ∧ Real.log n ≤ LL n l0 ∧
    ((l0 : ℝ) + 1) * Real.log ((l0 : ℝ) + 2) ≤ LL n l0 ∧ 0 ≤ Real.log n := by
  have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hl : (0 : ℝ) ≤ l0 := l0.cast_nonneg
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : Real.log 2 ≤ Real.log ((l0 : ℝ) + 2) := Real.log_le_log (by norm_num) (by linarith)
  have h4 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have h5 : ((l0 : ℝ) + 1) * (1 / 2) ≤ ((l0 : ℝ) + 1) * Real.log ((l0 : ℝ) + 2) := by gcongr; linarith
  unfold LL
  refine ⟨by linarith, by linarith, by linarith [mul_nonneg (by linarith : 0 ≤ (l0 : ℝ) + 1) (by linarith : 0 ≤ Real.log ((l0 : ℝ) + 2))], by linarith, h4⟩

theorem al_ratio_low (l : ℕ) {k b R : ℝ} (hk : 0 < k) (hb : 0 < b) (hbR : b ≤ R) (hkR : k * R ≤ 1 / 2) :
    9 / 25 * (b / R) ^ (2 * l + 3) ≤ alSq l k b / alSq l k R := by
  have hR := hb.trans_le hbR
  have h1 := (al_bounds l hk hb (le_trans (by gcongr) hkR)).1
  have h2 := (al_bounds l hk hR hkR).2
  rw [le_div_iff₀ (alSq_pos l hk hR hkR)]
  have hf : (0 : ℝ) < ((2 * l + 1)‼ : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  refine le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) (le_trans (le_of_eq ?_) h1)
  rw [div_pow]; have : 2 * (l : ℝ) + 3 ≠ 0 := by positivity
  field_simp
  try norm_num

theorem exp_of_log {c : ℝ} (hc : 0 < c) (x : ℝ) : c * Real.exp x = Real.exp (Real.log c + x) := by rw [Real.exp_add, Real.exp_log hc]

namespace FM
variable (F : FM)

theorem B_low : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ n l0 : ℕ, 2 ≤ n → ∀ K Kb : XR F.R →L[ℂ] XR F.R, KB F Kb → F.CG * ‖K‖ ≤ 1 / 2 →
    ‖K - Kb‖ ≤ Real.exp (-(C₀ * LL n l0)) → ∀ h : JJ n l0 → ℝ, Real.exp (-(C₀ * LL n l0)) * nm h ≤ nm (BB (n := n) K Kb *ᵥ h) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 12 + 3 * |Real.log F.k| + 3 * |Real.log F.R| := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨cb, hcb⟩ : ∃ cb, cb = 3 * Real.log (F.R / F.b) := ⟨_, rfl⟩
  have hb := F.hb
  have hR := F.hR
  have hcb0 : 0 ≤ cb := by rw [hcb]; have := Real.log_nonneg ((one_le_div hb).mpr F.hbR); positivity
  obtain ⟨Ck, hCk⟩ : ∃ Ck, Ck = 2 + 512 * (F.CW ^ 2 * (2 * F.CG)⁻¹ ^ 2) := ⟨_, rfl⟩
  have hCk2 : 2 ≤ Ck := by rw [hCk]; have : 0 ≤ 512 * (F.CW ^ 2 * (2 * F.CG)⁻¹ ^ 2) := by positivity
                           linarith
  have hlCk : 0 ≤ Real.log Ck := Real.log_nonneg (by linarith)
  obtain ⟨C', hC'⟩ : ∃ C', C' = 2 + 2 * c + 2 * cb + 2 * Real.log (25 / 9) + 2 * Real.log Ck + 8 := ⟨_, rfl⟩
  have hl9 : 0 ≤ Real.log (25 / 9) := Real.log_nonneg (by norm_num)
  have hC'0 : 8 ≤ C' := by rw [hC']; linarith
  obtain ⟨Cq, hCq⟩ : ∃ Cq, Cq = 256 * (8 * F.CG * F.CW) * 2 + 1 := ⟨_, rfl⟩
  have hCG := F.CG_nonneg
  have hCW := F.CW_nonneg
  have hCq1 : 1 ≤ Cq := by rw [hCq]; have : 0 ≤ 256 * (8 * F.CG * F.CW) * 2 := by positivity
                           linarith
  have hlCq : 0 ≤ Real.log Cq := Real.log_nonneg hCq1
  refine ⟨C' + 2 * Real.log Cq + 8 + 2, by linarith, fun n l0 hn K Kb hKb hK hQ h => ?_⟩
  obtain ⟨L, hL⟩ : ∃ L, L = LL n l0 := ⟨_, rfl⟩
  obtain ⟨f1, f2, f3, f4, f5⟩ := LL_facts (l0 := l0) hn
  rw [← hL] at f1 f2 f3 f4 hQ ⊢
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hcard : (Fintype.card (WI n) : ℝ) ≤ 16 * (n : ℝ) ^ 4 := by
    have : (Fintype.card (WI n) : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := by exact_mod_cast WI_card n
    calc _ ≤ ((n : ℝ) + 1) ^ 4 := this
      _ ≤ (2 * (n : ℝ)) ^ 4 := by gcongr; linarith
      _ = _ := by ring
  have hcardJ : (Fintype.card (JJ n l0) : ℝ) ≤ 16 * (n : ℝ) ^ 4 := le_trans (by exact_mod_cast Fintype.card_subtype_le _) hcard
  have hn8 : (n : ℝ) ^ 8 = Real.exp (8 * Real.log n) := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hn0]
  -- zero outer potential
  have h0 := B0_low (n := n) (l0 := l0) hKb hcard (Ωs := Real.exp (-(2 * L + c * (l0 + 1)))) (rs := 9 / 25 * Real.exp (-(cb * (l0 + 1)))) (by positivity)
    (by positivity) (fun j => by
      have h1 := (omega_decay j.1.1 F.hk hR F.hkR).1
      rw [← hc] at h1
      have hp := F.Om_pos (j.1.1 : ℕ)
      rw [Om] at hp ⊢
      rw [← Real.le_log_iff_exp_le hp]
      refine le_trans ?_ h1
      have hj : ((j.1.1 : ℕ) : ℝ) ≤ l0 := by exact_mod_cast j.2
      have hj0 : (0 : ℝ) ≤ ((j.1.1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h2 : Real.log (((j.1.1 : ℕ) : ℝ) + 1) ≤ Real.log ((l0 : ℝ) + 2) := Real.log_le_log (by positivity) (by linarith)
      have h3 : 0 ≤ Real.log (((j.1.1 : ℕ) : ℝ) + 1) := Real.log_nonneg (by linarith)
      have h4 : ((j.1.1 : ℕ) : ℝ) * Real.log (((j.1.1 : ℕ) : ℝ) + 1) ≤ L := le_trans (by gcongr; linarith) f4
      have h5 : c * (((j.1.1 : ℕ) : ℝ) + 1) ≤ c * (l0 + 1) := by gcongr
      linarith) (fun j => by
      refine le_trans ?_ (al_ratio_low j.1.1 F.hk hb F.hbR F.hkR)
      have hq0 : 0 < F.b / F.R := by positivity
      have hq1 : F.b / F.R ≤ 1 := (div_le_one hR).mpr F.hbR
      have e1 : Real.exp (-(cb * ((l0 : ℝ) + 1))) = (F.b / F.R) ^ (3 * (l0 + 1)) := by
        rw [← Real.exp_log (pow_pos hq0 _), Real.log_pow, hcb]
        congr 1
        rw [show F.R / F.b = (F.b / F.R)⁻¹ by rw [inv_div], Real.log_inv]; push_cast; ring
      rw [e1]
      have hj := j.2
      have := pow_le_pow_of_le_one hq0.le hq1 (show 2 * (j.1.1 : ℕ) + 3 ≤ 3 * (l0 + 1) by omega)
      gcongr) h
  have hκ : 2 + 2 * ((16 * (n : ℝ) ^ 4) ^ 2 * F.CW ^ 2 * (2 * F.CG)⁻¹ ^ 2) ≤ Ck * (n : ℝ) ^ 8 := by
    have a1 : (1 : ℝ) ≤ (n : ℝ) ^ 8 := one_le_pow₀ hn1
    rw [hCk]
    calc _ = 2 * 1 + 512 * (F.CW ^ 2 * (2 * F.CG)⁻¹ ^ 2) * (n : ℝ) ^ 8 := by ring
      _ ≤ 2 * (n : ℝ) ^ 8 + 512 * (F.CW ^ 2 * (2 * F.CG)⁻¹ ^ 2) * (n : ℝ) ^ 8 := by gcongr
      _ = _ := by ring
  have h1 : Real.exp (-(C' * L)) * nm h ≤ nm (BB (n := n) Kb Kb *ᵥ h) := by
    have a1 := h0.trans (mul_le_mul_of_nonneg_right hκ (nm_nonneg _))
    have hCkn : 0 < Ck * (n : ℝ) ^ 8 := by positivity
    have a2 : Ck * (n : ℝ) ^ 8 * Real.exp (-(C' * L)) ≤ Real.exp (-(2 * L + c * (l0 + 1))) * (9 / 25 * Real.exp (-(cb * (l0 + 1)))) := by
      have e2 : (9 / 25 : ℝ) = Real.exp (-Real.log (25 / 9)) := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      rw [hn8, e2, ← Real.exp_add, ← Real.exp_add, mul_assoc, ← Real.exp_add, exp_of_log (by linarith)]
      apply Real.exp_le_exp.mpr
      have b1 := mul_le_mul_of_nonneg_left f2 hc0
      have b2 := mul_le_mul_of_nonneg_left f2 hcb0
      have b3 := mul_le_mul_of_nonneg_left f1 hl9
      have b4 := mul_le_mul_of_nonneg_left f1 hlCk
      have b5 : C' * L = 2 * L + c * (2 * L) + cb * (2 * L) + Real.log (25 / 9) * (2 * L) + Real.log Ck * (2 * L) + 8 * L := by rw [hC']; ring
      rw [b5]; linarith
    refine le_of_mul_le_mul_left ?_ hCkn
    calc _ = Ck * (n : ℝ) ^ 8 * Real.exp (-(C' * L)) * nm h := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right a2 (nm_nonneg _)).trans a1
  -- perturbation
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = ‖K - Kb‖ := ⟨_, rfl⟩
  rw [← hQd] at hQ
  have hQ0 : 0 ≤ Q := by rw [hQd]; exact norm_nonneg _
  have h2 : nm ((BB (n := n) K Kb - BB Kb Kb) *ᵥ h) ≤ 256 * (n : ℝ) ^ 8 * (8 * F.CG * F.CW * Q) * nm h := by
    have hη : 0 ≤ 8 * F.CG * F.CW * Q := by positivity
    have a1 : ∀ c, |((BB (n := n) K Kb - BB Kb Kb) *ᵥ h) c| ≤ 16 * (n : ℝ) ^ 4 * (8 * F.CG * F.CW * Q) * nm h := by
      intro c
      refine (dot_le _ h).trans (mul_le_mul_of_nonneg_right ?_ (nm_nonneg _))
      refine (nm_le_of_abs hη fun j => ?_).trans (by gcongr)
      have := B_pert hK hKb c j
      rw [hQd]; exact this
    refine (nm_le_of_abs (by have := nm_nonneg h; positivity) a1).trans ?_
    have := nm_nonneg h
    calc _ ≤ 16 * (n : ℝ) ^ 4 * (16 * (n : ℝ) ^ 4 * (8 * F.CG * F.CW * Q) * nm h) := by gcongr
      _ = _ := by ring
  have h3 : 256 * (n : ℝ) ^ 8 * (8 * F.CG * F.CW * Q) ≤ 1 / 2 * Real.exp (-(C' * L)) := by
    have a1 : 256 * (8 * F.CG * F.CW) * 2 ≤ Cq := by rw [hCq]; linarith
    have a2 : Cq * ((n : ℝ) ^ 8 * Real.exp (-((C' + 2 * Real.log Cq + 8 + 2) * L))) ≤ Real.exp (-(C' * L)) := by
      rw [hn8, ← Real.exp_add, exp_of_log (by linarith)]
      apply Real.exp_le_exp.mpr
      have b4 := mul_le_mul_of_nonneg_left f1 hlCq
      have b5 : (C' + 2 * Real.log Cq + 8 + 2) * L = C' * L + Real.log Cq * (2 * L) + 8 * L + 2 * L := by ring
      rw [b5]; linarith
    calc _ = 1 / 2 * ((256 * (8 * F.CG * F.CW) * 2) * ((n : ℝ) ^ 8 * Q)) := by ring
      _ ≤ 1 / 2 * (Cq * ((n : ℝ) ^ 8 * Real.exp (-((C' + 2 * Real.log Cq + 8 + 2) * L)))) := by gcongr
      _ ≤ _ := by gcongr
  have h4 : nm (BB (n := n) Kb Kb *ᵥ h) ≤ nm (BB (n := n) K Kb *ᵥ h) + nm ((BB (n := n) K Kb - BB Kb Kb) *ᵥ h) := by
    have e : BB (n := n) Kb Kb *ᵥ h = BB (n := n) K Kb *ᵥ h - (BB (n := n) K Kb - BB Kb Kb) *ᵥ h := by rw [sub_mulVec]; abel
    rw [e]; exact nm_sub _ _
  have h5 := mul_le_mul_of_nonneg_right h3 (nm_nonneg h)
  have h6 : Real.exp (-((C' + 2 * Real.log Cq + 8 + 2) * L)) ≤ 1 / 2 * Real.exp (-(C' * L)) := by
    have e : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [e, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    have := Real.log_two_lt_d9
    have : 0 ≤ Real.log Cq * L := by have : 0 ≤ L := by linarith
                                     positivity
    have b5 : (C' + 2 * Real.log Cq + 8 + 2) * L = C' * L + 2 * (Real.log Cq * L) + 8 * L + 2 * L := by ring
    rw [b5]; linarith
  have h7 := mul_le_mul_of_nonneg_right h6 (nm_nonneg h)
  linarith

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.B_low
