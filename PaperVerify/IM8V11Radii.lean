import PaperVerify.IM8PmScale

/-!
# A generalization of `radii`

`radii` requires `n/W ≤ J` and `64Wp₂ ≤ n`. Here `n/W` is replaced by an arbitrary real `X` (`0 ≤ X ≤ n`,
`64 p₂ ≤ X ≤ J`), and the last item of the conclusion is `Bt ≤ e^{-X/32}`. The proof is that of `radii`.
-/

open Filter Topology

namespace PaperVerify.IM8

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- Choice of radii and constants. -/
theorem radiiX (C K₂ Cs : ℝ) (hC : 1 ≤ C) (hK₂ : 1 ≤ K₂) (hCs : 0 ≤ Cs) : ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ A ≥ A₀, ∀ (n : ℕ) (X : ℝ), 8 ≤ n → 0 ≤ X → X ≤ n → ∀ (p4 p6 g p₂ : ℝ), A * (1 + Real.log n) ≤ p4 → p4 ≤ p6 → 12 * p6 ≤ g → p6 ≤ p₂ → 64 * p₂ ≤ X →
    ∀ (J m : ℕ), X ≤ J → J ≤ 2 * m + 2 → ∀ e : ℝ, 0 ≤ e → e ≤ 1 →
    ∃ (β Rv Rx RY Θ Q Bt BY : ℝ), 0 < β ∧ β ≤ 1 ∧ 0 < Rv ∧ Rv ≤ 1 / 2 ∧ Rv ≤ Real.exp (-p6) ∧ C * (n : ℝ) ^ 88 * β⁻¹ * (Rv ^ 2)⁻¹ * Real.exp (3 * p4 + 3 * p6) ≤ Q ∧ Cs * Rv ≤ Real.exp (-p6) ∧
      Cs * Rx ≤ Real.exp (-p₂) ∧ K₂ * (n : ℝ) ^ 20 * RY ≤ Real.exp (-p₂) ∧ 1 ≤ Θ ∧ 4 * Real.exp p₂ ≤ Θ ∧ K₂ * (n : ℝ) ^ 10 * (Q / Θ + 1) ≤ Real.exp g ∧
      0 < Rx ∧ Rx ≤ 1 / 2 ∧ Rx ≤ Real.exp (-p6) ∧ 0 < RY ∧ RY ≤ 1 / 2 ∧ RY ≤ Real.exp (-p6) ∧
      C * (n : ℝ) ^ 16 * Θ * (e * ((1 / 2) ^ m + Real.exp (-(n / 4)))) ≤ Bt ∧ Real.exp (-n) ≤ Bt ∧ C * (n : ℝ) ^ 16 * Θ * RY ≤ BY ∧ Real.exp (-n) ≤ BY ∧
      4 * Bt ≤ Rx / 2 ∧ C * (n : ℝ) ^ 84 * (Rx⁻¹ + β * RY⁻¹) * BY ≤ 1 / 20 ∧ C * (n : ℝ) ^ 84 * (Rx⁻¹ + β * RY⁻¹) * Bt ≤ 1 / 20 ∧
      C * (n : ℝ) ^ 40 * Rx⁻¹ * (4 * Bt) ≤ 1 / 20 ∧ β * (C * (n : ℝ) ^ 16 * Θ) ≤ 1 / 2 ∧ Bt ≤ Real.exp (-(X / 32)) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1000 * C ^ 2 * K₂ * (Cs + 1) := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by
    have h1 : 1 ≤ C ^ 2 := one_le_pow₀ hC
    have h2 : 1 ≤ C ^ 2 * K₂ := one_le_mul_of_one_le_of_one_le h1 hK₂
    have h3 : 1 ≤ C ^ 2 * K₂ * (Cs + 1) := one_le_mul_of_one_le_of_one_le h2 (by linarith)
    rw [hB]; nlinarith
  have hlB : 0 ≤ Real.log B := Real.log_nonneg hB1
  refine ⟨Real.log B + 100, by linarith, fun A hA n X hn8 hX0 hXn p4 p6 g p₂ hp4 hp46 hg hp62 htop J m hJ hJm e he0 he1 => ?_⟩
  have hn1' : 1 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1'
  have hn0 : (0 : ℝ) < n := by linarith
  have hL : 0 ≤ Real.log n := Real.log_nonneg hn1
  -- the main polynomial bounds
  have hmain : Real.log B + (100 : ℕ) * Real.log n ≤ p6 := by
    refine le_trans ?_ (hp4.trans hp46)
    have : (Real.log B + 100) * (1 + Real.log n) ≤ A * (1 + Real.log n) := by gcongr
    push_cast; nlinarith
  have hP : B * (n : ℝ) ^ 100 ≤ Real.exp p6 := poly_exp hn1' (by linarith) hmain
  have hp60 : 0 ≤ p6 := by have := hmain; push_cast at this; nlinarith
  have hp40 : 0 ≤ p4 := by
    have : 0 ≤ A := by linarith
    exact le_trans (by positivity) hp4
  have hp₂0 : 0 ≤ p₂ := by linarith
  have hnn : ∀ a : ℕ, a ≤ 100 → (n : ℝ) ^ a ≤ (n : ℝ) ^ 100 := fun a ha => pow_le_pow_right₀ hn1 ha
  have hn100 : (1 : ℝ) ≤ (n : ℝ) ^ 100 := one_le_pow₀ hn1
  have hC0 : 0 < C := by linarith
  have hC2 : C ≤ C ^ 2 := by nlinarith
  -- comparison of constants: `T ≤ B`
  have hBc : ∀ T : ℝ, 0 ≤ T → T ≤ B → ∀ a : ℕ, a ≤ 100 → T * (n : ℝ) ^ a ≤ Real.exp p6 := fun T hT0 hT a ha =>
    le_trans (mul_le_mul hT (hnn a ha) (by positivity) (by linarith)) hP
  have hT1 : 1000 * C ^ 2 ≤ B := by
    rw [hB]
    have : 1 ≤ K₂ * (Cs + 1) := one_le_mul_of_one_le_of_one_le hK₂ (by linarith)
    calc 1000 * C ^ 2 = 1000 * C ^ 2 * 1 := (mul_one _).symm
      _ ≤ 1000 * C ^ 2 * (K₂ * (Cs + 1)) := by gcongr
      _ = _ := by ring
  have hT2 : 1000 * K₂ * C ≤ B := by
    rw [hB]
    calc 1000 * K₂ * C ≤ 1000 * K₂ * C ^ 2 := by gcongr
      _ = 1000 * C ^ 2 * K₂ * 1 := by ring
      _ ≤ _ := by gcongr; linarith
  have hT3 : Cs + 1 ≤ B := by
    rw [hB]
    have : 1 ≤ 1000 * C ^ 2 * K₂ := by
      have h1 : 1 ≤ C ^ 2 := one_le_pow₀ hC
      have h2 : 1 ≤ C ^ 2 * K₂ := one_le_mul_of_one_le_of_one_le h1 hK₂
      nlinarith
    exact le_mul_of_one_le_left (by linarith) this
  have hE6 : (1000 : ℝ) ≤ Real.exp p6 := by
    have := hBc 1000 (by norm_num) (le_trans (by nlinarith [one_le_pow₀ (n := 2) hC]) hT1) 0 (by norm_num)
    simpa using this
  have hCsE : Cs ≤ Real.exp p6 := by
    have := hBc Cs hCs (by linarith) 0 (by norm_num)
    simpa using this
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp p6 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = Real.exp p₂ := ⟨_, rfl⟩
  have hEn : Real.exp (-p6) = E⁻¹ := by rw [Real.exp_neg, hE]
  have hGn : Real.exp (-p₂) = G⁻¹ := by rw [Real.exp_neg, hG]
  have hEG : E ≤ G := by rw [hE, hG]; exact Real.exp_le_exp.mpr hp62
  rw [← hE] at hE6 hCsE
  have hE0 : 0 < E := by linarith
  have hG0 : 0 < G := by linarith
  -- Gaussian part: `(1/2)^m`
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Real.exp (-(X / 4)) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact Real.exp_pos _
  have hhalf : (1 / 2 : ℝ) ^ m ≤ 2 * q := by
    have h1 : X ≤ 2 * m + 2 := hJ.trans (by exact_mod_cast hJm)
    have h2 : (1 / 2 : ℝ) ^ m = Real.exp (-(m * Real.log 2)) := by
      rw [show -((m : ℝ) * Real.log 2) = m * Real.log (1 / 2) by rw [one_div, Real.log_inv]; ring, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have h3 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    rw [h2, hq]
    conv_rhs => rw [h3]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h4 := Real.log_two_gt_d9
    have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
    nlinarith
  have hquart : Real.exp (-((n : ℝ) / 4)) ≤ q := by
    rw [hq]; apply Real.exp_le_exp.mpr
    linarith
  have hexpn : Real.exp (-(n : ℝ)) ≤ q := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hquart; linarith
  have hqG : q * G ^ 12 ≤ Real.exp (-(X / 32)) := by
    rw [hq, hG, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast; linarith
  have hqG1 : q * G ^ 12 ≤ 1 := hqG.trans (Real.exp_le_one_iff.mpr (by linarith))
  have hG1 : 1000 ≤ G := hE6.trans hEG
  have hPE : ∀ T : ℝ, 0 ≤ T → T ≤ B → ∀ a : ℕ, a ≤ 100 → T * (n : ℝ) ^ a ≤ E := by rw [hE]; exact hBc
  -- the choice
  obtain ⟨Bt, hBt⟩ : ∃ Bt, Bt = C * (n : ℝ) ^ 16 * (4 * G) * (3 * q) + q := ⟨_, rfl⟩
  have hBtu : Bt ≤ q * G ^ 3 := by
    have h1 : 13 * C * (n : ℝ) ^ 16 ≤ E := hPE (13 * C) (by positivity) (by nlinarith) 16 (by norm_num)
    have h2 : q ≤ C * (n : ℝ) ^ 16 * G * q := by
      have : 1 ≤ C * (n : ℝ) ^ 16 * G := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hn1)) (by linarith)
      exact le_mul_of_one_le_left hq0.le this
    calc Bt ≤ 13 * C * (n : ℝ) ^ 16 * G * q := by rw [hBt]; linarith
      _ ≤ G * G * q := by gcongr; exact h1.trans hEG
      _ = q * G ^ 2 * 1 := by ring
      _ ≤ q * G ^ 2 * G := by gcongr; linarith
      _ = _ := by ring
  have hBt0 : 0 < Bt := by rw [hBt]; positivity
  have hG2 : (1 : ℝ) ≤ G := by linarith
  have hsmallB : ∀ T : ℝ, 0 ≤ T → T ≤ B → ∀ a : ℕ, a ≤ 100 → T * (n : ℝ) ^ a * G ^ 2 * Bt ≤ 1 := by
    intro T hT0 hT a ha
    calc T * (n : ℝ) ^ a * G ^ 2 * Bt ≤ G * G ^ 2 * (q * G ^ 3) := by gcongr; exact (hPE T hT0 hT a ha).trans hEG
      _ = q * G ^ 6 := by ring
      _ ≤ q * G ^ 12 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG2 (by norm_num)) hq0.le
      _ ≤ 1 := hqG1
  have hBtG : Bt ≤ Real.exp (-(X / 32)) := by
    refine hBtu.trans (le_trans ?_ hqG)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG2 (by norm_num)) hq0.le
  have hi2 : (G ^ 2)⁻¹ ≤ (1000 * G)⁻¹ := inv_anti₀ (by linarith) (by nlinarith)
  have hG2i : (G ^ 2)⁻¹ ≤ 1 / 2 := by
    refine hi2.trans ?_
    rw [one_div]; apply inv_anti₀ (by norm_num); nlinarith
  have hEi : E⁻¹ ≤ 1 / 1000 := by rw [one_div]; exact inv_anti₀ (by norm_num) hE6
  have hE2 : (E ^ 2)⁻¹ ≤ E⁻¹ := by apply inv_anti₀ hE0; nlinarith
  have hGE2 : (G ^ 2)⁻¹ ≤ E⁻¹ := by apply inv_anti₀ hE0; nlinarith
  obtain ⟨RY, hRY⟩ : ∃ RY, RY = (4 * G ^ 3 * E)⁻¹ := ⟨_, rfl⟩
  have hRY0 : 0 < RY := by rw [hRY]; positivity
  have hRYi : RY⁻¹ = 4 * G ^ 3 * E := by rw [hRY, inv_inv]
  have hRYE : RY ≤ E⁻¹ := by
    rw [hRY]; apply inv_anti₀ hE0
    have : 1 ≤ 4 * G ^ 3 := by have := one_le_pow₀ (n := 3) hG2; linarith
    nlinarith
  refine ⟨(4 * G * E)⁻¹, (E ^ 2)⁻¹, (G ^ 2)⁻¹, RY, 4 * G, C * (n : ℝ) ^ 88 * (4 * G * E) * E ^ 4 * Real.exp (3 * p4 + 3 * p6), Bt, C * (n : ℝ) ^ 16 * (4 * G) * RY,
    by positivity, ?_, by positivity, by linarith, by rw [hEn]; exact hE2, ?_, ?_, ?_, ?_, by linarith, by rw [hG], ?_, by positivity, hG2i, by rw [hEn]; exact hGE2, hRY0, by linarith, by rw [hEn]; exact hRYE, ?_, ?_, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, hBtG⟩
  · refine inv_le_one_of_one_le₀ ?_; nlinarith
  · refine le_of_eq ?_; rw [inv_inv, inv_pow, inv_inv]; ring
  · rw [hEn]
    calc Cs * (E ^ 2)⁻¹ ≤ E * (E ^ 2)⁻¹ := by gcongr
      _ = _ := by field_simp
  · rw [hGn]
    calc Cs * (G ^ 2)⁻¹ ≤ G * (G ^ 2)⁻¹ := by gcongr; exact hCsE.trans hEG
      _ = _ := by field_simp
  · rw [hGn, hRY]
    have h1 := hPE K₂ (by linarith) (le_trans (by nlinarith) hT2) 20 (by norm_num)
    calc K₂ * (n : ℝ) ^ 20 * (4 * G ^ 3 * E)⁻¹ ≤ E * (4 * G ^ 3 * E)⁻¹ := by gcongr
      _ = G⁻¹ * (4 * G ^ 2)⁻¹ := by field_simp
      _ ≤ G⁻¹ * 1 := by gcongr; apply inv_le_one_of_one_le₀; nlinarith
      _ = _ := mul_one _
  · have h1 : C * (n : ℝ) ^ 88 * (4 * G * E) * E ^ 4 * Real.exp (3 * p4 + 3 * p6) / (4 * G) = C * (n : ℝ) ^ 88 * E ^ 5 * Real.exp (3 * p4 + 3 * p6) := by field_simp
    have h2 : Real.exp (3 * p4 + 3 * p6) ≤ E ^ 6 := by
      rw [hE, ← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast; linarith
    have h3 : E ^ 12 ≤ Real.exp g := by rw [hE, ← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast; linarith
    have h4 : 2 * K₂ * C * (n : ℝ) ^ 98 ≤ E := hPE (2 * K₂ * C) (by positivity) (le_trans (by gcongr; norm_num) hT2) 98 (by norm_num)
    have h5 : 1 ≤ C * (n : ℝ) ^ 88 * E ^ 11 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hn1)) (one_le_pow₀ (by linarith))
    rw [h1]
    calc K₂ * (n : ℝ) ^ 10 * (C * (n : ℝ) ^ 88 * E ^ 5 * Real.exp (3 * p4 + 3 * p6) + 1) ≤ K₂ * (n : ℝ) ^ 10 * (C * (n : ℝ) ^ 88 * E ^ 5 * E ^ 6 + C * (n : ℝ) ^ 88 * E ^ 11) := by gcongr
      _ = (2 * K₂ * C * (n : ℝ) ^ 98) * E ^ 11 := by ring
      _ ≤ E * E ^ 11 := by gcongr
      _ = E ^ 12 := by ring
      _ ≤ _ := h3
  · rw [hBt]
    have h1 : e * ((1 / 2 : ℝ) ^ m + Real.exp (-(n / 4))) ≤ 1 * (2 * q + q) := by gcongr
    calc _ ≤ C * (n : ℝ) ^ 16 * (4 * G) * (1 * (2 * q + q)) := by gcongr
      _ = C * (n : ℝ) ^ 16 * (4 * G) * (3 * q) := by ring
      _ ≤ _ := by linarith
  · rw [hBt]; have : 0 ≤ C * (n : ℝ) ^ 16 * (4 * G) * (3 * q) := by positivity
    linarith
  · have h1 : C * (n : ℝ) ^ 16 * (4 * G) * RY = C * (n : ℝ) ^ 16 * (G ^ 2 * E)⁻¹ := by rw [hRY]; field_simp
    rw [h1]
    have h2 : Real.exp (-(n : ℝ)) ≤ (G ^ 2 * E)⁻¹ := by
      have h3 : G ^ 2 * E = Real.exp (2 * p₂ + p6) := by rw [hG, hE, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; rfl
      rw [h3, ← Real.exp_neg]; apply Real.exp_le_exp.mpr
      linarith
    refine h2.trans (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hn1)))
  · have h1 := hsmallB 8 (by norm_num) (by nlinarith [one_le_pow₀ (n := 2) hC]) 0 (by norm_num)
    rw [pow_zero, mul_one] at h1
    rw [show (G ^ 2)⁻¹ / 2 = 1 / (2 * G ^ 2) by field_simp, le_div_iff₀ (by positivity)]
    linarith
  · have h1 : C * (n : ℝ) ^ 84 * ((G ^ 2)⁻¹⁻¹ + (4 * G * E)⁻¹ * RY⁻¹) * (C * (n : ℝ) ^ 16 * (4 * G) * RY) = 2 * C ^ 2 * (n : ℝ) ^ 100 * E⁻¹ := by
      rw [hRYi, hRY, inv_inv]; field_simp; ring
    rw [h1]
    have h2 := hPE (40 * C ^ 2) (by positivity) (le_trans (by gcongr; norm_num) hT1) 100 le_rfl
    rw [← div_eq_mul_inv, div_le_iff₀ hE0]; linarith
  · have h1 : (G ^ 2)⁻¹⁻¹ + (4 * G * E)⁻¹ * RY⁻¹ = 2 * G ^ 2 := by rw [hRYi, inv_inv]; field_simp; ring
    rw [h1]
    have h2 := hsmallB (40 * C) (by positivity) (le_trans (by have hCC := le_self_pow₀ hC (by norm_num : (2 : ℕ) ≠ 0); linarith) hT1) 84 (by norm_num)
    linarith
  · rw [inv_inv]
    have h2 := hsmallB (80 * C) (by positivity) (le_trans (by have hCC := le_self_pow₀ hC (by norm_num : (2 : ℕ) ≠ 0); linarith) hT1) 40 (by norm_num)
    linarith
  · have h2 := hPE (2 * C) (by positivity) (le_trans (by have hCC := le_self_pow₀ hC (by norm_num : (2 : ℕ) ≠ 0); linarith) hT1) 16 (by norm_num)
    have h3 : (4 * G * E)⁻¹ * (C * (n : ℝ) ^ 16 * (4 * G)) = C * (n : ℝ) ^ 16 / E := by field_simp
    rw [h3, div_le_iff₀ hE0]; linarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.radiiX
