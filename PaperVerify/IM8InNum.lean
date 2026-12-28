import PaperVerify.IM8InCirc

/-!
# Scales in lem:inner, Steps 2–3

`N ≈ p₂₀`, `J₀ ≈ p₃₀`, `K ≈ p₃₂`, `p = p₄₃`, `g ≈ p₁₃`.
**`circ_num`**: for `κ` sufficiently small (depending only on `σ, c, β, C`), if `κ^{-1}(1+log n), κ^{-1}g ≤ N`,
`κ^{-1}N ≤ J₀`, `κ^{-1}J₀ ≤ K` and `κ^{-1}K log n ≤ p ≤ n`, then the right-hand side of `circ_sep` is `≤ e^{-κN}`.
-/

namespace PaperVerify.IM8

/-- Bound for `δ`. -/
theorem num_dl {n m : ℕ} {L p c g G ε h : ℝ} (hn : 8 ≤ n) (hL : L = Real.log n) (hc : 0 < c) (hc1 : c ≤ 1) (hLc : 32 / c ≤ L) (hpL : L ≤ p) (hp1 : 16 / c ≤ p)
    (hm : m = ⌈p / L⌉₊) (hg : g + L + 3 ≤ p) (hG0 : 0 ≤ G) (hG : G ≤ Real.exp g) (hε : ε ≤ Real.exp (-(c * p))) (hh : h = ((n : ℝ) ^ 3)⁻¹) :
    (2 * Real.exp 1) ^ m * (ε + (2 * n + 1) * (G * (2 * (h * n) ^ (m + 1)))) ≤ Real.exp (-(c * p / 2)) := by
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hLc
  have hp0 : 0 < p := by linarith
  have hen : Real.exp L = n := by rw [hL, Real.exp_log hn0]
  have hm1 : p ≤ m * L := by rw [← div_le_iff₀ hL0, hm]; exact Nat.le_ceil _
  have hm2 : (m : ℝ) ≤ 2 * p / L := by
    have h1 : (m : ℝ) < p / L + 1 := by rw [hm]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ p / L := (one_le_div hL0).mpr hpL
    have h3 : 2 * p / L = p / L + p / L := by ring
    linarith
  have e1 : (2 * Real.exp 1) ^ m ≤ Real.exp (c * p / 8) := by
    have h1 : 2 * Real.exp 1 ≤ Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]; have := Real.exp_one_gt_d9; have := Real.exp_pos 1; nlinarith
    calc _ ≤ Real.exp 2 ^ m := by gcongr
      _ = Real.exp (m * 2) := by rw [Real.exp_nat_mul]
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have h2 : 2 * p / L ≤ c * p / 16 := by
            rw [div_le_iff₀ hL0]
            have h3 : 32 ≤ c * L := by rw [div_le_iff₀ hc] at hLc; linarith
            nlinarith
          linarith
  have e2 : (h * n) ^ (m + 1) ≤ Real.exp (-(2 * p)) := by
    have h1 : h * n = Real.exp (-(2 * L)) := by
      rw [hh, Real.exp_neg, show (2 : ℝ) * L = ((2 : ℕ) : ℝ) * L by norm_num, Real.exp_nat_mul, hen]; field_simp
    rw [h1, ← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
    push_cast; nlinarith
  have hhn : 0 ≤ h * n := by rw [hh]; positivity
  have e3 : (2 * (n : ℝ) + 1) * (G * (2 * (h * n) ^ (m + 1))) ≤ Real.exp (-(c * p)) := by
    have h1 : (2 * (n : ℝ) + 1) * 2 ≤ Real.exp (L + 3) := by
      rw [Real.exp_add, hen]
      have h2 : (6 : ℝ) ≤ Real.exp 3 := by
        have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]; have := Real.exp_one_gt_d9
        calc (6 : ℝ) ≤ 2 ^ 3 := by norm_num
          _ ≤ _ := by gcongr <;> first | assumption | positivity | (norm_cast; omega) | linarith
      nlinarith
    calc _ = ((2 * (n : ℝ) + 1) * 2) * (G * (h * n) ^ (m + 1)) := by ring
      _ ≤ Real.exp (L + 3) * (Real.exp g * Real.exp (-(2 * p))) := by gcongr
      _ = Real.exp (L + 3 + (g + -(2 * p))) := by rw [Real.exp_add (L + 3), Real.exp_add g]
      _ ≤ _ := by apply Real.exp_le_exp.mpr; nlinarith
  rcases le_or_gt (ε + (2 * n + 1) * (G * (2 * (h * n) ^ (m + 1)))) 0 with hneg | hpos
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg) (Real.exp_pos _).le
  calc _ ≤ Real.exp (c * p / 8) * (Real.exp (-(c * p)) + Real.exp (-(c * p))) :=
        mul_le_mul e1 (by linarith [e3, hε]) hpos.le (by positivity)
    _ = 2 * Real.exp (c * p / 8 + -(c * p)) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp 1 * Real.exp (c * p / 8 + -(c * p)) := by gcongr <;> first | assumption | positivity | (have := Real.exp_one_gt_d9; linarith) | linarith
    _ ≤ _ := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have : 16 ≤ c * p := by rw [div_le_iff₀ hc] at hp1; linarith
        linarith

theorem num_fin {C β Γ x1 y1 x2 y2 A1 A2 E1 E2 M4 w z : ℝ} (hC : 0 ≤ C) (hβ : 0 < β) (hβ1 : β < 1) (h1 : 0 ≤ A1) (h2 : 0 ≤ A2) (h3 : 0 ≤ E1) (h4 : 0 ≤ E2)
    (a1 : A1 ≤ Real.exp x1) (a2 : A2 ≤ Real.exp x2) (b1 : E1 ≤ Real.exp (-y1)) (b2 : E2 ≤ Real.exp (-y2)) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hM : 0 ≤ M4) (hw : M4 * (3 * C) ≤ Real.exp w)
    (z1 : w + x1 + z ≤ β * y1) (z2 : w + x2 + z ≤ β * y2) :
    M4 * (2 * (C * A1 ^ (1 - β) * E1 ^ β) + C * A2 ^ (1 - β) * E2 ^ β) ≤ Real.exp (-z) := by
  have r : ∀ {A E x y : ℝ}, 0 ≤ A → 0 ≤ E → A ≤ Real.exp x → E ≤ Real.exp (-y) → 0 ≤ x → w + x + z ≤ β * y → A ^ (1 - β) * E ^ β ≤ Real.exp (-(w + z)) := by
    intro A E x y hA hE ha he hx hz
    have k1 : A ^ (1 - β) ≤ Real.exp x := by
      calc A ^ (1 - β) ≤ Real.exp x ^ (1 - β) := Real.rpow_le_rpow hA ha (by linarith)
        _ = Real.exp (x * (1 - β)) := by rw [Real.exp_mul]
        _ ≤ _ := by apply Real.exp_le_exp.mpr; nlinarith
    have k2 : E ^ β ≤ Real.exp (-(β * y)) := by
      calc E ^ β ≤ Real.exp (-y) ^ β := Real.rpow_le_rpow hE he hβ.le
        _ = Real.exp (-y * β) := by rw [Real.exp_mul]
        _ = _ := by congr 1; ring
    calc _ ≤ Real.exp x * Real.exp (-(β * y)) := mul_le_mul k1 k2 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (x + -(β * y)) := by rw [Real.exp_add]
      _ ≤ _ := by apply Real.exp_le_exp.mpr; linarith
  have r1 := r h1 h3 a1 b1 hx1 z1
  have r2 := r h2 h4 a2 b2 hx2 z2
  calc _ = M4 * (2 * (C * (A1 ^ (1 - β) * E1 ^ β)) + C * (A2 ^ (1 - β) * E2 ^ β)) := by ring
    _ ≤ M4 * (2 * (C * Real.exp (-(w + z))) + C * Real.exp (-(w + z))) := by gcongr
    _ = (M4 * (3 * C)) * Real.exp (-(w + z)) := by ring
    _ ≤ Real.exp w * Real.exp (-(w + z)) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

set_option maxHeartbeats 1000000 in
theorem num_E1 {n N J0 : ℕ} {L G Γ D δ c p κ g h E1 : ℝ} (hn : 8 ≤ n) (hL : L = Real.log n) (hL1 : 1 ≤ L) (hN : 1 ≤ N) (hNn : 3 * N ≤ n) (hG0 : 0 ≤ G) (hG : G ≤ Real.exp g)
    (hg : g ≤ κ * N) (hΓ0 : 0 ≤ Γ) (hΓ : Real.log (8 * Γ + 1) ≤ κ * N) (hD : 1 ≤ D) (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 50) (hκD : κ ≤ (D ^ 2 * Real.exp 6)⁻¹) (hκc : 200 * κ ≤ c)
    (hJ : (N : ℝ) ≤ κ * J0) (hp : (N : ℝ) * L ≤ κ * p) (hN40 : (40 : ℝ) ≤ N) (hh : h = ((n : ℝ) ^ 3)⁻¹) (hδ0 : 0 ≤ δ) (hδ : δ ≤ Real.exp (-(c * p / 2)))
    (hE : E1 = 2 * (9 ^ N * ((1 + 2 * (n : ℝ)) ^ (3 * N) * ((3 * N).factorial * ((h ^ (3 * N))⁻¹ * δ))) + 4 * G * Γ * D ^ N * (N / (J0 : ℝ)) ^ (N - N / 2)) + G * Γ * (1 / 2) ^ (N / 2 + 1)) :
    E1 ≤ Real.exp (-((N : ℝ) / 8)) := by
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hen : Real.exp L = n := by rw [hL, Real.exp_log hn0]
  have hN0 : (0 : ℝ) < N := by linarith
  have hNL : (N : ℝ) ≤ N * L := le_mul_of_one_le_right hN0.le hL1
  have npow : ∀ k : ℕ, (n : ℝ) ^ k = Real.exp (k * L) := fun k => by rw [Real.exp_nat_mul, hen]
  have t1 : 2 * (9 ^ N * ((1 + 2 * (n : ℝ)) ^ (3 * N) * ((3 * N).factorial * ((h ^ (3 * N))⁻¹ * δ)))) ≤ Real.exp (-(N : ℝ)) := by
    have a1 : (9 : ℝ) ^ N ≤ Real.exp (3 * N) := by
      have : (9 : ℝ) ≤ Real.exp 3 := by
        have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]; have := Real.exp_one_gt_d9
        calc (9 : ℝ) ≤ 2.7 ^ 3 := by norm_num
          _ ≤ _ := by gcongr <;> first | assumption | positivity | (norm_cast; omega) | linarith
      calc (9 : ℝ) ^ N ≤ Real.exp 3 ^ N := by gcongr
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
    have a2 : (1 + 2 * (n : ℝ)) ^ (3 * N) ≤ Real.exp (6 * (N * L)) := by
      calc _ ≤ ((n : ℝ) ^ 2) ^ (3 * N) := by gcongr; nlinarith
        _ = _ := by rw [← pow_mul, npow]; congr 1; push_cast; ring
    have a3 : ((3 * N).factorial : ℝ) ≤ Real.exp (3 * (N * L)) := by
      calc ((3 * N).factorial : ℝ) ≤ ((3 * N : ℕ) : ℝ) ^ (3 * N) := by exact_mod_cast Nat.factorial_le_pow (3 * N)
        _ ≤ (n : ℝ) ^ (3 * N) := by gcongr <;> exact_mod_cast hNn
        _ = _ := by rw [npow]; congr 1; push_cast; ring
    have a4 : (h ^ (3 * N))⁻¹ = Real.exp (9 * (N * L)) := by
      rw [hh, inv_pow, inv_inv, ← pow_mul, npow]; congr 1; push_cast; ring
    rw [a4]
    calc _ ≤ Real.exp 1 * (Real.exp (3 * N) * (Real.exp (6 * (N * L)) * (Real.exp (3 * (N * L)) * (Real.exp (9 * (N * L)) * Real.exp (-(c * p / 2)))))) := by
          gcongr; have := Real.exp_one_gt_d9; linarith
      _ = Real.exp (1 + (3 * N + (6 * (N * L) + (3 * (N * L) + (9 * (N * L) + -(c * p / 2)))))) := by simp only [Real.exp_add]
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have h1 : 50 * ((N : ℝ) * L) ≤ c * p / 2 := by
            have hp0 : 0 ≤ p := by by_contra h; push_neg at h; nlinarith
            have h2 : 200 * κ * p ≤ c * p := by gcongr
            nlinarith
          nlinarith
  have gG : 8 * G * Γ ≤ Real.exp (2 * κ * N) := by
    calc 8 * G * Γ ≤ Real.exp g * (8 * Γ + 1) := by nlinarith [Real.exp_pos g]
      _ = Real.exp (g + Real.log (8 * Γ + 1)) := by rw [Real.exp_add, Real.exp_log (by linarith)]
      _ ≤ _ := by apply Real.exp_le_exp.mpr; linarith
  have t2 : 2 * (4 * G * Γ * D ^ N * (N / (J0 : ℝ)) ^ (N - N / 2)) ≤ Real.exp (-(N : ℝ)) := by
    have hJ0 : (0 : ℝ) < J0 := by by_contra h; push_neg at h; nlinarith
    have a1 : (N : ℝ) / J0 ≤ κ := by rw [div_le_iff₀ hJ0]; exact hJ
    obtain ⟨q, hq⟩ : ∃ q, q = N - N / 2 := ⟨_, rfl⟩
    have hq2 : N ≤ 2 * q := by omega
    have a2 : D ^ N * (N / (J0 : ℝ)) ^ q ≤ Real.exp (-(3 * N)) := by
      calc _ ≤ D ^ (2 * q) * ((D ^ 2 * Real.exp 6)⁻¹) ^ q := by gcongr; exact a1.trans hκD
        _ = Real.exp (-6) ^ q := by rw [mul_inv, mul_pow, pow_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, one_mul, Real.exp_neg]
        _ = Real.exp (q * -6) := by rw [Real.exp_nat_mul]
        _ ≤ _ := by apply Real.exp_le_exp.mpr; have : (N : ℝ) ≤ 2 * q := by exact_mod_cast hq2
                    linarith
    rw [← hq]
    calc _ = (8 * G * Γ) * (D ^ N * (N / (J0 : ℝ)) ^ q) := by ring
      _ ≤ Real.exp (2 * κ * N) * Real.exp (-(3 * N)) := by gcongr
      _ = Real.exp (2 * κ * N + -(3 * N)) := by rw [Real.exp_add]
      _ ≤ _ := by apply Real.exp_le_exp.mpr; nlinarith
  have t3 : G * Γ * (1 / 2) ^ (N / 2 + 1) ≤ Real.exp (-((N : ℝ) / 4)) := by
    have a1 : (1 / 2 : ℝ) ^ (N / 2 + 1) ≤ Real.exp (-(3 / 10 * N)) := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(3 / 5)) := by
        rw [Real.exp_neg, one_div]; apply inv_anti₀ (Real.exp_pos _)
        have h2 := Real.log_two_gt_d9
        rw [← Real.le_log_iff_exp_le (by norm_num)]; linarith
      calc _ ≤ Real.exp (-(3 / 5)) ^ (N / 2 + 1) := by gcongr
        _ = Real.exp (((N / 2 + 1 : ℕ) : ℝ) * -(3 / 5)) := by rw [Real.exp_nat_mul]
        _ ≤ _ := by
            apply Real.exp_le_exp.mpr
            have : (N : ℝ) ≤ 2 * ((N / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * (N / 2 + 1))
            linarith
    calc _ ≤ Real.exp (2 * κ * N) * Real.exp (-(3 / 10 * N)) := by gcongr; nlinarith
      _ = Real.exp (2 * κ * N + -(3 / 10 * N)) := by rw [Real.exp_add]
      _ ≤ _ := by apply Real.exp_le_exp.mpr; nlinarith
  have t4 : 3 * Real.exp (-((N : ℝ) / 4)) ≤ Real.exp (-((N : ℝ) / 8)) := by
    calc _ ≤ Real.exp 2 * Real.exp (-((N : ℝ) / 4)) := by
          gcongr; have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [this]; have := Real.exp_one_gt_d9; nlinarith
      _ = Real.exp (2 + -((N : ℝ) / 4)) := by rw [Real.exp_add]
      _ ≤ _ := by apply Real.exp_le_exp.mpr; linarith
  have t5 : Real.exp (-(N : ℝ)) ≤ Real.exp (-((N : ℝ) / 4)) := by apply Real.exp_le_exp.mpr; linarith
  rw [hE, mul_add]; linarith

set_option maxHeartbeats 1000000 in
theorem num_E2 {n K J0 : ℕ} {L G Γ δ c p κ g h σ E2 : ℝ} (hn : 8 ≤ n) (hL : L = Real.log n) (hL1 : 1 ≤ L) (hG0 : 0 ≤ G) (hG : G ≤ Real.exp g)
    (hg : g ≤ κ * K) (hΓ0 : 0 ≤ Γ) (hΓ : Real.log (8 * Γ + 1) ≤ κ * K) (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 50) (hκc : 200 * κ ≤ c) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hJ : (J0 : ℝ) ≤ κ * K) (hp : (K : ℝ) * L ≤ κ * p) (hK40 : (40 : ℝ) ≤ K) (hh : h = ((n : ℝ) ^ 3)⁻¹) (hδ : δ ≤ Real.exp (-(c * p / 2)))
    (hE : E2 = 2 * ((h ^ K)⁻¹ * δ) + G * Real.exp (2 * σ * J0) * Γ * (1 / 2) ^ K) : E2 ≤ Real.exp (-((K : ℝ) / 8)) ∧ G * Real.exp (2 * σ * J0) * Γ ≤ Real.exp (4 * κ * K) := by
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hen : Real.exp L = n := by rw [hL, Real.exp_log hn0]
  have hK0 : (0 : ℝ) < K := by linarith
  have hKL : (K : ℝ) ≤ K * L := le_mul_of_one_le_right hK0.le hL1
  have a4 : (h ^ K)⁻¹ = Real.exp (3 * (K * L)) := by
    rw [hh, inv_pow, inv_inv, ← pow_mul, ← hen, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have t1 : 2 * ((h ^ K)⁻¹ * δ) ≤ Real.exp (-(K : ℝ)) := by
    rw [a4]
    calc _ ≤ Real.exp 1 * (Real.exp (3 * (K * L)) * Real.exp (-(c * p / 2))) := by
          have e1 := mul_le_mul_of_nonneg_left hδ (Real.exp_pos (3 * (K * L))).le
          have e2 : 0 ≤ Real.exp (3 * (K * L)) * Real.exp (-(c * p / 2)) := by positivity
          have e3 := Real.exp_one_gt_d9
          nlinarith
      _ = Real.exp (1 + (3 * (K * L) + -(c * p / 2))) := by simp only [Real.exp_add]
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have h1 : 50 * ((K : ℝ) * L) ≤ c * p / 2 := by
            have hp0 : 0 ≤ p := by by_contra h; push_neg at h; nlinarith
            have h2 : 200 * κ * p ≤ c * p := by gcongr
            nlinarith
          nlinarith
  have gG : G * Real.exp (2 * σ * J0) * Γ ≤ Real.exp (4 * κ * K) := by
    have h1 : Real.exp (2 * σ * J0) ≤ Real.exp (2 * κ * K) := by
      apply Real.exp_le_exp.mpr
      have : σ * J0 ≤ 1 * J0 := by gcongr
      linarith
    calc _ ≤ Real.exp g * Real.exp (2 * κ * K) * (8 * Γ + 1) := by gcongr <;> first | assumption | positivity | (norm_cast; omega) | linarith
      _ = Real.exp (g + 2 * κ * K + Real.log (8 * Γ + 1)) := by rw [Real.exp_add, Real.exp_add, Real.exp_log (by linarith)]
      _ ≤ _ := by apply Real.exp_le_exp.mpr; linarith
  refine ⟨?_, gG⟩
  have t3 : G * Real.exp (2 * σ * J0) * Γ * (1 / 2) ^ K ≤ Real.exp (-((K : ℝ) / 4)) := by
    have a1 : (1 / 2 : ℝ) ^ K ≤ Real.exp (-(3 / 5 * K)) := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(3 / 5)) := by
        rw [Real.exp_neg, one_div]; apply inv_anti₀ (Real.exp_pos _)
        have h2 := Real.log_two_gt_d9
        rw [← Real.le_log_iff_exp_le (by norm_num)]; linarith
      calc _ ≤ Real.exp (-(3 / 5)) ^ K := by gcongr
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
    calc _ ≤ Real.exp (4 * κ * K) * Real.exp (-(3 / 5 * K)) := by gcongr
      _ = Real.exp (4 * κ * K + -(3 / 5 * K)) := by rw [Real.exp_add]
      _ ≤ _ := by apply Real.exp_le_exp.mpr; nlinarith
  have t4 : 3 * Real.exp (-((K : ℝ) / 4)) ≤ Real.exp (-((K : ℝ) / 8)) := by
    calc _ ≤ Real.exp 2 * Real.exp (-((K : ℝ) / 4)) := by
          gcongr; have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [this]; have := Real.exp_one_gt_d9; nlinarith
      _ = Real.exp (2 + -((K : ℝ) / 4)) := by rw [Real.exp_add]
      _ ≤ _ := by apply Real.exp_le_exp.mpr; linarith
  have t5 : Real.exp (-(K : ℝ)) ≤ Real.exp (-((K : ℝ) / 4)) := by apply Real.exp_le_exp.mpr; linarith
  have := Real.exp_pos (-((K : ℝ) / 4))
  rw [hE]; linarith

/-- The scale conditions. -/
structure InS (κ : ℝ) (n N J0 K : ℕ) (g p : ℝ) : Prop where
  g0 : 0 ≤ g
  n1 : κ⁻¹ * (1 + Real.log n) ≤ N
  n2 : g ≤ κ * N
  n3 : (N : ℝ) ≤ κ * J0
  n4 : (J0 : ℝ) ≤ κ * K
  n5 : (K : ℝ) * Real.log n ≤ κ * p
  n6 : p ≤ n

set_option maxHeartbeats 1000000 in
/-- **The conclusion on the circle**. -/
theorem circ_num {σ c : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1) : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (N J0 K : ℕ) (g p G ε : ℝ),
    InS κ n N J0 K g p → 0 ≤ G → G ≤ Real.exp g → 0 ≤ ε → ε ≤ Real.exp (-(c * p)) → ∀ k : ℤ → ℤ → ℂ,
    (∀ u v : ℤ, |u| ≤ n → |v| ≤ n → ‖k u v‖ ≤ G * Real.exp (-(2 * σ * min |(u : ℝ)| |(v : ℝ)|))) →
    (∀ s t : ℝ, |t| ≤ ((n : ℝ) ^ 3)⁻¹ → ‖PhC n k (s + t) s‖ ≤ ε) → ∀ s t : ℝ, |t| ≤ Real.pi → ‖PhC n k (s + t) s‖ ≤ Real.exp (-(κ * N)) := by
  obtain ⟨C, hC, β, hβ, hβ1, H⟩ := circ_sep hσ hσ1
  obtain ⟨D, hD⟩ : ∃ D, D = 7200 * Real.exp 1 * σ⁻¹ ^ 5 := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by
    have h1 : 1 ≤ σ⁻¹ ^ 5 := one_le_pow₀ ((one_le_inv₀ hσ).mpr hσ1)
    have h2 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    rw [hD]; nlinarith [one_le_mul_of_one_le_of_one_le h2 h1]
  have hΓ := gammaSum_nonneg σ
  refine ⟨min (min (1 / 50) (D ^ 2 * Real.exp 6)⁻¹) (min (c / 200) (β / 80)), by positivity, fun κ hκ0 hκ => ?_⟩
  have k1 : κ ≤ 1 / 50 := hκ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have k2 : κ ≤ (D ^ 2 * Real.exp 6)⁻¹ := hκ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have k3 : κ ≤ c / 200 := hκ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have k4 : κ ≤ β / 80 := hκ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨X, hX⟩ : ∃ X, X = 32 / c + 16 / c + Real.log (8 * gammaSum σ + 1) + Real.log (15 * C + 1) + 3 := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (Real.exp X)
  refine ⟨max n₁ 8, fun n hn N J0 K g p G ε hS hG0 hG hε0 hε k hk hs s t ht => ?_⟩
  have hn8 : 8 ≤ n := (le_max_right _ _).trans hn
  have hn8' : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log n := ⟨_, rfl⟩
  have hLX : X ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hn0]; exact hn₁.trans (by exact_mod_cast (le_max_left _ _).trans hn)
  have hl1 : 0 ≤ Real.log (8 * gammaSum σ + 1) := Real.log_nonneg (by linarith)
  have hl2 : 0 ≤ Real.log (15 * C + 1) := Real.log_nonneg (by linarith)
  have hc32 : 0 < 32 / c := by positivity
  have hc16 : 0 < 16 / c := by positivity
  have hL1 : 1 ≤ L := by rw [hX] at hLX; linarith
  have hκi : 50 ≤ κ⁻¹ := by rw [le_inv_comm₀ (by norm_num) hκ0]; linarith
  have hNL : κ⁻¹ * (1 + L) ≤ N := by rw [hL]; exact hS.n1
  have hNL' : 1 + L ≤ κ * N := by rw [inv_mul_le_iff₀ hκ0] at hNL; exact hNL
  have hN50 : 50 * (1 + L) ≤ N := le_trans (by gcongr) hNL
  have hN1 : 1 ≤ N := by have : (1 : ℝ) ≤ N := by linarith
                         exact_mod_cast this
  have hNJ : (N : ℝ) ≤ J0 := by have := hS.n3; have : (0 : ℝ) ≤ J0 := J0.cast_nonneg
                                nlinarith
  have hJK : (J0 : ℝ) ≤ K := by have := hS.n4; have : (0 : ℝ) ≤ K := K.cast_nonneg
                                nlinarith
  have hNKn : N ≤ K := by exact_mod_cast hNJ.trans hJK
  have hNK : (N : ℝ) ≤ κ * K := by have := hS.n4; linarith
  have h5 : (K : ℝ) * L ≤ κ * p := by rw [hL]; exact hS.n5
  have hK0 : (0 : ℝ) ≤ K := K.cast_nonneg
  have hKL : (K : ℝ) ≤ K * L := le_mul_of_one_le_right hK0 hL1
  have hp0 : 0 ≤ p := by by_contra h; push_neg at h; nlinarith
  have hκp : κ * p ≤ p / 50 := by nlinarith
  have hpL : L ≤ p := by linarith
  have hNL5 : (N : ℝ) * L ≤ κ * p := le_trans (by gcongr <;> first | assumption | positivity | (norm_cast; omega) | linarith) h5
  have hgN : g ≤ κ * N := hS.n2
  have hgK : g ≤ κ * K := by have : κ * (N : ℝ) ≤ κ * K := by gcongr <;> first | assumption | positivity | (norm_cast; omega) | linarith
                             linarith
  have hκN : κ * (N : ℝ) ≤ κ * K := by gcongr <;> first | assumption | positivity | (norm_cast; omega) | linarith
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈p / L⌉₊ := ⟨_, rfl⟩
  have hL0 : 0 < L := by linarith
  have hKm : (K : ℝ) ≤ m := by
    have h1 : (K : ℝ) ≤ p / L := by rw [le_div_iff₀ hL0]; linarith
    rw [hm]; exact h1.trans (Nat.le_ceil _)
  have h3Nm : (3 * N : ℝ) ≤ K := by nlinarith
  have h3Nn : 3 * N ≤ n := by
    have : (3 * N : ℝ) ≤ n := by have := hS.n6; linarith
    exact_mod_cast this
  obtain ⟨h, hh⟩ : ∃ h, h = ((n : ℝ) ^ 3)⁻¹ := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; positivity
  have hh1 : h ≤ 1 := by rw [hh]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hhn : h * n ≤ 1 / 2 := by
    rw [hh, inv_mul_le_iff₀ (by positivity)]; nlinarith [sq_nonneg ((n : ℝ) - 2), mul_pos hn0 hn0]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (2 * Real.exp 1) ^ m * (ε + (2 * n + 1) * (G * (2 * (h * n) ^ (m + 1)))) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hδb : δ ≤ Real.exp (-(c * p / 2)) := by
    rw [hδ]
    refine num_dl hn8 hL hc hc1 (by rw [hX] at hLX; linarith) hpL (by rw [hX] at hLX; linarith) hm ?_ hG0 hG hε hh
    have e1 : κ * (K : ℝ) ≤ K := by nlinarith
    have e2 : (100 : ℝ) * L ≤ N * L := by nlinarith
    linarith
  obtain ⟨E1, hE1⟩ : ∃ E1, E1 = 2 * (9 ^ N * ((1 + 2 * (n : ℝ)) ^ (3 * N) * ((3 * N).factorial * ((h ^ (3 * N))⁻¹ * δ))) +
        4 * G * gammaSum σ * (7200 * Real.exp 1 * σ⁻¹ ^ 5) ^ N * (N / (J0 : ℝ)) ^ (N - N / 2)) + G * gammaSum σ * (1 / 2) ^ (N / 2 + 1) := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E2, E2 = 2 * ((h ^ K)⁻¹ * δ) + G * Real.exp (2 * σ * J0) * gammaSum σ * (1 / 2) ^ K := ⟨_, rfl⟩
  have hE10 : 0 ≤ E1 := by rw [hE1, ← hD]; positivity
  have hE20 : 0 ≤ E2 := by rw [hE2]; positivity
  have hfin := H n k G ε h hG0 hε0 hh0 hh1 hhn hk (by rw [hh]; exact hs) N J0 K m hN1 (by exact_mod_cast hNJ) (by exact_mod_cast h3Nm.trans hKm) (by exact_mod_cast hKm)
    (by have : 0 < m := by rw [hm]; exact Nat.ceil_pos.mpr (div_pos (by linarith) (by linarith))
        omega) δ E1 E2 hδ hE1 hE2 s t ht
  refine hfin.trans ?_
  have hΓL : Real.log (8 * gammaSum σ + 1) ≤ L := by rw [hX] at hLX; linarith
  have b1 := num_E1 (D := D) (κ := κ) (E1 := E1) hn8 hL hL1 hN1 h3Nn hG0 hG hgN hΓ (by linarith) hD1 hκ0 k1 k2 (by linarith) hS.n3 hNL5 (by linarith) hh hδ0 hδb (by rw [hD]; exact hE1)
  obtain ⟨b2, b3⟩ := num_E2 (κ := κ) hn8 hL hL1 hG0 hG hgK hΓ (by linarith) hκ0 k1 (by linarith) hσ hσ1 hS.n4 h5 (by linarith) hh hδb hE2
  have b0 : G * gammaSum σ ≤ Real.exp (2 * κ * N) := by
    calc G * gammaSum σ ≤ Real.exp g * (8 * gammaSum σ + 1) := by gcongr <;> first | assumption | positivity | (norm_cast; omega) | linarith
      _ = Real.exp (g + Real.log (8 * gammaSum σ + 1)) := by rw [Real.exp_add, Real.exp_log (by linarith)]
      _ ≤ _ := by apply Real.exp_le_exp.mpr; linarith
  refine num_fin (w := 2 * κ * N) hC.le hβ hβ1 (by positivity) (by positivity) hE10 hE20 b0 b3 b1 b2 (by positivity) (by positivity) (by positivity) ?_ ?_ ?_ (Γ := 0)
  · have h1 : (4 * (n : ℝ) + 1) * (3 * C) ≤ n * (15 * C + 1) := by nlinarith
    refine h1.trans ?_
    have h2 : (n : ℝ) * (15 * C + 1) = Real.exp (L + Real.log (15 * C + 1)) := by rw [Real.exp_add, Real.exp_log (by linarith), hL, Real.exp_log hn0]
    rw [h2]; apply Real.exp_le_exp.mpr
    have : Real.log (15 * C + 1) ≤ L := by rw [hX] at hLX; linarith
    linarith
  · have : 80 * κ * N ≤ β * N := by gcongr <;> first | assumption | positivity | (norm_cast; omega) | linarith
    linarith
  · have : 80 * κ * K ≤ β * K := by gcongr <;> first | assumption | positivity | (norm_cast; omega) | linarith
    linarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.circ_num
