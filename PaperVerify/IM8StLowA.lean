import PaperVerify.IM8SteerTrace
import PaperVerify.IM8RadialNorm

/-!
# Numerical part of steerlem, Step 2

`ρ₁ = R(1-2/n)`, `ρ₂ = R(1-2/n-n^{-5})`.
* **`two_inv`**: recovers `A j_l(kρ₁)` and `B y_l(kρ₁)` from `A j_l(kρ_i) + B y_l(kρ_i)` at the two radii, at
  cost `100 n⁵`;
* `al_u`: `a_l(R)² ≤ (25/9)e⁸R³ j_l(kρ₁)²`; `al_w`: `k²a_l(b)²y_l(kρ₁)² ≥ κ^{l+1}`.
-/

open scoped Nat

namespace PaperVerify.IM8

theorem one_sub_ge_exp {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp (-(2 * x)) ≤ 1 - x := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
  have h2 := Real.add_one_le_exp (2 * x)
  refine le_trans ?_ h2
  rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith

theorem rho_facts {n : ℕ} (hn : 8 ≤ n) {R ρ₁ ρ₂ : ℝ} (hR : 0 < R) (h1 : ρ₁ = R * (1 - 2 / n)) (h2 : ρ₂ = R * (1 - 2 / n - ((n : ℝ) ^ 5)⁻¹)) :
    0 < ρ₂ ∧ ρ₂ < ρ₁ ∧ ρ₁ < R ∧ R / 2 ≤ ρ₂ ∧ ((n : ℝ) ^ 5)⁻¹ ≤ (ρ₁ - ρ₂) / ρ₁ ∧ ∀ m : ℕ, m ≤ 2 * n + 2 → 1 / 2 ≤ (ρ₂ / ρ₁) ^ m := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 2 / n := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = ((n : ℝ) ^ 5)⁻¹ := ⟨_, rfl⟩
  rw [← hx] at h1 h2; rw [← he] at h2 ⊢
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx1 : x ≤ 1 / 4 := by rw [hx, div_le_iff₀ hn0]; linarith
  have he0 : 0 < e := by rw [he]; positivity
  have hen : e * (n : ℝ) ≤ 1 / 4096 := by
    rw [he, show (n : ℝ) ^ 5 = n ^ 4 * n by ring, mul_inv, mul_assoc, inv_mul_cancel₀ hn0.ne', mul_one]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    calc (1 / 4096 : ℝ)⁻¹ = 8 ^ 4 := by norm_num
      _ ≤ _ := by gcongr
  have he1 : e ≤ 1 / 4096 := by nlinarith
  have hρ1 : 0 < ρ₁ := by rw [h1]; have : 0 < 1 - x := by linarith
                          positivity
  have hρ12 : ρ₁ - ρ₂ = R * e := by rw [h1, h2]; ring
  have hρ2R : R / 2 ≤ ρ₂ := by rw [h2]; nlinarith
  have hρ1R : ρ₁ < R := by rw [h1]; nlinarith
  refine ⟨by linarith, by nlinarith, hρ1R, hρ2R, ?_, ?_⟩
  · rw [hρ12, le_div_iff₀ hρ1]; nlinarith
  · intro m hm
    have h3 : 1 - 2 * e ≤ ρ₂ / ρ₁ := by
      rw [le_div_iff₀ hρ1]
      have hh : R / 2 ≤ ρ₁ := by
        have : 0 ≤ R * e := by positivity
        linarith
      have : R * e ≤ 2 * e * ρ₁ := by have := mul_le_mul_of_nonneg_left hh he0.le; linarith
      nlinarith
    have hm' : (m : ℝ) ≤ 2 * n + 2 := by exact_mod_cast hm
    have h4 := one_add_mul_le_pow (a := -(2 * e)) (by linarith) m
    have h5 : (1 + -(2 * e)) ^ m ≤ (ρ₂ / ρ₁) ^ m := by
      have : 0 ≤ 1 + -(2 * e) := by linarith
      gcongr; linarith
    have h6 : (m : ℝ) * (2 * e) ≤ 1 / 2 := by
      calc (m : ℝ) * (2 * e) ≤ (2 * n + 2) * (2 * e) := by gcongr
        _ = 4 * (e * n) + 4 * e := by ring
        _ ≤ _ := by linarith
    linarith

theorem two_inv {n l : ℕ} (hn : 8 ≤ n) (hl : l ≤ n) {k R ρ₁ ρ₂ : ℝ} (hk : 0 < k) (hR : 0 < R) (hkR : k * R ≤ 1 / 2)
    (h1 : ρ₁ = R * (1 - 2 / n)) (h2 : ρ₂ = R * (1 - 2 / n - ((n : ℝ) ^ 5)⁻¹)) (A B : ℝ) :
    |A * sbj l (k * ρ₁)| ≤ 100 * (n : ℝ) ^ 5 * (|A * sbj l (k * ρ₁) + B * sby l (k * ρ₁)| + |A * sbj l (k * ρ₂) + B * sby l (k * ρ₂)|) ∧
    |B * sby l (k * ρ₁)| ≤ 100 * (n : ℝ) ^ 5 * (|A * sbj l (k * ρ₁) + B * sby l (k * ρ₁)| + |A * sbj l (k * ρ₂) + B * sby l (k * ρ₂)|) := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rho_facts hn hR h1 h2
  have hρ1 : 0 < ρ₁ := r1.trans r2
  have hkρ1 : k * ρ₁ ≤ 1 / 2 := le_trans (by gcongr) hkR
  have hkρ2 : k * ρ₂ ≤ 1 / 2 := le_trans (by gcongr) hkρ1
  have hx1 : 0 < k * ρ₁ := by positivity
  have hx2 : 0 < k * ρ₂ := by positivity
  have hdet := steer_det l hk r1 r2 hkρ1
  obtain ⟨a1, a2⟩ := sbj_pos_bounds l hx1 hkρ1
  obtain ⟨b1, b2⟩ := sbj_pos_bounds l hx2 hkρ2
  obtain ⟨c1, c2⟩ := sby_small hx1.ne' (by rw [abs_of_pos hx1]; exact hkρ1) l
  obtain ⟨d1, d2⟩ := sby_small hx2.ne' (by rw [abs_of_pos hx2]; exact hkρ2) l
  have hf : (0 : ℝ) < ((2 * l + 1)‼ : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have hg : (0 : ℝ) < ((2 * l - 1)‼ : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have u1p : 0 < sbj l (k * ρ₁) := lt_of_lt_of_le (by positivity) a1
  have hq0 : 0 < ρ₂ / ρ₁ := by positivity
  have hq1 : ρ₂ / ρ₁ ≤ 1 := (div_le_one hρ1).mpr r2.le
  -- ratio
  have hu : |sbj l (k * ρ₂) / sbj l (k * ρ₁)| ≤ 4 := by
    have h0 : 0 ≤ sbj l (k * ρ₂) := le_trans (by positivity) b1
    rw [abs_of_nonneg (by positivity), div_le_iff₀ u1p]
    have : (k * ρ₂) ^ l / ((2 * l + 1)‼ : ℝ) ≤ (k * ρ₁) ^ l / ((2 * l + 1)‼ : ℝ) := by gcongr
    have : 0 ≤ (k * ρ₁) ^ l / ((2 * l + 1)‼ : ℝ) := by positivity
    linarith
  have w1n : sby l (k * ρ₁) ≠ 0 := by
    rw [sby_eq_Yn l hx1.ne']
    have : 0 < Yn l (k * ρ₁) := by linarith
    have : 0 < Yn l (k * ρ₁) * ((2 * l - 1)‼ : ℝ) / (k * ρ₁) ^ (l + 1) := by positivity
    rw [neg_mul, neg_div]; exact neg_ne_zero.mpr this.ne'
  have hw : |sby l (k * ρ₂) / sby l (k * ρ₁)| ≤ 4 := by
    have e1 : sby l (k * ρ₂) / sby l (k * ρ₁) = Yn l (k * ρ₂) / Yn l (k * ρ₁) * ((ρ₂ / ρ₁) ^ (l + 1))⁻¹ := by
      rw [sby_eq_Yn l hx1.ne', sby_eq_Yn l hx2.ne', mul_pow, mul_pow, div_pow]
      have : Yn l (k * ρ₁) ≠ 0 := by linarith
      field_simp
    have e2 : 1 / 2 ≤ (ρ₂ / ρ₁) ^ (l + 1) := r6 _ (by omega)
    have e3 : ((ρ₂ / ρ₁) ^ (l + 1))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    have e4 : Yn l (k * ρ₂) / Yn l (k * ρ₁) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have e5 : 0 ≤ Yn l (k * ρ₂) / Yn l (k * ρ₁) := div_nonneg (by linarith) (by linarith)
    rw [e1, abs_of_nonneg (by positivity)]
    exact (mul_le_mul e4 e3 (by positivity) (by norm_num)).trans (by norm_num)
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = sby l (k * ρ₂) / sby l (k * ρ₁) - sbj l (k * ρ₂) / sbj l (k * ρ₁) := ⟨_, rfl⟩
  have hΔ1 : ((n : ℝ) ^ 5)⁻¹ / 25 ≤ |Δ| := by
    rw [div_self u1p.ne', div_self w1n, one_mul, mul_one, ← hΔ] at hdet
    refine le_trans ?_ hdet
    have h3 := r6 (2 * l + 2) (by omega)
    have h4 : (1 : ℝ) ≤ 2 * l + 1 := by have : (0 : ℝ) ≤ l := l.cast_nonneg
                                        linarith
    have h5 : (0 : ℝ) ≤ ((n : ℝ) ^ 5)⁻¹ := by positivity
    calc ((n : ℝ) ^ 5)⁻¹ / 25 = 2 / 25 * 1 * ((n : ℝ) ^ 5)⁻¹ * (1 / 2) := by ring
      _ ≤ _ := by gcongr
  have hn5 : (0 : ℝ) < (n : ℝ) ^ 5 := by have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
                                         positivity
  have fin : ∀ X c d r : ℝ, X * Δ = c * r - d ∨ X * Δ = d - c * r → |r| ≤ 4 → |X| ≤ 100 * (n : ℝ) ^ 5 * (|c| + |d|) := by
    intro X c d r hX hr
    have h3 : |X| * |Δ| ≤ 4 * (|c| + |d|) := by
      rw [← abs_mul]
      have h4 : |c * r| ≤ |c| * 4 := by rw [abs_mul]; gcongr
      have h5 : |X * Δ| ≤ |c * r| + |d| := by
        rcases hX with h | h
        · rw [h]; exact abs_sub _ _
        · rw [h, abs_sub_comm]; exact abs_sub _ _
      have := abs_nonneg d
      linarith
    have h4 : |X| * (((n : ℝ) ^ 5)⁻¹ / 25) ≤ 4 * (|c| + |d|) := le_trans (by gcongr) h3
    have h5 : |X| = |X| * (((n : ℝ) ^ 5)⁻¹ / 25) * (25 * (n : ℝ) ^ 5) := by field_simp
    rw [h5]
    calc _ ≤ 4 * (|c| + |d|) * (25 * (n : ℝ) ^ 5) := by gcongr
      _ = _ := by ring
  constructor
  · refine fin _ _ _ (sby l (k * ρ₂) / sby l (k * ρ₁)) (Or.inl ?_) hw
    rw [hΔ]; field_simp; ring
  · refine fin _ _ _ (sbj l (k * ρ₂) / sbj l (k * ρ₁)) (Or.inr ?_) hu
    rw [hΔ]; field_simp; ring

theorem al_u {n l : ℕ} (hn : 8 ≤ n) (hl : l ≤ n) {k R ρ₁ : ℝ} (hk : 0 < k) (hR : 0 < R) (hkR : k * R ≤ 1 / 2) (h1 : ρ₁ = R * (1 - 2 / n)) :
    alSq l k R ≤ 25 / 9 * Real.exp 8 * R ^ 3 * sbj l (k * ρ₁) ^ 2 := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hx1 : (2 : ℝ) / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
  have hρ1 : 0 < ρ₁ := by rw [h1]; have : (0 : ℝ) < 1 - 2 / n := by linarith
                          positivity
  have hρR : ρ₁ ≤ R := by rw [h1]; have : (0 : ℝ) ≤ 2 / n := by positivity
                          nlinarith
  have hkρ1 : k * ρ₁ ≤ 1 / 2 := le_trans (by gcongr) hkR
  obtain ⟨a1, -⟩ := sbj_pos_bounds l (by positivity : 0 < k * ρ₁) hkρ1
  have hf : (0 : ℝ) < ((2 * l + 1)‼ : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have h2 := (al_bounds l hk hR hkR).2
  have h3 : R ^ (2 * l) ≤ Real.exp 8 * ρ₁ ^ (2 * l) := by
    have h4 := one_sub_ge_exp (x := 2 / n) (by positivity) hx1
    have h5 : Real.exp (-8) ≤ (1 - 2 / (n : ℝ)) ^ (2 * l) := by
      calc Real.exp (-8) ≤ Real.exp (-(2 * (2 / (n : ℝ)))) ^ (2 * l) := by
            rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
            push_cast
            have hl' : (l : ℝ) ≤ n := by exact_mod_cast hl
            have : (l : ℝ) / n ≤ 1 := (div_le_one hn0).mpr hl'
            have e : 2 * (l : ℝ) * -(2 * (2 / n)) = -(8 * (l / n)) := by ring
            rw [e]; linarith
        _ ≤ _ := by gcongr
    rw [h1, mul_pow]
    have h6 : 1 ≤ Real.exp 8 * (1 - 2 / (n : ℝ)) ^ (2 * l) := by
      calc 1 = Real.exp 8 * Real.exp (-8) := by rw [← Real.exp_add]; simp
        _ ≤ _ := by gcongr
    calc R ^ (2 * l) = R ^ (2 * l) * 1 := (mul_one _).symm
      _ ≤ R ^ (2 * l) * (Real.exp 8 * (1 - 2 / (n : ℝ)) ^ (2 * l)) := by gcongr
      _ = _ := by ring
  have h4 : (3 / 4 * ((k * ρ₁) ^ l / ((2 * l + 1)‼ : ℝ))) ^ 2 ≤ sbj l (k * ρ₁) ^ 2 := by gcongr
  have h5 : R ^ (2 * l + 3) / (2 * (l : ℝ) + 3) ≤ R ^ (2 * l + 3) := div_le_self (by positivity) (by have : (0 : ℝ) ≤ l := Nat.cast_nonneg l; linarith)
  calc alSq l k R ≤ 25 / 16 * (k ^ (2 * l) / ((2 * l + 1)‼ : ℝ) ^ 2) * R ^ (2 * l + 3) := h2.trans (by gcongr)
    _ = 25 / 16 * (k ^ (2 * l) / ((2 * l + 1)‼ : ℝ) ^ 2) * R ^ 3 * R ^ (2 * l) := by ring
    _ ≤ 25 / 16 * (k ^ (2 * l) / ((2 * l + 1)‼ : ℝ) ^ 2) * R ^ 3 * (Real.exp 8 * ρ₁ ^ (2 * l)) := by gcongr
    _ = 25 / 9 * Real.exp 8 * R ^ 3 * (3 / 4 * ((k * ρ₁) ^ l / ((2 * l + 1)‼ : ℝ))) ^ 2 := by
        rw [mul_pow (3 / 4 : ℝ), div_pow ((k * ρ₁) ^ l), ← pow_mul, mul_pow k ρ₁, mul_comm l 2]; ring
    _ ≤ _ := by gcongr

theorem al_w {b R : ℝ} (hb : 0 < b) (hbR : b ≤ R) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ (l : ℕ) (k ρ : ℝ), 0 < k → k * R ≤ 1 / 2 → 0 < ρ → ρ ≤ R →
    κ ^ (l + 1) ≤ k ^ 2 * alSq l k b * sby l (k * ρ) ^ 2 := by
  have hR : 0 < R := hb.trans_le hbR
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀, κ₀ = 225 / 1024 * (b ^ 3 / R ^ 2) / 27 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (b / R) ^ 2 * Real.exp (-3) := ⟨_, rfl⟩
  have hκ0 : 0 < κ₀ := by rw [hκ₀]; positivity
  have ht0 : 0 < t := by rw [ht]; positivity
  refine ⟨min 1 (min κ₀ t), by positivity, min_le_left _ _, fun l k ρ hk hkR hρ hρR => ?_⟩
  have hκ1 : min 1 (min κ₀ t) ≤ κ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hκ2 : min 1 (min κ₀ t) ≤ t := (min_le_right _ _).trans (min_le_right _ _)
  have hκ3 : 0 < min 1 (min κ₀ t) := by positivity
  have h0 : min 1 (min κ₀ t) ^ (l + 1) ≤ κ₀ * t ^ l := by
    rw [pow_succ, mul_comm]; gcongr
  refine h0.trans ?_
  have hkb : k * b ≤ 1 / 2 := le_trans (by gcongr) hkR
  have hkρ : k * ρ ≤ 1 / 2 := le_trans (by gcongr) hkR
  have hx : 0 < k * ρ := by positivity
  have h1 := (al_bounds l hk hb hkb).1
  obtain ⟨c1, -⟩ := sby_small hx.ne' (by rw [abs_of_pos hx]; exact hkρ) l
  have hg : (0 : ℝ) < ((2 * l - 1)‼ : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have hl : (0 : ℝ) ≤ l := l.cast_nonneg
  have h2 : 25 / 64 * (((2 * l - 1)‼ : ℝ) ^ 2 / (k * ρ) ^ (2 * l + 2)) ≤ sby l (k * ρ) ^ 2 := by
    rw [sby_eq_Yn l hx.ne', div_pow, mul_pow (-Yn l (k * ρ)), neg_sq, ← pow_mul, show (l + 1) * 2 = 2 * l + 2 by ring]
    calc _ = (5 / 8) ^ 2 * ((2 * l - 1)‼ : ℝ) ^ 2 / (k * ρ) ^ (2 * l + 2) := by ring
      _ ≤ _ := by gcongr
  have h3 : (k * ρ) ^ (2 * l + 2) ≤ (k * R) ^ (2 * l + 2) := by gcongr
  have h4 : 2 * (l : ℝ) + 3 ≤ 3 * Real.exp l := by have := Real.add_one_le_exp (l : ℝ); linarith
  have h5 : (2 * (l : ℝ) + 1) ^ 2 * (2 * l + 3) ≤ 27 * Real.exp (3 * l) := by
    calc _ ≤ (2 * (l : ℝ) + 3) ^ 2 * (2 * l + 3) := by gcongr; linarith
      _ = (2 * (l : ℝ) + 3) ^ 3 := by ring
      _ ≤ (3 * Real.exp l) ^ 3 := by gcongr
      _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; norm_num
  have hal : 0 ≤ alSq l k b := le_trans (by positivity) h1
  have e1 : κ₀ * t ^ l = 225 / 1024 * (b ^ 3 / R ^ 2) * (b / R) ^ (2 * l) / (27 * Real.exp (3 * l)) := by
    rw [hκ₀, ht, mul_pow, ← pow_mul, ← Real.exp_nat_mul]
    have : Real.exp ((l : ℝ) * -3) = (Real.exp (3 * l))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    rw [this]; field_simp
  rw [e1]
  calc _ ≤ 225 / 1024 * (b ^ 3 / R ^ 2) * (b / R) ^ (2 * l) / ((2 * (l : ℝ) + 1) ^ 2 * (2 * l + 3)) := by gcongr
    _ = k ^ 2 * (9 / 16 * (k ^ (2 * l) / ((2 * l + 1)‼ : ℝ) ^ 2) * (b ^ (2 * l + 3) / (2 * l + 3))) *
        (25 / 64 * (((2 * l - 1)‼ : ℝ) ^ 2 / (k * R) ^ (2 * l + 2))) := by
        rw [dfac_odd l, div_pow, mul_pow, mul_pow]
        have a1 : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
        have a2 : (2 * (l : ℝ) + 3) ≠ 0 := by positivity
        field_simp
        ring
    _ ≤ k ^ 2 * alSq l k b * (25 / 64 * (((2 * l - 1)‼ : ℝ) ^ 2 / (k * ρ) ^ (2 * l + 2))) := by gcongr
    _ ≤ _ := by
        have : 0 ≤ alSq l k b := le_trans (by positivity) h1
        gcongr

end PaperVerify.IM8

#print axioms PaperVerify.IM8.two_inv
#print axioms PaperVerify.IM8.al_u
#print axioms PaperVerify.IM8.al_w
