import PaperVerify.IM8PmMat
import PaperVerify.IM8V11Radii

/-!
# prop:matrix (without source structure)

`mat_core` takes `J = n/W + 1`; in the paper `J` is of the same order as `H_n = D_n(log n)²`. Here:
* `chain_pm2`: `chain_pm` with the additional conclusion `p₂ ≤ 8W¹⁴((800m)^{1/4} + 1 + log n)(log n)²`;
* `end_smallX`: `2e^{-X/32} ≤ c(X+K)^{-σ}` when `X ≥ A(1+log n)`;
* **`mat_core2`**: `J = ⌈64p₂⌉ + K_c`, with the additional conclusion `J ≤ C_J (m^{1/4} + log n)(log n)²`;
  otherwise the same as `mat_core`.
Difference from the paper: the paper takes `J = ⌊H_nϖ⁷⌋` (`ϖ → ∞` arbitrary); here `J ≤ C_J H'_n`,
`H'_n = (m^{1/4}+log n)(log n)²`, where `C_J` depends on `η` (fixed). The condition `m (log n)^8 ≤ δ n^4` corresponds
to `H_n = o(n)` in the paper. Only `𝔰 = d` (no source structure assumed) is treated in this file.
-/

open MeasureTheory Metric Set Filter Topology Matrix
open scoped Real ENNReal ContDiff SchwartzMap BoundedContinuousFunction

namespace PaperVerify.IM8


/-- `2e^{-X/32} ≤ c (X+K)^{-σ}` when `X ≥ A(1+log n)`. -/
theorem end_smallX (σ : ℕ) {c : ℝ} (hc : 0 < c) {K : ℝ} (hK : 0 ≤ K) {A : ℝ} (hA : 0 < A) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ X : ℝ, A * (1 + Real.log n) ≤ X → 2 * Real.exp (-(X / 32)) ≤ c * ((X + K) ^ σ)⁻¹ := by
  -- `(X+K)^σ e^{-X/32} → 0`
  have h1 : Tendsto (fun X : ℝ => (X + K) ^ σ * Real.exp (-(X / 32))) atTop (𝓝 0) := by
    have a := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero σ).comp
      ((tendsto_id.atTop_add (tendsto_const_nhds (x := K))).atTop_div_const (by norm_num : (0 : ℝ) < 32))
    have b : Tendsto (fun X : ℝ => (32 : ℝ) ^ σ * Real.exp (K / 32) * (((X + K) / 32) ^ σ * Real.exp (-((X + K) / 32)))) atTop (𝓝 0) := by
      simpa using a.const_mul ((32 : ℝ) ^ σ * Real.exp (K / 32))
    refine b.congr' (Eventually.of_forall fun X => ?_)
    simp only [Function.comp, id]
    rw [div_pow, show -((X + K) / 32) = -(X / 32) + -(K / 32) by ring, Real.exp_add, Real.exp_neg (K / 32)]
    field_simp
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (h1.eventually (gt_mem_nhds (by positivity : 0 < c / 2)))
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (Real.exp (max X₀ 0 / A))
  refine ⟨max n₀ 1, fun n hn X hX => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : max X₀ 0 / A ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]; exact hn₀.trans (by exact_mod_cast (le_max_left _ _).trans hn)
  have hXX : X₀ ≤ X := by
    have h2 : max X₀ 0 ≤ A * Real.log n := by rw [div_le_iff₀ hA] at hlog; linarith
    have h3 : A * Real.log n ≤ A * (1 + Real.log n) := by nlinarith
    linarith [le_max_left X₀ 0]
  have h4 := hX₀ X hXX
  have hX0 : 0 ≤ X := by have : 0 ≤ A * (1 + Real.log n) := by have := Real.log_nonneg hn1; positivity
                         linarith
  have hpos : 0 < (X + K) ^ σ := by
    rcases (add_nonneg hX0 hK).eq_or_lt with h | h
    · rw [← h]; rcases Nat.eq_zero_or_pos σ with hs | hs
      · rw [hs, pow_zero]; norm_num
      · -- `X = K = 0` contradicts `X ≥ A(1+log n) > 0`
        exfalso
        have : 0 < A * (1 + Real.log n) := by have := Real.log_nonneg hn1; positivity
        linarith [hK]
    · positivity
  rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ hpos]
  linarith

set_option maxHeartbeats 1000000 in
theorem chain_pm2 (K₁ K₂ κ A : ℝ) (hκ : 0 < κ) : ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → ∃ (δ : ℝ) (n₀ : ℕ), 0 < δ ∧ 8 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ m : ℕ, (m : ℝ) * Real.log n ^ 8 ≤ δ * (n : ℝ) ^ 4 →
    ∃ (l0 : ℕ) (p1 p2 p23 p28 p4 p5 p6 : ℝ) (N J0 Kk : ℕ) (g p p₁ p₂ : ℝ), Chn K₁ K₂ κ A W n m l0 p1 p2 p23 p28 p4 p5 p6 N J0 Kk g p p₁ p₂ ∧
      p₂ ≤ 8 * (W : ℝ) ^ 14 * (((800 * (m : ℝ)) ^ (1 / 4 : ℝ) + 1 + Real.log n) * Real.log n ^ 2) := by
  obtain ⟨W₀, hW₀⟩ := exists_nat_ge (|K₁| + |K₂| + κ⁻¹ + |A| + 12)
  refine ⟨W₀, fun W hWW => ?_⟩
  have hWr : |K₁| + |K₂| + κ⁻¹ + |A| + 12 ≤ (W : ℝ) := hW₀.trans (by exact_mod_cast hWW)
  have hκi : 0 < κ⁻¹ := inv_pos.mpr hκ
  have k1 : K₁ ≤ W := (le_abs_self _).trans (by linarith [abs_nonneg K₂, abs_nonneg A])
  have k2 : K₂ ≤ W := (le_abs_self _).trans (by linarith [abs_nonneg K₁, abs_nonneg A])
  have k3 : κ⁻¹ ≤ W := by linarith [abs_nonneg K₁, abs_nonneg K₂, abs_nonneg A]
  have k4 : A ≤ W := (le_abs_self _).trans (by linarith [abs_nonneg K₁, abs_nonneg K₂])
  have k5 : (12 : ℝ) ≤ W := by linarith [abs_nonneg K₁, abs_nonneg K₂, abs_nonneg A]
  have hW0 : (0 : ℝ) < W := by linarith
  have hκW : 1 ≤ κ * W := by
    have := mul_le_mul_of_nonneg_left k3 hκ.le
    rwa [mul_inv_cancel₀ hκ.ne'] at this
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 / (2048 * (W : ℝ) ^ 15) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  -- `2ℓ³ ≤ ρn`
  have hlog : ∃ n₁ : ℕ, ∀ n ≥ n₁, 2 * Real.log n ^ 3 ≤ ρ * n := by
    have h1 := (Real.isLittleO_pow_log_id_atTop (n := 3)).bound (by positivity : 0 < ρ / 2)
    have h2 := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually h1
    obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp h2
    refine ⟨max n₁ 1, fun n hn => ?_⟩
    have h3 := hn₁ n ((le_max_left _ _).trans hn)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    have hl : 0 ≤ Real.log n := Real.log_nonneg hn1
    simp only [id] at h3
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith)] at h3
    linarith
  obtain ⟨n₁, hn₁⟩ := hlog
  refine ⟨ρ ^ 4 / 800, max n₁ 8, by positivity, le_max_right _ _, fun n hn m hm => ?_⟩
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log n := ⟨_, rfl⟩
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le hn0]
    have := Real.exp_one_lt_d9; linarith
  have h3 := hn₁ n ((le_max_left _ _).trans hn)
  rw [← hℓ] at h3 hm
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (800 * (m : ℝ)) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  have hz4 : z ^ 4 = 800 * m := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  obtain ⟨l0, hl0⟩ : ∃ l0 : ℕ, l0 = ⌊z⌋₊ := ⟨_, rfl⟩
  have hl0a : (l0 : ℝ) ≤ z := by rw [hl0]; exact Nat.floor_le hz0
  have hl0b : z < (l0 : ℝ) + 1 := by rw [hl0]; exact Nat.lt_floor_add_one z
  have hl00 : (0 : ℝ) ≤ l0 := l0.cast_nonneg
  have hzℓ : z * ℓ ^ 2 ≤ ρ * n := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    calc (z * ℓ ^ 2) ^ 4 = 800 * (m * ℓ ^ 8) := by rw [mul_pow, hz4]; ring
      _ ≤ 800 * (ρ ^ 4 / 800 * (n : ℝ) ^ 4) := by gcongr
      _ = _ := by ring
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (l0 : ℝ) + 1 + ℓ := ⟨_, rfl⟩
  have hbℓ : 1 + ℓ ≤ b := by rw [hb]; linarith
  have hb1 : 1 ≤ b := by linarith
  have hℓ23 : ℓ ^ 2 ≤ ℓ ^ 3 := pow_le_pow_right₀ hℓ1 (by norm_num)
  have hbu : b * ℓ ^ 2 ≤ 2 * ρ * n := by
    have : (l0 : ℝ) * ℓ ^ 2 ≤ z * ℓ ^ 2 := by gcongr
    calc b * ℓ ^ 2 = l0 * ℓ ^ 2 + ℓ ^ 2 + ℓ ^ 3 := by rw [hb]; ring
      _ ≤ _ := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = b * ℓ := ⟨_, rfl⟩
  have hXb : b ≤ X := by rw [hX]; exact le_mul_of_one_le_right (by linarith) hℓ1
  have hX1 : 1 ≤ X := hb1.trans hXb
  have hXℓ : 1 + ℓ ≤ X := hbℓ.trans hXb
  have hpow : ∀ i j : ℕ, i ≤ j → (W : ℝ) ^ i ≤ (W : ℝ) ^ j := fun i j hij => pow_le_pow_right₀ (by linarith) hij
  have hWp : ∀ i : ℕ, (1 : ℝ) ≤ (W : ℝ) ^ i := fun i => one_le_pow₀ (by linarith)
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 4 * (W : ℝ) ^ 8 * X := ⟨_, rfl⟩
  have hg1 : 1 ≤ g := by
    rw [hg]; have := one_le_mul_of_one_le_of_one_le (hWp 8) hX1; nlinarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = W * ⌈g⌉₊ := ⟨_, rfl⟩
  have hNr : (N : ℝ) = W * ⌈g⌉₊ := by rw [hN]; push_cast; rfl
  have hNl : W * g ≤ N := by rw [hNr]; gcongr; exact Nat.le_ceil g
  have hNu : (N : ℝ) ≤ 8 * (W : ℝ) ^ 9 * X := by
    have h1 : (⌈g⌉₊ : ℝ) ≤ 2 * g := by have := Nat.ceil_lt_add_one (by linarith : 0 ≤ g); linarith
    calc (N : ℝ) ≤ W * (2 * g) := by rw [hNr]; gcongr
      _ = _ := by rw [hg]; ring
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (W : ℝ) ^ 3 * N * ℓ := ⟨_, rfl⟩
  have hpu : p ≤ 8 * (W : ℝ) ^ 12 * (b * ℓ ^ 2) := by
    calc p ≤ (W : ℝ) ^ 3 * (8 * (W : ℝ) ^ 9 * X) * ℓ := by rw [hp]; gcongr
      _ = _ := by rw [hX]; ring
  have hpl : W * g ≤ p := by
    calc W * g ≤ N := hNl
      _ ≤ 1 * N * 1 := by linarith
      _ ≤ p := by rw [hp]; gcongr; exact hWp 3
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hgX : X ≤ g := by rw [hg]; have := hWp 8; nlinarith
  have hWg : g ≤ W * g := by nlinarith
  have hXp : W * X ≤ p := le_trans (by gcongr) hpl
  have hp₂u : (W : ℝ) ^ 2 * p ≤ n / (64 * W) := by
    rw [le_div_iff₀ (by positivity)]
    calc (W : ℝ) ^ 2 * p * (64 * W) ≤ (W : ℝ) ^ 2 * (8 * (W : ℝ) ^ 12 * (2 * ρ * n)) * (64 * W) := by gcongr; exact hpu.trans (by gcongr)
      _ = (2048 * (W : ℝ) ^ 15 * ρ) * n / 2 := by ring
      _ = n / 2 := by rw [hρ]; field_simp
      _ ≤ n := by linarith
  have hnW : (n : ℝ) / (64 * W) ≤ n := div_le_self hn0.le (by nlinarith)
  have hpp₂ : p ≤ (W : ℝ) ^ 2 * p := le_mul_of_one_le_left hp0 (hWp 2)
  have hpn : p ≤ n := by linarith
  have hℓX : ∀ K : ℝ, K ≤ W → K * (1 + ℓ) ≤ W * X := fun K hK => mul_le_mul hK hXℓ (by linarith) hW0.le
  have hl0n : (l0 : ℝ) + 1 ≤ n := by
    have h1 : (l0 : ℝ) + 1 ≤ X := le_trans (by rw [hb]; linarith) hXb
    have h2 : X ≤ W * X := by nlinarith
    linarith
  -- the outer scales
  have e4 : (0 : ℝ) ≤ X := by linarith
  refine ⟨l0, W * b, 2 * (W : ℝ) ^ 2 * b, 2 * (W : ℝ) ^ 3 * X, 2 * (W : ℝ) ^ 4 * X, 4 * (W : ℝ) ^ 5 * X, 4 * (W : ℝ) ^ 6 * X, 4 * (W : ℝ) ^ 7 * X, N, W * N, W * (W * N), g, p, W * p, W * (W * p), ?_, ?_⟩
  have m1 : ∀ i : ℕ, 1 ≤ i → W * X ≤ 4 * (W : ℝ) ^ i * X := fun i hi => by
    have h1 : (W : ℝ) ≤ (W : ℝ) ^ i := by simpa using hpow 1 i hi
    have h2 : (0 : ℝ) ≤ (W : ℝ) ^ i * X := by positivity
    calc W * X ≤ (W : ℝ) ^ i * X := by gcongr
      _ ≤ _ := by linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨by linarith, ?_, ?_, ?_, ?_, ?_, hpn⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hℓ]
    calc K₁ * (1 + l0 + ℓ) ≤ W * (1 + l0 + ℓ) := by gcongr
      _ = _ := by rw [hb]; ring
  · rw [← hℓ]
    have h1 : 1 + W * b + ℓ ≤ 2 * (W * b) := by nlinarith
    calc K₁ * (1 + W * b + ℓ) ≤ W * (1 + W * b + ℓ) := by gcongr
      _ ≤ W * (2 * (W * b)) := by gcongr
      _ = _ := by ring
  · calc 2 * (W : ℝ) ^ 2 * b ≤ 4 * (W : ℝ) ^ 8 * X := by
          have := hpow 2 8 (by norm_num)
          gcongr; norm_num
      _ = g := hg.symm
      _ ≤ n := by linarith
  · rw [← hℓ]
    calc K₁ * (2 * (W : ℝ) ^ 2 * b) * ℓ ≤ W * (2 * (W : ℝ) ^ 2 * b) * ℓ := by gcongr
      _ = _ := by rw [hX]; ring
  · calc K₁ * (2 * (W : ℝ) ^ 3 * X) ≤ W * (2 * (W : ℝ) ^ 3 * X) := by gcongr
      _ = _ := by ring
  · have hLL : LL n l0 ≤ 2 * X := by
      have h1 : Real.log ((l0 : ℝ) + 2) ≤ 2 * ℓ := by
        have h2 : (l0 : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by nlinarith
        calc _ ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by linarith) h2
          _ = _ := by rw [Real.log_pow, hℓ]; push_cast; ring
      have h2 : Real.log n = ℓ := hℓ.symm
      rw [LL, h2]
      have h3 : ((l0 : ℝ) + 1) * Real.log ((l0 : ℝ) + 2) ≤ ((l0 : ℝ) + 1) * (2 * ℓ) := by gcongr
      have h4 : 2 * X = ((l0 : ℝ) + 1) * (2 * ℓ) + 2 * ℓ ^ 2 := by rw [hX, hb]; ring
      nlinarith
    calc K₁ * LL n l0 ≤ W * LL n l0 := by
          gcongr
          have := (LL_facts (n := n) (l0 := l0) (by exact_mod_cast (by linarith : (2 : ℝ) ≤ n))).1; linarith
      _ ≤ W * (2 * X) := by gcongr
      _ = 2 * (W * X) := by ring
      _ ≤ 4 * (W : ℝ) ^ 5 * X := by
          have h1 : (W : ℝ) ≤ (W : ℝ) ^ 5 := by simpa using hpow 1 5 (by norm_num)
          have : (W : ℝ) * X ≤ (W : ℝ) ^ 5 * X := by gcongr
          have : 0 ≤ (W : ℝ) ^ 5 * X := by positivity
          linarith
  · rw [← hℓ]
    have h1 : 1 + 2 * (W : ℝ) ^ 4 * X + ℓ ≤ 4 * (W : ℝ) ^ 4 * X := by
      have : 1 * X ≤ (W : ℝ) ^ 4 * X := by gcongr; exact hWp 4
      linarith
    calc K₁ * (1 + 2 * (W : ℝ) ^ 4 * X + ℓ) ≤ W * (1 + 2 * (W : ℝ) ^ 4 * X + ℓ) := by gcongr
      _ ≤ W * (4 * (W : ℝ) ^ 4 * X) := by gcongr
      _ = _ := by ring
  · calc K₁ * (4 * (W : ℝ) ^ 5 * X) ≤ W * (4 * (W : ℝ) ^ 5 * X) := by gcongr
      _ = _ := by ring
  · calc K₁ * (4 * (W : ℝ) ^ 6 * X) ≤ W * (4 * (W : ℝ) ^ 6 * X) := by gcongr
      _ = _ := by ring
  · rw [← hℓ]
    calc κ⁻¹ * (1 + ℓ) ≤ W * X := hℓX _ k3
      _ ≤ W * g := by gcongr
      _ ≤ N := hNl
  · calc g = 1 * g := (one_mul _).symm
      _ ≤ (κ * W) * g := by gcongr
      _ = κ * (W * g) := by ring
      _ ≤ κ * N := by gcongr
  · push_cast
    calc (N : ℝ) = 1 * N := (one_mul _).symm
      _ ≤ (κ * W) * N := by gcongr
      _ = _ := by ring
  · push_cast
    calc (W : ℝ) * N = 1 * (W * N) := (one_mul _).symm
      _ ≤ (κ * W) * (W * N) := by gcongr
      _ = _ := by ring
  · push_cast
    rw [← hℓ, hp]
    calc (W : ℝ) * (W * N) * ℓ = 1 * ((W : ℝ) ^ 2 * N * ℓ) := by ring
      _ ≤ (κ * W) * ((W : ℝ) ^ 2 * N * ℓ) := by gcongr
      _ = _ := by ring
  · rw [← hℓ]; exact (hℓX _ k2).trans hXp
  · gcongr
  · gcongr
  · exact_mod_cast (by linarith : (l0 : ℝ) ≤ n)
  · rw [← hz4]; gcongr
  · rw [← hℓ]; exact (hℓX _ k4).trans (m1 5 (by norm_num))
  · have := hpow 5 7 (by norm_num); gcongr
  · calc 12 * (4 * (W : ℝ) ^ 7 * X) ≤ W * (4 * (W : ℝ) ^ 7 * X) := by gcongr
      _ = g := by rw [hg]; ring
  · rw [← hℓ]; exact (hℓX _ k4).trans hXp
  · have h1 : 4 * (W : ℝ) ^ 7 * X ≤ g := by rw [hg]; have := hpow 7 8 (by norm_num); gcongr
    have h2 : W * (W * p) = (W : ℝ) ^ 2 * p := by ring
    rw [h2]; linarith
  · rw [le_div_iff₀ (by positivity)] at hp₂u
    calc 64 * (W : ℝ) * (W * (W * p)) = (W : ℝ) ^ 2 * p * (64 * W) := by ring
      _ ≤ n := hp₂u
  · have hb2 : b ≤ z + 1 + ℓ := by rw [hb]; linarith
    rw [← hz, ← hℓ]
    calc (W : ℝ) * (W * p) = (W : ℝ) ^ 2 * p := by ring
      _ ≤ (W : ℝ) ^ 2 * (8 * (W : ℝ) ^ 12 * (b * ℓ ^ 2)) := by gcongr
      _ ≤ (W : ℝ) ^ 2 * (8 * (W : ℝ) ^ 12 * ((z + 1 + ℓ) * ℓ ^ 2)) := by gcongr
      _ = _ := by ring


/-- Upper bound for `J` (separate from `mat_core2`, to avoid arithmetic in a large context). -/
theorem jc_bound {J Kc W m : ℕ} {X p₂ ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hJup : (J : ℝ) ≤ X + Kc + 1) (hX : X = 64 * p₂)
    (hp : p₂ ≤ 8 * (W : ℝ) ^ 14 * (((800 * (m : ℝ)) ^ (1 / 4 : ℝ) + 1 + ℓ) * ℓ ^ 2)) :
    (J : ℝ) ≤ (3072 * (W : ℝ) ^ 14 + Kc + 1) * (((m : ℝ) ^ (1 / 4 : ℝ) + ℓ) * ℓ ^ 2) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hz6 : (800 * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ 6 * (m : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hm0]
    have : (800 : ℝ) ^ (1 / 4 : ℝ) ≤ 6 := by
      rw [show (6 : ℝ) = (6 ^ (4 : ℝ)) ^ (1 / 4 : ℝ) by rw [← Real.rpow_mul (by norm_num)]; norm_num]
      exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hmq : 0 ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hℓ2 : 1 ≤ ℓ ^ 2 := one_le_pow₀ hℓ
  set Y := ((m : ℝ) ^ (1 / 4 : ℝ) + ℓ) * ℓ ^ 2 with hY
  have hY1 : 1 ≤ Y := by
    have : ℓ ^ 2 ≤ Y := by rw [hY]; exact le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  have a1 : (800 * (m : ℝ)) ^ (1 / 4 : ℝ) + 1 + ℓ ≤ 6 * (m : ℝ) ^ (1 / 4 : ℝ) + 2 * ℓ := by linarith
  have a2 : ((800 * (m : ℝ)) ^ (1 / 4 : ℝ) + 1 + ℓ) * ℓ ^ 2 ≤ (6 * (m : ℝ) ^ (1 / 4 : ℝ) + 2 * ℓ) * ℓ ^ 2 :=
    mul_le_mul_of_nonneg_right a1 (by positivity)
  have a3 : (6 * (m : ℝ) ^ (1 / 4 : ℝ) + 2 * ℓ) * ℓ ^ 2 ≤ 6 * Y := by
    have e : 6 * Y - (6 * (m : ℝ) ^ (1 / 4 : ℝ) + 2 * ℓ) * ℓ ^ 2 = 4 * ℓ * ℓ ^ 2 := by rw [hY]; ring
    have : 0 ≤ 4 * ℓ * ℓ ^ 2 := by positivity
    linarith
  have a4 : 8 * (W : ℝ) ^ 14 * (((800 * (m : ℝ)) ^ (1 / 4 : ℝ) + 1 + ℓ) * ℓ ^ 2) ≤ 8 * (W : ℝ) ^ 14 * (6 * Y) :=
    mul_le_mul_of_nonneg_left (a2.trans a3) (by positivity)
  have b3 : (Kc : ℝ) + 1 ≤ ((Kc : ℝ) + 1) * Y := le_mul_of_one_le_right (by positivity) hY1
  have hXb : X ≤ 64 * (8 * (W : ℝ) ^ 14 * (6 * Y)) := by rw [hX]; linarith
  calc (J : ℝ) ≤ X + Kc + 1 := hJup
    _ ≤ 64 * (8 * (W : ℝ) ^ 14 * (6 * Y)) + ((Kc : ℝ) + 1) * Y := by linarith
    _ = (3072 * (W : ℝ) ^ 14 + Kc + 1) * Y := by ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **prop:matrix**. -/
theorem mat_core2 (S : Setup) {σ : ℕ} (hσ : S.s = σ) (hM : 0 < S.M) {F : FM} {d₀ B : ℝ} (hg : Geo S F d₀ B) {t : ℝ} (ht0 : 0 ≤ t) (hts : t < S.s) :
    ∃ ct : ℝ, 0 < ct ∧ ∀ CM ε η : ℝ, 0 ≤ CM → 0 < ε → 0 < η → ∃ (δ CJ : ℝ) (n₀ : ℕ), 0 < δ ∧ 0 ≤ CJ ∧ ∀ n ≥ n₀, ∀ m : ℕ, 1 ≤ m → (m : ℝ) * Real.log n ^ 8 ≤ δ * (n : ℝ) ^ 4 →
      ∀ M : Fin (2 * m) → Matrix (WI n) (WI n) ℂ, (∀ j, (M j)ᵀ = M j) → (∀ j a b, ‖M j a b‖ ≤ CM) →
      ∃ (J : ℕ) (qp qm : S.KK) (Kp Km : XR F.R →L[ℂ] XR F.R), 1 ≤ J ∧ (J : ℝ) ≤ η * n ∧ (J : ℝ) ≤ CJ * (((m : ℝ) ^ (1 / 4 : ℝ) + Real.log n) * Real.log n ^ 2) ∧ qp ∈ S.KP ∧ qm ∈ S.KP ∧ ‖qp.1‖ ≤ ε ∧ ‖qm.1‖ ≤ ε ∧
        (∀ z ∉ ball (0 : E3) F.R, qp.1 z = 0 ∧ qm.1 z = 0) ∧ MulBy Kp (fun z => (qp.1 z).re) ∧ MulBy Km (fun z => (qm.1 z).re) ∧
        ‖F.Dat M Kp - F.Dat M Km‖ ≤ Real.exp (-n) ∧ ct * (J : ℝ) ^ (-(S.s - t)) ≤ hsN t (fun x => qp.1 x - qm.1 x) := by
  classical
  obtain ⟨Φ⟩ := prof_ex
  have hs : 3 / 2 < S.s := by have := S.hs; linarith
  have hs0 : 0 ≤ S.s := by linarith
  have hR := F.hR
  have hb := F.hb
  have hCs := FM.Cs_nonneg S.s
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = F.b / 100 := ⟨_, rfl⟩
  have h0 : 0 < rc := by rw [hrc]; positivity
  have h1 : rc ≤ F.b / 100 := hrc.le
  have h1' : rc ≤ F.b := by linarith
  obtain ⟨qh, Ch, hCh, q1, q2, q3, q4, q5, q6⟩ := core_ex S hσ hM h0
  obtain ⟨ct, hct, q6⟩ := q6 t ht0
  obtain ⟨Cu, hCu, Hu⟩ := us_small Φ hs
  refine ⟨ct / 2, by positivity, fun CM ε η hCM hε hη => ?_⟩
  obtain ⟨K₁, K₂, κ, ε₀, C, na, hK₁, hK₂, hκ, hε₀, hC, hna, HP⟩ := F.path_main (by rw [hg.hb]) hg.hR1 Φ hs 343 30 (by norm_num) (by norm_num) rc h0 h1 h1' hCM (c₀ := 4) (by norm_num) le_rfl
  obtain ⟨A₀, hA₀, HR⟩ := radiiX C K₂ (Cs S.s) hC hK₂ hCs
  have hCG := F.CG_nonneg
  have hCGi := (F.inn rc h0 h1').CG_nonneg
  -- the small quantity `τ`
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = min (min (1 / (48 * (F.CG + (F.inn rc h0 h1').CG + 1))) (ε₀ / 4)) (min (1 / 16) (min (ε / 10) (S.M / 10))) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have τ1 : (F.CG + (F.inn rc h0 h1').CG) * (6 * τ) ≤ 1 / 8 := by
    have : τ ≤ 1 / (48 * (F.CG + (F.inn rc h0 h1').CG + 1)) := by rw [hτ]; exact (min_le_left _ _).trans (min_le_left _ _)
    calc _ ≤ (F.CG + (F.inn rc h0 h1').CG + 1) * (6 * (1 / (48 * (F.CG + (F.inn rc h0 h1').CG + 1)))) := by
          have a := F.CG_pos; have b := (F.inn rc h0 h1').CG_pos
          exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      _ = 1 / 8 := by field_simp; norm_num
  have τ2 : τ ≤ ε₀ / 4 := by rw [hτ]; exact (min_le_left _ _).trans (min_le_right _ _)
  have τ3 : τ ≤ 1 / 16 := by rw [hτ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have τ4 : τ ≤ ε / 10 := by rw [hτ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have τ5 : τ ≤ S.M / 10 := by rw [hτ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ν0, -, -, -⟩ := nuP_small hs
  obtain ⟨A1, hA1, Hb1⟩ := absorb (X := 686 * Cu / τ) (θ := 1 / 2) (by positivity) (by norm_num) 30
  obtain ⟨A2, hA2, Hb2⟩ := absorb (X := (Cs S.s + 1) / τ) (θ := 1) (by positivity) (by norm_num) 0
  obtain ⟨A3, hA3, Hb3⟩ := absorb (X := 8 / F.b) (θ := nuP S.s) (by positivity) ν0 1
  obtain ⟨A4, hA4, Hb4⟩ := absorb (X := 8 / F.R) (θ := nuP S.s) (by positivity) ν0 1
  obtain ⟨A, hA⟩ : ∃ A, A = A₀ + A1 + A2 + A3 + A4 + 1 := ⟨_, rfl⟩
  obtain ⟨W₀, HW⟩ := chain_pm2 K₁ K₂ κ A hκ
  obtain ⟨W₁, hW₁⟩ := exists_nat_ge (2 / η)
  obtain ⟨W, hW⟩ : ∃ W, W = max (max W₀ W₁) 2 := ⟨_, rfl⟩
  have hW2 : 2 ≤ W := by rw [hW]; exact le_max_right _ _
  have hWη : 2 / η ≤ W := hW₁.trans (by exact_mod_cast (by rw [hW]; exact (le_max_right _ _).trans (le_max_left _ _) : W₁ ≤ W))
  obtain ⟨δ, nb, hδ, hnb, Hch⟩ := HW W (by rw [hW]; exact (le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨nc, hnc⟩ := exists_nat_ge (W * (4 * Ch / τ + 1))
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℕ, Kc = ⌈4 * Ch / τ⌉₊ + 1 := ⟨_, rfl⟩
  have hA0p : 0 < A := by rw [hA]; positivity
  obtain ⟨nd, hnd⟩ := end_smallX σ (c := ct / 2) (by positivity) (K := (Kc : ℝ) + 1) (by positivity) hA0p
  obtain ⟨ne, hne⟩ := exists_nat_ge (2 * ((Kc : ℝ) + 2) / η + 2 * ((Kc : ℝ) + 2))
  obtain ⟨CJ, hCJ⟩ : ∃ CJ : ℝ, CJ = 3072 * (W : ℝ) ^ 14 + Kc + 1 := ⟨_, rfl⟩
  have hCJ0 : 0 ≤ CJ := by rw [hCJ]; positivity
  refine ⟨min δ 1, CJ, max (max na nb) (max nc (max nd (max W ne))), lt_min hδ one_pos, hCJ0, fun n hn m hm hmδ M hMs hMb => ?_⟩
  have hn4 : (0 : ℝ) ≤ (n : ℝ) ^ 4 := by positivity
  have n1 : na ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have n2 : nb ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have n3 : nc ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have n4 : nd ≤ n := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
  have n5 : W ≤ n := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
  have n6 : ne ≤ n := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
  have hn8 : 8 ≤ n := hna.trans n1
  have hn1' : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1'
  have hW0 : (0 : ℝ) < W := by exact_mod_cast (by omega : 0 < W)
  obtain ⟨l0, p1, p2, p23, p28, p4, p5, p6, N, J0, Kk, g, p, p₁, p₂, hc, hp₂b⟩ := Hch n n2 m (hmδ.trans (by gcongr; exact min_le_left _ _))
  have hL1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    have h8 : (8 : ℝ) ≤ n := by exact_mod_cast hn8
    have := Real.exp_one_lt_d9; linarith
  have hAle : ∀ a : ℝ, a ≤ A → ∀ y : ℝ, A * (1 + Real.log n) ≤ y → a * (1 + Real.log n) ≤ y := fun a ha y hy => le_trans (by gcongr) hy
  -- `J` (here `J ≍ p₂`, not `n/W`)
  have hp₂0 : 0 ≤ p₂ := by
    have := hc.b4; have := hc.b6; have := hc.bpp
    have : 0 ≤ A * (1 + Real.log n) := by positivity
    linarith
  set X : ℝ := 64 * p₂ with hXdef
  have hX0 : 0 ≤ X := by positivity
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌈X⌉₊ + Kc := ⟨_, rfl⟩
  have hJ1 : 1 ≤ J := by rw [hJ, hKc]; omega
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
  have hXJ : X ≤ J := by
    rw [hJ]; push_cast
    have := Nat.le_ceil X; have : (0 : ℝ) ≤ Kc := Nat.cast_nonneg _; linarith
  have hJup : (J : ℝ) ≤ X + Kc + 1 := by
    rw [hJ]; push_cast
    have := Nat.ceil_lt_add_one hX0; linarith
  have hKcJ : 4 * Ch / τ ≤ J := by
    have h1 : 4 * Ch / τ ≤ (⌈4 * Ch / τ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈4 * Ch / τ⌉₊ : ℕ) : ℝ) ≤ J := by rw [hJ, hKc]; push_cast; have := Nat.cast_nonneg (α := ℝ) ⌈X⌉₊; linarith
    linarith
  have hW2r : (2 : ℝ) ≤ W := by exact_mod_cast hW2
  have hXn2 : X ≤ n / W := by
    rw [le_div_iff₀ hW0]; have := hc.btop; rw [hXdef]; nlinarith
  have hne' : 2 * ((Kc : ℝ) + 2) / η + 2 * ((Kc : ℝ) + 2) ≤ n := hne.trans (by exact_mod_cast n6)
  have hKn : (Kc : ℝ) + 1 ≤ n / 2 := by
    have : 0 ≤ 2 * ((Kc : ℝ) + 2) / η := by positivity
    linarith
  have hXn : X ≤ n := by
    have : (n : ℝ) / W ≤ n := div_le_self hn0.le (by linarith)
    linarith
  have hJη : (J : ℝ) ≤ η * n := by
    have a1 : X ≤ η * n / 2 := by
      refine hXn2.trans ?_
      rw [div_le_iff₀ hW0]
      rw [div_le_iff₀ hη] at hWη
      nlinarith
    have a2 : (Kc : ℝ) + 1 ≤ η * n / 2 := by
      have : 2 * ((Kc : ℝ) + 2) / η ≤ n := by have : 0 ≤ 2 * ((Kc : ℝ) + 2) := by positivity
                                              linarith
      rw [div_le_iff₀ hη] at this
      linarith
    linarith
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ, m' = (J - 1) / 2 := ⟨_, rfl⟩
  -- the core potential
  obtain ⟨h, hh⟩ : ∃ h : E3 → ℝ, h = fun x => (qh J x).re := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Ch / J := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; positivity
  have he4 : 4 * e ≤ τ := by
    have h2 : 4 * Ch / τ ≤ J := hKcJ
    rw [div_le_iff₀ hτ0] at h2
    rw [he, ← mul_div_assoc, div_le_iff₀ hJ0]; linarith
  have hhm : Measurable h := by rw [hh]; exact Complex.measurable_re.comp (qh J).continuous.measurable
  have hhb : ∀ x, |h x| ≤ e := fun x => by rw [hh, he]; exact q4 J hJ1 x
  obtain ⟨Mh, hMh, hMhn⟩ := mul_ex F.b hhm he0 hhb
  -- the nets
  obtain ⟨N₁, N₂, hNet⟩ := Net_ex hR hg.hR1 hn8
  have h2n : (2 : ℝ) / n ≤ 1 / 4 := by rw [div_le_iff₀ hn0]; have h8 : (8 : ℝ) ≤ n := by exact_mod_cast hn8
                                       linarith
  have h2n0 : 0 < (2 : ℝ) / n := by positivity
  obtain ⟨𝒩, x1, x2, x3, x4⟩ := net_ex (n := n) (r := F.b * (1 - 2 / n)) hn1' (mul_nonneg hb.le (by linarith)) (mul_le_one₀ (F.hbR.trans hg.hR1) (by linarith) (by linarith))
  obtain ⟨N12, hN12⟩ : ∃ N12 : Finset E3, N12 = (by classical exact N₁ ∪ N₂ : Finset E3) := ⟨_, rfl⟩
  have hN12c : (N12.card : ℝ) ≤ 686 * (n : ℝ) ^ 30 := by
    have a1 : N12.card ≤ N₁.card + N₂.card := by rw [hN12]; convert Finset.card_union_le N₁ N₂
    have a2 : (N12.card : ℝ) ≤ N₁.card + N₂.card := by exact_mod_cast a1
    have := hNet.c1; have := hNet.c2; linarith
  have hA0' : 0 ≤ A := by rw [hA]; positivity
  have hp4 : 0 ≤ p4 := le_trans (by positivity) hc.b4
  have hp0 : 0 ≤ p := le_trans (by positivity) hc.bp
  have hp6 : 0 ≤ p6 := hp4.trans hc.b6
  -- small quantities: bumps
  have hexpb : ∀ y : ℝ, A * (1 + Real.log n) ≤ y → ∀ c : ℝ, 0 ≤ c → c ≤ 686 * (n : ℝ) ^ 30 → c * (Cu * Real.exp (-(y / 2))) ≤ τ := fun y hy c hc0 hc1 => by
    have a1 := Hb1 A1 le_rfl n hn1' y (hAle _ (by rw [hA]; linarith) y hy)
    have a2 : 686 * (n : ℝ) ^ 30 * Cu ≤ τ * Real.exp (1 / 2 * y) := by
      calc _ = τ * (686 * Cu / τ * (n : ℝ) ^ 30) := by field_simp
        _ ≤ _ := by gcongr
    have a3 : Real.exp (1 / 2 * y) * Real.exp (-(y / 2)) = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc _ ≤ 686 * (n : ℝ) ^ 30 * (Cu * Real.exp (-(y / 2))) := by gcongr
      _ = (686 * (n : ℝ) ^ 30 * Cu) * Real.exp (-(y / 2)) := by ring
      _ ≤ (τ * Real.exp (1 / 2 * y)) * Real.exp (-(y / 2)) := by gcongr
      _ = τ := by rw [mul_assoc, a3, mul_one]
  obtain ⟨ui1, Gi, ui2, ui3⟩ := Hu 𝒩 p hp0
  obtain ⟨uo1, Go, uo2, uo3⟩ := Hu N12 p4 hp4
  have hmi := hexpb p hc.bp 𝒩.card (Nat.cast_nonneg _) (x4.trans (by have : 0 ≤ (n : ℝ) ^ 30 := (by positivity); linarith))
  have hmo := hexpb p4 hc.b4 N12.card (Nat.cast_nonneg _) hN12c
  obtain ⟨Mi, hMi, hMin⟩ := mul_ex F.b (us_meas Φ 𝒩 _ _) hτ0.le (fun x => (ui1 x).trans hmi)
  obtain ⟨Mo, hMo, hMon⟩ := mul_ex F.R (us_meas Φ N12 _ _) hτ0.le (fun x => (uo1 x).trans hmo)
  -- radii
  obtain ⟨β, Rv, Rx, RY, Θ, Q, Bt, BY, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28⟩ :=
    HR A (by rw [hA]; linarith) n X hn8 hX0 hXn p4 p6 g p₂ hc.b4 hc.b6 hc.bg hc.bpp le_rfl J m' hXJ (by omega) e he0 (by linarith)
  have hexp6 : (Cs S.s + 1) * Real.exp (-p6) ≤ τ := by
    have a1 := Hb2 A2 le_rfl n hn1' p6 (hAle _ (by rw [hA]; linarith) p6 (hc.b4.trans hc.b6))
    rw [pow_zero, mul_one, one_mul, div_le_iff₀ hτ0] at a1
    calc _ ≤ (Real.exp p6 * τ) * Real.exp (-p6) := by gcongr
      _ = τ * (Real.exp p6 * Real.exp (-p6)) := by ring
      _ = τ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hE6 : 0 < Real.exp (-p6) := Real.exp_pos _
  have r1 : Cs S.s * Rv ≤ τ := (mul_le_mul_of_nonneg_left s5 hCs).trans (by linarith)
  have r2 : Cs S.s * Rx ≤ τ := (mul_le_mul_of_nonneg_left s15 hCs).trans (by linarith)
  have hCsE : 0 ≤ Cs S.s * Real.exp (-p6) := by positivity
  have r3 : RY ≤ τ := s18.trans (by linarith)
  have r4 : Rv ≤ τ := s5.trans (by linarith)
  have r5 : Rx ≤ τ := s15.trans (by linarith)
  have hri : Real.exp (-(nuP S.s * p)) ≤ F.b / 8 / n := by
    have a1 := Hb3 A3 le_rfl n hn1' p (hAle _ (by rw [hA]; linarith) p hc.bp)
    rw [pow_one] at a1
    rw [Real.exp_neg, div_div]
    rw [show F.b / (8 * n) = (8 / F.b * n)⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) a1
  have hro : Real.exp (-(nuP S.s * p4)) ≤ F.R / 8 / n := by
    have a1 := Hb4 A4 le_rfl n hn1' p4 (hAle _ (by rw [hA]; linarith) p4 hc.b4)
    rw [pow_one] at a1
    rw [Real.exp_neg, div_div]
    rw [show F.R / (8 * n) = (8 / F.R * n)⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) a1
  have hMd : FM.Mdl F Φ S.s rc n N₁ N₂ 𝒩 p4 p J h Mh Mi Mo e τ τ := by
    refine ⟨hMh, fun x hx => by rw [hh]; simp only [q2 J x hx, Complex.zero_re], fun x => by rw [hh]; exact q3 J hJ1 x, hMhn, hMi, hMin, ?_, hMon, hri⟩
    rw [← hN12]; exact hMo
  have hmn : (m : ℝ) ≤ (n : ℝ) ^ 4 := by
    have a1 : (1 : ℝ) ≤ Real.log n ^ 8 := one_le_pow₀ hL1
    calc (m : ℝ) ≤ m * Real.log n ^ 8 := le_mul_of_one_le_right (Nat.cast_nonneg _) a1
      _ ≤ min δ 1 * (n : ℝ) ^ 4 := hmδ
      _ ≤ 1 * (n : ℝ) ^ 4 := by gcongr; exact min_le_right _ _
      _ = _ := one_mul _
  have hk2 : 2 * m ≤ 2 * n ^ 4 := by have : m ≤ n ^ 4 := by exact_mod_cast hmn
                                     omega
  have hcount : 24 * (2 * m) < Fintype.card (FM.JJ n l0) ^ 2 := by
    have a1 := JJ_card hc.l0n
    have a2 := hc.cnt
    have a3 : (50 : ℝ) * m < (Fintype.card (FM.JJ n l0) : ℝ) ^ 2 := by linarith
    have a4 : 50 * m < Fintype.card (FM.JJ n l0) ^ 2 := by exact_mod_cast a3
    omega
  obtain ⟨v, x₀, x₁, K₀, K₁', y1, y2, y3, y4, y5, y6, y7⟩ := HP n n1 l0 p1 p2 p23 p28 p4 p5 p6 hc.scl N₁ N₂ hNet N J0 Kk g p p₁ p₂ Θ Q ⟨hc.ins, hc.a1, hc.a2, hc.a3, s11, s12⟩ 𝒩 x1 x2 x3 x4
    (2 * m) hk2 hcount M hMs hMb β (Real.exp (-n)) s1 s2 (by congr 1; ring) Rv Rx RY s3 s4 s6 s7 s8 s9 s10 s13 s14 s16 s17 J m' h Mh Mi Mo e τ τ (by omega) hMd (by linarith) (by linarith)
    (le_trans (by gcongr; linarith) τ1) Bt BY s19 s20 s21 s22 s23 s24 s25 s26 s27
  have hBt0 : 0 < Bt := (Real.exp_pos _).trans_le s20
  -- endpoint potentials
  have us0i : ∀ z ∉ ball (0 : E3) F.R, Φ.us 𝒩 (Real.exp (-p)) (Real.exp (-(nuP S.s * p))) z = 0 := by
    intro z hz
    refine us_zero Φ (Real.exp_pos _) fun w hw hzw => hz ?_
    rw [mem_ball_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hzw
    have a1 := norm_add_le (z - w) w
    rw [sub_add_cancel, x1 w hw] at a1
    have a3 : F.b * (1 - 2 / (n : ℝ)) = F.b - 2 * (F.b / n) := by ring
    have a4 : F.b / 8 / (n : ℝ) = (F.b / n) / 8 := by ring
    have a5 : 0 < F.b / (n : ℝ) := by positivity
    rw [a3] at a1
    rw [a4] at hri
    have := F.hbR; linarith
  have us0o : ∀ z ∉ ball (0 : E3) F.R, Φ.us N12 (Real.exp (-p4)) (Real.exp (-(nuP S.s * p4))) z = 0 := by
    intro z hz
    refine us_zero Φ (Real.exp_pos _) fun w hw hzw => hz ?_
    rw [mem_ball_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hzw
    have a1 := norm_add_le (z - w) w
    rw [sub_add_cancel] at a1
    have a3 : F.R * (1 - 2 / (n : ℝ)) = F.R - 2 * (F.R / n) := by ring
    have a4 : F.R / 8 / (n : ℝ) = (F.R / n) / 8 := by ring
    have a5 : 0 < F.R / (n : ℝ) := by positivity
    have a6 : ‖w‖ ≤ F.R * (1 - 2 / n) := by
      rw [hN12, Finset.mem_union] at hw
      rcases hw with h | h
      · exact (hNet.s1 w h).le
      · rw [hNet.s2 w h]; have : 0 ≤ ((n : ℝ) ^ 5)⁻¹ := by positivity
        first | exact mul_le_mul_of_nonneg_left (by linarith) F.hR.le | (gcongr; linarith)
    rw [a3] at a6
    rw [a4] at hro
    linarith
  have sh0 : ∀ x : shell S.s (shA F.b n), ∀ z ∉ ball (0 : E3) F.R, iF x.1 z = 0 := fun x z hz => by
    have h2 := shA_ball hb hn8 x z (fun h => hz (ball_subset_ball F.hbR h))
    exact Complex.ext h2 (x.2.1 z)
  have sv0 : ∀ z ∉ ball (0 : E3) F.R, iF v.1 z = 0 := fun z hz => Complex.ext (shA_ball hR hn8 v z hz) (v.2.1 z)
  have qh0 : ∀ z ∉ ball (0 : E3) F.R, qh J z = 0 := fun z hz => q2 J z fun h => hz (ball_subset_ball (h1'.trans F.hbR) h)
  have hbK : ball (0 : E3) F.R ⊆ S.K := ball_subset_closedBall.trans hg.hK
  -- construction
  have build : ∀ (f : 𝓢(E3, ℂ)) (ς : ℝ), (∀ z, f z = ((ς * h z : ℝ) : ℂ)) → |ς| = 1 → (∀ z ∉ ball (0 : E3) F.R, f z = 0) → hsr S.s f ≤ (S.M / 2) ^ 2 → ∀ x : shell S.s (shA F.b n), ‖x‖ ≤ Rx →
      ∃ q : S.KK, q ∈ S.KP ∧ ‖q.1‖ ≤ ε ∧ (∀ z ∉ ball (0 : E3) F.R, q.1 z = 0) ∧ (∀ z, q.1 z = (FM.endq Φ S.s N₁ N₂ 𝒩 p4 p ς h v x z : ℂ)) ∧
        ∀ z, q.1 z = f z + iF (((x : HsSp S.s) + (v : HsSp S.s)) + (Gi + Go)) z := by
    intro f ς hf hς hf0 hfs x hx
    obtain ⟨G, hG⟩ : ∃ G : HsSp S.s, G = ((x : HsSp S.s) + (v : HsSp S.s)) + (Gi + Go) := ⟨_, rfl⟩
    have hGv : ∀ z, iF G z = iF x.1 z + iF v.1 z + ((Φ.us 𝒩 (Real.exp (-p)) (Real.exp (-(nuP S.s * p))) z : ℂ) + (Φ.us N12 (Real.exp (-p4)) (Real.exp (-(nuP S.s * p4))) z : ℂ)) := fun z => by
      rw [hG, iF_add, iF_add, iF_add, ui2, uo2]
    have hG0 : ∀ z ∉ ball (0 : E3) F.R, iF G z = 0 := fun z hz => by rw [hGv, sh0 x z hz, sv0 z hz, us0i z hz, us0o z hz]; simp
    have hGn : ‖G‖ ≤ 4 * τ := by
      have b1 : ‖(x : HsSp S.s)‖ ≤ τ := le_trans hx r5
      have b2 : ‖(v : HsSp S.s)‖ ≤ τ := le_trans y1 r4
      rw [hG]
      refine (norm_add_le _ _).trans ?_
      have := norm_add_le (x : HsSp S.s) (v : HsSp S.s); have := norm_add_le Gi Go
      have := ui3.trans hmi; have := uo3.trans hmo; linarith
    obtain ⟨hAd, hcomb⟩ := hs_comb hs f G S.hK (fun z hz => hf0 z fun h => hz (hbK h)) (fun z hz => hG0 z fun h => hz (hbK h))
    obtain ⟨c1, c2, -⟩ := hcomb S.s le_rfl
    have hval : ∀ z, f z + iF G z = (FM.endq Φ S.s N₁ N₂ 𝒩 p4 p ς h v x z : ℂ) := fun z => by
      have e1 : iF x.1 z = ((iF x.1 z).re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact x.2.1 z)
      have e2 : iF v.1 z = ((iF v.1 z).re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact v.2.1 z)
      rw [hf, hGv, FM.endq, ← hN12, e1, e2]; push_cast; simp only [Complex.ofReal_re]; ring
    have hbd : ∀ z, ‖f z + iF G z‖ ≤ ε := fun z => by
      have b0 : ∀ y : HsSp S.s, ‖iF y z‖ ≤ Cs S.s * ‖y‖ := fun y => iF_bd hs y z
      have b1 : ‖f z‖ ≤ τ := by rw [hf, Complex.norm_real, Real.norm_eq_abs, abs_mul, hς, one_mul]; have := hhb z; linarith
      have b2 : ‖iF x.1 z‖ ≤ τ := (b0 _).trans ((mul_le_mul_of_nonneg_left hx hCs).trans r2)
      have b3 : ‖iF v.1 z‖ ≤ τ := (b0 _).trans ((mul_le_mul_of_nonneg_left y1 hCs).trans r1)
      have b4 : ‖(Φ.us 𝒩 (Real.exp (-p)) (Real.exp (-(nuP S.s * p))) z : ℂ)‖ ≤ τ := by rw [Complex.norm_real]; exact (ui1 z).trans hmi
      have b5 : ‖(Φ.us N12 (Real.exp (-p4)) (Real.exp (-(nuP S.s * p4))) z : ℂ)‖ ≤ τ := by rw [Complex.norm_real]; exact (uo1 z).trans hmo
      rw [hGv]
      have c1 := norm_add_le (f z) (iF x.1 z + iF v.1 z + ((Φ.us 𝒩 (Real.exp (-p)) (Real.exp (-(nuP S.s * p))) z : ℂ) + (Φ.us N12 (Real.exp (-p4)) (Real.exp (-(nuP S.s * p4))) z : ℂ)))
      have c2 := norm_add_le (iF x.1 z + iF v.1 z) ((Φ.us 𝒩 (Real.exp (-p)) (Real.exp (-(nuP S.s * p))) z : ℂ) + (Φ.us N12 (Real.exp (-p4)) (Real.exp (-(nuP S.s * p4))) z : ℂ))
      have c3 := norm_add_le (iF x.1 z) (iF v.1 z)
      have c4 := norm_add_le (Φ.us 𝒩 (Real.exp (-p)) (Real.exp (-(nuP S.s * p))) z : ℂ) (Φ.us N12 (Real.exp (-p4)) (Real.exp (-(nuP S.s * p4))) z : ℂ)
      linarith
    obtain ⟨qb, hqb⟩ : ∃ qb : E3 →ᵇ ℂ, ∀ z, qb z = f z + iF G z := ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun z => f z + iF G z) hAd.cont ε hbd, fun z => rfl⟩
    have hqbf : (qb : E3 → ℂ) = fun z => f z + iF G z := funext hqb
    have hmem := (S.mem_KP_iff qb).mpr ⟨fun z hz => by rw [hqb]; exact hAd.supp z hz, fun z => by rw [hqb, hval, Complex.ofReal_im], by
      rw [hqbf]
      have d1 : Real.sqrt (hsr S.s f) ≤ S.M / 2 := by rw [← Real.sqrt_sq (half_pos hM).le]; exact Real.sqrt_le_sqrt hfs
      have d2 : hsN S.s (fun z => f z + iF G z) ≤ S.M := by linarith
      rw [hsN, Real.sqrt_le_left hM.le] at d2
      rw [← ENNReal.ofReal_toReal c1]; exact ENNReal.ofReal_le_ofReal d2⟩
    obtain ⟨hq1, hq2⟩ := hmem
    refine ⟨⟨qb, hq1⟩, hq2, ?_, fun z hz => ?_, fun z => ?_, fun z => ?_⟩
    · exact (BoundedContinuousFunction.norm_le hε.le).mpr fun z => by rw [hqb]; exact hbd z
    · change qb z = 0; rw [hqb, hf0 z hz, hG0 z hz, add_zero]
    · change qb z = _; rw [hqb]; exact hval z
    · change qb z = _; rw [hqb, hG]
  have hqhv : ∀ z, qh J z = ((h z : ℝ) : ℂ) := fun z => by rw [hh]; exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact q1 J z)
  obtain ⟨qp, P1, P2, P3, P4, P5⟩ := build (qh J) 1 (fun z => by rw [one_mul]; exact hqhv z) abs_one qh0 (q5 J hJ1) x₁ y3
  obtain ⟨qm, Q1, Q2, Q3, Q4, Q5⟩ := build (-qh J) (-1) (fun z => by change -(qh J z) = _; rw [hqhv]; push_cast; ring) (by rw [abs_neg, abs_one])
    (fun z hz => by change -(qh J z) = 0; rw [qh0 z hz, neg_zero]) (by
      have : hsr S.s (-qh J) = hsr S.s (qh J) := by
        have h2 := hsr_smul S.s (-1) (qh J)
        have h3 : (((-1 : ℝ) : ℂ) • qh J : 𝓢(E3, ℂ)) = -qh J := by push_cast; exact neg_one_smul ℂ _
        rw [h3] at h2; rw [h2]; ring
      rw [this]; exact q5 J hJ1) x₀ y2
  have hJC : (J : ℝ) ≤ CJ * (((m : ℝ) ^ (1 / 4 : ℝ) + Real.log n) * Real.log n ^ 2) := by
    rw [hCJ]; exact jc_bound hL1 hJup hXdef hp₂b
  refine ⟨J, qp, qm, K₁', K₀, hJ1, hJη, hJC, P1, Q1, P2, Q2, fun z hz => ⟨P3 z hz, Q3 z hz⟩, ?_, ?_, ?_, ?_⟩
  · have e1 : (fun z => (qp.1 z).re) = FM.endq Φ S.s N₁ N₂ 𝒩 p4 p 1 h v x₁ := by funext z; rw [P4, Complex.ofReal_re]
    rw [e1]; exact y6
  · have e1 : (fun z => (qm.1 z).re) = FM.endq Φ S.s N₁ N₂ 𝒩 p4 p (-1) h v x₀ := by funext z; rw [Q4, Complex.ofReal_re]
    rw [e1]; exact y5
  · refine y7.trans ?_
    have : 3 * Bt ≤ 1 := by linarith
    have h3 := Real.exp_pos (-(n : ℝ))
    calc 3 * Real.exp (-(n : ℝ)) * Bt = Real.exp (-(n : ℝ)) * (3 * Bt) := by ring
      _ ≤ Real.exp (-(n : ℝ)) * 1 := by gcongr
      _ = _ := mul_one _
  · obtain ⟨Gd, hGd⟩ : ∃ Gd : HsSp S.s, Gd = (x₁ : HsSp S.s) - (x₀ : HsSp S.s) := ⟨_, rfl⟩
    have hGdv : ∀ z, iF Gd z = iF x₁.1 z - iF x₀.1 z := fun z => by rw [hGd]; exact inner_sub_right _ _ _
    have hdiff : (fun z => qp.1 z - qm.1 z) = fun z => (qh J - -qh J) z + iF Gd z := by
      funext z
      rw [P5, Q5, hGdv]
      simp only [iF_add, Pi.sub_apply, Pi.neg_apply, sub_apply, neg_apply]
      ring
    obtain ⟨-, hcomb⟩ := hs_comb hs (qh J - -qh J) Gd S.hK (fun z hz => by
        have h2 := qh0 z fun h => hz (hbK h)
        change qh J z - -(qh J z) = 0; rw [h2]; simp) (fun z hz => by
        have h2 : z ∉ ball (0 : E3) F.R := fun h => hz (hbK h)
        rw [hGdv, sh0 x₁ z h2, sh0 x₀ z h2, sub_zero])
    obtain ⟨-, -, c3⟩ := hcomb t hts.le
    rw [hdiff]
    have c4 := q6 J hJ1
    have c5 : ‖Gd‖ ≤ 2 * Real.exp (-(X / 32)) := by
      have : ‖Gd‖ ≤ 2 * Bt := by rw [hGd]; exact y4
      linarith
    have hXA : A * (1 + Real.log n) ≤ X := by
      have := hc.b4; have := hc.b6; have := hc.bpp; rw [hXdef]; linarith
    have c6 := hnd n n4 X hXA
    have c7 : ((X + ((Kc : ℝ) + 1)) ^ σ)⁻¹ ≤ (J : ℝ) ^ (t - S.s) := by
      have d1 : (J : ℝ) ^ (-S.s) ≤ (J : ℝ) ^ (t - S.s) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hJ1) (by linarith)
      refine le_trans ?_ d1
      rw [Real.rpow_neg hJ0.le, hσ, Real.rpow_natCast]
      apply inv_anti₀ (by positivity); gcongr; linarith
    have e1 : -(S.s - t) = t - S.s := by ring
    rw [e1]
    have c8 : ct / 2 * ((X + ((Kc : ℝ) + 1)) ^ σ)⁻¹ ≤ ct / 2 * (J : ℝ) ^ (t - S.s) := by gcongr
    linarith


end PaperVerify.IM8

#print axioms PaperVerify.IM8.chain_pm2
#print axioms PaperVerify.IM8.end_smallX
#print axioms PaperVerify.IM8.mat_core2
