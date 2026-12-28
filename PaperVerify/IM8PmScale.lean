import PaperVerify.IM8StAdj
import PaperVerify.IM8InNum

/-!
# The scales in prop:matrix

Difference from the paper: instead of `ξ` tending to infinity we take a fixed large integer `W` (depending on
the constants of the lemmas and on the requirement `J ≤ ηn`), and the condition is written
`m (log n)^8 ≤ δn^4`, `n ≥ n₀`; this is an equivalent quantified form of `m = o(n^4/(log n)^8)`.
-/

open Real

namespace PaperVerify.IM8

/-- All comparisons along one chain. -/
structure Chn (K₁ K₂ κ A : ℝ) (W n m l0 : ℕ) (p1 p2 p23 p28 p4 p5 p6 : ℝ) (N J0 Kk : ℕ) (g p p₁ p₂ : ℝ) : Prop where
  scl : FM.Scl K₁ n l0 p1 p2 p23 p28 p4 p5 p6
  ins : InS κ n N J0 Kk g p
  a1 : K₂ * (1 + Real.log n) ≤ p
  a2 : K₂ * p ≤ p₁
  a3 : K₂ * p₁ ≤ p₂
  l0n : l0 ≤ n
  cnt : 800 * (m : ℝ) < ((l0 : ℝ) + 1) ^ 4
  b4 : A * (1 + Real.log n) ≤ p4
  b6 : p4 ≤ p6
  bg : 12 * p6 ≤ g
  bp : A * (1 + Real.log n) ≤ p
  bpp : p6 ≤ p₂
  btop : 64 * W * p₂ ≤ n

set_option maxHeartbeats 1000000 in
theorem chain_pm (K₁ K₂ κ A : ℝ) (hκ : 0 < κ) : ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → ∃ (δ : ℝ) (n₀ : ℕ), 0 < δ ∧ 8 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ m : ℕ, (m : ℝ) * Real.log n ^ 8 ≤ δ * (n : ℝ) ^ 4 →
    ∃ (l0 : ℕ) (p1 p2 p23 p28 p4 p5 p6 : ℝ) (N J0 Kk : ℕ) (g p p₁ p₂ : ℝ), Chn K₁ K₂ κ A W n m l0 p1 p2 p23 p28 p4 p5 p6 N J0 Kk g p p₁ p₂ := by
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
  refine ⟨l0, W * b, 2 * (W : ℝ) ^ 2 * b, 2 * (W : ℝ) ^ 3 * X, 2 * (W : ℝ) ^ 4 * X, 4 * (W : ℝ) ^ 5 * X, 4 * (W : ℝ) ^ 6 * X, 4 * (W : ℝ) ^ 7 * X, N, W * N, W * (W * N), g, p, W * p, W * (W * p), ?_⟩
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

/-- `n^a X ≤ e^{y}`. -/
theorem poly_exp {X y : ℝ} {n a : ℕ} (hn : 1 ≤ n) (hX : 0 < X) (h : Real.log X + a * Real.log n ≤ y) : X * (n : ℝ) ^ a ≤ Real.exp y := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  calc X * (n : ℝ) ^ a = Real.exp (Real.log X + a * Real.log n) := by rw [Real.exp_add, Real.exp_log hX, Real.exp_nat_mul, Real.exp_log hn0]
    _ ≤ _ := Real.exp_le_exp.mpr h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- Choice of radii and constants. -/
theorem radii (C K₂ Cs : ℝ) (hC : 1 ≤ C) (hK₂ : 1 ≤ K₂) (hCs : 0 ≤ Cs) : ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ A ≥ A₀, ∀ (W n : ℕ), 1 ≤ W → 8 ≤ n → ∀ (p4 p6 g p₂ : ℝ), A * (1 + Real.log n) ≤ p4 → p4 ≤ p6 → 12 * p6 ≤ g → p6 ≤ p₂ → 64 * W * p₂ ≤ n →
    ∀ (J m : ℕ), (n : ℝ) / W ≤ J → J ≤ 2 * m + 2 → ∀ e : ℝ, 0 ≤ e → e ≤ 1 →
    ∃ (β Rv Rx RY Θ Q Bt BY : ℝ), 0 < β ∧ β ≤ 1 ∧ 0 < Rv ∧ Rv ≤ 1 / 2 ∧ Rv ≤ Real.exp (-p6) ∧ C * (n : ℝ) ^ 88 * β⁻¹ * (Rv ^ 2)⁻¹ * Real.exp (3 * p4 + 3 * p6) ≤ Q ∧ Cs * Rv ≤ Real.exp (-p6) ∧
      Cs * Rx ≤ Real.exp (-p₂) ∧ K₂ * (n : ℝ) ^ 20 * RY ≤ Real.exp (-p₂) ∧ 1 ≤ Θ ∧ 4 * Real.exp p₂ ≤ Θ ∧ K₂ * (n : ℝ) ^ 10 * (Q / Θ + 1) ≤ Real.exp g ∧
      0 < Rx ∧ Rx ≤ 1 / 2 ∧ Rx ≤ Real.exp (-p6) ∧ 0 < RY ∧ RY ≤ 1 / 2 ∧ RY ≤ Real.exp (-p6) ∧
      C * (n : ℝ) ^ 16 * Θ * (e * ((1 / 2) ^ m + Real.exp (-(n / 4)))) ≤ Bt ∧ Real.exp (-n) ≤ Bt ∧ C * (n : ℝ) ^ 16 * Θ * RY ≤ BY ∧ Real.exp (-n) ≤ BY ∧
      4 * Bt ≤ Rx / 2 ∧ C * (n : ℝ) ^ 84 * (Rx⁻¹ + β * RY⁻¹) * BY ≤ 1 / 20 ∧ C * (n : ℝ) ^ 84 * (Rx⁻¹ + β * RY⁻¹) * Bt ≤ 1 / 20 ∧
      C * (n : ℝ) ^ 40 * Rx⁻¹ * (4 * Bt) ≤ 1 / 20 ∧ β * (C * (n : ℝ) ^ 16 * Θ) ≤ 1 / 2 ∧ Bt ≤ Real.exp (-(n / (32 * W))) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1000 * C ^ 2 * K₂ * (Cs + 1) := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by
    have h1 : 1 ≤ C ^ 2 := one_le_pow₀ hC
    have h2 : 1 ≤ C ^ 2 * K₂ := one_le_mul_of_one_le_of_one_le h1 hK₂
    have h3 : 1 ≤ C ^ 2 * K₂ * (Cs + 1) := one_le_mul_of_one_le_of_one_le h2 (by linarith)
    rw [hB]; nlinarith
  have hlB : 0 ≤ Real.log B := Real.log_nonneg hB1
  refine ⟨Real.log B + 100, by linarith, fun A hA W n hW hn8 p4 p6 g p₂ hp4 hp46 hg hp62 htop J m hJ hJm e he0 he1 => ?_⟩
  have hn1' : 1 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1'
  have hn0 : (0 : ℝ) < n := by linarith
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW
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
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Real.exp (-(n / (4 * W))) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact Real.exp_pos _
  have hhalf : (1 / 2 : ℝ) ^ m ≤ 2 * q := by
    have h1 : (n : ℝ) / W ≤ 2 * m + 2 := hJ.trans (by exact_mod_cast hJm)
    have h2 : (1 / 2 : ℝ) ^ m = Real.exp (-(m * Real.log 2)) := by
      rw [show -((m : ℝ) * Real.log 2) = m * Real.log (1 / 2) by rw [one_div, Real.log_inv]; ring, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have h3 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    rw [h2, hq]
    conv_rhs => rw [h3]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h4 := Real.log_two_gt_d9
    have h5 : (n : ℝ) / (4 * W) = (n / W) / 4 := by rw [div_div]; ring
    rw [h5]
    have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
    nlinarith
  have hquart : Real.exp (-((n : ℝ) / 4)) ≤ q := by
    rw [hq]; apply Real.exp_le_exp.mpr
    have : (n : ℝ) / (4 * W) ≤ n / 4 := by apply div_le_div_of_nonneg_left hn0.le (by norm_num); linarith
    linarith
  have hexpn : Real.exp (-(n : ℝ)) ≤ q := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hquart; linarith
  -- `q G^{12} ≤ e^{-n/(32W)}`
  have hqG : q * G ^ 12 ≤ Real.exp (-(n / (32 * W))) := by
    rw [hq, hG, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : p₂ ≤ (n / W) / 64 := by rw [div_div, le_div_iff₀ (by positivity)]; linarith
    have h2 : (n : ℝ) / (4 * W) = (n / W) / 4 := by rw [div_div]; ring
    have h3 : (n : ℝ) / (32 * W) = (n / W) / 32 := by rw [div_div]; ring
    have h4 : 0 ≤ (n : ℝ) / W := by positivity
    rw [h2, h3]; push_cast; linarith
  have hqG1 : q * G ^ 12 ≤ 1 := hqG.trans (Real.exp_le_one_iff.mpr (by have : 0 ≤ (n : ℝ) / (32 * W) := (by positivity); linarith))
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
  have hBtG : Bt ≤ Real.exp (-(n / (32 * W))) := by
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
      have h4 : 64 * p₂ ≤ 64 * W * p₂ := by nlinarith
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

#print axioms PaperVerify.IM8.chain_pm
#print axioms PaperVerify.IM8.radii
