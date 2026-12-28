import PaperVerify.IM8Sum

/-!
# `H^s` on the torus `𝕋^d` is an algebra when `Σ⟨m⟩^{−2s} < ∞` (`s > 3/2` in dimension three); Fourier coefficients

`‖v‖²_{H^s} = Σ_m ⟨m⟩^{2s}|v̂_m|²` (`⟨m⟩² = jap2 m`), and the coefficients of a product are the convolution
`(uv)^_m = Σ_k û_k v̂_{m−k}` (`IM8Sum.coeff_mul`).
* `cs_tsum`: Cauchy–Schwarz for `ℝ≥0∞`-valued series (supremum of Hölder for finite sums).
* `young_tsum`: `Σ_m (Σ_k F_k G_{m−k})² ≤ (Σ G)² Σ F²` (ℓ¹ ⋆ ℓ² ⊂ ℓ²).
* `jap2_split`: `⟨m⟩² ≤ 2(⟨k⟩² + ⟨m−k⟩²)`; `weight_split`: `⟨m⟩^s ≤ 4^s(⟨k⟩^s + ⟨m−k⟩^s)`.
* `l1_le`: `Σ|v̂| ≤ (Σ⟨m⟩^{−2s})^{1/2} ‖v‖_{H^s}`.
* **`sobolev_algebra`**: `‖u⋆v‖²_{H^s} ≤ 4·16^s·(Σ⟨m⟩^{−2s})·‖u‖²_{H^s}‖v‖²_{H^s}`.
This is the fact, used in lem:cgo and (eq:R), that `H²` is an algebra in dimension three (`s = 2 > 3/2`).
-/

open ENNReal

namespace PaperVerify.IM8

section CS

variable {ι : Type*}

theorem cs_tsum (f g : ι → ℝ≥0∞) :
    ∑' i, f i * g i ≤ (∑' i, f i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∑' i, g i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  refine (ENNReal.inner_le_Lp_mul_Lq s f g Real.HolderConjugate.two_two).trans ?_
  gcongr <;> exact ENNReal.sum_le_tsum s

theorem sq_half (A : ℝ≥0∞) : (A ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = A := by
  rw [← ENNReal.rpow_mul]; norm_num

theorem cs_tsum_sq (f g : ι → ℝ≥0∞) :
    (∑' i, f i * g i) ^ (2 : ℝ) ≤ (∑' i, f i ^ (2 : ℝ)) * (∑' i, g i ^ (2 : ℝ)) := by
  calc (∑' i, f i * g i) ^ (2 : ℝ)
      ≤ ((∑' i, f i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∑' i, g i ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow (cs_tsum f g) (by norm_num)
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), sq_half, sq_half]

end CS

variable {d : Type*} [Fintype d]

theorem half_sq (G : ℝ≥0∞) : (G ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = G := sq_half G

/-- **Young**: `Σ_m (Σ_k F_k G_{m−k})² ≤ (Σ G)² Σ F²`. -/
theorem young_tsum (F G : (d → ℤ) → ℝ≥0∞) :
    ∑' m, (∑' k, F k * G (m - k)) ^ (2 : ℝ) ≤ (∑' k, G k) ^ (2 : ℝ) * ∑' k, F k ^ (2 : ℝ) := by
  have hshift : ∀ m : d → ℤ, ∑' k, G (m - k) = ∑' k, G k := fun m =>
    (Equiv.subLeft m).tsum_eq G
  have hpt : ∀ m, (∑' k, F k * G (m - k)) ^ (2 : ℝ) ≤
      (∑' k, F k ^ (2 : ℝ) * G (m - k)) * ∑' k, G k := by
    intro m
    have e : ∀ k, F k * G (m - k) = (F k * G (m - k) ^ (1 / 2 : ℝ)) * G (m - k) ^ (1 / 2 : ℝ) := by
      intro k
      rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    simp_rw [e]
    refine (cs_tsum_sq _ _).trans (le_of_eq ?_)
    rw [← hshift m]
    congr 1
    · congr 1; funext k
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), half_sq]
    · congr 1; funext k; rw [half_sq]
  calc ∑' m, (∑' k, F k * G (m - k)) ^ (2 : ℝ)
      ≤ ∑' m, (∑' k, F k ^ (2 : ℝ) * G (m - k)) * ∑' k, G k := ENNReal.tsum_le_tsum hpt
    _ = (∑' k, F k ^ (2 : ℝ) * ∑' m, G (m - k)) * ∑' k, G k := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_comm]
        congr 1
        refine tsum_congr fun k => ?_
        rw [ENNReal.tsum_mul_left]
    _ = (∑' k, G k) ^ (2 : ℝ) * ∑' k, F k ^ (2 : ℝ) := by
        have : ∀ k : d → ℤ, ∑' m, G (m - k) = ∑' j, G j := fun k => (Equiv.subRight k).tsum_eq G
        simp_rw [this]
        rw [ENNReal.tsum_mul_right, ENNReal.rpow_two]
        ring

theorem conv_comm (F G : (d → ℤ) → ℝ≥0∞) (m : d → ℤ) :
    ∑' k, F k * G (m - k) = ∑' k, G k * F (m - k) := by
  rw [← (Equiv.subLeft m).tsum_eq]
  refine tsum_congr fun k => ?_
  simp [Equiv.subLeft, mul_comm]

theorem jap2_split (m k : d → ℤ) : jap2 m ≤ 2 * (jap2 k + jap2 (m - k)) := by
  unfold jap2
  have h : ∀ i, ((m i : ℤ) : ℝ) ^ 2 ≤ 2 * ((k i : ℝ) ^ 2 + (((m - k) i : ℤ) : ℝ) ^ 2) := by
    intro i
    simp only [Pi.sub_apply, Int.cast_sub]
    nlinarith [sq_nonneg ((m i : ℝ) - 2 * k i)]
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at this
  nlinarith [Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset d)) => sq_nonneg ((k i : ℝ))]

theorem add_rpow_le_two {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) :
    (x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := by
  rcases le_total x y with h | h
  · calc (x + y) ^ p ≤ (2 * y) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
      _ = 2 ^ p * y ^ p := Real.mul_rpow (by norm_num) hy
      _ ≤ 2 ^ p * (x ^ p + y ^ p) := by
          have := Real.rpow_nonneg hx p
          have := Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) p
          nlinarith
  · calc (x + y) ^ p ≤ (2 * x) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
      _ = 2 ^ p * x ^ p := Real.mul_rpow (by norm_num) hx
      _ ≤ 2 ^ p * (x ^ p + y ^ p) := by
          have := Real.rpow_nonneg hy p
          have := Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) p
          nlinarith

/-- The weight `W_m = ⟨m⟩^s = jap2(m)^{s/2}` (in `ℝ≥0∞`). -/
noncomputable def Wt (s : ℝ) (m : d → ℤ) : ℝ≥0∞ := ENNReal.ofReal (jap2 m ^ (s / 2))

theorem weight_split {s : ℝ} (hs : 0 ≤ s) (m k : d → ℤ) :
    Wt s m ≤ ENNReal.ofReal (4 ^ (s / 2)) * (Wt s k + Wt s (m - k)) := by
  unfold Wt
  rw [← ENNReal.ofReal_add (Real.rpow_nonneg (jap2_pos k).le _)
      (Real.rpow_nonneg (jap2_pos (m - k)).le _),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 := jap2_split m k
  have hk := (jap2_pos k).le
  have hmk := (jap2_pos (m - k)).le
  calc jap2 m ^ (s / 2) ≤ (2 * (jap2 k + jap2 (m - k))) ^ (s / 2) :=
        Real.rpow_le_rpow (jap2_pos m).le h1 (by linarith)
    _ = 2 ^ (s / 2) * (jap2 k + jap2 (m - k)) ^ (s / 2) := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 2 ^ (s / 2) * (2 ^ (s / 2) * (jap2 k ^ (s / 2) + jap2 (m - k) ^ (s / 2))) := by
        gcongr; exact add_rpow_le_two hk hmk (by linarith)
    _ = 4 ^ (s / 2) * (jap2 k ^ (s / 2) + jap2 (m - k) ^ (s / 2)) := by
        rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num

theorem Wt_ne_zero (s : ℝ) (m : d → ℤ) : Wt s m ≠ 0 := by
  unfold Wt; rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact Real.rpow_pos_of_pos (jap2_pos m) _

theorem Wt_ne_top (s : ℝ) (m : d → ℤ) : Wt s m ≠ ⊤ := ENNReal.ofReal_ne_top

/-- `Σ|v̂| ≤ (Σ W^{−2})^{1/2} (Σ (W|v̂|)²)^{1/2}`. -/
theorem l1_le (s : ℝ) (b : (d → ℤ) → ℝ≥0∞) :
    ∑' k, b k ≤ (∑' k : d → ℤ, (Wt s k)⁻¹ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
      (∑' k, (Wt s k * b k) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have e : ∀ k, b k = (Wt s k)⁻¹ * (Wt s k * b k) := fun k => by
    rw [← mul_assoc, ENNReal.inv_mul_cancel (Wt_ne_zero s k) (Wt_ne_top s k), one_mul]
  calc ∑' k, b k = ∑' k, (Wt s k)⁻¹ * (Wt s k * b k) := tsum_congr fun k => e k
    _ ≤ _ := cs_tsum _ _

theorem Wt_inv_sq {s : ℝ} (m : d → ℤ) : (Wt s m)⁻¹ ^ (2 : ℝ) = ENNReal.ofReal (jap2 m ^ (-s)) := by
  unfold Wt
  rw [ENNReal.rpow_two, ← ENNReal.inv_pow, ← ENNReal.ofReal_pow (Real.rpow_nonneg (jap2_pos m).le _),
    ← ENNReal.ofReal_inv_of_pos (by have := jap2_pos m; positivity)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (jap2_pos m).le, ← Real.rpow_neg (jap2_pos m).le]
  norm_num

/-- **`H^s(𝕋^d)` is an algebra** (coefficient form): `S = Σ⟨m⟩^{−2s}`. -/
theorem sobolev_algebra {s : ℝ} (hs : 0 ≤ s) (a b : (d → ℤ) → ℂ) :
    ∑' m, (Wt s m * ‖∑' k, a k * b (m - k)‖ₑ) ^ (2 : ℝ) ≤
      4 * ENNReal.ofReal (4 ^ (s / 2)) ^ (2 : ℝ) * (∑' k : d → ℤ, ENNReal.ofReal (jap2 k ^ (-s))) *
        (∑' k, (Wt s k * ‖a k‖ₑ) ^ (2 : ℝ)) * (∑' k, (Wt s k * ‖b k‖ₑ) ^ (2 : ℝ)) := by
  set K := ENNReal.ofReal (4 ^ (s / 2))
  set S := ∑' k : d → ℤ, ENNReal.ofReal (jap2 k ^ (-s))
  set Na := ∑' k, (Wt s k * ‖a k‖ₑ) ^ (2 : ℝ)
  set Nb := ∑' k, (Wt s k * ‖b k‖ₑ) ^ (2 : ℝ)
  set X : (d → ℤ) → ℝ≥0∞ := fun m => ∑' k, (Wt s k * ‖a k‖ₑ) * ‖b (m - k)‖ₑ
  set Y : (d → ℤ) → ℝ≥0∞ := fun m => ∑' k, (Wt s k * ‖b k‖ₑ) * ‖a (m - k)‖ₑ
  have hpt : ∀ m, Wt s m * ‖∑' k, a k * b (m - k)‖ₑ ≤ K * (X m + Y m) := by
    intro m
    calc Wt s m * ‖∑' k, a k * b (m - k)‖ₑ ≤ Wt s m * ∑' k, ‖a k‖ₑ * ‖b (m - k)‖ₑ := by
          gcongr
          refine (enorm_tsum_le_tsum_enorm).trans (le_of_eq ?_)
          exact tsum_congr fun k => by rw [enorm_mul]
      _ = ∑' k, Wt s m * (‖a k‖ₑ * ‖b (m - k)‖ₑ) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' k, K * (Wt s k + Wt s (m - k)) * (‖a k‖ₑ * ‖b (m - k)‖ₑ) :=
          ENNReal.tsum_le_tsum fun k => by gcongr; exact weight_split hs m k
      _ = K * (X m + ∑' k, ‖a k‖ₑ * (Wt s (m - k) * ‖b (m - k)‖ₑ)) := by
          rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun k => ?_
          ring
      _ = K * (X m + Y m) := by
          congr 2
          exact conv_comm (fun k => ‖a k‖ₑ) (fun k => Wt s k * ‖b k‖ₑ) m
  have hX : ∑' m, X m ^ (2 : ℝ) ≤ S * Nb * Na := by
    refine (young_tsum (fun k => Wt s k * ‖a k‖ₑ) (fun k => ‖b k‖ₑ)).trans ?_
    gcongr
    calc (∑' k, ‖b k‖ₑ) ^ (2 : ℝ)
        ≤ ((∑' k : d → ℤ, (Wt s k)⁻¹ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
            (∑' k, (Wt s k * ‖b k‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (l1_le s _) (by norm_num)
      _ = S * Nb := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), sq_half, sq_half]
          simp only [S, Nb, Wt_inv_sq]
  have hY : ∑' m, Y m ^ (2 : ℝ) ≤ S * Na * Nb := by
    refine (young_tsum (fun k => Wt s k * ‖b k‖ₑ) (fun k => ‖a k‖ₑ)).trans ?_
    gcongr
    calc (∑' k, ‖a k‖ₑ) ^ (2 : ℝ)
        ≤ ((∑' k : d → ℤ, (Wt s k)⁻¹ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
            (∑' k, (Wt s k * ‖a k‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (l1_le s _) (by norm_num)
      _ = S * Na := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), sq_half, sq_half]
          simp only [S, Na, Wt_inv_sq]
  calc ∑' m, (Wt s m * ‖∑' k, a k * b (m - k)‖ₑ) ^ (2 : ℝ)
      ≤ ∑' m, (K * (X m + Y m)) ^ (2 : ℝ) :=
        ENNReal.tsum_le_tsum fun m => ENNReal.rpow_le_rpow (hpt m) (by norm_num)
    _ ≤ ∑' m, K ^ (2 : ℝ) * (2 * (X m ^ (2 : ℝ) + Y m ^ (2 : ℝ))) := by
        refine ENNReal.tsum_le_tsum fun m => ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        gcongr
        have := ENNReal.rpow_add_le_mul_rpow_add_rpow (X m) (Y m) (p := 2) (by norm_num)
        rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at this
        exact this
    _ = K ^ (2 : ℝ) * 2 * (∑' m, X m ^ (2 : ℝ) + ∑' m, Y m ^ (2 : ℝ)) := by
        rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun m => ?_
        ring
    _ ≤ K ^ (2 : ℝ) * 2 * (S * Nb * Na + S * Na * Nb) := by gcongr
    _ = 4 * K ^ (2 : ℝ) * S * Na * Nb := by ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.sobolev_algebra
