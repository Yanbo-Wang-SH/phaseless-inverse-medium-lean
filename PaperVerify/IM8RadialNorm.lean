import PaperVerify.IM8SteerTrace

/-!
# Two-sided bounds for the radial norm `a_l(D)² = ∫₀ᴰ j_l(kt)²t² dt` (DLMF 10.53.1)

* `sbj_continuous`: `j_l` is continuous.
* **`al_bounds`**: `0 < kD ≤ 1/2` ⇒
  `(9/16)·k^{2l}D^{2l+3}/(((2l+1)‼)²(2l+3)) ≤ a_l(D)² ≤ (25/16)·k^{2l}D^{2l+3}/(((2l+1)‼)²(2l+3))`,
  that is, `a_l(D) ≍ k^l D^{l+3/2}/((2l+1)‼√(2l+3))` as in the paper, with explicit constants.
* **`al_ratio`**: `0 < b ≤ D`, `kD ≤ 1/2` ⇒ `a_l(b)² ≤ (25/9)(b/D)^{2l+3} a_l(D)²`, that is,
  `a_l(b)/a_l(R/2) ≤ C(2b/R)^{l+3/2}` (`D = R/2`) and `a_l(R)/a_l(2R) ≤ C2^{−l−3/2}` (`D = 2R`, `C = 5/3`).
-/

open Nat intervalIntegral

namespace PaperVerify.IM8

theorem sbj_continuous (l : ℕ) : Continuous (sbj l) := by
  rw [sbj_eq_S0]
  exact continuous_iff_continuousAt.mpr fun y => (hasDerivAt_S0 l y).continuousAt

noncomputable def alSq (l : ℕ) (k D : ℝ) : ℝ := ∫ t in (0 : ℝ)..D, sbj l (k * t) ^ 2 * t ^ 2

theorem pointwise_sq (l : ℕ) {k t : ℝ} (hk : 0 < k) (ht : 0 ≤ t) (hkt : k * t ≤ 1 / 2) :
    9 / 16 * (k ^ (2 * l) / ((2 * l + 1)‼ : ℝ) ^ 2) * t ^ (2 * l + 2) ≤ sbj l (k * t) ^ 2 * t ^ 2 ∧
      sbj l (k * t) ^ 2 * t ^ 2 ≤ 25 / 16 * (k ^ (2 * l) / ((2 * l + 1)‼ : ℝ) ^ 2) * t ^ (2 * l + 2) := by
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0; simp
  have hx : 0 < k * t := mul_pos hk hpos
  obtain ⟨h1, h2⟩ := sbj_pos_bounds l hx hkt
  set c := (k * t) ^ l / ((2 * l + 1)‼ : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  have hsq1 : (3 / 4 * c) ^ 2 ≤ sbj l (k * t) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have hsq2 : sbj l (k * t) ^ 2 ≤ (5 / 4 * c) ^ 2 :=
    pow_le_pow_left₀ (le_trans (by positivity) h1) h2 2
  have e : c ^ 2 * t ^ 2 = k ^ (2 * l) / ((2 * l + 1)‼ : ℝ) ^ 2 * t ^ (2 * l + 2) := by
    rw [hc]; ring
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  constructor
  · calc 9 / 16 * (k ^ (2 * l) / ((2 * l + 1)‼ : ℝ) ^ 2) * t ^ (2 * l + 2)
        = (3 / 4 * c) ^ 2 * t ^ 2 := by linear_combination (-9 / 16 : ℝ) * e
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq1 ht2
  · calc sbj l (k * t) ^ 2 * t ^ 2 ≤ (5 / 4 * c) ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right hsq2 ht2
      _ = 25 / 16 * (k ^ (2 * l) / ((2 * l + 1)‼ : ℝ) ^ 2) * t ^ (2 * l + 2) := by
          linear_combination (25 / 16 : ℝ) * e

theorem al_bounds (l : ℕ) {k D : ℝ} (hk : 0 < k) (hD : 0 < D) (hkD : k * D ≤ 1 / 2) :
    9 / 16 * (k ^ (2 * l) / ((2 * l + 1)‼ : ℝ) ^ 2) * (D ^ (2 * l + 3) / (2 * l + 3)) ≤ alSq l k D ∧
      alSq l k D ≤ 25 / 16 * (k ^ (2 * l) / ((2 * l + 1)‼ : ℝ) ^ 2) * (D ^ (2 * l + 3) / (2 * l + 3)) := by
  have hcont : Continuous fun t : ℝ => sbj l (k * t) ^ 2 * t ^ 2 :=
    ((sbj_continuous l).comp (continuous_const.mul continuous_id)).pow 2 |>.mul (continuous_pow 2)
  have hpow : ∫ t in (0 : ℝ)..D, t ^ (2 * l + 2) = D ^ (2 * l + 3) / (2 * l + 3) := by
    rw [integral_pow]; push_cast; ring_nf
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) D, 9 / 16 * (k ^ (2 * l) / ((2 * l + 1)‼ : ℝ) ^ 2) * t ^ (2 * l + 2) ≤
      sbj l (k * t) ^ 2 * t ^ 2 ∧ sbj l (k * t) ^ 2 * t ^ 2 ≤
        25 / 16 * (k ^ (2 * l) / ((2 * l + 1)‼ : ℝ) ^ 2) * t ^ (2 * l + 2) := fun t ht =>
    pointwise_sq l hk ht.1 (le_trans (mul_le_mul_of_nonneg_left ht.2 hk.le) hkD)
  set c := k ^ (2 * l) / ((2 * l + 1)‼ : ℝ) ^ 2 with hc
  have hi1 : IntervalIntegrable (fun t : ℝ => 9 / 16 * c * t ^ (2 * l + 2)) MeasureTheory.volume 0 D :=
    (by fun_prop : Continuous fun t : ℝ => 9 / 16 * c * t ^ (2 * l + 2)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ => 25 / 16 * c * t ^ (2 * l + 2)) MeasureTheory.volume 0 D :=
    (by fun_prop : Continuous fun t : ℝ => 25 / 16 * c * t ^ (2 * l + 2)).intervalIntegrable _ _
  have hi0 : IntervalIntegrable (fun t : ℝ => sbj l (k * t) ^ 2 * t ^ 2) MeasureTheory.volume 0 D :=
    hcont.intervalIntegrable _ _
  constructor
  · have := integral_mono_on hD.le hi1 hi0 (fun t ht => (hpt t ht).1)
    rw [integral_const_mul, hpow] at this
    exact this
  · have := integral_mono_on hD.le hi0 hi2 (fun t ht => (hpt t ht).2)
    rw [integral_const_mul, hpow] at this
    exact this

theorem al_ratio (l : ℕ) {k b D : ℝ} (hk : 0 < k) (hb : 0 < b) (hbD : b ≤ D) (hkD : k * D ≤ 1 / 2) :
    alSq l k b ≤ 25 / 9 * (b / D) ^ (2 * l + 3) * alSq l k D := by
  have hD : 0 < D := lt_of_lt_of_le hb hbD
  have hkb : k * b ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left hbD hk.le) hkD
  obtain ⟨-, hb2⟩ := al_bounds l hk hb hkb
  obtain ⟨hD1, -⟩ := al_bounds l hk hD hkD
  set c := k ^ (2 * l) / ((2 * l + 1)‼ : ℝ) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hl3 : (0 : ℝ) < 2 * l + 3 := by positivity
  have hq : 0 ≤ (b / D) ^ (2 * l + 3) := by positivity
  calc alSq l k b ≤ 25 / 16 * c * (b ^ (2 * l + 3) / (2 * l + 3)) := hb2
    _ = 25 / 9 * (b / D) ^ (2 * l + 3) * (9 / 16 * c * (D ^ (2 * l + 3) / (2 * l + 3))) := by
        rw [div_pow]; field_simp
    _ ≤ 25 / 9 * (b / D) ^ (2 * l + 3) * alSq l k D :=
        mul_le_mul_of_nonneg_left hD1 (by positivity)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.al_bounds
#print axioms PaperVerify.IM8.al_ratio
