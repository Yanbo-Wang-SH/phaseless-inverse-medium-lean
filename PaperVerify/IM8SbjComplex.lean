import PaperVerify.IM8RadialNorm

/-!
# Complex extension of `j_l` and the bound for regular waves in steerlem, Step 3

* `sbjC l z = Σ_k c_k z^{l+2k}` (with the same coefficients `cK` as `sbj`); `sbjC_real`: equals `sbj` on the
  real axis.
* `cK_le`: `|c_k| ≤ (1/(2l+1)‼)(1/2)^k`.
* **`sbjC_bound`**: `‖z‖ ≤ 1` ⇒ `‖j_l(z)‖ ≤ 2‖z‖^l/(2l+1)‼` (from the power series for `j_l`).
* **`regular_ratio`**: `0 < kR ≤ 1/2`, `‖kw‖ ≤ 1` ⇒ `‖j_l(kw)‖²/a_l(R)² ≤ (64/9)(2l+3)(‖w‖/R)^{2l}/R³`,
  that is, `|j_l(kr_z)|/a_l(R) ≤ C√(2l+3)(|r_z|/R)^l` as in the paper (squared form, `R` fixed).
-/

open Nat

namespace PaperVerify.IM8

noncomputable def sbjC (l : ℕ) (z : ℂ) : ℂ := ∑' k, (cK l k : ℂ) * z ^ (l + 2 * k)

theorem cK_le (l k : ℕ) : |cK l k| ≤ 1 / ((2 * l + 1)‼ : ℝ) * (1 / 2) ^ k := by
  unfold cK
  have hd : ((2 * l + 1)‼ : ℝ) ≤ ((2 * l + 2 * k + 1)‼ : ℝ) := by exact_mod_cast dfac_mono l k
  have hd0 : (0 : ℝ) < ((2 * l + 1)‼ : ℝ) := by exact_mod_cast doubleFactorial_pos _
  have hf : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast factorial_pos _
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity), div_pow, one_pow]
  rw [one_div_mul_one_div]
  apply one_div_le_one_div_of_le (by positivity)
  calc ((2 * l + 1)‼ : ℝ) * 2 ^ k ≤ ((2 * l + 2 * k + 1)‼ : ℝ) * (2 ^ k * (k.factorial : ℝ)) := by
        apply mul_le_mul hd _ (by positivity) (by positivity)
        nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) k]
    _ = 2 ^ k * (k.factorial : ℝ) * ((2 * l + 2 * k + 1)‼ : ℝ) := by ring

theorem sbjC_term_le (l k : ℕ) (z : ℂ) :
    ‖(cK l k : ℂ) * z ^ (l + 2 * k)‖ ≤ ‖z‖ ^ l / ((2 * l + 1)‼ : ℝ) * (‖z‖ ^ 2 / 2) ^ k := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, pow_add, pow_mul]
  have h := cK_le l k
  have hz : 0 ≤ ‖z‖ ^ l * (‖z‖ ^ 2) ^ k := by positivity
  calc |cK l k| * (‖z‖ ^ l * (‖z‖ ^ 2) ^ k) ≤ 1 / ((2 * l + 1)‼ : ℝ) * (1 / 2) ^ k *
        (‖z‖ ^ l * (‖z‖ ^ 2) ^ k) := mul_le_mul_of_nonneg_right h hz
    _ = ‖z‖ ^ l / ((2 * l + 1)‼ : ℝ) * (‖z‖ ^ 2 / 2) ^ k := by
        rw [div_pow, div_pow, one_pow]; field_simp

theorem sbjC_bound (l : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖sbjC l z‖ ≤ 2 * (‖z‖ ^ l / ((2 * l + 1)‼ : ℝ)) := by
  set c := ‖z‖ ^ l / ((2 * l + 1)‼ : ℝ) with hc
  have hq0 : 0 ≤ ‖z‖ ^ 2 / 2 := by positivity
  have hq1 : ‖z‖ ^ 2 / 2 ≤ 1 / 2 := by
    have : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    linarith
  have hg := (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left c
  have hsum : Summable fun k => (cK l k : ℂ) * z ^ (l + 2 * k) :=
    Summable.of_norm_bounded hg.summable (fun k => sbjC_term_le l k z)
  have h := hsum.hasSum.norm_le_of_bounded hg (fun k => sbjC_term_le l k z)
  refine h.trans ?_
  have hc0 : 0 ≤ c := by positivity
  rw [mul_comm 2 c]
  apply mul_le_mul_of_nonneg_left _ hc0
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  linarith

theorem sbjC_real (l : ℕ) (x : ℝ) : sbjC l (x : ℂ) = (sbj l x : ℂ) := by
  rw [sbjC, sbj_eq_S0]
  simp only [g0]
  rw [Complex.ofReal_tsum]
  push_cast
  rfl

theorem regular_ratio (l : ℕ) {k R : ℝ} (hk : 0 < k) (hR : 0 < R) (hkR : k * R ≤ 1 / 2)
    {w : ℂ} (hw : ‖(k : ℂ) * w‖ ≤ 1) :
    ‖sbjC l ((k : ℂ) * w)‖ ^ 2 / alSq l k R ≤ 64 / 9 * (2 * l + 3) * (‖w‖ / R) ^ (2 * l) / R ^ 3 := by
  obtain ⟨hA1, -⟩ := al_bounds l hk hR hkR
  set d := ((2 * l + 1)‼ : ℝ) with hd
  have hd0 : 0 < d := by rw [hd]; exact_mod_cast doubleFactorial_pos _
  have hl3 : (0 : ℝ) < 2 * l + 3 := by positivity
  have hApos : 0 < alSq l k R := lt_of_lt_of_le (by positivity) hA1
  have hj := sbjC_bound l hw
  have hkw : ‖(k : ℂ) * w‖ = k * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
  rw [hkw] at hj
  have hj2 : ‖sbjC l ((k : ℂ) * w)‖ ^ 2 ≤ (2 * ((k * ‖w‖) ^ l / d)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hj 2
  rw [div_le_iff₀ hApos]
  calc ‖sbjC l ((k : ℂ) * w)‖ ^ 2 ≤ (2 * ((k * ‖w‖) ^ l / d)) ^ 2 := hj2
    _ = 64 / 9 * (2 * l + 3) * (‖w‖ / R) ^ (2 * l) / R ^ 3 *
          (9 / 16 * (k ^ (2 * l) / d ^ 2) * (R ^ (2 * l + 3) / (2 * l + 3))) := by
        rw [div_pow]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hA1 (by positivity)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.sbjC_bound
#print axioms PaperVerify.IM8.sbjC_real
#print axioms PaperVerify.IM8.regular_ratio
