import PaperVerify.IM8RadialNorm

/-!
# lem:inner, Step 4: lower bound for the singular values of the trace of `H_b`

In the paper these singular values are `|j_l(kb(1−2/n))|/a_l(b) ≳ √(2l+3)(1−2/n)^l`.
* **`trace_sv_lower`**: `0 < kb ≤ 1/2`, `0 < ρ ≤ 1` ⇒
  `(9/25)(2l+3)ρ^{2l}/b³ ≤ j_l(kbρ)²/a_l(b)²` (squared form with explicit constant; for fixed `b`, `b^{−3}` is a
  constant).
-/

open Nat

namespace PaperVerify.IM8

theorem trace_sv_lower (l : ℕ) {k b ρ : ℝ} (hk : 0 < k) (hb : 0 < b) (hkb : k * b ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    9 / 25 * (2 * l + 3) * ρ ^ (2 * l) / b ^ 3 ≤ sbj l (k * b * ρ) ^ 2 / alSq l k b := by
  have hx : 0 < k * b * ρ := by positivity
  have hx2 : k * b * ρ ≤ 1 / 2 := by nlinarith [mul_pos hk hb]
  obtain ⟨hj, -⟩ := sbj_pos_bounds l hx hx2
  obtain ⟨hA1, hA2⟩ := al_bounds l hk hb hkb
  set d := ((2 * l + 1)‼ : ℝ) with hd
  have hd0 : 0 < d := by rw [hd]; exact_mod_cast doubleFactorial_pos _
  have hl3 : (0 : ℝ) < 2 * l + 3 := by positivity
  have hApos : 0 < alSq l k b := lt_of_lt_of_le (by positivity) hA1
  have hj2 : (3 / 4 * ((k * b * ρ) ^ l / d)) ^ 2 ≤ sbj l (k * b * ρ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hj 2
  rw [le_div_iff₀ hApos]
  calc 9 / 25 * (2 * l + 3) * ρ ^ (2 * l) / b ^ 3 * alSq l k b
      ≤ 9 / 25 * (2 * l + 3) * ρ ^ (2 * l) / b ^ 3 *
          (25 / 16 * (k ^ (2 * l) / d ^ 2) * (b ^ (2 * l + 3) / (2 * l + 3))) :=
        mul_le_mul_of_nonneg_left hA2 (by positivity)
    _ = (3 / 4 * ((k * b * ρ) ^ l / d)) ^ 2 := by
        field_simp; ring
    _ ≤ _ := hj2

end PaperVerify.IM8

#print axioms PaperVerify.IM8.trace_sv_lower
