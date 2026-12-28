import PaperVerify.IM8SbjSmall
import PaperVerify.IM8SbySmall
import PaperVerify.IM8WronskiJY

/-!
# steerlem, Step 2: lower bound for the `2 × 2` determinant of radial samples at two radii

`u(r) = j_l(kr)/j_l(kR)`, `w(r) = y_l(kr)/y_l(kR)`, `0 < kR ≤ 1/2`, `0 < r < R`.
* `jy_bounds`: `0 < x ≤ 1/2` ⇒ `j_l(x) > 0`, `15/32 ≤ −j_l(x)y_l(x)(2l+1)x ≤ 25/16`;
* `w_bounds`: `½(R/r)^{l+1} ≤ w(r) ≤ 2(R/r)^{l+1}` (so both normalized factors are comparable to one between
  the two radii: `(R/r)^{l+1}` is bounded when `r = R(1−n^{−5})`, `l ≤ n`);
* `quot_deriv_lower`: `(u/w)′(ξ) ≥ (4/25)(2l+1)R^{−1}(r/R)^{2l+2}` (`r ≤ ξ ≤ R`), from the Wronskian
  (`quot_deriv_jy`); in the paper `|(u/w)′(r)| = 1/(kr²|j_l(kR)y_l(kR)||w(r)|²) ≍ (2l+1)/R`; the derivative
  is positive throughout;
* **`steer_det`**: `|u(R)w(r) − u(r)w(R)| ≥ (2/25)(2l+1)((R−r)/R)(r/R)^{2l+2}` (mean value theorem).
  For `R − r = Rn^{−5}`, `l ≤ n` one has `(r/R)^{2l+2} ≥ 1/2`, which is the lower bound `c(2l+1)n^{−5}` of the paper.
-/

open Nat

namespace PaperVerify.IM8

theorem sbj_pos_bounds (l : ℕ) {x : ℝ} (hx : 0 < x) (hx2 : x ≤ 1 / 2) :
    3 / 4 * (x ^ l / ((2 * l + 1)‼ : ℝ)) ≤ sbj l x ∧ sbj l x ≤ 5 / 4 * (x ^ l / ((2 * l + 1)‼ : ℝ)) := by
  have h := sbj_small l (x := x) (by rw [abs_of_pos hx]; linarith)
  rw [abs_of_pos hx] at h
  have hc : 0 ≤ x ^ l / ((2 * l + 1)‼ : ℝ) := by positivity
  have hsq : x ^ 2 ≤ 1 / 4 := by nlinarith
  rw [abs_le] at h
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hsq hc]

theorem sby_eq_Yn (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    sby l x = -(Yn l x) * ((2 * l - 1)‼ : ℝ) / x ^ (l + 1) := by
  unfold Yn
  have h0 : (0 : ℝ) < ((2 * l - 1)‼ : ℝ) := by exact_mod_cast doubleFactorial_pos _
  field_simp

theorem jy_bounds (l : ℕ) {x : ℝ} (hx : 0 < x) (hx2 : x ≤ 1 / 2) :
    0 < sbj l x ∧ 15 / 32 ≤ -(sbj l x * sby l x) * ((2 * l + 1) * x) ∧
      -(sbj l x * sby l x) * ((2 * l + 1) * x) ≤ 25 / 16 := by
  obtain ⟨hj1, hj2⟩ := sbj_pos_bounds l hx hx2
  obtain ⟨hy1, hy2⟩ := sby_small hx.ne' (by rw [abs_of_pos hx]; exact hx2) l
  have hd := dfac_odd l
  have hd0 : (0 : ℝ) < ((2 * l - 1)‼ : ℝ) := by exact_mod_cast doubleFactorial_pos _
  have hc0 : 0 < x ^ l / ((2 * l + 1)‼ : ℝ) := by positivity
  refine ⟨by linarith, ?_, ?_⟩ <;> rw [sby_eq_Yn l hx.ne'] <;>
  · have e : -(sbj l x * (-(Yn l x) * ((2 * l - 1)‼ : ℝ) / x ^ (l + 1))) * ((2 * l + 1) * x) =
        (sbj l x / (x ^ l / ((2 * l + 1)‼ : ℝ))) * Yn l x := by
      rw [hd]; field_simp; ring
    rw [e]
    have hJ1 : 3 / 4 ≤ sbj l x / (x ^ l / ((2 * l + 1)‼ : ℝ)) := by rw [le_div_iff₀ hc0]; linarith
    have hJ2 : sbj l x / (x ^ l / ((2 * l + 1)‼ : ℝ)) ≤ 5 / 4 := by rw [div_le_iff₀ hc0]; linarith
    nlinarith

theorem w_bounds (l : ℕ) {k R r : ℝ} (hk : 0 < k) (hr : 0 < r) (hrR : r ≤ R) (hkR : k * R ≤ 1 / 2) :
    1 / 2 * (R / r) ^ (l + 1) ≤ sby l (k * r) / sby l (k * R) ∧
      sby l (k * r) / sby l (k * R) ≤ 2 * (R / r) ^ (l + 1) := by
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  have hkr : 0 < k * r := mul_pos hk hr
  have hkR0 : 0 < k * R := mul_pos hk hR
  have hkr2 : k * r ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left hrR hk.le) hkR
  obtain ⟨a1, a2⟩ := sby_small hkr.ne' (by rw [abs_of_pos hkr]; exact hkr2) l
  obtain ⟨b1, b2⟩ := sby_small hkR0.ne' (by rw [abs_of_pos hkR0]; exact hkR) l
  have hd0 : (0 : ℝ) < ((2 * l - 1)‼ : ℝ) := by exact_mod_cast doubleFactorial_pos _
  have e : sby l (k * r) / sby l (k * R) = Yn l (k * r) / Yn l (k * R) * (R / r) ^ (l + 1) := by
    rw [sby_eq_Yn l hkr.ne', sby_eq_Yn l hkR0.ne']
    have hY : Yn l (k * R) ≠ 0 := by linarith
    have hr0 : r ≠ 0 := hr.ne'
    have hR0 : R ≠ 0 := hR.ne'
    have hk0 : k ≠ 0 := hk.ne'
    rw [div_pow, mul_pow, mul_pow]
    field_simp
  rw [e]
  have hp : 0 < (R / r) ^ (l + 1) := by positivity
  have hq1 : 1 / 2 ≤ Yn l (k * r) / Yn l (k * R) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hq2 : Yn l (k * r) / Yn l (k * R) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  constructor <;> nlinarith

theorem quot_deriv_lower (l : ℕ) {k R r ξ : ℝ} (hk : 0 < k) (hr : 0 < r) (hrξ : r ≤ ξ)
    (hξR : ξ ≤ R) (hkR : k * R ≤ 1 / 2) :
    4 / 25 * (2 * l + 1) / R * (r / R) ^ (2 * l + 2) ≤
      -(1 / (k * ξ ^ 2 * (sbj l (k * R) * sby l (k * R)) *
        (sby l (k * ξ) / sby l (k * R)) ^ 2)) := by
  have hξ : 0 < ξ := lt_of_lt_of_le hr hrξ
  have hR : 0 < R := lt_of_lt_of_le hξ hξR
  have hkR0 : 0 < k * R := mul_pos hk hR
  obtain ⟨-, hjy1, hjy2⟩ := jy_bounds l hkR0 hkR
  obtain ⟨hw1, hw2⟩ := w_bounds l hk hξ hξR hkR
  set P := -(sbj l (k * R) * sby l (k * R)) with hP
  set w := sby l (k * ξ) / sby l (k * R) with hw
  have hl : (0 : ℝ) < 2 * l + 1 := by positivity
  have hP0 : 0 < P := by
    have : 0 < (2 * l + 1) * (k * R) := by positivity
    by_contra hneg; push_neg at hneg
    nlinarith
  have hPle : P ≤ 25 / 16 / ((2 * l + 1) * (k * R)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hRξ1 : 1 ≤ R / ξ := by rw [le_div_iff₀ hξ]; linarith
  have hw0 : 0 < w := by
    have : 0 < (R / ξ) ^ (l + 1) := by positivity
    linarith
  have hRξ : (R / ξ) ^ (l + 1) ≤ (R / r) ^ (l + 1) := by
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_left hR.le hr hrξ
  have hwle : w ≤ 2 * (R / r) ^ (l + 1) := le_trans hw2 (by linarith)
  have e : -(1 / (k * ξ ^ 2 * (sbj l (k * R) * sby l (k * R)) * w ^ 2)) = 1 / (k * ξ ^ 2 * P * w ^ 2) := by
    rw [hP]; field_simp
  rw [e]
  -- 1/(kξ²Pw²) ≥ 1/(kR²·(25/16)/((2l+1)kR)·4(R/r)^{2l+2})
  have hden : k * ξ ^ 2 * P * w ^ 2 ≤
      k * R ^ 2 * (25 / 16 / ((2 * l + 1) * (k * R))) * (2 * (R / r) ^ (l + 1)) ^ 2 := by
    have h1 : ξ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hξ.le hξR 2
    have h2 : w ^ 2 ≤ (2 * (R / r) ^ (l + 1)) ^ 2 := pow_le_pow_left₀ hw0.le hwle 2
    have h3 : k * ξ ^ 2 * P ≤ k * R ^ 2 * (25 / 16 / ((2 * l + 1) * (k * R))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 hk.le) hPle hP0.le (by positivity)
    exact mul_le_mul h3 h2 (by positivity) (by positivity)
  have hpos : 0 < k * ξ ^ 2 * P * w ^ 2 := by positivity
  set t := (r / R) ^ (l + 1) with ht
  have hq : 0 < r / R := by positivity
  have ht0 : 0 < t := by positivity
  have hRr : (R / r) ^ (l + 1) = t⁻¹ := by
    rw [ht, ← inv_pow, inv_div]
  have hpow : (r / R) ^ (2 * l + 2) = t ^ 2 := by
    rw [ht, ← pow_mul, show (l + 1) * 2 = 2 * l + 2 by ring]
  rw [hRr] at hden
  rw [hpow, le_div_iff₀ hpos]
  have hA : 0 ≤ 4 / 25 * (2 * l + 1) / R * t ^ 2 := by positivity
  calc 4 / 25 * (2 * l + 1) / R * t ^ 2 * (k * ξ ^ 2 * P * w ^ 2)
      ≤ 4 / 25 * (2 * l + 1) / R * t ^ 2 *
          (k * R ^ 2 * (25 / 16 / ((2 * l + 1) * (k * R))) * (2 * t⁻¹) ^ 2) :=
        mul_le_mul_of_nonneg_left hden hA
    _ = 1 := by
        have hk0 : k ≠ 0 := hk.ne'
        have hR0 : R ≠ 0 := hR.ne'
        have ht1 : t ≠ 0 := ht0.ne'
        have hl1 : (2 * (l : ℝ) + 1) ≠ 0 := hl.ne'
        field_simp
        ring

/-- **The determinant lower bound of steerlem, Step 2**. -/
theorem steer_det (l : ℕ) {k R r : ℝ} (hk : 0 < k) (hr : 0 < r) (hrR : r < R)
    (hkR : k * R ≤ 1 / 2) :
    2 / 25 * (2 * l + 1) * ((R - r) / R) * (r / R) ^ (2 * l + 2) ≤
      |(sbj l (k * R) / sbj l (k * R)) * (sby l (k * r) / sby l (k * R)) -
        (sbj l (k * r) / sbj l (k * R)) * (sby l (k * R) / sby l (k * R))| := by
  have hR : 0 < R := lt_trans hr hrR
  have hkR0 : 0 < k * R := mul_pos hk hR
  obtain ⟨hj0, -, -⟩ := jy_bounds l hkR0 hkR
  have hyne : ∀ s, 0 < s → s ≤ R → sby l (k * s) ≠ 0 := by
    intro s hs hsR
    have hks : 0 < k * s := mul_pos hk hs
    have hks2 : k * s ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left hsR hk.le) hkR
    obtain ⟨a1, -⟩ := sby_small hks.ne' (by rw [abs_of_pos hks]; exact hks2) l
    rw [sby_eq_Yn l hks.ne']
    have hd0 : (0 : ℝ) < ((2 * l - 1)‼ : ℝ) := by exact_mod_cast doubleFactorial_pos _
    have : 0 < Yn l (k * s) * ((2 * l - 1)‼ : ℝ) / (k * s) ^ (l + 1) := by
      apply div_pos (mul_pos (by linarith) hd0) (by positivity)
    intro h; rw [neg_mul, neg_div] at h; linarith
  have hY0 := hyne R hR le_rfl
  set f : ℝ → ℝ := fun s => (sbj l (k * s) / sbj l (k * R)) / (sby l (k * s) / sby l (k * R))
    with hf
  set f' : ℝ → ℝ := fun s => -(1 / (k * s ^ 2 * (sbj l (k * R) * sby l (k * R)) *
      (sby l (k * s) / sby l (k * R)) ^ 2)) with hf'
  have hder : ∀ s ∈ Set.Icc r R, HasDerivAt f (f' s) s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hr hs.1
    exact quot_deriv_jy l hk hs0 hj0.ne' hY0 (hyne s hs0 hs.2)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hrR
    (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
    (fun s hs => hder s (Set.Ioo_subset_Icc_self hs))
  have hlow := quot_deriv_lower l hk hr hξ.1.le hξ.2.le hkR
  obtain ⟨hw1, -⟩ := w_bounds l hk hr hrR.le hkR
  set w := sby l (k * r) / sby l (k * R) with hw
  have hw0 : 0 < w := by
    have : 0 < (R / r) ^ (l + 1) := by positivity
    linarith
  have hRr1 : 1 ≤ (R / r) ^ (l + 1) := one_le_pow₀ (by rw [le_div_iff₀ hr]; linarith)
  have hfR : f R = 1 := by
    simp only [hf, div_self hj0.ne', div_self hY0]; norm_num
  have hdet : (sbj l (k * R) / sbj l (k * R)) * w - (sbj l (k * r) / sbj l (k * R)) *
      (sby l (k * R) / sby l (k * R)) = w * (f R - f r) := by
    rw [hfR]; simp only [hf, div_self hj0.ne', div_self hY0, ← hw]
    field_simp
  rw [hdet, abs_mul, abs_of_pos hw0]
  have hgap : 0 < R - r := by linarith
  have hfd : f R - f r = f' ξ * (R - r) := by
    rw [hslope]; field_simp
  rw [hfd]
  have hf'pos : 0 < f' ξ := lt_of_lt_of_le (by positivity) hlow
  rw [abs_mul, abs_of_pos hf'pos, abs_of_pos hgap]
  calc 2 / 25 * (2 * l + 1) * ((R - r) / R) * (r / R) ^ (2 * l + 2)
      = 1 / 2 * (4 / 25 * (2 * l + 1) / R * (r / R) ^ (2 * l + 2)) * (R - r) := by
        field_simp; ring
    _ ≤ w * (f' ξ * (R - r)) := by
        have h1 : 1 / 2 ≤ w := by nlinarith
        have h2 : 0 ≤ 4 / 25 * (2 * l + 1) / R * (r / R) ^ (2 * l + 2) := by positivity
        calc 1 / 2 * (4 / 25 * (2 * l + 1) / R * (r / R) ^ (2 * l + 2)) * (R - r)
            ≤ w * (f' ξ) * (R - r) :=
              mul_le_mul_of_nonneg_right (mul_le_mul h1 hlow h2 hw0.le) hgap.le
          _ = w * (f' ξ * (R - r)) := by ring

/-- The form used in the paper: `r = R(1 − n^{−5})`, `l ≤ n`, `n ≥ 2` ⇒ determinant `≥ (1/25)(2l+1)n^{−5}`. -/
theorem steer_det_n (l n : ℕ) (hn : 2 ≤ n) (hl : l ≤ n) {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hkR : k * R ≤ 1 / 2) :
    1 / 25 * (2 * l + 1) * ((n : ℝ) ^ 5)⁻¹ ≤
      |(sbj l (k * R) / sbj l (k * R)) *
          (sby l (k * (R * (1 - ((n : ℝ) ^ 5)⁻¹))) / sby l (k * R)) -
        (sbj l (k * (R * (1 - ((n : ℝ) ^ 5)⁻¹))) / sbj l (k * R)) *
          (sby l (k * R) / sby l (k * R))| := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn5 : (32 : ℝ) ≤ (n : ℝ) ^ 5 := by
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ (n : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hn2 5
  set ε := ((n : ℝ) ^ 5)⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 32 := by rw [hε]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hr : 0 < R * (1 - ε) := mul_pos hR (by linarith)
  have hrR : R * (1 - ε) < R := by nlinarith
  have h := steer_det l hk hr hrR hkR
  have e1 : (R - R * (1 - ε)) / R = ε := by field_simp; ring
  have e2 : R * (1 - ε) / R = 1 - ε := by field_simp
  rw [e1, e2] at h
  -- Bernoulli: (1−ε)^{2l+2} ≥ 1 − (2l+2)ε ≥ 1/2
  have hb := one_add_mul_le_pow (a := -ε) (by linarith) (2 * l + 2)
  have hl' : ((2 * l + 2 : ℕ) : ℝ) * ε ≤ 1 / 2 := by
    have hlr : (l : ℝ) ≤ n := by exact_mod_cast hl
    have h1 : ((2 * l + 2 : ℕ) : ℝ) ≤ 2 * n + 2 := by push_cast; linarith
    have h2 : (2 * (n : ℝ) + 2) * ε ≤ 1 / 2 := by
      rw [hε, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have h4 : (16 : ℝ) ≤ (n : ℝ) ^ 4 := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hn2 4
      have h5 : (16 : ℝ) * n ≤ (n : ℝ) ^ 5 := by
        calc (16 : ℝ) * n ≤ (n : ℝ) ^ 4 * n := mul_le_mul_of_nonneg_right h4 (by linarith)
          _ = (n : ℝ) ^ 5 := by ring
      linarith
    nlinarith
  have hpow : 1 / 2 ≤ (1 - ε) ^ (2 * l + 2) := by
    have : 1 + ((2 * l + 2 : ℕ) : ℝ) * -ε ≤ (1 + -ε) ^ (2 * l + 2) := hb
    rw [show (1 : ℝ) + -ε = 1 - ε by ring] at this
    linarith
  have hl0 : (0 : ℝ) ≤ 2 * l + 1 := by positivity
  calc 1 / 25 * (2 * l + 1) * ε = 2 / 25 * (2 * l + 1) * ε * (1 / 2) := by ring
    _ ≤ 2 / 25 * (2 * l + 1) * ε * (1 - ε) ^ (2 * l + 2) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ _ := h

end PaperVerify.IM8

#print axioms PaperVerify.IM8.jy_bounds
#print axioms PaperVerify.IM8.quot_deriv_lower
#print axioms PaperVerify.IM8.steer_det
#print axioms PaperVerify.IM8.steer_det_n
