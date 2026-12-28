import PaperVerify.IM8PolesRatio
import Mathlib

/-!
# Combining the numerical bounds in lem:poles

`L = log n`, `μ = e^{-p}`, `h = n^{-20}`, `D₁ = c₂n^{-10}`, `D₂ = n^{-1}`, `rs = 10n^{-3}`, interpolation degrees
`⌈p/L⌉` and `⌈(ν/72)p/L⌉`.
* `sig_num`: the total error in Step 1 is `≤ e^{-(1+ν/2)p}`;
* **`fin_num`**: the explicit bound in Step 2 is `≤ e^{-(ν/200)p}`.
-/

namespace PaperVerify.IM8

open Real

theorem sig_num {s ν p p1 p2 Y : ℝ} (hs : 0 ≤ s) (hν : 0 < ν) (hν1 : ν ≤ 1 / 100) (hp : 0 ≤ p) (h1 : 3 * p ≤ p1)
    (h2 : (s + 3) * p1 ≤ p2) (hY0 : 0 ≤ Y) (hY : 6 * Y ≤ exp (ν / 2 * p)) {Q E T3 T4 : ℝ}
    (hQ : Q ≤ Y * exp ((s + 3 / 2) * p1 - p2)) (hE : E ≤ Y * (exp (-((2 - 6 * ν) * p)) + exp (-p2)))
    (hT3 : T3 ≤ Y * exp (-p1)) (hT4 : T4 ≤ Y * (exp (-p) * (exp (-p1) + exp (-(ν * p))))) :
    Q + (E + T3 + T4) ≤ exp (-((1 + ν / 2) * p)) := by
  have hp1 : 0 ≤ p1 := by linarith
  have key : ∀ x : ℝ, x ≤ -((1 + ν) * p) → exp x ≤ exp (-((1 + ν) * p)) := fun x hx => exp_le_exp.mpr hx
  have e1 := key ((s + 3 / 2) * p1 - p2) (by nlinarith)
  have e2 := key (-((2 - 6 * ν) * p)) (by nlinarith)
  have e3 := key (-p2) (by nlinarith)
  have e4 := key (-p1) (by nlinarith)
  have e5 := key (-p + -p1) (by nlinarith)
  have e6 := key (-p + -(ν * p)) (by linarith)
  have e7 : exp (-p) * (exp (-p1) + exp (-(ν * p))) = exp (-p + -p1) + exp (-p + -(ν * p)) := by
    rw [mul_add, exp_add, exp_add]
  rw [e7] at hT4
  set X := exp (-((1 + ν) * p))
  have h3 : Q + (E + T3 + T4) ≤ 6 * Y * X := by
    have a1 := mul_le_mul_of_nonneg_left e1 hY0
    have a2 := mul_le_mul_of_nonneg_left e2 hY0
    have a3 := mul_le_mul_of_nonneg_left e3 hY0
    have a4 := mul_le_mul_of_nonneg_left e4 hY0
    have a5 := mul_le_mul_of_nonneg_left e5 hY0
    have a6 := mul_le_mul_of_nonneg_left e6 hY0
    nlinarith
  refine h3.trans ?_
  calc 6 * Y * X ≤ exp (ν / 2 * p) * X := mul_le_mul_of_nonneg_right hY (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem frac_id (A M B D D' : ℝ) (m : ℕ) : A * M * B ^ (m + 1) / (D ^ (m + 1) * D') = (A / D') * M * (B / D) ^ (m + 1) := by
  rw [div_pow]; ring

set_option maxHeartbeats 3000000 in
theorem fin_num {ν p L n c₂ σ Y : ℝ} {m1 m2 : ℕ} (hν : 0 < ν) (hν1 : ν ≤ 1 / 100) (hL : L = log n) (hp : 0 ≤ p)
    (hn24 : 24 ≤ n) (hc2 : 0 < c₂) (hc21 : c₂ ≤ 1) (hnc : 6 ≤ c₂ * n) (hL4 : 400 / ν ≤ L)
    (hpL : 18 * L + 10 ≤ ν * p / 100) (hY0 : 0 ≤ Y) (hY : Y ≤ exp (ν * p / 1000)) (hσ0 : 0 ≤ σ) (hσ : σ ≤ exp (-((1 + ν / 2) * p)))
    (hm1 : m1 = ⌈p / L⌉₊) (hm2 : m2 = ⌈ν / 72 * p / L⌉₊) {M1 M2 : ℝ} (hM1 : M1 ≤ Y) (hM10 : 0 ≤ M1) (hM2 : M2 ≤ Y) (hM20 : 0 ≤ M2) :
    (2 * ((8 * π * n ^ (-20 : ℤ) * σ) * (2 * exp 1 * (2 * n ^ (-20 : ℤ) + 2 * n ^ (-20 : ℤ)) / n ^ (-20 : ℤ)) ^ m1 +
          c₂ * n ^ (-10 : ℤ) * M1 * (2 * n ^ (-20 : ℤ) + 2 * n ^ (-20 : ℤ)) ^ (m1 + 1) /
            ((c₂ * n ^ (-10 : ℤ) - 2 * n ^ (-20 : ℤ)) ^ (m1 + 1) * (c₂ * n ^ (-10 : ℤ) - 2 * n ^ (-20 : ℤ)))) / exp (-p)) *
        (2 * exp 1 * (10 * n ^ (-3 : ℤ) + 2 * n ^ (-20 : ℤ)) / (2 * (2 * n ^ (-20 : ℤ)))) ^ m2 +
      n ^ (-1 : ℤ) * M2 * (10 * n ^ (-3 : ℤ) + 2 * n ^ (-20 : ℤ)) ^ (m2 + 1) /
        ((n ^ (-1 : ℤ) - 2 * n ^ (-20 : ℤ)) ^ (m2 + 1) * (n ^ (-1 : ℤ) - 10 * n ^ (-3 : ℤ))) ≤ exp (-(ν / 200 * p)) := by
  have hn0 : 0 < n := by linarith
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL4
  have hnL : ∀ m : ℕ, n ^ m = exp (m * L) := fun m => by rw [exp_nat_mul, hL, exp_log hn0]
  have he : exp 1 ≤ 2.7182818286 := exp_one_lt_d9.le
  have he0 := exp_pos (1 : ℝ)
  have hm1a : p / L ≤ m1 := by rw [hm1]; exact Nat.le_ceil _
  have hm1b : (m1 : ℝ) ≤ p / L + 1 := by rw [hm1]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hm2a : ν / 72 * p / L ≤ m2 := by rw [hm2]; exact Nat.le_ceil _
  have hm2b : (m2 : ℝ) ≤ ν / 72 * p / L + 1 := by rw [hm2]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hLm1 : p ≤ m1 * L := by rwa [div_le_iff₀ hL0] at hm1a
  have hLm2 : ν / 72 * p ≤ m2 * L := by rwa [div_le_iff₀ hL0] at hm2a
  have hLm2' : (m2 : ℝ) * L ≤ ν / 72 * p + L := by
    have := mul_le_mul_of_nonneg_right hm2b hL0.le
    rwa [add_mul, div_mul_cancel₀ _ hL0.ne', one_mul] at this
  -- the bases
  have hh : (0 : ℝ) < n ^ (-20 : ℤ) := by positivity
  set h := n ^ (-20 : ℤ) with hhdef
  set d := n ^ (-10 : ℤ) with hddef
  have hd : 0 < d := by positivity
  have hhd : h = d * d := by rw [hhdef, hddef, ← zpow_add₀ hn0.ne']; norm_num
  have hdn : d * n ≤ 1 := by
    rw [hddef, ← zpow_add_one₀ hn0.ne']
    exact zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
  have hd1 : d ≤ 1 / 24 := by nlinarith
  have hh1 : h ≤ 1 / 100 := by nlinarith
  -- b1
  have b1 : (2 * exp 1 * (2 * h + 2 * h) / h) ^ m1 ≤ exp (ν * p / 100 + 4) := by
    have e1 : 2 * exp 1 * (2 * h + 2 * h) / h = 8 * exp 1 := by field_simp; ring
    have e2 : 8 * exp 1 ≤ exp 4 := by
      have h1 : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
      have h2 : (2.7 : ℝ) ≤ exp 1 := by have := exp_one_gt_d9; linarith
      rw [h1]
      have h3 : (8 : ℝ) ≤ exp 1 ^ 3 := by
        calc (8 : ℝ) ≤ 2.7 ^ 3 := by norm_num
          _ ≤ exp 1 ^ 3 := by gcongr
      calc 8 * exp 1 ≤ exp 1 ^ 3 * exp 1 := by gcongr
        _ = _ := by ring
    rw [e1]
    calc (8 * exp 1) ^ m1 ≤ exp 4 ^ m1 := by gcongr
      _ = exp (m1 * 4) := (exp_nat_mul _ _).symm
      _ ≤ _ := by
          apply exp_le_exp.mpr
          have h4 : p / L ≤ p * (ν / 400) := by
            rw [div_le_iff₀ hL0]
            have : 1 ≤ ν / 400 * L := by
              rw [div_le_iff₀ hν] at hL4; linarith
            nlinarith
          nlinarith
  -- b2
  have hden : 0 < c₂ * d - 2 * h := by rw [hhd]; nlinarith
  have hden2 : c₂ * d / (c₂ * d - 2 * h) ≤ 2 := by
    rw [div_le_iff₀ hden, hhd]; nlinarith
  have b2 : (2 * h + 2 * h) / (c₂ * d - 2 * h) ≤ (n ^ 9)⁻¹ := by
    have hd9 : d = (n ^ 9)⁻¹ * n⁻¹ := by
      rw [hddef, ← mul_inv, ← pow_succ, ← zpow_natCast, ← zpow_neg]; norm_num
    rw [div_le_iff₀ hden]
    have h9 : 0 < (n ^ 9)⁻¹ := by positivity
    have e1 : 2 * h + 2 * h = (n ^ 9)⁻¹ * (4 * (n⁻¹ * d)) := by rw [hhd]; nth_rewrite 1 [hd9]; nth_rewrite 2 [hd9]; ring
    rw [e1]
    gcongr
    have h10 : 6 * n⁻¹ ≤ c₂ := by rw [← div_eq_mul_inv, div_le_iff₀ hn0]; exact hnc
    have h11 : 2 * h ≤ 2 * (n⁻¹ * d) := by
      rw [hhd]
      have : d ≤ n⁻¹ := by rw [le_inv_comm₀ hd hn0, ← one_div, le_div_iff₀ hd]; linarith
      gcongr
    have hdd := mul_le_mul_of_nonneg_right h10 hd.le
    nlinarith
  have b2' : c₂ * d * M1 * (2 * h + 2 * h) ^ (m1 + 1) / ((c₂ * d - 2 * h) ^ (m1 + 1) * (c₂ * d - 2 * h)) ≤ 2 * Y * exp (-(9 * p)) := by
    have e1 : c₂ * d * M1 * (2 * h + 2 * h) ^ (m1 + 1) / ((c₂ * d - 2 * h) ^ (m1 + 1) * (c₂ * d - 2 * h)) =
        (c₂ * d / (c₂ * d - 2 * h)) * M1 * ((2 * h + 2 * h) / (c₂ * d - 2 * h)) ^ (m1 + 1) := frac_id _ _ _ _ _ _
    rw [e1]
    have e2 : ((2 * h + 2 * h) / (c₂ * d - 2 * h)) ^ (m1 + 1) ≤ exp (-(9 * p)) := by
      calc _ ≤ ((n ^ 9)⁻¹) ^ (m1 + 1) := by gcongr
        _ ≤ ((n ^ 9)⁻¹) ^ m1 := pow_le_pow_of_le_one (by positivity)
            (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))) (Nat.le_succ _)
        _ = exp (-(9 * (m1 * L))) := by
            rw [hnL 9, ← exp_neg, ← exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ _ := exp_le_exp.mpr (by linarith)
    gcongr
  -- b3
  have b3 : (2 * exp 1 * (10 * n ^ (-3 : ℤ) + 2 * h) / (2 * (2 * h))) ^ m2 ≤ exp (ν / 4 * p + 18 * L) := by
    have h1 := nodal_base (n := n) (by linarith)
    have e1 : 2 * (2 * h) = 4 * n ^ (-20 : ℤ) := by rw [hhdef]; ring
    have h2 : 2 * exp 1 * (10 * n ^ (-3 : ℤ) + 2 * h) / (2 * (2 * h)) ≤ n ^ 18 := by
      rw [e1]
      refine h1.trans ?_
      calc 6 * exp 1 * n ^ 17 ≤ n * n ^ 17 := by gcongr; linarith
        _ = _ := by ring
    calc _ ≤ (n ^ 18) ^ m2 := by gcongr
      _ = exp (18 * (m2 * L)) := by rw [hnL 18, ← exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  -- b4
  have b4 : n ^ (-1 : ℤ) * M2 * (10 * n ^ (-3 : ℤ) + 2 * h) ^ (m2 + 1) /
        ((n ^ (-1 : ℤ) - 2 * h) ^ (m2 + 1) * (n ^ (-1 : ℤ) - 10 * n ^ (-3 : ℤ))) ≤ 2 * Y * exp (-(ν / 72 * p)) := by
    have hi : (0 : ℝ) < n ^ (-1 : ℤ) := by positivity
    have h3n : n ^ (-3 : ℤ) = n ^ (-1 : ℤ) * (n ^ (-1 : ℤ) * n ^ (-1 : ℤ)) := by
      rw [← zpow_add₀ hn0.ne', ← zpow_add₀ hn0.ne']; norm_num
    have hi2 : n ^ (-1 : ℤ) ≤ 1 / 24 := by
      rw [zpow_neg_one, inv_le_comm₀ hn0 (by norm_num)]; norm_num; exact hn24
    set v := n ^ (-1 : ℤ)
    have hv2 : v * v ≤ 1 / 576 := by nlinarith
    have hq1 : 0 < v - 10 * n ^ (-3 : ℤ) := by rw [h3n]; nlinarith
    have hq2 : v / (v - 10 * n ^ (-3 : ℤ)) ≤ 2 := by rw [div_le_iff₀ hq1, h3n]; nlinarith
    have hdv : d ≤ v := by
      rw [hddef]; exact zpow_le_zpow_right₀ (by linarith) (by norm_num)
    have hq3 : 0 < v - 2 * h := by rw [hhd]; nlinarith
    have h1 := remainder_base (n := n) (by linarith)
    have h2 : (10 * n ^ (-3 : ℤ) + 2 * h) / (v - 2 * h) ≤ n⁻¹ := by
      refine h1.trans ?_
      have e2 : n ^ (-2 : ℤ) = n⁻¹ * n⁻¹ := by rw [← zpow_neg_one, ← zpow_add₀ hn0.ne']; norm_num
      rw [e2, ← mul_assoc]
      have : 24 * n⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hn0]; exact hn24
      exact mul_le_of_le_one_left (by positivity) this
    have e1 : v * M2 * (10 * n ^ (-3 : ℤ) + 2 * h) ^ (m2 + 1) / ((v - 2 * h) ^ (m2 + 1) * (v - 10 * n ^ (-3 : ℤ))) =
        (v / (v - 10 * n ^ (-3 : ℤ))) * M2 * ((10 * n ^ (-3 : ℤ) + 2 * h) / (v - 2 * h)) ^ (m2 + 1) := frac_id _ _ _ _ _ _
    rw [e1]
    have e3 : ((10 * n ^ (-3 : ℤ) + 2 * h) / (v - 2 * h)) ^ (m2 + 1) ≤ exp (-(ν / 72 * p)) := by
      calc _ ≤ (n⁻¹) ^ (m2 + 1) := by gcongr
        _ ≤ (n⁻¹) ^ m2 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (Nat.le_succ _)
        _ = exp (-(m2 * L)) := by rw [inv_pow, hnL, ← exp_neg]
        _ ≤ _ := exp_le_exp.mpr (by linarith)
    gcongr
  -- combine
  have hpi : 8 * π * h ≤ 1 := by nlinarith [pi_lt_d2]
  have hEp : exp (-p) ≠ 0 := (exp_pos _).ne'
  have c1 : 8 * π * h * σ * (2 * exp 1 * (2 * h + 2 * h) / h) ^ m1 ≤ exp (-((1 + ν / 2) * p)) * exp (ν * p / 100 + 4) := by
    have : 8 * π * h * σ ≤ 1 * exp (-((1 + ν / 2) * p)) := by gcongr
    rw [one_mul] at this
    gcongr
  have hNp : 0 ≤ ν * p := by positivity
  calc _ ≤ (2 * (exp (-((1 + ν / 2) * p)) * exp (ν * p / 100 + 4) + 2 * Y * exp (-(9 * p))) / exp (-p)) * exp (ν / 4 * p + 18 * L) +
        2 * Y * exp (-(ν / 72 * p)) := by gcongr
    _ ≤ (2 * (exp (-((1 + ν / 2) * p)) * exp (ν * p / 100 + 4) + 2 * exp (ν * p / 1000) * exp (-(9 * p))) / exp (-p)) * exp (ν / 4 * p + 18 * L) +
        2 * exp (ν * p / 1000) * exp (-(ν / 72 * p)) := by gcongr
    _ = 2 * exp (-((1 + ν / 2) * p) + (ν * p / 100 + 4) + p + (ν / 4 * p + 18 * L)) +
        4 * exp (ν * p / 1000 + -(9 * p) + p + (ν / 4 * p + 18 * L)) + 2 * exp (ν * p / 1000 + -(ν / 72 * p)) := by
        rw [div_eq_mul_inv, ← exp_neg, neg_neg]
        simp only [exp_add]; ring
    _ ≤ 2 * exp (-(ν / 200 * p) - 4) + 4 * exp (-(ν / 200 * p) - 4) + 2 * exp (-(ν / 200 * p) - 4) := by
        have hA : 10 ≤ ν * p / 100 := by linarith
        have hB : ν * p ≤ p := by nlinarith
        gcongr
        · nlinarith
        · nlinarith
        · nlinarith
    _ = 8 * exp (-4) * exp (-(ν / 200 * p)) := by rw [sub_eq_add_neg, exp_add]; ring
    _ ≤ 1 * exp (-(ν / 200 * p)) := by
        gcongr
        rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
        have := add_one_le_exp (4 : ℝ)
        have h1 : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
        rw [h1]
        calc (8 : ℝ) ≤ 2 ^ 4 := by norm_num
          _ ≤ exp 1 ^ 4 := by have := add_one_le_exp (1 : ℝ); gcongr; linarith
    _ = _ := one_mul _

end PaperVerify.IM8

#print axioms PaperVerify.IM8.sig_num
#print axioms PaperVerify.IM8.fin_num
