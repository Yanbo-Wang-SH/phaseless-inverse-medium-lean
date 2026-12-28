import PaperVerify.IM8PlFinal

/-!
# lem:poles with the constant of the paper

The conclusion in the paper is `|𝒞(z'+ζω, z')| ≤ μ^{ν₀/60}`. `lem_poles` states only the existence of some `c > 0`,
and its proof takes `ν₀/200`. Here the interpolation degree in Step 3 is raised from `⌈ν₀p/(72 log n)⌉` to
`⌈ν₀p/(48 log n)⌉` (the paper takes `⌈ν₀p/(108 log n)⌉`, but the remainder estimate here uses only `n^{-1}`,
not the `21n^{-2}` of the paper). This gives `fin_num60` and **`lem_poles60`**, whose conclusion is exactly
`e^{-(ν₀/60)p} = μ^{ν₀/60}`. The other hypotheses are those of `lem_poles`.
-/

open MeasureTheory Metric Set Filter Topology

namespace PaperVerify.IM8

section num
open Real
set_option maxHeartbeats 3000000 in
theorem fin_num60 {ν p L n c₂ σ Y : ℝ} {m1 m2 : ℕ} (hν : 0 < ν) (hν1 : ν ≤ 1 / 100) (hL : L = log n) (hp : 0 ≤ p)
    (hn24 : 24 ≤ n) (hc2 : 0 < c₂) (hc21 : c₂ ≤ 1) (hnc : 6 ≤ c₂ * n) (hL4 : 400 / ν ≤ L)
    (hpL : 18 * L + 10 ≤ ν * p / 100) (hY0 : 0 ≤ Y) (hY : Y ≤ exp (ν * p / 1000)) (hσ0 : 0 ≤ σ) (hσ : σ ≤ exp (-((1 + ν / 2) * p)))
    (hm1 : m1 = ⌈p / L⌉₊) (hm2 : m2 = ⌈ν / 48 * p / L⌉₊) {M1 M2 : ℝ} (hM1 : M1 ≤ Y) (hM10 : 0 ≤ M1) (hM2 : M2 ≤ Y) (hM20 : 0 ≤ M2) :
    (2 * ((8 * π * n ^ (-20 : ℤ) * σ) * (2 * exp 1 * (2 * n ^ (-20 : ℤ) + 2 * n ^ (-20 : ℤ)) / n ^ (-20 : ℤ)) ^ m1 +
          c₂ * n ^ (-10 : ℤ) * M1 * (2 * n ^ (-20 : ℤ) + 2 * n ^ (-20 : ℤ)) ^ (m1 + 1) /
            ((c₂ * n ^ (-10 : ℤ) - 2 * n ^ (-20 : ℤ)) ^ (m1 + 1) * (c₂ * n ^ (-10 : ℤ) - 2 * n ^ (-20 : ℤ)))) / exp (-p)) *
        (2 * exp 1 * (10 * n ^ (-3 : ℤ) + 2 * n ^ (-20 : ℤ)) / (2 * (2 * n ^ (-20 : ℤ)))) ^ m2 +
      n ^ (-1 : ℤ) * M2 * (10 * n ^ (-3 : ℤ) + 2 * n ^ (-20 : ℤ)) ^ (m2 + 1) /
        ((n ^ (-1 : ℤ) - 2 * n ^ (-20 : ℤ)) ^ (m2 + 1) * (n ^ (-1 : ℤ) - 10 * n ^ (-3 : ℤ))) ≤ exp (-(ν / 60 * p)) := by
  have hn0 : 0 < n := by linarith
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL4
  have hnL : ∀ m : ℕ, n ^ m = exp (m * L) := fun m => by rw [exp_nat_mul, hL, exp_log hn0]
  have he : exp 1 ≤ 2.7182818286 := exp_one_lt_d9.le
  have he0 := exp_pos (1 : ℝ)
  have hm1a : p / L ≤ m1 := by rw [hm1]; exact Nat.le_ceil _
  have hm1b : (m1 : ℝ) ≤ p / L + 1 := by rw [hm1]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hm2a : ν / 48 * p / L ≤ m2 := by rw [hm2]; exact Nat.le_ceil _
  have hm2b : (m2 : ℝ) ≤ ν / 48 * p / L + 1 := by rw [hm2]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hLm1 : p ≤ m1 * L := by rwa [div_le_iff₀ hL0] at hm1a
  have hLm2 : ν / 48 * p ≤ m2 * L := by rwa [div_le_iff₀ hL0] at hm2a
  have hLm2' : (m2 : ℝ) * L ≤ ν / 48 * p + L := by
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
  have b3 : (2 * exp 1 * (10 * n ^ (-3 : ℤ) + 2 * h) / (2 * (2 * h))) ^ m2 ≤ exp (3 * ν / 8 * p + 18 * L) := by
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
        ((n ^ (-1 : ℤ) - 2 * h) ^ (m2 + 1) * (n ^ (-1 : ℤ) - 10 * n ^ (-3 : ℤ))) ≤ 2 * Y * exp (-(ν / 48 * p)) := by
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
    have e3 : ((10 * n ^ (-3 : ℤ) + 2 * h) / (v - 2 * h)) ^ (m2 + 1) ≤ exp (-(ν / 48 * p)) := by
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
  calc _ ≤ (2 * (exp (-((1 + ν / 2) * p)) * exp (ν * p / 100 + 4) + 2 * Y * exp (-(9 * p))) / exp (-p)) * exp (3 * ν / 8 * p + 18 * L) +
        2 * Y * exp (-(ν / 48 * p)) := by gcongr
    _ ≤ (2 * (exp (-((1 + ν / 2) * p)) * exp (ν * p / 100 + 4) + 2 * exp (ν * p / 1000) * exp (-(9 * p))) / exp (-p)) * exp (3 * ν / 8 * p + 18 * L) +
        2 * exp (ν * p / 1000) * exp (-(ν / 48 * p)) := by gcongr
    _ = 2 * exp (-((1 + ν / 2) * p) + (ν * p / 100 + 4) + p + (3 * ν / 8 * p + 18 * L)) +
        4 * exp (ν * p / 1000 + -(9 * p) + p + (3 * ν / 8 * p + 18 * L)) + 2 * exp (ν * p / 1000 + -(ν / 48 * p)) := by
        rw [div_eq_mul_inv, ← exp_neg, neg_neg]
        simp only [exp_add]; ring
    _ ≤ 2 * exp (-(ν / 60 * p) - 4) + 4 * exp (-(ν / 60 * p) - 4) + 2 * exp (-(ν / 60 * p) - 4) := by
        have hA : 10 ≤ ν * p / 100 := by linarith
        have hL4' : 40000 ≤ L := le_trans (by rw [le_div_iff₀ hν]; nlinarith) hL4
        have hBig : 100000 ≤ ν * p := by nlinarith
        have hB : ν * p ≤ p := by nlinarith
        gcongr
        · nlinarith
        · nlinarith
        · nlinarith
    _ = 8 * exp (-4) * exp (-(ν / 60 * p)) := by rw [sub_eq_add_neg, exp_add]; ring
    _ ≤ 1 * exp (-(ν / 60 * p)) := by
        gcongr
        rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
        have := add_one_le_exp (4 : ℝ)
        have h1 : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
        rw [h1]
        calc (8 : ℝ) ≤ 2 ^ 4 := by norm_num
          _ ≤ exp 1 ^ 4 := by have := add_one_le_exp (1 : ℝ); gcongr; linarith
    _ = _ := one_mul _

end num

set_option maxHeartbeats 1000000 in
/-- **lem:poles**: the conclusion is `μ^{ν₀/60}`, `μ = e^{-p}`, `ν₀ = nuP s = 1/(100(s+3))`. -/
theorem lem_poles60 (Φ : Prof) {s k C₀ c₀ c₁ d₀ R₀ : ℝ} (hs : 3 / 2 < s) (hk : 0 ≤ k) (hC₀ : 1 ≤ C₀) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hd₀ : 0 < d₀) (a : ℕ) : ∃ (K : ℝ) (n₀ : ℕ), 0 < K ∧ ∀ n ≥ n₀, ∀ q p p₁ p₂ : ℝ, 0 ≤ q →
      K * (1 + q + Real.log n) ≤ p → K * p ≤ p₁ → K * p₁ ≤ p₂ →
      ∀ (A : Set E3) (N : Finset E3) (Dsh D0 : E3 → ℝ) (P H : E3 → E3 → ℝ) (Pt : E3 → E3 → ℂ → ℂ) (dn h B : ℝ),
      PolesHyp Φ s k C₀ c₀ c₁ d₀ R₀ a n dn h q p p₂ A N Dsh D0 P H Pt B →
      ∀ w ∈ N, ∀ e : E3, ‖e‖ = 1 → ∀ x : ℝ, |x| ≤ 10 * (n : ℝ) ^ (-3 : ℤ) → ‖Pt w e x‖ ≤ Real.exp (-(nuP s / 60 * p)) := by
  have hν : 0 < nuP s := by unfold nuP; have : 0 < s + 3 := by linarith
                            positivity
  have hν1 : nuP s ≤ 1 / 100 := by
    unfold nuP; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  obtain ⟨ν, hνdef⟩ : ∃ ν, ν = nuP s := ⟨_, rfl⟩
  rw [← hνdef] at hν hν1
  obtain ⟨c₂, hc2⟩ : ∃ c₂, c₂ = min (min (c₀ / 2) (c₁ / 5)) 1 := ⟨_, rfl⟩
  have hc20 : 0 < c₂ := by rw [hc2]; positivity
  have hc21 : c₂ ≤ 1 := by rw [hc2]; exact min_le_right _ _
  have hc2a : c₂ ≤ c₀ / 2 := by rw [hc2]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hc2b : c₂ ≤ c₁ / 5 := by rw [hc2]; exact (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨E', hE'⟩ : ∃ E', E' = Real.exp (2 * k * (2 * R₀)) := ⟨_, rfl⟩
  have hE0 : 0 < E' := by rw [hE']; exact Real.exp_pos _
  have hCp : 0 ≤ Φ.Cp s := Real.sqrt_nonneg _
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀, Y₀ = C₀ ^ 2 * (4 * (k + 3) + Real.exp k + 4 * Real.pi * (E' + 3) + Real.exp C₀) + Φ.Cp s + 1 := ⟨_, rfl⟩
  have hY₀1 : 1 ≤ Y₀ := by
    rw [hY₀]
    have : 0 ≤ C₀ ^ 2 * (4 * (k + 3) + Real.exp k + 4 * Real.pi * (E' + 3) + Real.exp C₀) := by have := Real.pi_pos; positivity
    linarith
  have hlY : 0 ≤ Real.log Y₀ := Real.log_nonneg hY₀1
  have haa : (0 : ℝ) ≤ a := a.cast_nonneg
  obtain ⟨U, hU⟩ : ∃ U, U = Real.log Y₀ + (2 * a + 40) + 20 := ⟨_, rfl⟩
  have hU60 : 60 ≤ U := by rw [hU]; linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1000 / ν * U + s + 5 := ⟨_, rfl⟩
  have hKν : 1000 * U ≤ ν * K := by
    have e1 : ν * (1000 / ν * U) = 1000 * U := by field_simp
    have e2 : ν * K = ν * (1000 / ν * U) + ν * (s + 5) := by rw [hK]; ring
    have e3 : 0 ≤ ν * (s + 5) := by have : 0 < s + 5 := by linarith
                                    positivity
    linarith
  have hKs : s + 5 ≤ K := by rw [hK]; have : 0 ≤ 1000 / ν * U := by positivity
                             linarith
  have hK0 : 0 < K := by linarith
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (max (max (max 24 (2 * k)) (6 / c₂)) (max (Real.exp (400 / ν)) (2 / d₀)))
  refine ⟨K, n₁, hK0, ?_⟩
  rw [← hνdef]
  intro n hn q p p₁ p₂ hq h1 h2 h3 A N Dsh D0 P H Pt dn h B HH w hw e he x hx
  have hnn : max (max (max 24 (2 * k)) (6 / c₂)) (max (Real.exp (400 / ν)) (2 / d₀)) ≤ (n : ℝ) := hn₁.trans (by exact_mod_cast hn)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (n : ℝ) := ⟨_, rfl⟩
  rw [← hm] at hnn
  have hn24 : 24 ≤ m := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hnn
  have hn2k : 2 * k ≤ m := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hnn
  have hnc : 6 ≤ c₂ * m := by
    have := ((le_max_right _ _).trans (le_max_left _ _)).trans hnn
    rw [div_le_iff₀ hc20] at this; linarith
  have hnd : 2 ≤ d₀ * m := by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans hnn
    rw [div_le_iff₀ hd₀] at this; linarith
  have hn0 : 0 < m := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log m := ⟨_, rfl⟩
  rw [← hm, ← hL] at h1
  have hL4 : 400 / ν ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hn0]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hnn
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL4
  have hS : 1 ≤ 1 + q + L := by linarith
  have hp0 : 0 ≤ p := (by positivity : 0 ≤ K * (1 + q + L)).trans h1
  have hmain : 1000 * U * (1 + q + L) ≤ ν * p := by
    calc _ ≤ ν * K * (1 + q + L) := by gcongr
      _ = ν * (K * (1 + q + L)) := by ring
      _ ≤ _ := by gcongr
  have hνp0 : 60000 * (1 + q + L) ≤ ν * p := by
    refine le_trans ?_ hmain
    gcongr; linarith
  have hpL : 18 * L + 10 ≤ ν * p / 100 := by linarith
  have hνp : ν * p ≤ p := by have := mul_le_mul_of_nonneg_right hν1 hp0; linarith
  have hp1 : 5 * p ≤ p₁ := by
    refine le_trans ?_ h2; gcongr; linarith
  have hp10 : 0 ≤ p₁ := by linarith
  have hp2 : (s + 3) * p₁ ≤ p₂ := by
    refine le_trans ?_ h3; gcongr; linarith
  obtain ⟨Y, hY0, hYexp, hYcp, hYcmp⟩ := pl_Y (k := k) (C₀ := C₀) (q := q) (E' := E') (cp := Φ.Cp s) (νp := ν * p) (L := L) (Y₀ := Y₀) (n := m) (a := a)
    hk hC₀ hE0 hCp hq hn24 hL hY₀ (by rw [← hU]; exact hmain)
  have hY1 : Y ≤ Real.exp (ν * p / 1000) := hYexp.trans (Real.exp_le_exp.mpr (by linarith))
  have hY6 : 6 * Y ≤ Real.exp (ν / 2 * p) := by
    have h6 : (6 : ℝ) ≤ Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; have := Real.exp_one_gt_d9; nlinarith
    calc 6 * Y ≤ Real.exp 2 * Real.exp (ν * p / 1000 - 2) := by gcongr
      _ = Real.exp (ν * p / 1000) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hdn := HH.hdn
  have hhh := HH.hh
  have hB := HH.hB
  have hcard := HH.card
  rw [← hm] at hdn hhh hB hcard hx
  obtain ⟨hd0, hh0, hd1, hdm, h6h, h2d, hh1, hhm, hm40, hd3, hdinv⟩ := pl_small hn24 hc20 hc21 hnc hdn hhh
  have hrh : Real.exp (-(ν * p)) ≤ h / 4 := pl_exp4 hn0 hL hhh (by linarith)
  have hεh : Real.exp (-p₁) ≤ h / 4 := pl_exp4 hn0 hL hhh (by linarith)
  have hna1 : (1 : ℝ) ≤ m ^ a := one_le_pow₀ (by linarith)
  obtain ⟨X, hX⟩ : ∃ X, X = C₀ * m ^ a := ⟨_, rfl⟩
  rw [← hX] at hB hcard hYcmp
  have hX1 : 1 ≤ X := by rw [hX]; exact one_le_mul_of_one_le_of_one_le hC₀ hna1
  have hB1 : 0 ≤ B := by rw [hB]; positivity
  rw [← hB] at hYcmp
  have hpi := Real.pi_pos
  have hek := Real.exp_pos k
  have heC := Real.exp_pos C₀
  have hpiE : 0 ≤ 4 * Real.pi * (E' + 3) := by positivity
  -- Step 1
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = Real.exp (-((1 + ν / 2) * p)) := ⟨_, rfl⟩
  have hc2d : c₂ * d₀ = c₂ * d₀ := rfl
  have h3τ : 3 * h ≤ c₀ * dn := by
    have := mul_le_mul_of_nonneg_right hc2a hd0.le; linarith
  have h3s : 3 * h ≤ c₁ * dn := by
    have := mul_le_mul_of_nonneg_right hc2b hd0.le
    have : 0 ≤ c₁ * dn := by positivity
    linarith
  have hσ : ∀ t : ℝ, h ≤ |t| → |t| ≤ 2 * h →
      |D0 (w + t • e) + Real.exp (-p) * ∑ w' ∈ N, (kk k (w + t • e) w' * P (w + t • e) w' + H (w + t • e) w')| ≤ σ := by
    intro t ht1 ht2
    have a1 := step1 hs hk HH hB1 hp10 hh0 hh1 h3τ hεh (by rw [← hνdef]; exact hrh) h3s hw he ht1 ht2
    rw [← hνdef] at a1
    refine a1.trans ?_
    rw [hσdef]
    have hy := hYcmp (4 * (k + 3)) (by positivity) (by linarith) 40 le_rfl
    rw [hm40] at hy
    exact step1_num hs hν hν1 hp0 (by linarith) hp2 hY0 hY6 hk hB1 hh0 hh1 hX1 hYcp (Nat.cast_nonneg _) hcard hy
  -- Step 2
  obtain ⟨Dc, dD, bD, rD⟩ := HH.holD w hw e he
  choose! Pc dP bP rP using fun w' hw' => HH.holP w hw w' hw' e he
  choose! Hc dH bH rH using fun w' hw' => HH.holH w hw w' hw' e he
  obtain ⟨dT, bT, rT⟩ := HH.ext w hw e he
  rw [← hm] at bT
  have hballR := HH.ball
  have hsepN := HH.sep
  clear HH
  have hninv : m ^ (-1 : ℤ) = m⁻¹ := zpow_neg_one _
  have hD2d : m ^ (-1 : ℤ) < d₀ := by
    rw [hninv, inv_lt_iff_one_lt_mul₀ hn0]; linarith
  have hD20 : 0 < m ^ (-1 : ℤ) := by positivity
  have hD2' : closedBall (0 : ℂ) (m ^ (-1 : ℤ)) ⊆ Metric.ball 0 d₀ := closedBall_subset_ball hD2d
  have hrsD : 10 * m ^ (-3 : ℤ) < m ^ (-1 : ℤ) := by
    have e1 : m ^ (-1 : ℤ) = m ^ (-3 : ℤ) * m ^ 2 := by rw [← zpow_natCast, ← zpow_add₀ hn0.ne']; norm_num
    rw [e1]
    have e2 : 0 < m ^ (-3 : ℤ) := by positivity
    have e3 : 10 < m ^ 2 := by nlinarith
    rw [mul_comm]; exact mul_lt_mul_of_pos_left e3 e2
  have hkh : k * (2 * h) ≤ 1 := by
    calc k * (2 * h) = 2 * k * h := by ring
      _ ≤ m * h := by gcongr
      _ ≤ 1 := by linarith
  have hp00 : 0 < p := by
    have : 0 < K * (1 + q + L) := by positivity
    linarith
  have hcd1 : c₂ * dn ≤ 1 := by
    calc c₂ * dn ≤ 1 * 1 := by gcongr; linarith
      _ = 1 := one_mul 1
  have hcd2 : c₂ * dn ≤ c₀ * dn / 2 := by have := mul_le_mul_of_nonneg_right hc2a hd0.le; linarith
  have hc0d : 0 < c₀ * dn := by positivity
  have hμ1 : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  obtain ⟨M2, hM2⟩ : ∃ M2, M2 = B * Real.exp (C₀ * m * m ^ (-1 : ℤ)) := ⟨_, rfl⟩
  have hM2e : M2 = B * Real.exp C₀ := by
    rw [hM2, hninv]; congr 2; field_simp
  refine le_trans (branch (k := k) (μ := Real.exp (-p)) (σ := σ) (B := B) (τ := c₀ * dn) (D1 := c₂ * dn) (D2 := m ^ (-1 : ℤ))
    (M2 := M2) (h := h) (rs := 10 * m ^ (-3 : ℤ)) (R0 := R₀)
    (m1 := ⌈p / L⌉₊) (m2 := ⌈ν / 48 * p / L⌉₊) hw he hk (Real.exp_pos _) hB1 hh0 (by linarith)
    (by linarith) ?_ ?_ hkh ?_ hballR dD bD rD dP bP rP dH bH rH ?_ ?_ ?_ (by linarith) hrsD hσ x hx) ?_
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  · intro w' hw' hne
    refine le_trans ?_ (hsepN w hw w' hw' hne)
    have := mul_le_mul_of_nonneg_right hc2b hd0.le; linarith
  · refine ⟨dT.mono (ball_subset_ball hD2d.le), ?_⟩
    rw [closure_ball _ hD20.ne']
    exact dT.continuousOn.mono hD2'
  · intro z hz
    rw [hM2]
    exact bT _ hD2d z (mem_sphere_zero_iff_norm.mp hz).le
  · intro t ht
    have h1 : |t| < c₀ * dn := by linarith
    have h2 : |t| < d₀ := by linarith
    rw [rT t h2 h1, rP w hw t h1]
  · obtain ⟨g1, g2⟩ := pl_M1 (k := k) (μ := Real.exp (-p)) (B := B) (D1 := c₂ * dn) (R0 := R₀) (X := X) (cN := N.card) hk (Real.exp_pos _) hμ1 hB1
      (by positivity) hcd1 hX1 hcard
    rw [← hE'] at g2
    have e0 := hYcmp (Real.exp k + 4 * Real.pi * (E' + 3)) (by positivity) (by linarith) 0 (by norm_num)
    rw [pow_zero, mul_one] at e0
    have e1 := hYcmp (Real.exp C₀) heC.le (by linarith) 0 (by norm_num)
    rw [pow_zero, mul_one] at e1
    have g3 : M2 ≤ Y := by
      refine le_trans ?_ e1
      rw [hM2e]
      have : B ≤ X * B := le_mul_of_one_le_left hB1 hX1
      calc B * Real.exp C₀ ≤ X * B * Real.exp C₀ := by gcongr
        _ = _ := by ring
    have hfin := fin_num60 (ν := ν) (p := p) (L := L) (n := m) (c₂ := c₂) (σ := σ) (Y := Y) hν hν1 hL hp0 hn24 hc20 hc21 hnc hL4
      hpL hY0 hY1 (by rw [hσdef]; positivity) hσdef.le rfl rfl (g2.trans e0) g1 g3 (by rw [hM2]; positivity)
    rw [← hhh, ← hdn] at hfin
    exact hfin

end PaperVerify.IM8

#print axioms PaperVerify.IM8.fin_num60
#print axioms PaperVerify.IM8.lem_poles60
