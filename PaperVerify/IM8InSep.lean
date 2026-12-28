import PaperVerify.IM8FilterTermB
import PaperVerify.IM8HalfDeriv
import PaperVerify.IM8InnerSplit
import PaperVerify.IM8InExp

/-!
# lem:inner, Step 3: separating two carrier frequencies

`Ψ(t) = Σ_u a_u e^{iut} + e^{ijt} Σ_w b_w e^{iwt}`, `|a_u|, |b_u| ≤ Ge^{-2σ|u|}`, `J = |j| ≥ N`.
* `mom_A`: if the moments of `Ψ` at 0 up to order `3N` are `≤ δ`, then
  `|Σ a_u u^α| ≤ α!(9^Nδ + 4GΓ(σ)D^N(N/J)^{N-N/2})` for `2α ≤ N`;
* **`sep_small`**: for `|t| ≤ σ/4` both `A` and `B` are `≤ 2(9^Nδ′ + 4GΓD^N(N/J)^{N-N/2}) + GΓ2^{-(N/2+1)}`,
  `δ′ = (1+J)^{3N}δ`.
Difference from the paper: the Taylor remainder is not estimated by a Cauchy integral; each `e^{iut}` is
expanded directly. The moments of `B` are obtained from the binomial expansion.
-/

open Polynomial Finset

namespace PaperVerify.IM8

theorem HN_deg (N : ℕ) : (HN N).natDegree ≤ 2 * N - 1 := by
  unfold HN
  refine natDegree_sum_le_of_forall_le _ _ fun a ha => ?_
  have ha' := Finset.mem_range.mp ha
  have h1 : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  calc _ ≤ (C (((2 * N - 1).choose a : ℕ) : ℝ) * X ^ a : ℝ[X]).natDegree + ((1 - X : ℝ[X]) ^ (2 * N - 1 - a)).natDegree := natDegree_mul_le
    _ ≤ a + (2 * N - 1 - a) * 1 := by
        refine Nat.add_le_add (natDegree_C_mul_X_pow_le _ _) (natDegree_pow_le.trans ?_)
        gcongr
    _ = _ := by omega

theorem gammaSum_nonneg (a : ℝ) : 0 ≤ gammaSum a := tsum_nonneg fun _ => (Real.exp_pos _).le

theorem gam_le {σ : ℝ} (hσ : 0 < σ) (S : Finset ℤ) : ∑ u ∈ S, Real.exp (-(σ * |(u : ℝ)|)) ≤ gammaSum σ := by
  have := (gamma_summable hσ).sum_le_tsum S (fun _ _ => (Real.exp_pos _).le)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun u _ => ?_)) this
  rw [neg_mul]

/-- `Σ_k h_k j^{-k}·`: the moments of `H_N(D/j)Ψ`. -/
theorem HN_expand (N : ℕ) (y : ℝ) : (HN N).eval y = ∑ k ∈ range (2 * N), (HN N).coeff k * y ^ k := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp [HN]
  · exact eval_eq_sum_range' (by have := HN_deg N; omega) y

/-- Moments. -/
theorem mom_A {S : Finset ℤ} {a b : ℤ → ℂ} {G σ δ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hG : 0 ≤ G) (ha : ∀ u ∈ S, ‖a u‖ ≤ G * Real.exp (-(2 * σ * |(u : ℝ)|)))
    (hb : ∀ u ∈ S, ‖b u‖ ≤ G * Real.exp (-(2 * σ * |(u : ℝ)|))) {j : ℤ} {N : ℕ} (hN : 1 ≤ N) (hj : (N : ℝ) ≤ |(j : ℝ)|)
    (hm : ∀ m ≤ 3 * N, ‖∑ u ∈ S, a u * (u : ℂ) ^ m + ∑ w ∈ S, b w * ((j : ℂ) + w) ^ m‖ ≤ δ) (hδ : 0 ≤ δ) {α : ℕ} (hα : 2 * α ≤ N) :
    ‖∑ u ∈ S, a u * (u : ℂ) ^ α‖ ≤ α.factorial * (9 ^ N * δ + 4 * G * gammaSum σ * (7200 * Real.exp 1 * σ⁻¹ ^ 5) ^ N * (N / |(j : ℝ)|) ^ (N - N / 2)) := by
  obtain ⟨J, hJ⟩ : ∃ J, J = |(j : ℝ)| := ⟨_, rfl⟩
  rw [← hJ] at hj ⊢
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hJ1 : 1 ≤ J := hN1.trans hj
  have hJ0 : 0 < J := by linarith
  have hjr : (j : ℝ) ≠ 0 := by intro h; rw [h, abs_zero] at hJ; linarith
  have hjc : (j : ℂ) ≠ 0 := by exact_mod_cast hjr
  have hΓ := gammaSum_nonneg σ
  have hσi : 1 ≤ σ⁻¹ := (one_le_inv₀ hσ).mpr hσ1
  have hα3 : α ≤ 3 * N := by omega
  -- identity
  have hre : ∀ y : ℝ, (((HN N).eval y : ℝ) : ℂ) = ∑ k ∈ range (2 * N), ((HN N).coeff k : ℂ) * (y : ℂ) ^ k := fun y => by
    rw [HN_expand]; push_cast; rfl
  have key : ∑ u ∈ S, a u * (u : ℂ) ^ α = ∑ u ∈ S, a u * (u : ℂ) ^ α * ((1 - (HN N).eval ((u : ℝ) / j) : ℝ) : ℂ) -
      ∑ w ∈ S, b w * ((j : ℂ) + w) ^ α * (((HN N).eval (1 + (w : ℝ) / j) : ℝ) : ℂ) +
      ∑ k ∈ range (2 * N), ((HN N).coeff k : ℂ) * ((j : ℂ)⁻¹) ^ k * (∑ u ∈ S, a u * (u : ℂ) ^ (α + k) + ∑ w ∈ S, b w * ((j : ℂ) + w) ^ (α + k)) := by
    have e1 : ∑ k ∈ range (2 * N), ((HN N).coeff k : ℂ) * ((j : ℂ)⁻¹) ^ k * (∑ u ∈ S, a u * (u : ℂ) ^ (α + k) + ∑ w ∈ S, b w * ((j : ℂ) + w) ^ (α + k)) =
        ∑ u ∈ S, a u * (u : ℂ) ^ α * (((HN N).eval ((u : ℝ) / j) : ℝ) : ℂ) + ∑ w ∈ S, b w * ((j : ℂ) + w) ^ α * (((HN N).eval (1 + (w : ℝ) / j) : ℝ) : ℂ) := by
      simp_rw [hre, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => ?_
        push_cast; rw [div_eq_mul_inv, mul_pow, pow_add]; ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun k _ => ?_
        have : (((1 + (w : ℝ) / j : ℝ)) : ℂ) = (j : ℂ)⁻¹ * ((j : ℂ) + w) := by push_cast; field_simp
        rw [this, mul_pow, pow_add]; ring
    rw [e1]
    have e2 : ∑ u ∈ S, a u * (u : ℂ) ^ α * ((1 - (HN N).eval ((u : ℝ) / j) : ℝ) : ℂ) = ∑ u ∈ S, a u * (u : ℂ) ^ α - ∑ u ∈ S, a u * (u : ℂ) ^ α * (((HN N).eval ((u : ℝ) / j) : ℝ) : ℂ) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun u _ => ?_
      push_cast; ring
    rw [e2]; ring
  obtain ⟨E, hE⟩ : ∃ E, E = (N / J) ^ N + (N / J) ^ (2 * N) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hf : (0 : ℝ) < α.factorial := by exact_mod_cast α.factorial_pos
  obtain ⟨D, hD⟩ : ∃ D, D = 3600 * Real.exp 1 * σ⁻¹ ^ 5 := ⟨_, rfl⟩
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have h225 : 225 * σ⁻¹ ^ 5 ≤ D := by
    rw [hD]; have : (0 : ℝ) ≤ σ⁻¹ ^ 5 := by positivity
    nlinarith
  have hb1 : 1 ≤ (1 + J / N) ^ α := one_le_pow₀ (by have : 0 ≤ J / N := by positivity
                                                    linarith)
  have hvu : ∀ u : ℤ, |(u : ℝ) / j| = |(u : ℝ)| / J := fun u => by rw [abs_div, hJ]
  -- first term
  have t1 : ‖∑ u ∈ S, a u * (u : ℂ) ^ α * ((1 - (HN N).eval ((u : ℝ) / j) : ℝ) : ℂ)‖ ≤ α.factorial * (G * (D ^ N * ((1 + J / N) ^ α * E)) * gammaSum σ) := by
    calc _ ≤ ∑ u ∈ S, α.factorial * (G * (D ^ N * ((1 + J / N) ^ α * E))) * Real.exp (-(σ * |(u : ℝ)|)) := by
          refine norm_sum_le_of_le _ fun u hu => ?_
          have h1 := filter_term (abs_nonneg (u : ℝ)) hσ hσ1 hJ0 (hvu u) hN hα3
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs]
          calc ‖a u‖ * |(u : ℝ)| ^ α * |1 - (HN N).eval ((u : ℝ) / j)| ≤ (G * Real.exp (-(2 * σ * |(u : ℝ)|))) * |(u : ℝ)| ^ α * |1 - (HN N).eval ((u : ℝ) / j)| := by
                have := ha u hu; gcongr
            _ = α.factorial * (G * (|1 - (HN N).eval ((u : ℝ) / j)| * (|(u : ℝ)| ^ α / α.factorial) * Real.exp (-(2 * σ * |(u : ℝ)|)))) := by field_simp
            _ ≤ α.factorial * (G * ((225 * σ⁻¹ ^ 5) ^ N * ((N / J) ^ N + (N / J) ^ (2 * N)) * Real.exp (-(σ * |(u : ℝ)|)))) := by gcongr
            _ ≤ α.factorial * (G * (D ^ N * ((1 + J / N) ^ α * E) * Real.exp (-(σ * |(u : ℝ)|)))) := by
                rw [← hE]; gcongr; exact le_mul_of_one_le_left hE0 hb1
            _ = _ := by ring
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          calc _ ≤ α.factorial * (G * (D ^ N * ((1 + J / N) ^ α * E))) * gammaSum σ := by gcongr; exact gam_le hσ S
            _ = _ := by ring
  have t2 : ‖∑ w ∈ S, b w * ((j : ℂ) + w) ^ α * (((HN N).eval (1 + (w : ℝ) / j) : ℝ) : ℂ)‖ ≤ α.factorial * (G * (D ^ N * ((1 + J / N) ^ α * E)) * gammaSum σ) := by
    calc _ ≤ ∑ w ∈ S, α.factorial * (G * (D ^ N * ((1 + J / N) ^ α * E))) * Real.exp (-(σ * |(w : ℝ)|)) := by
          refine norm_sum_le_of_le _ fun w hw => ?_
          have h1 := filter_term_B (abs_nonneg (w : ℝ)) hσ hσ1 hJ0 (hvu w) hN hα3
          rw [← hD, ← hE] at h1
          have h2 : ‖(j : ℂ) + w‖ ≤ J + |(w : ℝ)| := by
            refine (norm_add_le _ _).trans ?_
            rw [Complex.norm_intCast, Complex.norm_intCast, hJ]
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          calc ‖b w‖ * ‖(j : ℂ) + w‖ ^ α * |(HN N).eval (1 + (w : ℝ) / j)| ≤ (G * Real.exp (-(2 * σ * |(w : ℝ)|))) * (J + |(w : ℝ)|) ^ α * |(HN N).eval (1 + (w : ℝ) / j)| := by
                have := hb w hw; gcongr
            _ = α.factorial * (G * (|(HN N).eval (1 + (w : ℝ) / j)| * ((J + |(w : ℝ)|) ^ α / α.factorial) * Real.exp (-(2 * σ * |(w : ℝ)|)))) := by field_simp
            _ ≤ α.factorial * (G * (D ^ N * (1 + J / N) ^ α * E * Real.exp (-(σ * |(w : ℝ)|)))) := by gcongr
            _ = _ := by ring
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          calc _ ≤ α.factorial * (G * (D ^ N * ((1 + J / N) ^ α * E))) * gammaSum σ := by gcongr; exact gam_le hσ S
            _ = _ := by ring
  have t3 : ‖∑ k ∈ range (2 * N), ((HN N).coeff k : ℂ) * ((j : ℂ)⁻¹) ^ k * (∑ u ∈ S, a u * (u : ℂ) ^ (α + k) + ∑ w ∈ S, b w * ((j : ℂ) + w) ^ (α + k))‖ ≤ 9 ^ N * δ := by
    calc _ ≤ ∑ k ∈ range (2 * N), |(HN N).coeff k| * δ := by
          refine norm_sum_le_of_le _ fun k hk => ?_
          have hk' := Finset.mem_range.mp hk
          rw [norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_intCast, ← hJ, Complex.norm_real, Real.norm_eq_abs]
          have h1 : (J⁻¹) ^ k ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hJ1)
          calc _ ≤ |(HN N).coeff k| * 1 * δ := by gcongr; exact hm _ (by omega)
            _ = _ := by ring
      _ ≤ 3 ^ (2 * N - 1) * δ := by rw [← Finset.sum_mul]; gcongr; exact HN_coeff_sum N _
      _ ≤ 9 ^ N * δ := by
          gcongr
          calc (3 : ℝ) ^ (2 * N - 1) ≤ 3 ^ (2 * N) := pow_le_pow_right₀ (by norm_num) (by omega)
            _ = 9 ^ N := by rw [pow_mul]; norm_num
  have h4 := half_deriv hN hj hα
  rw [← hE] at h4
  have h5 : (N / J) ^ (N - α) ≤ (N / J) ^ (N - N / 2) := pow_le_pow_of_le_one (by positivity) ((div_le_one hJ0).mpr hj) (by omega)
  have hf1 : (1 : ℝ) ≤ α.factorial := by exact_mod_cast α.factorial_pos
  rw [key]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add t1 t2)) t3).trans ?_)
  have h6 : D ^ N * ((1 + J / N) ^ α * E) ≤ 2 * ((7200 * Real.exp 1 * σ⁻¹ ^ 5) ^ N * (N / J) ^ (N - N / 2)) := by
    calc _ ≤ D ^ N * (2 ^ (N + 1) * (N / J) ^ (N - N / 2)) := by exact mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h5 (by positivity))) (by positivity)
      _ = 2 * ((2 * D) ^ N * (N / J) ^ (N - N / 2)) := by rw [mul_pow, pow_succ]; ring
      _ = _ := by rw [hD]; congr 3; ring
  have h7 : 9 ^ N * δ ≤ α.factorial * (9 ^ N * δ) := le_mul_of_one_le_left (by positivity) hf1
  calc _ ≤ α.factorial * (G * (2 * ((7200 * Real.exp 1 * σ⁻¹ ^ 5) ^ N * (N / J) ^ (N - N / 2))) * gammaSum σ) +
        α.factorial * (G * (2 * ((7200 * Real.exp 1 * σ⁻¹ ^ 5) ^ N * (N / J) ^ (N - N / 2))) * gammaSum σ) + α.factorial * (9 ^ N * δ) := by gcongr
    _ = _ := by ring

/-- Recovering the values on a small interval from the moments. -/
theorem taylor_mom {S : Finset ℤ} {a : ℤ → ℂ} {G σ T : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hG : 0 ≤ G) (ha : ∀ u ∈ S, ‖a u‖ ≤ G * Real.exp (-(2 * σ * |(u : ℝ)|)))
    {K : ℕ} (hT : 0 ≤ T) (hm : ∀ α < K, ‖∑ u ∈ S, a u * (u : ℂ) ^ α‖ ≤ α.factorial * T) {t : ℝ} (ht : |t| ≤ σ / 4) :
    ‖∑ u ∈ S, a u * Complex.exp (Complex.I * u * t)‖ ≤ 2 * T + G * gammaSum σ * (1 / 2) ^ K := by
  have hexp : ∀ (x : ℝ), ‖Complex.exp (Complex.I * x) - ∑ α ∈ range K, (Complex.I * x) ^ α / α.factorial‖ ≤ |x| ^ K / K.factorial * Real.exp |x| := by
    intro x
    have h := exp_tail (Complex.I * x) K
    have hn : ‖Complex.I * (x : ℂ)‖ = |x| := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hn] at h
    exact h
  have hsplit : ∑ u ∈ S, a u * Complex.exp (Complex.I * u * t) = ∑ α ∈ range K, (Complex.I * t) ^ α / α.factorial * ∑ u ∈ S, a u * (u : ℂ) ^ α +
      ∑ u ∈ S, a u * (Complex.exp (Complex.I * ((u * t : ℝ) : ℂ)) - ∑ α ∈ range K, (Complex.I * ((u * t : ℝ) : ℂ)) ^ α / α.factorial) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have e1 : ∑ α ∈ range K, ∑ u ∈ S, (Complex.I * t) ^ α / α.factorial * (a u * (u : ℂ) ^ α) = ∑ u ∈ S, ∑ α ∈ range K, a u * ((Complex.I * ((u * t : ℝ) : ℂ)) ^ α / α.factorial) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun α _ => ?_
      push_cast; rw [mul_pow, mul_pow, mul_pow]; ring
    rw [e1, add_sub_cancel]
    refine Finset.sum_congr rfl fun u _ => ?_
    push_cast; congr 2; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hr : |t| ≤ 1 / 2 := by linarith
    calc _ ≤ ∑ α ∈ range K, (1 / 2 : ℝ) ^ α * T := by
          refine norm_sum_le_of_le _ fun α hα => ?_
          have hf : (0 : ℝ) < α.factorial := by exact_mod_cast α.factorial_pos
          rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
          calc _ ≤ (1 / 2 : ℝ) ^ α / α.factorial * (α.factorial * T) := by gcongr; exact hm α (Finset.mem_range.mp hα)
            _ = _ := by field_simp
      _ ≤ 2 * T := by
          rw [← Finset.sum_mul]; gcongr
          exact sum_geometric_two_le K
  · calc _ ≤ ∑ u ∈ S, G * (1 / 2) ^ K * Real.exp (-(σ * |(u : ℝ)|)) := by
          refine norm_sum_le_of_le _ fun u hu => ?_
          rw [norm_mul]
          have h1 := hexp (u * t)
          obtain ⟨y, hy⟩ : ∃ y, y = σ / 2 * |(u : ℝ)| := ⟨_, rfl⟩
          have hy0 : 0 ≤ y := by rw [hy]; positivity
          have hx : |(u : ℝ) * t| ≤ y / 2 := by
            rw [abs_mul, hy]
            calc _ ≤ |(u : ℝ)| * (σ / 4) := by gcongr
              _ = _ := by ring
          have h2 : |(u : ℝ) * t| ^ K / K.factorial * Real.exp |(u : ℝ) * t| ≤ (1 / 2) ^ K * Real.exp (2 * y) := by
            have h3 : y ^ K / K.factorial ≤ Real.exp y := Real.pow_div_factorial_le_exp y hy0 K
            calc _ ≤ (y / 2) ^ K / K.factorial * Real.exp (y / 2) := by gcongr
              _ = (1 / 2) ^ K * ((y ^ K / K.factorial) * Real.exp (y / 2)) := by rw [div_pow, one_div, inv_pow]; ring
              _ ≤ (1 / 2) ^ K * (Real.exp y * Real.exp y) := by gcongr; linarith
              _ = _ := by rw [← Real.exp_add]; congr 2; ring
          calc _ ≤ (G * Real.exp (-(2 * σ * |(u : ℝ)|))) * ((1 / 2) ^ K * Real.exp (2 * y)) := by
                have := ha u hu; gcongr; exact h1.trans h2
            _ = G * (1 / 2) ^ K * (Real.exp (-(2 * σ * |(u : ℝ)|)) * Real.exp (2 * y)) := by ring
            _ = _ := by rw [← Real.exp_add, hy]; congr 2; ring
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          calc _ ≤ G * (1 / 2) ^ K * gammaSum σ := by gcongr; exact gam_le hσ S
            _ = _ := by ring

/-- **Separation of two carrier frequencies**. -/
theorem sep_small {S : Finset ℤ} {a b : ℤ → ℂ} {G σ δ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hG : 0 ≤ G) (ha : ∀ u ∈ S, ‖a u‖ ≤ G * Real.exp (-(2 * σ * |(u : ℝ)|)))
    (hb : ∀ u ∈ S, ‖b u‖ ≤ G * Real.exp (-(2 * σ * |(u : ℝ)|))) {j : ℤ} {N : ℕ} (hN : 1 ≤ N) (hj : (N : ℝ) ≤ |(j : ℝ)|)
    (hm : ∀ m ≤ 3 * N, ‖∑ u ∈ S, a u * (u : ℂ) ^ m + ∑ w ∈ S, b w * ((j : ℂ) + w) ^ m‖ ≤ δ) (hδ : 0 ≤ δ) {t : ℝ} (ht : |t| ≤ σ / 4) {T : ℝ}
    (hT : T = 9 ^ N * ((1 + |(j : ℝ)|) ^ (3 * N) * δ) + 4 * G * gammaSum σ * (7200 * Real.exp 1 * σ⁻¹ ^ 5) ^ N * (N / |(j : ℝ)|) ^ (N - N / 2)) :
    ‖∑ u ∈ S, a u * Complex.exp (Complex.I * u * t)‖ ≤ 2 * T + G * gammaSum σ * (1 / 2) ^ (N / 2 + 1) ∧
      ‖∑ w ∈ S, b w * Complex.exp (Complex.I * w * t)‖ ≤ 2 * T + G * gammaSum σ * (1 / 2) ^ (N / 2 + 1) := by
  have hΓ := gammaSum_nonneg σ
  have hσi : 0 < σ⁻¹ := inv_pos.mpr hσ
  obtain ⟨J, hJ⟩ : ∃ J, J = |(j : ℝ)| := ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := by rw [hJ]; positivity
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have h1J : 1 ≤ (1 + J) ^ (3 * N) := one_le_pow₀ (by linarith)
  have hδ' : δ ≤ (1 + J) ^ (3 * N) * δ := le_mul_of_one_le_left hδ h1J
  have hT' : ∀ α < N / 2 + 1, ‖∑ u ∈ S, a u * (u : ℂ) ^ α‖ ≤ α.factorial * T := fun α hα => by
    rw [hT]; exact mom_A hσ hσ1 hG ha hb hN hj (fun m hm' => (hm m hm').trans (by rw [← hJ]; exact hδ')) (by positivity) (by omega)
  -- `B`: change the carrier frequency to `-j`
  have hmB : ∀ m ≤ 3 * N, ‖∑ w ∈ S, b w * (w : ℂ) ^ m + ∑ u ∈ S, a u * (((-j : ℤ) : ℂ) + u) ^ m‖ ≤ (1 + J) ^ (3 * N) * δ := by
    intro m hm'
    have e : ∑ w ∈ S, b w * (w : ℂ) ^ m + ∑ u ∈ S, a u * (((-j : ℤ) : ℂ) + u) ^ m =
        ∑ k ∈ range (m + 1), (∑ u ∈ S, a u * (u : ℂ) ^ k + ∑ w ∈ S, b w * ((j : ℂ) + w) ^ k) * ((-(j : ℂ)) ^ (m - k) * (m.choose k : ℂ)) := by
      have e1 : ∀ x : ℂ, (x + -(j : ℂ)) ^ m = ∑ k ∈ range (m + 1), x ^ k * (-(j : ℂ)) ^ (m - k) * (m.choose k : ℂ) := fun x => add_pow x _ m
      have e2 : ∀ w ∈ S, b w * (w : ℂ) ^ m = ∑ k ∈ range (m + 1), b w * ((j : ℂ) + w) ^ k * ((-(j : ℂ)) ^ (m - k) * (m.choose k : ℂ)) := fun w _ => by
        have : (w : ℂ) = ((j : ℂ) + w) + -(j : ℂ) := by ring
        conv_lhs => rw [this, e1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      have e3 : ∀ u ∈ S, a u * (((-j : ℤ) : ℂ) + u) ^ m = ∑ k ∈ range (m + 1), a u * (u : ℂ) ^ k * ((-(j : ℂ)) ^ (m - k) * (m.choose k : ℂ)) := fun u _ => by
        have : (((-j : ℤ) : ℂ) + u) = (u : ℂ) + -(j : ℂ) := by push_cast; ring
        rw [this, e1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [Finset.sum_congr rfl e2, Finset.sum_congr rfl e3, Finset.sum_comm, Finset.sum_comm (s := S) (t := range (m + 1)), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [add_mul, Finset.sum_mul, Finset.sum_mul, add_comm]
    rw [e]
    calc _ ≤ ∑ k ∈ range (m + 1), δ * (J ^ (m - k) * (m.choose k : ℝ)) := by
          refine norm_sum_le_of_le _ fun k hk => ?_
          have hk' := Finset.mem_range.mp hk
          rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_intCast, ← hJ, Complex.norm_natCast]
          gcongr; exact hm k (by omega)
      _ = (1 + J) ^ m * δ := by
          rw [← Finset.mul_sum, add_pow]; simp only [one_pow, one_mul]; ring
      _ ≤ _ := by gcongr; linarith
  have hT2 : ∀ α < N / 2 + 1, ‖∑ w ∈ S, b w * (w : ℂ) ^ α‖ ≤ α.factorial * T := fun α hα => by
    have hj' : (N : ℝ) ≤ |((-j : ℤ) : ℝ)| := by push_cast; rw [abs_neg]; exact hj
    have := mom_A hσ hσ1 hG hb ha hN hj' hmB (by positivity) (α := α) (by omega)
    push_cast at this
    rw [abs_neg] at this
    rw [hT, ← hJ]; rw [← hJ] at this; exact this
  exact ⟨taylor_mom hσ hσ1 hG ha hT0 hT' ht, taylor_mom hσ hσ1 hG hb hT0 hT2 ht⟩

end PaperVerify.IM8

#print axioms PaperVerify.IM8.mom_A
#print axioms PaperVerify.IM8.sep_small
