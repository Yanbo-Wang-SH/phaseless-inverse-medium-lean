import PaperVerify.IM8Lower
import PaperVerify.IM8RotEq
import PaperVerify.IM8Injective

/-!
# th:lower, with `W_q` defined by (eq:vol) and no unproved hypotheses

Both hypotheses of `th_lower_cond` are proved: (A) = `lem_analytic_full`, (R) = `eq_rot`.
* `mem_KsetR`: a real-valued Schwartz function with `‖q‖_{H^s} ≤ M` and support in `K` belongs to `𝒦`;
* **`th_lower_vol`**: `D = B_r`, `K ⊆ B_r` compact, `Γ ⊆ {r + d₀ ≤ |x| ≤ B}`, `k, M > 0`, integer `s ≥ 2` ⇒
  there exist `q_N^± ∈ 𝒦` with `1 + q_N^±/k² ≥ 1/2`, `‖q_N^+ − q_N^-‖_{H^t} ≥ c_tN^{t−s}` (`t ≥ 0`),
  `|W_{q_N^+} − W_{q_N^-}| ≤ Ce^{−bN}` on `Γ²`, i.e. (eq:lo1) and (eq:lo2).
The relation between `W_q` and the outgoing solution of (eq:green) is treated in `IM8Scattered.lean`.
-/

open MeasureTheory SchwartzMap Metric Set FourierTransform
open scoped Real ContDiff BoundedContinuousFunction

namespace PaperVerify.IM8

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem mem_KsetR {K : Set R3} {s : ℕ} {M : ℝ} {q : 𝓢(R3, ℂ)} (h1 : hsr s q ≤ M ^ 2)
    (h2 : ∀ x, x ∉ K → q x = 0) (h3 : ∀ x, (q x).im = 0) :
    q.toBoundedContinuousFunction ∈ KsetR K (s : ℝ) M := by
  refine ⟨⟨h2, ?_⟩, h3⟩
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal h1)
  rw [← hsr_lint]
  refine lintegral_mono fun ξ => ?_
  unfold wFun
  have e : 𝓕 (q.toBoundedContinuousFunction : R3 → ℂ) ξ = 𝓕 q ξ := by
    rw [SchwartzMap.fourier_coe]; rfl
  rw [e, ENNReal.ofReal_rpow_of_pos (wt_pos ξ), ← ENNReal.ofReal_mul (Real.rpow_nonneg (wt_pos ξ).le _)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  refine Real.rpow_le_rpow (by positivity) ?_ (Nat.cast_nonneg s)
  unfold wt
  have h4 : ‖ξ‖ ≤ ‖(2 * π) • ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : 1 ≤ 2 * π := by linarith [Real.pi_gt_three]
    nlinarith [norm_nonneg ξ]
  have := pow_le_pow_left₀ (norm_nonneg ξ) h4 2
  linarith

theorem Orot_embC (α : ℝ) (x : R3) : Orot α (cx x) = embC (rotFun α x) := by
  funext i
  fin_cases i
  · show Complex.cos α * cx x 0 - Complex.sin α * cx x 1 = ((rotFun α x 0 : ℝ) : ℂ)
    rw [rotFun_0]; simp [cx]
  · show Complex.sin α * cx x 0 + Complex.cos α * cx x 1 = ((rotFun α x 1 : ℝ) : ℂ)
    rw [rotFun_1]; simp [cx]; ring
  · show cx x 2 = ((rotFun α x 2 : ℝ) : ℂ)
    rw [rotFun_2]; rfl

theorem rotFun_norm (α : ℝ) (x : R3) : ‖rotFun α x‖ = ‖x‖ := (rotZ α).norm_map x

/-- **th:lower (with `W_q` given by (eq:vol))**. -/
theorem th_lower_vol {ψ : R3 → ℝ} {c : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (hc : 0 < c) (hax : ∀ α x, ψ (rotFun α x) = ψ x) (hsupp : ∀ x, ψ x ≠ 0 → c ≤ rho2 x)
    (hne : ∃ x, ψ x ≠ 0) {K : Set R3} (hKc : IsCompact K) (hK : ∀ x, ψ x ≠ 0 → x ∈ K)
    {s : ℕ} (hs2 : 2 ≤ s) {k M r d₀ B : ℝ} (hk : 0 < k) (hM : 0 < M) (hr : 0 ≤ r) (hd₀ : 0 < d₀)
    {Γ : Set R3} (hΓ : ∀ x ∈ Γ, r + d₀ ≤ ‖x‖ ∧ ‖x‖ ≤ B) :
    ∃ qp qm : ℕ → 𝓢(R3, ℂ),
      (∀ N, 1 ≤ N → hsr s (qp N) ≤ M ^ 2 ∧ hsr s (qm N) ≤ M ^ 2) ∧
      (∀ N x, x ∉ K → qp N x = 0 ∧ qm N x = 0) ∧
      (∀ N, 1 ≤ N → ∀ x, 1 / 2 ≤ 1 + (qp N x).re / k ^ 2 ∧ 1 / 2 ≤ 1 + (qm N x).re / k ^ 2) ∧
      (∀ t : ℝ, 0 ≤ t → ∃ ct : ℝ, 0 < ct ∧ ∀ N : ℕ, 1 ≤ N →
        ct * (N : ℝ) ^ (t - s) ≤ Real.sqrt (hsr t (qp N - qm N))) ∧
      ∃ b C : ℝ, 0 < b ∧ ∀ N : ℕ, 1 ≤ N → ∀ x ∈ Γ, ∀ y ∈ Γ,
        ‖Wq k (measurableSet_ball (x := (0 : R3)) (ε := r)) subset_rfl
            (qp N).toBoundedContinuousFunction (embC x) (embC y) -
          Wq k (measurableSet_ball (x := (0 : R3)) (ε := r)) subset_rfl
            (qm N).toBoundedContinuousFunction (embC x) (embC y)‖ ≤ C * Real.exp (-(b * N)) := by
  have hDm : MeasurableSet (ball (0 : R3) r) := measurableSet_ball
  set Er : Set R3 := {e | ∃ x ∈ Γ, ∃ t : ℝ, e = rotFun t x}
  have hdist : ∀ e ∈ Er, ∀ x ∈ ball (0 : R3) r, d₀ ≤ ‖e - x‖ ∧ ‖e - x‖ ≤ |B| + r := by
    rintro e ⟨y, hy, t, rfl⟩ x hx
    have h1 := hΓ y hy
    have h2 := (mem_ball_zero_iff.mp hx).le
    have h3 := norm_sub_norm_le (rotFun t y) x
    have h4 := norm_sub_le (rotFun t y) x
    rw [rotFun_norm] at h3 h4
    exact ⟨by linarith, by linarith [le_abs_self B]⟩
  obtain ⟨η, hη, hsmall⟩ := exists_eta (d0 := d₀) (CD := |B| + r) hd₀ (by positivity)
  obtain ⟨Λ, hA1, hA2, -, -⟩ := lem_analytic_full (Er := Er) hk hDm (subset_rfl) hd₀ hη hdist hsmall
    hKc (s := (s : ℝ)) (M := M) (by exact_mod_cast hs2)
  refine th_lower_cond hψ hs hc hax hsupp hne hK s hk hM
    (fun q p => Wq k hDm subset_rfl q.toBoundedContinuousFunction p.1 p.2) (Γ := Γ) (B := B)
    (d := η) (Λ₀ := Λ) hη ?_ ?_ ?_
  · intro x hx
    refine le_trans ?_ (hΓ x hx).2
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => PiLp.norm_apply_le x i
  · intro q h1 h2 h3 x hx y hy z w ⟨t, hz, hw⟩
    have hq := mem_KsetR h1 h2 h3
    rw [Orot_embC] at hz hw
    have hzE : z ∈ Eeta Er η := mem_biUnion (show rotFun t x ∈ Er from ⟨x, hx, t, rfl⟩)
      (by rw [mem_ball, dist_eq_norm]; exact hz)
    have hwE : w ∈ Eeta Er η := mem_biUnion (show rotFun t y ∈ Er from ⟨y, hy, t, rfl⟩)
      (by rw [mem_ball, dist_eq_norm]; exact hw)
    refine ⟨(hA1 _ hq (z, w) ⟨hzE, hwE⟩).differentiableAt ?_, hA2 _ hq z hzE w hwE⟩
    exact ((Eeta_open Er η).prod (Eeta_open Er η)).mem_nhds ⟨hzE, hwE⟩
  · intro q q' _ _ _ α hqq x _ y _
    show Wq _ _ _ _ (Orot α (cx x)) (Orot α (cx y)) = _
    rw [Orot_embC, Orot_embC]
    exact eq_rot (rotZ α) (fun z => by
      rw [mem_ball_zero_iff, mem_ball_zero_iff, (rotZ α).norm_map]) k hDm subset_rfl
      (q := q.toBoundedContinuousFunction) (q' := q'.toBoundedContinuousFunction) hqq x y

end PaperVerify.IM8

#print axioms PaperVerify.IM8.mem_KsetR
#print axioms PaperVerify.IM8.th_lower_vol
