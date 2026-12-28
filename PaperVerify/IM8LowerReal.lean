import PaperVerify.IM8LowerFull

/-!
# th:lower, with the statement that the examples are real-valued

`th_lower_vol_r`: same as `th_lower_vol`, with `Im q_N^± = 0` stated explicitly in the conclusion.
This is needed for cor:mod.
-/

open MeasureTheory SchwartzMap Metric Set FourierTransform
open scoped Real ContDiff BoundedContinuousFunction

namespace PaperVerify.IM8

local notation "R3" => EuclideanSpace ℝ (Fin 3)

variable {ψ : R3 → ℝ} {c : ℝ}

theorem th_lower_cond_r (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (hc : 0 < c)
    (hax : ∀ α x, ψ (rotFun α x) = ψ x) (hsupp : ∀ x, ψ x ≠ 0 → c ≤ rho2 x) (hne : ∃ x, ψ x ≠ 0)
    {K : Set R3} (hK : ∀ x, ψ x ≠ 0 → x ∈ K)
    (s : ℕ) {k M : ℝ} (hk : 0 < k) (hM : 0 < M)
    (W : 𝓢(R3, ℂ) → (Fin 3 → ℂ) × (Fin 3 → ℂ) → ℂ) {Γ : Set R3} {B d Λ₀ : ℝ} (hd : 0 < d)
    (hB : ∀ x ∈ Γ, ‖(fun i => x i : Fin 3 → ℝ)‖ ≤ B)
    (hA : ∀ q : 𝓢(R3, ℂ), hsr s q ≤ M ^ 2 → (∀ x, x ∉ K → q x = 0) → (∀ x, (q x).im = 0) →
      ∀ x ∈ Γ, ∀ y ∈ Γ, ∀ z w,
      (∃ t : ℝ, ‖z - Orot t (cx x)‖ < d ∧ ‖w - Orot t (cx y)‖ < d) →
        DifferentiableAt ℂ (W q) (z, w) ∧ ‖W q (z, w)‖ ≤ Λ₀)
    (hR : ∀ q q' : 𝓢(R3, ℂ), hsr s q ≤ M ^ 2 → (∀ x, x ∉ K → q x = 0) → (∀ x, (q x).im = 0) →
      ∀ α : ℝ,
      (∀ x, q' x = q (rotFun α x)) → ∀ x ∈ Γ, ∀ y ∈ Γ,
        W q (Orot α (cx x), Orot α (cx y)) = W q' (cx x, cx y)) :
    ∃ qp qm : ℕ → 𝓢(R3, ℂ),
      (∀ N, 1 ≤ N → hsr s (qp N) ≤ M ^ 2 ∧ hsr s (qm N) ≤ M ^ 2) ∧
      (∀ N x, x ∉ K → qp N x = 0 ∧ qm N x = 0) ∧
      (∀ N x, (qp N x).im = 0 ∧ (qm N x).im = 0) ∧
      (∀ N, 1 ≤ N → ∀ x, 1 / 2 ≤ 1 + (qp N x).re / k ^ 2 ∧ 1 / 2 ≤ 1 + (qm N x).re / k ^ 2) ∧
      (∀ t : ℝ, 0 ≤ t → ∃ ct : ℝ, 0 < ct ∧ ∀ N : ℕ, 1 ≤ N →
        ct * (N : ℝ) ^ (t - s) ≤ Real.sqrt (hsr t (qp N - qm N))) ∧
      ∃ b C : ℝ, 0 < b ∧ ∀ N : ℕ, 1 ≤ N → ∀ x ∈ Γ, ∀ y ∈ Γ,
        ‖W (qp N) (cx x, cx y) - W (qm N) (cx x, cx y)‖ ≤ C * Real.exp (-(b * N)) := by
  obtain ⟨γ, -, qp, qm, hval, hneg, -, hnorm, hhalf, hlow⟩ :=
    lem_size hψ hs hc hax hsupp hne s hk hM
  have hpK : ∀ N x, x ∉ K → qp N x = 0 := by
    intro N x hx
    have h0 : ψ x = 0 := by by_contra h; exact hx (hK x h)
    rw [hval]; simp [ENf, h0]
  have hre : ∀ N x, (qp N x).im = 0 := fun N x => by rw [hval]; exact Complex.ofReal_im _
  refine ⟨qp, qm, hnorm, fun N x hx => ⟨hpK N x hx, by rw [hneg]; simp [hpK N x hx]⟩,
    fun N x => ⟨hre N x, by rw [hneg]; simp [hre N x]⟩, hhalf, hlow, ?_⟩
  -- bandwidth
  set B' := |B|
  have hB0 : 0 ≤ B' := abs_nonneg B
  set δ := Real.log (1 + d / (4 * (B' + 1)))
  have hfr : 0 < d / (4 * (B' + 1)) := by positivity
  have hδ : 0 < δ := Real.log_pos (by linarith)
  have hexp : Real.exp δ - 1 = d / (4 * (B' + 1)) := by
    rw [Real.exp_log (by linarith)]; ring
  have hsmall : ∀ x ∈ Γ, 2 * ‖(fun i => x i : Fin 3 → ℝ)‖ * (Real.exp δ - 1) < d := by
    intro x hx
    rw [hexp, mul_div_assoc', div_lt_iff₀ (by positivity)]
    have h1 := (hB x hx).trans (le_abs_self B)
    have h2 : ‖(fun i => x i : Fin 3 → ℝ)‖ * d ≤ B' * d := mul_le_mul_of_nonneg_right h1 hd.le
    nlinarith
  refine ⟨δ / 2, 4 * Λ₀ / (1 - Real.exp (-(2 * (δ / 2)))), by linarith, fun N hN x hx y hy => ?_⟩
  have hqN := (hnorm N hN).1
  refine lem_rotation_cond (fun i => x i) (fun i => y i) (F := W (qp N)) (d := d) (δ := δ)
    (hA (qp N) hqN (hpK N) (hre N) x hx y hy) (hsmall x hx) (hsmall y hy) (by linarith) (by linarith) hN
    ?_ rfl ?_
  · intro t
    obtain ⟨q', hq'⟩ := exists_rot (qp N) t
    have h1 := hR (qp N) q' hqN (hpK N) (hre N) t hq' x hx y hy
    have h2 := hR (qp N) q' hqN (hpK N) (hre N) (t + 2 * π / N) (fun z => by
      rw [hq', hval, hval, add_comm t, ← rotFun_add, EN_rot_period hax hN]) x hx y hy
    push_cast at h2
    exact h2.trans h1.symm
  · refine hR (qp N) (qm N) hqN (hpK N) (hre N) (π / N) (fun z => ?_) x hx y hy
    rw [hneg, hval, EN_rot_half hax hN]
    show -(qp N z) = _
    rw [hval]; push_cast; simp


theorem th_lower_vol_r {ψ : R3 → ℝ} {c : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (hc : 0 < c) (hax : ∀ α x, ψ (rotFun α x) = ψ x) (hsupp : ∀ x, ψ x ≠ 0 → c ≤ rho2 x)
    (hne : ∃ x, ψ x ≠ 0) {K : Set R3} (hKc : IsCompact K) (hK : ∀ x, ψ x ≠ 0 → x ∈ K)
    {s : ℕ} (hs2 : 2 ≤ s) {k M r d₀ B : ℝ} (hk : 0 < k) (hM : 0 < M) (hr : 0 ≤ r) (hd₀ : 0 < d₀)
    {Γ : Set R3} (hΓ : ∀ x ∈ Γ, r + d₀ ≤ ‖x‖ ∧ ‖x‖ ≤ B) :
    ∃ qp qm : ℕ → 𝓢(R3, ℂ),
      (∀ N, 1 ≤ N → hsr s (qp N) ≤ M ^ 2 ∧ hsr s (qm N) ≤ M ^ 2) ∧
      (∀ N x, x ∉ K → qp N x = 0 ∧ qm N x = 0) ∧
      (∀ N x, (qp N x).im = 0 ∧ (qm N x).im = 0) ∧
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
  refine th_lower_cond_r hψ hs hc hax hsupp hne hK s hk hM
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

#print axioms PaperVerify.IM8.th_lower_vol_r
