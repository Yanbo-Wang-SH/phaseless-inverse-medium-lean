import PaperVerify.IM8CgoCoeff

/-!
# lem:cgo: the operator `Q` of multiplication by a periodic potential `q` on `X_a` (coefficient form)

`(Qx)_m = w_m Σ_k q_k x_{m−k}/w_{m−k}` (`x_m = w_m v_m` are the weighted coefficients), with weights satisfying
`w_m ≤ K(w^q_k + w_{m−k})` and `w, w^q ≥ 1`.
`mulQ_sumsq`: `Σ|(Qx)_m|² ≤ C_E Σ|x_m|²`, `C_E = 2K²(Σw^{−2} + Σ(w^q)^{−2})Σ(w^q|q|)²` (`weighted_conv`).
**`mulQ`**: a continuous linear operator on `ℓ²` with `‖Q‖ ≤ C_E^{1/2}`; `lem_cgo_mulQ`: inserted into
`lem_cgo_coeff`.
-/

open ENNReal

namespace PaperVerify.IM8

variable {d : Type*} [Fintype d]

local notation "L2" => lp (fun _ : d → ℤ => ℂ) 2

/-- The constant `C_E`. -/
noncomputable def CE (w wq : (d → ℤ) → ℝ) (K : ℝ) (q : (d → ℤ) → ℂ) : ℝ≥0∞ :=
  2 * ENNReal.ofReal K ^ (2 : ℝ) *
    ((∑' k, (ENNReal.ofReal (w k))⁻¹ ^ (2 : ℝ)) + ∑' k, (ENNReal.ofReal (wq k))⁻¹ ^ (2 : ℝ)) *
    ∑' k, (ENNReal.ofReal (wq k) * ‖q k‖ₑ) ^ (2 : ℝ)

/-- The convolution term. -/
noncomputable def convQ (w : (d → ℤ) → ℝ) (q : (d → ℤ) → ℂ) (x : L2) (m : d → ℤ) : ℂ :=
  (w m : ℂ) * ∑' k, q k * (x (m - k) / (w (m - k) : ℂ))

theorem mulQ_sumsq {w wq : (d → ℤ) → ℝ} (hw : ∀ m, 1 ≤ w m) (hwq : ∀ m, 1 ≤ wq m) {K : ℝ}
    (hsplit : ∀ m k, w m ≤ K * (wq k + w (m - k))) (q : (d → ℤ) → ℂ) (x : L2) :
    ∑' m, ‖convQ w q x m‖ₑ ^ (2 : ℝ) ≤ CE w wq K q * ∑' m, ‖x m‖ₑ ^ (2 : ℝ) := by
  have hw0 : ∀ m, 0 < w m := fun m => lt_of_lt_of_le one_pos (hw m)
  have hK : 0 ≤ K := by
    have h := hsplit 0 0
    have hpos : 0 < wq 0 + w (0 - 0) := by linarith [hw (0 - 0), hwq 0]
    by_contra hneg; push_neg at hneg
    have := mul_neg_of_neg_of_pos hneg hpos
    linarith [hw 0]
  have h := weighted_conv (fun m => ENNReal.ofReal (w m)) (fun m => ENNReal.ofReal (wq m))
    (fun m => by simp [hw0 m]) (fun m => ENNReal.ofReal_ne_top)
    (fun m => by simp [lt_of_lt_of_le one_pos (hwq m)]) (fun m => ENNReal.ofReal_ne_top)
    (K := ENNReal.ofReal K)
    (fun m k => by
      rw [← ENNReal.ofReal_add (by linarith [hwq k]) (by linarith [hw (m - k)]),
        ← ENNReal.ofReal_mul hK]
      exact ENNReal.ofReal_le_ofReal (hsplit m k))
    q (fun j => x j / (w j : ℂ))
  have e1 : ∀ m, ‖convQ w q x m‖ₑ = ENNReal.ofReal (w m) * ‖∑' k, q k * (x (m - k) / (w (m - k) : ℂ))‖ₑ := by
    intro m
    rw [convQ, enorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw0 m)]
  have e2 : ∀ k, ENNReal.ofReal (w k) * ‖x k / (w k : ℂ)‖ₑ = ‖x k‖ₑ := by
    intro k
    simp only [← ofReal_norm]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw0 k),
      ← ENNReal.ofReal_mul (hw0 k).le, mul_div_cancel₀ _ (ne_of_gt (hw0 k))]
  simp_rw [e1]
  simp_rw [e2] at h
  exact h

/-- **The operator of multiplication by `q`**. -/
noncomputable def mulQ {w wq : (d → ℤ) → ℝ} (hw : ∀ m, 1 ≤ w m) (hwq : ∀ m, 1 ≤ wq m) {K : ℝ}
    (hsplit : ∀ m k, w m ≤ K * (wq k + w (m - k))) (q : (d → ℤ) → ℂ)
    (hq1 : Summable fun k => ‖q k‖) (hCE : CE w wq K q ≠ ⊤) : L2 →L[ℂ] L2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨convQ w q x, by
        refine memℓp_of_sumsq (ne_top_of_le_ne_top ?_ (mulQ_sumsq hw hwq hsplit q x))
        rw [sumsq_lp]; exact ENNReal.mul_ne_top hCE ENNReal.ofReal_ne_top⟩
      map_add' := fun x y => by
        have hw0 : ∀ m, 0 < w m := fun m => lt_of_lt_of_le one_pos (hw m)
        have hs : ∀ (z : L2) (m : d → ℤ), Summable fun k => q k * (z (m - k) / (w (m - k) : ℂ)) := by
          intro z m
          refine Summable.of_norm_bounded (hq1.mul_right ‖z‖) fun k => ?_
          rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw0 _)]
          gcongr
          calc ‖z (m - k)‖ / w (m - k) ≤ ‖z (m - k)‖ / 1 := by
                gcongr; exact hw _
            _ ≤ ‖z‖ := by rw [div_one]; exact lp.norm_apply_le_norm (by norm_num) z _
        ext m
        change convQ w q (x + y) m = convQ w q x m + convQ w q y m
        unfold convQ
        rw [← mul_add, ← (hs x m).tsum_add (hs y m)]
        congr 1
        refine tsum_congr fun k => ?_
        rw [lp.coeFn_add, Pi.add_apply, add_div, mul_add]
      map_smul' := fun c x => by
        ext m
        change convQ w q (c • x) m = c * convQ w q x m
        unfold convQ
        rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
        refine tsum_congr fun k => ?_
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        ring }
    ((CE w wq K q).toReal ^ (1 / 2 : ℝ)) (fun x => by
      apply norm_le_of_sumsq (by positivity)
      refine (mulQ_sumsq hw hwq hsplit q x).trans (le_of_eq ?_)
      congr 1
      rw [← Real.rpow_mul ENNReal.toReal_nonneg]
      norm_num
      exact (ENNReal.ofReal_toReal hCE).symm)

theorem mulQ_norm {w wq : (d → ℤ) → ℝ} (hw : ∀ m, 1 ≤ w m) (hwq : ∀ m, 1 ≤ wq m) {K : ℝ}
    (hsplit : ∀ m k, w m ≤ K * (wq k + w (m - k))) (q : (d → ℤ) → ℂ)
    (hq1 : Summable fun k => ‖q k‖) (hCE : CE w wq K q ≠ ⊤) :
    ‖mulQ hw hwq hsplit q hq1 hCE‖ ≤ (CE w wq K q).toReal ^ (1 / 2 : ℝ) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- **The first estimate of lem:cgo (coefficient form, concrete operators)**. -/
theorem lem_cgo_mulQ (σ : (d → ℤ) → ℂ) {T Kc : ℝ} (hT : 0 < T) (hσ : ∀ m, T ≤ ‖σ m‖)
    {w wq : (d → ℤ) → ℝ} (hw : ∀ m, 1 ≤ w m) (hwq : ∀ m, 1 ≤ wq m) {K : ℝ}
    (hsplit : ∀ m k, w m ≤ K * (wq k + w (m - k))) (q : (d → ℤ) → ℂ)
    (hq1 : Summable fun k => ‖q k‖) (hCE : CE w wq K q ≠ ⊤)
    (hQK : (CE w wq K q).toReal ^ (1 / 2 : ℝ) ≤ Kc) (g : L2) (hg : ‖g‖ ≤ Kc) (hKT : Kc / T ≤ 1 / 2) :
    ∃ r : L2, r = divP σ hT hσ (g + mulQ hw hwq hsplit q hq1 hCE r) ∧ ‖r‖ ≤ 2 * Kc / T :=
  lem_cgo_coeff σ hT hσ _ ((mulQ_norm hw hwq hsplit q hq1 hCE).trans hQK) g hg hKT

end PaperVerify.IM8

#print axioms PaperVerify.IM8.lem_cgo_mulQ
