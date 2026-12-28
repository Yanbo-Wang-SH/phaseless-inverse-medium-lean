import PaperVerify.IM8SobShift
import PaperVerify.IM8Cgo

/-!
# The first estimate of lem:cgo (coefficient form)

`X = ℓ²(ℤ^d)`; an element `x` represents the weighted coefficients `x_m = w_m v_m` (for
`w = 1+|λ_m|²` this is `X_a`).
* The operator `mulQ` of multiplication by a periodic potential `q` and its norm bound are in `IM8CgoMulQ.lean`;
* `divP`: `(Px)_m = x_m/σ_m`, `|σ_m| ≥ T` ⇒ `‖P‖ ≤ 1/T` (for the lower bound on the imaginary part of the symbol
  see `IM8Cgo.symbol_im_bound`);
* **`lem_cgo_coeff`**: if `‖Q‖ ≤ K`, `‖g‖ ≤ K` (`g` the coefficients of `q` in `X_a`) and `K/T ≤ 1/2`,
  then `r = P(g + Qr)` has a solution with `‖r‖ ≤ 2K/T` (the coefficient form of (eq:remainder) and of
  `‖r_j‖_{X_a} ≤ C/T`).
-/

open ENNReal

namespace PaperVerify.IM8

variable {ι : Type*}

theorem enorm_rpow_two' (z : ℂ) : ‖z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖z‖ ^ (2 : ℝ)) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]

theorem memℓp_of_sumsq {f : ι → ℂ} (h : ∑' m, ‖f m‖ₑ ^ (2 : ℝ) ≠ ⊤) : Memℓp f 2 := by
  refine memℓp_gen ?_
  have := ENNReal.summable_toReal h
  convert this using 1
  funext m
  rw [enorm_rpow_two', ENNReal.toReal_ofReal (by positivity)]
  norm_num

theorem sumsq_lp (x : lp (fun _ : ι => ℂ) 2) :
    ∑' m, ‖x m‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖x‖ ^ (2 : ℝ)) := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
  have hs := (lp.memℓp x).summable (p := 2) (by norm_num)
  simp only [ENNReal.toReal_ofNat] at h hs
  rw [h, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
  simp_rw [enorm_rpow_two']

theorem norm_le_of_sumsq {x y : lp (fun _ : ι => ℂ) 2} {C : ℝ} (hC : 0 ≤ C)
    (h : ∑' m, ‖y m‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (C ^ (2 : ℝ)) * ∑' m, ‖x m‖ₑ ^ (2 : ℝ)) :
    ‖y‖ ≤ C * ‖x‖ := by
  rw [sumsq_lp, sumsq_lp, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  rw [← Real.mul_rpow hC (norm_nonneg _)] at h
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) (by norm_num)).mp h

section Ops

variable {d : Type*} [Fintype d]

/-- The diagonal operator `x ↦ x/σ`. -/
noncomputable def divP (σ : (d → ℤ) → ℂ) {T : ℝ} (hT : 0 < T) (hσ : ∀ m, T ≤ ‖σ m‖) :
    lp (fun _ : d → ℤ => ℂ) 2 →L[ℂ] lp (fun _ : d → ℤ => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun m => x m / σ m, by
        refine memℓp_of_sumsq (ne_top_of_le_ne_top (b := ENNReal.ofReal ((1 / T) ^ (2 : ℝ)) *
          ∑' m, ‖x m‖ₑ ^ (2 : ℝ)) ?_ ?_)
        · rw [sumsq_lp]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
        · rw [← ENNReal.tsum_mul_left]
          refine ENNReal.tsum_le_tsum fun m => ?_
          rw [enorm_rpow_two', enorm_rpow_two', ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
          apply Real.rpow_le_rpow (norm_nonneg _) _ (by norm_num)
          have hσ0 : 0 < ‖σ m‖ := hT.trans_le (hσ m)
          rw [norm_div, div_le_iff₀ hσ0]
          calc ‖x m‖ = 1 / T * ‖x m‖ * T := by field_simp
            _ ≤ 1 / T * ‖x m‖ * ‖σ m‖ := by gcongr; exact hσ m⟩
      map_add' := fun x y => by
        ext m
        change (x + y : lp (fun _ : d → ℤ => ℂ) 2) m / σ m = x m / σ m + y m / σ m
        rw [lp.coeFn_add, Pi.add_apply, add_div]
      map_smul' := fun c x => by ext m; simp [mul_div_assoc] }
    (1 / T) (fun x => by
      apply norm_le_of_sumsq (by positivity)
      refine ENNReal.tsum_mul_left ▸ ENNReal.tsum_le_tsum fun m => ?_
      show ‖x m / σ m‖ₑ ^ (2 : ℝ) ≤ _
      rw [enorm_rpow_two', enorm_rpow_two', ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
      apply Real.rpow_le_rpow (norm_nonneg _) _ (by norm_num)
      have hσ0 : 0 < ‖σ m‖ := hT.trans_le (hσ m)
      rw [norm_div, div_le_iff₀ hσ0]
      calc ‖x m‖ = 1 / T * ‖x m‖ * T := by field_simp
        _ ≤ 1 / T * ‖x m‖ * ‖σ m‖ := by gcongr; exact hσ m)

end Ops

/-- **The first estimate of lem:cgo (coefficient form)**: abstractly, `P` and `Q` are operators on `ℓ²`. -/
theorem lem_cgo_coeff {d : Type*} [Fintype d] (σ : (d → ℤ) → ℂ) {T K : ℝ} (hT : 0 < T)
    (hσ : ∀ m, T ≤ ‖σ m‖) (Q : lp (fun _ : d → ℤ => ℂ) 2 →L[ℂ] lp (fun _ : d → ℤ => ℂ) 2)
    (hQ : ‖Q‖ ≤ K) (g : lp (fun _ : d → ℤ => ℂ) 2) (hg : ‖g‖ ≤ K) (hKT : K / T ≤ 1 / 2) :
    ∃ r : lp (fun _ : d → ℤ => ℂ) 2, r = divP σ hT hσ (g + Q r) ∧ ‖r‖ ≤ 2 * K / T := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hg
  have hP : ‖divP σ hT hσ‖ ≤ 1 / T :=
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  exact cgo_fixed_point _ Q g hT hK hP hQ hg hKT

end PaperVerify.IM8

#print axioms PaperVerify.IM8.lem_cgo_coeff
