import PaperVerify.IM8Poles

/-!
# lem:poles, Step 2: the holomorphic square root that is positive at `t = 0`, and a polynomial bound for
its reciprocal

`a = w − w′`, `e` is a real unit vector, `Q(t) = (a+te)·(a+te)`. For `|t| ≤ |a|/5`, `Re Q ≥ |a|²/2`
(`sqdist_re_pos`), so `Q(t)` lies in the slit plane. With the principal value `√Q = Q^{1/2}`:
* `sqrt_branch_diff`: `t ↦ Q(t)^{1/2}` is complex differentiable at `t`;
* `sqrt_branch_lower`, `sqrt_branch_inv`: `|Q^{1/2}| ≥ √(|a|²/2)`, `|Q^{−1/2}| ≤ 1/√(|a|²/2)`;
* `sqrt_branch_zero`: `Q^{1/2} = |a|` at `t = 0` (the positive branch).
-/

open Complex Finset

namespace PaperVerify.IM8

variable {ι : Type*} [Fintype ι]

theorem sqrt_branch_diff (a e : ι → ℝ) (he : ∑ i, e i ^ 2 = 1) (hS : 0 < ∑ i, a i ^ 2) (t : ℂ)
    (ht : ‖t‖ ≤ Real.sqrt (∑ i, a i ^ 2) / 5) :
    DifferentiableAt ℂ (fun t : ℂ => (∑ i, ((a i : ℂ) + t * e i) ^ 2) ^ (((1 / 2 : ℝ)) : ℂ)) t := by
  obtain ⟨-, hre⟩ := sqdist_re_pos a e he t ht
  have hslit : (∑ i, ((a i : ℂ) + t * e i) ^ 2) ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inl (by linarith))
  exact (by fun_prop : DifferentiableAt ℂ (fun t : ℂ => ∑ i, ((a i : ℂ) + t * e i) ^ 2) t).cpow
    (differentiableAt_const _) hslit

theorem sqrt_branch_lower (a e : ι → ℝ) (he : ∑ i, e i ^ 2 = 1) (t : ℂ)
    (ht : ‖t‖ ≤ Real.sqrt (∑ i, a i ^ 2) / 5) :
    Real.sqrt ((∑ i, a i ^ 2) / 2) ≤ ‖(∑ i, ((a i : ℂ) + t * e i) ^ 2) ^ (((1 / 2 : ℝ)) : ℂ)‖ := by
  obtain ⟨-, hre⟩ := sqdist_re_pos a e he t ht
  have hS0 : 0 ≤ (∑ i, a i ^ 2) / 2 := by
    have : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  rw [norm_cpow_real, Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow hS0 (hre.trans (Complex.re_le_norm _)) (by norm_num)

theorem sqrt_branch_inv (a e : ι → ℝ) (he : ∑ i, e i ^ 2 = 1) (hS : 0 < ∑ i, a i ^ 2) (t : ℂ)
    (ht : ‖t‖ ≤ Real.sqrt (∑ i, a i ^ 2) / 5) :
    ‖((∑ i, ((a i : ℂ) + t * e i) ^ 2) ^ (((1 / 2 : ℝ)) : ℂ))⁻¹‖ ≤
      1 / Real.sqrt ((∑ i, a i ^ 2) / 2) := by
  have h := sqrt_branch_lower a e he t ht
  have hpos : 0 < Real.sqrt ((∑ i, a i ^ 2) / 2) := Real.sqrt_pos.mpr (by linarith)
  rw [norm_inv]
  exact (inv_anti₀ hpos h).trans_eq (one_div _).symm

theorem sqrt_branch_zero (a e : ι → ℝ) :
    (∑ i, ((a i : ℂ) + 0 * e i) ^ 2) ^ (((1 / 2 : ℝ)) : ℂ) =
      ((Real.sqrt (∑ i, a i ^ 2) : ℝ) : ℂ) := by
  have hS0 : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have e1 : (∑ i, ((a i : ℂ) + 0 * e i) ^ 2) = ((∑ i, a i ^ 2 : ℝ) : ℂ) := by push_cast; simp
  rw [e1, ← ofReal_cpow hS0, Real.sqrt_eq_rpow]

end PaperVerify.IM8

#print axioms PaperVerify.IM8.sqrt_branch_diff
#print axioms PaperVerify.IM8.sqrt_branch_inv
#print axioms PaperVerify.IM8.sqrt_branch_zero
