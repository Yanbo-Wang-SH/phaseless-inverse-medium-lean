import Mathlib

/-!
# Absence of boundary terms for complex frequencies, and the coefficient relation for `(Δ + k² + q)v = 0`

`E_μ(x) = exp(−i μ·x)`, `μ ∈ ℂ^d` (`μ = λ − iτe₁` gives `e^{−τx₁}e^{−iλ·x}`).
* `no_boundaryC`: `∫(∂_u f)E_μ = i(μ·u)∫ f E_μ` (`f` of class `C¹`, compactly supported); `no_boundary_twoC`: second
  order.
* **`pde_coeff`**: `v` of class `C²`, compactly supported, `Σ_j ∂_j²v + k²v + qv = 0` (`q` continuous); then
  `(k² − Σ_j μ_j²) ∫ v E_μ = −∫ q v E_μ`. With `μ = λ − iτe₁`, `k² − μ·μ = −|λ|² + τ² + k² + 2iτλ₁`,
  which is the coefficient form `σ_m ŵ_m = −(qw)^_m` of the paper's `[Δ + 2τ∂₁ + τ² + k²]w = −qw`
  (`w = e^{−τx₁}v`), without differentiating `w`.
-/

open MeasureTheory Complex

namespace PaperVerify.IM8

variable {d : Type*} [Fintype d]

/-- `x ↦ μ·x` (`ℝ`-linear). -/
noncomputable def phaseC (μ : d → ℂ) : (d → ℝ) →L[ℝ] ℂ :=
  ∑ i, (ContinuousLinearMap.smulRight (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d => ℝ) i) (μ i))

theorem phaseC_apply (μ : d → ℂ) (x : d → ℝ) : phaseC μ x = ∑ i, (x i : ℂ) * μ i := by
  simp [phaseC, ContinuousLinearMap.sum_apply, Complex.real_smul]

/-- `E_μ(x) = exp(−i μ·x)`. -/
noncomputable def expC (μ : d → ℂ) (x : d → ℝ) : ℂ := Complex.exp (-I * phaseC μ x)

theorem expC_hasFDerivAt (μ : d → ℂ) (x : d → ℝ) :
    HasFDerivAt (expC μ) (expC μ x • ((-I) • phaseC μ)) x :=
  ((phaseC μ).hasFDerivAt.const_mul (-I)).cexp

theorem fderiv_expC (μ : d → ℂ) (x v : d → ℝ) :
    fderiv ℝ (expC μ) x v = expC μ x * (-I * phaseC μ v) := by
  rw [(expC_hasFDerivAt μ x).fderiv]; simp [smul_eq_mul]

theorem expC_cont (μ : d → ℂ) : Continuous (expC μ) := by unfold expC; fun_prop

theorem no_boundaryC {f : (d → ℝ) → ℂ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (μ : d → ℂ) (v : d → ℝ) :
    ∫ x, fderiv ℝ f x v * expC μ x = I * phaseC μ v * ∫ x, f x * expC μ x := by
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hfc' : Continuous fun x => fderiv ℝ f x v :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsupp' : HasCompactSupport fun x => fderiv ℝ f x v := hfc.fderiv_apply (𝕜 := ℝ) v
  have i1 : Integrable (fun x => fderiv ℝ (expC μ) x v * f x) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (hfc.mul_left)
    have : Continuous fun x => fderiv ℝ (expC μ) x v := by
      simp_rw [fderiv_expC]; exact (expC_cont μ).mul continuous_const
    exact this.mul hf.continuous
  have i2 : Integrable (fun x => expC μ x * fderiv ℝ f x v) :=
    ((expC_cont μ).mul hfc').integrable_of_hasCompactSupport hsupp'.mul_left
  have i3 : Integrable (fun x => expC μ x * f x) :=
    ((expC_cont μ).mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    i1 i2 i3 (fun x _ => (expC_hasFDerivAt μ x).differentiableAt) (fun x _ => hfd x)
  simp_rw [fderiv_expC] at h
  have e1 : ∫ x, fderiv ℝ f x v * expC μ x = ∫ x, expC μ x * fderiv ℝ f x v := by
    congr 1; funext x; ring
  have e2 : ∫ x, expC μ x * (-I * phaseC μ v) * f x = (-I * phaseC μ v) * ∫ x, f x * expC μ x := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  rw [e1, h, e2]; ring

theorem no_boundary_twoC {f : (d → ℝ) → ℂ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (μ : d → ℂ) (u v : d → ℝ) :
    ∫ x, fderiv ℝ (fun y => fderiv ℝ f y v) x u * expC μ x =
      I * phaseC μ u * (I * phaseC μ v * ∫ x, f x * expC μ x) := by
  have hg : ContDiff ℝ 1 fun y => fderiv ℝ f y v :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  rw [no_boundaryC hg (hfc.fderiv_apply (𝕜 := ℝ) v) μ u, no_boundaryC (hf.of_le (by norm_num)) hfc μ v]

/-- The `j`-th coordinate direction. -/
noncomputable def ej [DecidableEq d] (j : d) : d → ℝ := Pi.single j 1

/-- The second partial derivative `∂_j² v`. -/
noncomputable def d2 [DecidableEq d] (v : (d → ℝ) → ℂ) (j : d) (x : d → ℝ) : ℂ :=
  fderiv ℝ (fun y => fderiv ℝ v y (ej j)) x (ej j)

theorem phaseC_ej [DecidableEq d] (μ : d → ℂ) (j : d) : phaseC μ (ej j) = μ j := by
  rw [phaseC_apply]
  simp only [ej, Pi.single_apply, apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_one,
    Complex.ofReal_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **Coefficient relation for the PDE**. -/
theorem pde_coeff [DecidableEq d] {v q : (d → ℝ) → ℂ} {k : ℝ} (hv : ContDiff ℝ 2 v)
    (hvc : HasCompactSupport v) (hq : Continuous q)
    (hpde : ∀ x, ∑ j, d2 v j x + (k : ℂ) ^ 2 * v x + q x * v x = 0) (μ : d → ℂ) :
    ((k : ℂ) ^ 2 - ∑ j, μ j ^ 2) * ∫ x, v x * expC μ x = -∫ x, q x * v x * expC μ x := by
  have hd2c : ∀ j, Continuous fun x => d2 v j x := by
    intro j
    have hg : ContDiff ℝ 1 fun y => fderiv ℝ v y (ej j) :=
      (hv.fderiv_right (by norm_num)).clm_apply contDiff_const
    exact (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hd2s : ∀ j, HasCompactSupport fun x => d2 v j x := fun j =>
    (hvc.fderiv_apply (𝕜 := ℝ) (ej j)).fderiv_apply (𝕜 := ℝ) (ej j)
  have iD : ∀ j, Integrable fun x => d2 v j x * expC μ x := fun j =>
    ((hd2c j).mul (expC_cont μ)).integrable_of_hasCompactSupport (hd2s j).mul_right
  have iV : Integrable fun x => (k : ℂ) ^ 2 * v x * expC μ x :=
    ((continuous_const.mul hv.continuous).mul (expC_cont μ)).integrable_of_hasCompactSupport
      (hvc.mul_left.mul_right)
  have iQ : Integrable fun x => q x * v x * expC μ x :=
    ((hq.mul hv.continuous).mul (expC_cont μ)).integrable_of_hasCompactSupport
      (hvc.mul_left.mul_right)
  have h0 : ∫ x, (∑ j, d2 v j x + (k : ℂ) ^ 2 * v x + q x * v x) * expC μ x = 0 := by
    simp [hpde]
  have hsplit : ∫ x, (∑ j, d2 v j x + (k : ℂ) ^ 2 * v x + q x * v x) * expC μ x =
      (∑ j, ∫ x, d2 v j x * expC μ x) + (∫ x, (k : ℂ) ^ 2 * v x * expC μ x) +
        (∫ x, q x * v x * expC μ x) := by
    have e : (fun x => (∑ j, d2 v j x + (k : ℂ) ^ 2 * v x + q x * v x) * expC μ x) =
        fun x => (∑ j, d2 v j x * expC μ x) + (k : ℂ) ^ 2 * v x * expC μ x +
          q x * v x * expC μ x := by
      funext x; rw [add_mul, add_mul, Finset.sum_mul]
    have iS : Integrable (fun x => ∑ j, d2 v j x * expC μ x) :=
      integrable_finsetSum _ fun j _ => iD j
    have iSV : Integrable (fun x => ∑ j, d2 v j x * expC μ x + (k : ℂ) ^ 2 * v x * expC μ x) :=
      iS.add iV
    rw [e, integral_add iSV iQ, integral_add iS iV, integral_finsetSum _ fun j _ => iD j]
  have hD : ∀ j, ∫ x, d2 v j x * expC μ x = -(μ j ^ 2) * ∫ x, v x * expC μ x := by
    intro j
    unfold d2
    rw [no_boundary_twoC hv hvc μ (ej j) (ej j), phaseC_ej]
    ring_nf; rw [I_sq]; ring
  have hV : ∫ x, (k : ℂ) ^ 2 * v x * expC μ x = (k : ℂ) ^ 2 * ∫ x, v x * expC μ x := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  have H : (∑ j, ∫ x, d2 v j x * expC μ x) + (∫ x, (k : ℂ) ^ 2 * v x * expC μ x) +
      (∫ x, q x * v x * expC μ x) = 0 := by rw [← hsplit]; exact h0
  have hsum : ∑ j, ∫ x, d2 v j x * expC μ x = (-∑ j, μ j ^ 2) * ∫ x, v x * expC μ x := by
    calc ∑ j, ∫ x, d2 v j x * expC μ x = ∑ j, -(μ j ^ 2) * ∫ x, v x * expC μ x :=
          Finset.sum_congr rfl fun j _ => hD j
      _ = _ := by rw [← Finset.sum_mul, Finset.sum_neg_distrib]
  rw [hsum, hV] at H
  linear_combination H

end PaperVerify.IM8

#print axioms PaperVerify.IM8.pde_coeff
