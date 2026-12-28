import PaperVerify.IM8BoxSeries
import PaperVerify.IM8CgoMulQ
import PaperVerify.IM8Injective

/-!
# Function form of lem:cgo

`u_F(x) = e^{iζ·x}(1 + Σ_{m∈F} c_m e^{2πi⟨ν_m,x⟩})`, `ζ = X + iY`, `ν_m = O(κ(m + e₁/2))`, `F` finite.
The coefficients `c` are the fixed point of `lem_cgo_mulQ` (the contraction of the paper). **`cgo_fun`**:
`Σ⟨m⟩⁴|c_m|² ≤ (C/T)²` (the first formula of (eq:cgoest)), and as `F` increases, `(Δ+k²+q)u_F → 0` uniformly on
`B̄_{ρ₁}`, with `u_F`, `∇u_F` bounded by `C(1+|X|+|Y|)²e^{ρ₁|Y|}` (this replaces the second formula of
(eq:cgoest); approximating by `u_F` avoids weak derivatives).
-/

open MeasureTheory Set FourierTransform Filter Metric Laplacian InnerProductSpace
open scoped Real ENNReal RealInnerProductSpace Topology ComplexConjugate

namespace PaperVerify.IM8

/-! ## The complex exponential -/

theorem dotC (A B : E3) : ∑ j, embC A j * embC B j = ((⟪A, B⟫ : ℝ) : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, star_trivial]
  push_cast
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]; rfl

/-- `−(X + iY + 2πν)`. -/
noncomputable def mu3 (X Y ν : E3) : Fin 3 → ℂ := fun j =>
  -(embC X j + Complex.I * embC Y j + 2 * π * embC ν j)

/-- The symbol `|2πν|² + 2ζ·(2πν)`. -/
noncomputable def sym (X Y ν : E3) : ℂ :=
  ((4 * π ^ 2 * ‖ν‖ ^ 2 + 4 * π * ⟪X, ν⟫ : ℝ) : ℂ) + ((4 * π * ⟪Y, ν⟫ : ℝ) : ℂ) * Complex.I

theorem mu3_sq {X Y : E3} {k : ℝ} (hXY : ⟪X, Y⟫ = 0) (hk : ‖X‖ ^ 2 - ‖Y‖ ^ 2 = k ^ 2) (ν : E3) :
    ∑ j, mu3 X Y ν j ^ 2 = (k : ℂ) ^ 2 + sym X Y ν := by
  have e : ∑ j, mu3 X Y ν j ^ 2 = (∑ j, embC X j * embC X j) - (∑ j, embC Y j * embC Y j) +
      2 * Complex.I * (∑ j, embC X j * embC Y j) + 4 * π ^ 2 * (∑ j, embC ν j * embC ν j) +
      4 * π * (∑ j, embC X j * embC ν j) + 4 * π * Complex.I * (∑ j, embC Y j * embC ν j) := by
    simp only [mu3, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (embC Y j ^ 2) * Complex.I_sq
  rw [e, dotC, dotC, dotC, dotC, dotC, dotC, hXY, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  have hk' : ((‖X‖ ^ 2 : ℝ) : ℂ) - ((‖Y‖ ^ 2 : ℝ) : ℂ) = (k : ℂ) ^ 2 := by exact_mod_cast hk
  unfold sym
  push_cast at hk' ⊢
  linear_combination hk'

theorem linC_mu3 (X Y ν x : E3) :
    linC (mu3 X Y ν) x = ((-⟪Y, x⟫ : ℝ) : ℂ) + ((⟪X, x⟫ + 2 * π * ⟪ν, x⟫ : ℝ) : ℂ) * Complex.I := by
  rw [linC_apply]
  have e : ∑ i, (x i : ℂ) * mu3 X Y ν i = -((∑ j, embC X j * embC x j) +
      Complex.I * (∑ j, embC Y j * embC x j) + 2 * π * (∑ j, embC ν j * embC x j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mu3]
    show (x i : ℂ) * _ = _
    have : embC x i = (x i : ℂ) := rfl
    rw [this]; ring
  rw [e, dotC, dotC, dotC]
  push_cast
  linear_combination ((⟪Y, x⟫ : ℝ) : ℂ) * Complex.I_sq

theorem eC_mu3 (X Y ν x : E3) : eC (mu3 X Y ν) x = eC (mu3 X Y 0) x * pwE ν x := by
  unfold eC pwE
  rw [← Complex.exp_add, linC_mu3, linC_mu3]
  congr 1
  rw [inner_zero_left]; push_cast; ring

theorem eC_norm (X Y ν x : E3) : ‖eC (mu3 X Y ν) x‖ ≤ Real.exp (‖Y‖ * ‖x‖) := by
  unfold eC
  rw [linC_mu3, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have : (((-⟪Y, x⟫ : ℝ) : ℂ) + ((⟪X, x⟫ + 2 * π * ⟪ν, x⟫ : ℝ) : ℂ) * Complex.I).re = -⟪Y, x⟫ := by
    simp
  rw [this]
  exact (neg_le_abs _).trans (abs_real_inner_le_norm Y x)

theorem linC_norm (X Y ν v : E3) : ‖linC (mu3 X Y ν) v‖ ≤ (‖X‖ + ‖Y‖ + 2 * π * ‖ν‖) * ‖v‖ := by
  rw [linC_mu3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_neg]
  have h1 := abs_real_inner_le_norm Y v
  have h2 := abs_real_inner_le_norm X v
  have h3 := abs_real_inner_le_norm ν v
  have h4 := abs_add_le ⟪X, v⟫ (2 * π * ⟪ν, v⟫)
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at h4
  have h5 : 2 * π * |⟪ν, v⟫| ≤ 2 * π * (‖ν‖ * ‖v‖) := mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

/-- `u_F`. -/
noncomputable def uF (X Y : E3) (ν : (Fin 3 → ℤ) → E3) (c : (Fin 3 → ℤ) → ℂ) (F : Finset (Fin 3 → ℤ))
    (x : E3) : ℂ := eC (mu3 X Y 0) x + ∑ m ∈ F, c m * eC (mu3 X Y (ν m)) x

variable {X Y : E3} {ν : (Fin 3 → ℤ) → E3} {c : (Fin 3 → ℤ) → ℂ} {F : Finset (Fin 3 → ℤ)}

theorem uF_smooth : ContDiff ℝ 2 (uF X Y ν c F) :=
  (eC_smooth _).add (ContDiff.sum fun _ _ => contDiff_const.mul (eC_smooth _))

theorem uF_eq (x : E3) : uF X Y ν c F x = eC (mu3 X Y 0) x * (1 + ∑ m ∈ F, c m * pwE (ν m) x) := by
  unfold uF
  rw [mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eC_mu3 X Y (ν m)]; ring

theorem uF_fderiv (x v : E3) : fderiv ℝ (uF X Y ν c F) x v =
    eC (mu3 X Y 0) x * linC (mu3 X Y 0) v + ∑ m ∈ F, c m * (eC (mu3 X Y (ν m)) x * linC (mu3 X Y (ν m)) v) := by
  have h0 : ∀ μ, HasFDerivAt (eC μ) (eC μ x • linC μ) x := fun μ => (linC μ).hasFDerivAt.cexp
  have h : HasFDerivAt (uF X Y ν c F) (eC (mu3 X Y 0) x • linC (mu3 X Y 0) +
      ∑ m ∈ F, c m • (eC (mu3 X Y (ν m)) x • linC (mu3 X Y (ν m)))) x :=
    (h0 _).add (HasFDerivAt.fun_sum fun m _ => (h0 _).const_mul (c m))
  rw [h.fderiv]
  simp [ContinuousLinearMap.sum_apply]

theorem uF_lap {k : ℝ} (hXY : ⟪X, Y⟫ = 0) (hk : ‖X‖ ^ 2 - ‖Y‖ ^ 2 = k ^ 2) (x : E3) :
    Δ (uF X Y ν c F) x + (k : ℂ) ^ 2 * uF X Y ν c F x =
      -(eC (mu3 X Y 0) x * ∑ m ∈ F, sym X Y (ν m) * c m * pwE (ν m) x) := by
  have h1 : ∀ m, ContDiffAt ℝ 2 (fun x => c m * eC (mu3 X Y (ν m)) x) x := fun m =>
    contDiffAt_const.mul (eC_smooth _).contDiffAt
  have hS : ContDiffAt ℝ 2 (fun x => ∑ m ∈ F, c m * eC (mu3 X Y (ν m)) x) x :=
    ContDiffAt.sum fun m _ => h1 m
  have e0 : uF X Y ν c F = eC (mu3 X Y 0) + fun x => ∑ m ∈ F, c m * eC (mu3 X Y (ν m)) x := rfl
  have e1 : Δ (fun x => ∑ m ∈ F, c m * eC (mu3 X Y (ν m)) x) x =
      ∑ m ∈ F, c m * Δ (eC (mu3 X Y (ν m))) x := by
    classical
    clear hS e0
    induction F using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact congrFun (laplacian_const (E := E3) (c := (0 : ℂ))) x
    | insert i s hi ih =>
      have e2 : (fun x => ∑ m ∈ insert i s, c m * eC (mu3 X Y (ν m)) x) =
          (fun x => c i * eC (mu3 X Y (ν i)) x) + fun x => ∑ m ∈ s, c m * eC (mu3 X Y (ν m)) x := by
        funext x; rw [Finset.sum_insert hi]; rfl
      rw [e2, ContDiffAt.laplacian_add (h1 i) (ContDiffAt.sum fun m _ => h1 m), ih, Finset.sum_insert hi]
      congr 1
      exact laplacian_smul (c i) (eC_smooth (mu3 X Y (ν i))).contDiffAt
  rw [e0, ContDiffAt.laplacian_add (eC_smooth _).contDiffAt hS, e1]
  simp only [eC_lap, mu3_sq hXY hk]
  have hs0 : sym X Y 0 = 0 := by unfold sym; simp
  rw [hs0, Pi.add_apply, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  have e3 : ∀ m, c m * (-((k : ℂ) ^ 2 + sym X Y (ν m)) * eC (mu3 X Y (ν m)) x) =
      -((k : ℂ) ^ 2 * (c m * eC (mu3 X Y (ν m)) x)) -
        eC (mu3 X Y 0) x * (sym X Y (ν m) * c m * pwE (ν m) x) := fun m => by
    rw [eC_mu3 X Y (ν m)]; ring
  simp only [e3, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.uF_lap
