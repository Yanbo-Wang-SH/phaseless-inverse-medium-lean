import Mathlib

/-!
# lem:analytic: extension of the free kernel to complex endpoints (pointwise part)

Proof of lem:analytic: `x = x₀ + h`, `x₀` real, `h ∈ ℂ³`, `z` real,
`Re((x−z)·(x−z)) ≥ |x₀−z|² − 2|x₀−z||h| − |h|²`, and for `|h|` small the right-hand side has a positive lower
bound. Taking the square root with positive real part, the free kernel `e^{iks}/(4πs)` is holomorphic and
bounded in `x`.

* `csq`: the bilinear square `(x−z)·(x−z)` of the difference of complex vectors;
* `re_csq_ge`, `re_csq_pos`: the inequalities above;
* `Phic`: the extended kernel; `Phic_real`: at real points it is `e^{ik|x−z|}/(4π|x−z|)`;
* `norm_Phic_le`: the bound; `differentiableAt_Phic`: holomorphy in `x`.

Holomorphy with values in `L²(D)` (uniformly in `z ∈ D`) is not treated in this file.
-/

open Finset

namespace PaperVerify.IM8

/-- The bilinear square `(x−z)·(x−z)` of the difference of complex vectors. -/
def csq (x z : Fin 3 → ℂ) : ℂ := ∑ i, (x i - z i) ^ 2

lemma re_csq_ge (x0 z : Fin 3 → ℝ) (h : Fin 3 → ℂ) :
    (∑ i, (x0 i - z i) ^ 2) -
        2 * Real.sqrt (∑ i, (x0 i - z i) ^ 2) * Real.sqrt (∑ i, ‖h i‖ ^ 2) -
        ∑ i, ‖h i‖ ^ 2 ≤
      (csq (fun i => (x0 i : ℂ) + h i) (fun i => (z i : ℂ))).re := by
  have hterm : ∀ i, (((x0 i : ℂ) + h i - (z i : ℂ)) ^ 2).re =
      (x0 i - z i) ^ 2 + 2 * ((x0 i - z i) * (h i).re) + ((h i).re ^ 2 - (h i).im ^ 2) := by
    intro i
    have : ((x0 i : ℂ) + h i - (z i : ℂ)) = ((x0 i - z i : ℝ) : ℂ) + h i := by push_cast; ring
    rw [this]
    simp [sq, Complex.add_re, Complex.mul_re]
    ring
  have hn : ∀ i, ‖h i‖ ^ 2 = (h i).re ^ 2 + (h i).im ^ 2 := fun i => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hcs : |∑ i, (x0 i - z i) * (h i).re| ≤
      Real.sqrt (∑ i, (x0 i - z i) ^ 2) * Real.sqrt (∑ i, ‖h i‖ ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    refine Real.abs_le_sqrt ?_
    refine (Finset.sum_mul_sq_le_sq_mul_sq univ _ _).trans ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
      (Finset.sum_nonneg fun i _ => sq_nonneg _)
    rw [hn]; nlinarith [sq_nonneg (h i).im]
  have hre : (csq (fun i => (x0 i : ℂ) + h i) (fun i => (z i : ℂ))).re =
      ∑ i, ((x0 i - z i) ^ 2 + 2 * ((x0 i - z i) * (h i).re) +
        ((h i).re ^ 2 - (h i).im ^ 2)) := by
    unfold csq
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => hterm i
  rw [hre, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h3 : -(∑ i, ‖h i‖ ^ 2) ≤ ∑ i, ((h i).re ^ 2 - (h i).im ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hn]; nlinarith [sq_nonneg (h i).re]
  have h4 := (abs_le.1 hcs).1
  linarith

lemma re_csq_pos {d0 CD η : ℝ} (x0 z : Fin 3 → ℝ) (h : Fin 3 → ℂ)
    (hlow : d0 ≤ Real.sqrt (∑ i, (x0 i - z i) ^ 2)) (hd : 0 ≤ d0)
    (hup : Real.sqrt (∑ i, (x0 i - z i) ^ 2) ≤ CD)
    (hh : Real.sqrt (∑ i, ‖h i‖ ^ 2) ≤ η) (hsmall : 2 * CD * η + η ^ 2 ≤ d0 ^ 2 / 2) :
    d0 ^ 2 / 2 ≤ (csq (fun i => (x0 i : ℂ) + h i) (fun i => (z i : ℂ))).re := by
  have hge := re_csq_ge x0 z h
  have hA := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (x0 i - z i))
  have hH := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg ‖h i‖)
  have hA0 := Real.sqrt_nonneg (∑ i, (x0 i - z i) ^ 2)
  have hH0 := Real.sqrt_nonneg (∑ i, ‖h i‖ ^ 2)
  have h1 : Real.sqrt (∑ i, (x0 i - z i) ^ 2) * Real.sqrt (∑ i, ‖h i‖ ^ 2) ≤ CD * η :=
    mul_le_mul hup hh hH0 (hA0.trans hup)
  have h2 : d0 ^ 2 ≤ Real.sqrt (∑ i, (x0 i - z i) ^ 2) ^ 2 := pow_le_pow_left₀ hd hlow 2
  have h3 : Real.sqrt (∑ i, ‖h i‖ ^ 2) ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hH0 hh 2
  nlinarith

/-- The extended free kernel `e^{iks}/(4πs)`, `s = ((x−z)·(x−z))^{1/2}` (principal value). -/
noncomputable def Phic (k : ℝ) (x z : Fin 3 → ℂ) : ℂ :=
  Complex.exp (Complex.I * k * (csq x z) ^ (((1 / 2 : ℝ)) : ℂ)) /
    (4 * Real.pi * (csq x z) ^ (((1 / 2 : ℝ)) : ℂ))

lemma norm_half_pow (w : ℂ) : ‖w ^ (((1 / 2 : ℝ)) : ℂ)‖ = ‖w‖ ^ (1 / 2 : ℝ) :=
  Complex.norm_cpow_real w (1 / 2)

/-- Bound: if `Re w ≥ c₀ > 0` and `‖w‖ ≤ Mw`, then `|Φ| ≤ e^{|k| Mw^{1/2}} / (4π c₀^{1/2})`. -/
lemma norm_Phic_le (k : ℝ) {x z : Fin 3 → ℂ} {c0 Mw : ℝ} (hc0 : 0 < c0)
    (hre : c0 ≤ (csq x z).re) (hM : ‖csq x z‖ ≤ Mw) :
    ‖Phic k x z‖ ≤ Real.exp (|k| * Mw ^ (1 / 2 : ℝ)) / (4 * Real.pi * c0 ^ (1 / 2 : ℝ)) := by
  have hwn : c0 ≤ ‖csq x z‖ := hre.trans (Complex.re_le_norm _)
  have hs_lo : c0 ^ (1 / 2 : ℝ) ≤ ‖(csq x z) ^ (((1 / 2 : ℝ)) : ℂ)‖ := by
    rw [norm_half_pow]; exact Real.rpow_le_rpow hc0.le hwn (by norm_num)
  have hs_hi : ‖(csq x z) ^ (((1 / 2 : ℝ)) : ℂ)‖ ≤ Mw ^ (1 / 2 : ℝ) := by
    rw [norm_half_pow]; exact Real.rpow_le_rpow (norm_nonneg _) hM (by norm_num)
  have hc0p : 0 < c0 ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hexp : ‖Complex.exp (Complex.I * k * (csq x z) ^ (((1 / 2 : ℝ)) : ℂ))‖ ≤
      Real.exp (|k| * Mw ^ (1 / 2 : ℝ)) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hs_hi (abs_nonneg k)
  unfold Phic
  rw [norm_div, norm_mul, norm_mul]
  have h4 : ‖(4 : ℂ)‖ = 4 := by simp
  have hpi : ‖(Real.pi : ℂ)‖ = Real.pi := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [h4, hpi]
  have hpos : 0 < 4 * Real.pi * c0 ^ (1 / 2 : ℝ) := by positivity
  exact div_le_div₀ (Real.exp_pos _).le hexp hpos
    (mul_le_mul_of_nonneg_left hs_lo (by positivity))

/-- Holomorphic in `x` (where `Re((x−z)·(x−z)) > 0`). -/
lemma differentiableAt_Phic (k : ℝ) {x z : Fin 3 → ℂ} (hre : 0 < (csq x z).re) :
    DifferentiableAt ℂ (fun x => Phic k x z) x := by
  have hcsq : DifferentiableAt ℂ (fun x : Fin 3 → ℂ => csq x z) x := by
    unfold csq; fun_prop
  have hs : DifferentiableAt ℂ (fun x : Fin 3 → ℂ => (csq x z) ^ (((1 / 2 : ℝ)) : ℂ)) x :=
    hcsq.cpow (differentiableAt_const _) (Or.inl hre)
  have hne : (csq x z) ^ (((1 / 2 : ℝ)) : ℂ) ≠ 0 := by
    intro h0
    have h1 := norm_half_pow (csq x z)
    rw [h0, norm_zero] at h1
    have hpos : 0 < ‖csq x z‖ ^ (1 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (lt_of_lt_of_le hre (Complex.re_le_norm _)) _
    linarith
  unfold Phic
  have hnum : DifferentiableAt ℂ (fun x : Fin 3 → ℂ =>
      Complex.exp (Complex.I * (k : ℂ) * (csq x z) ^ (((1 / 2 : ℝ)) : ℂ))) x :=
    ((differentiableAt_const (Complex.I * (k : ℂ))).mul hs).cexp
  have hden : DifferentiableAt ℂ (fun x : Fin 3 → ℂ =>
      (4 : ℂ) * (Real.pi : ℂ) * (csq x z) ^ (((1 / 2 : ℝ)) : ℂ)) x :=
    (differentiableAt_const ((4 : ℂ) * (Real.pi : ℂ))).mul hs
  have h4pi : (4 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  have hne' : (4 : ℂ) * (Real.pi : ℂ) * (csq x z) ^ (((1 / 2 : ℝ)) : ℂ) ≠ 0 :=
    mul_ne_zero h4pi hne
  have hinv : DifferentiableAt ℂ (fun x : Fin 3 → ℂ =>
      ((4 : ℂ) * (Real.pi : ℂ) * (csq x z) ^ (((1 / 2 : ℝ)) : ℂ))⁻¹) x :=
    (differentiableAt_inv hne').comp x hden
  have h : DifferentiableAt ℂ (fun x : Fin 3 → ℂ =>
      Complex.exp (Complex.I * (k : ℂ) * (csq x z) ^ (((1 / 2 : ℝ)) : ℂ)) *
        ((4 : ℂ) * (Real.pi : ℂ) * (csq x z) ^ (((1 / 2 : ℝ)) : ℂ))⁻¹) x := hnum.mul hinv
  simp only [div_eq_mul_inv]
  exact h

/-- At real points it is `e^{ik r}/(4π r)`, `r = |x − z|`. -/
lemma Phic_real (k : ℝ) (x z : Fin 3 → ℝ) :
    Phic k (fun i => (x i : ℂ)) (fun i => (z i : ℂ)) =
      Complex.exp (Complex.I * k * (Real.sqrt (∑ i, (x i - z i) ^ 2) : ℝ)) /
        (4 * Real.pi * (Real.sqrt (∑ i, (x i - z i) ^ 2) : ℝ)) := by
  have h1 : csq (fun i => (x i : ℂ)) (fun i => (z i : ℂ)) =
      ((∑ i, (x i - z i) ^ 2 : ℝ) : ℂ) := by
    unfold csq; push_cast; rfl
  have h2 : (((∑ i, (x i - z i) ^ 2 : ℝ) : ℂ)) ^ (((1 / 2 : ℝ)) : ℂ) =
      ((Real.sqrt (∑ i, (x i - z i) ^ 2) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  unfold Phic
  rw [h1, h2]

end PaperVerify.IM8

#print axioms PaperVerify.IM8.re_csq_pos
#print axioms PaperVerify.IM8.norm_Phic_le
#print axioms PaperVerify.IM8.differentiableAt_Phic
#print axioms PaperVerify.IM8.Phic_real
