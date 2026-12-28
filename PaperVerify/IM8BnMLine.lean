import PaperVerify.IM8PhaseLine

/-!
# lem:born-stab, step 1 (`Ṁ_U`): separating `a` and `b` along a chord

In the paper: `Ẇ = a + ib`, `f_± = cos(kσ)a ± sin(kσ)b`; `f_± = Ṁ` for `±u > 0`; apply lem:prop to each `f_±`,
then on `[κ, 2κ]` use `a = (f₊+f₋)/(2cos kσ)`, `b = (f₊−f₋)/(2 sin kσ)`, `sin kσ ≥ ckκ`.

**`mline`**: the abstract one-dimensional form (`phase_step2` gives the propagation for the two functions).
-/

open Metric Set

namespace PaperVerify.IM8

/-- **Separation along a chord**. -/
theorem mline {k ρ a m B Λ K : ℝ} (ha : 0 < a) (hρ : 5 * a ≤ ρ) (hk : 0 < k) (hm : 0 < m) (hB : 0 < B)
    (hΛ : 0 ≤ Λ) (hK : 0 ≤ K) (hkB : k * (B * (2 * a)) ≤ 1) :
    ∃ C β : ℝ, 0 < β ∧ ∀ (σ A Bf : ℂ → ℂ) (t Ar Br : ℝ → ℝ) (ε : ℝ), 0 ≤ ε → ε ≤ 1 →
      DifferentiableOn ℂ σ (ball 0 ρ) → DifferentiableOn ℂ A (ball 0 ρ) →
      DifferentiableOn ℂ Bf (ball 0 ρ) →
      (∀ u ∈ ball (0 : ℂ) ρ, ‖σ u‖ ≤ B * ‖u‖ ∧ ‖A u‖ ≤ Λ ∧ ‖Bf u‖ ≤ Λ) →
      (∀ u : ℝ, |u| < ρ → m ≤ t u ∧ σ u = ((u * t u : ℝ) : ℂ) ∧ A u = Ar u ∧ Bf u = Br u) →
      (∀ u : ℝ, 3 * a ≤ |u| → |u| ≤ 7 * a / 2 →
        |Real.cos (k * (|u| * t u)) * Ar u + Real.sin (k * (|u| * t u)) * Br u| ≤ K * ε) →
      ∀ u ∈ Icc a (2 * a), |Ar u| + |Br u| ≤ C * ε ^ β := by
  obtain ⟨C1, C2, β1, β2, hC1, hC2, hβ1, hβ1', hβ2, hβ2', hst⟩ := phase_step2 ha ha
  set M₀ := 2 * Λ * Real.exp (k * B * ρ) + 1 with hM₀d
  have hρ0 : 0 < ρ := by linarith
  have hM₀ : 0 < M₀ := by positivity
  set D := C1 * M₀ ^ (1 - β1) * K ^ β1 + C2 * M₀ ^ (1 - β2) * K ^ β2 with hDd
  have hD : 0 ≤ D := by positivity
  set s0 := k * (a * m)
  have hs0 : 0 < s0 := by positivity
  refine ⟨(1 + 1 / s0) * D, min β1 β2, lt_min hβ1 hβ2, ?_⟩
  intro σ A Bf t Ar Br ε hε0 hε1 hσ hA hBf hb hr hH u hu
  have hsub := nbhd_sub (a := a) hρ
  set Pp : ℂ → ℂ := fun z => Complex.cos (k * σ z) * A z + Complex.sin (k * σ z) * Bf z
  set Pm : ℂ → ℂ := fun z => Complex.cos (k * σ z) * A z - Complex.sin (k * σ z) * Bf z
  have hc : DifferentiableOn ℂ (fun z => Complex.cos (k * σ z)) (ball 0 ρ) := (hσ.const_mul _).ccos
  have hs : DifferentiableOn ℂ (fun z => Complex.sin (k * σ z)) (ball 0 ρ) := (hσ.const_mul _).csin
  have dPp : DifferentiableOn ℂ Pp (ball 0 ρ) := (hc.mul hA).add (hs.mul hBf)
  have dPm : DifferentiableOn ℂ Pm (ball 0 ρ) := (hc.mul hA).sub (hs.mul hBf)
  have hbd : ∀ z ∈ ball (0 : ℂ) ρ, ‖Pp z‖ ≤ M₀ ∧ ‖Pm z‖ ≤ M₀ := by
    intro z hz
    obtain ⟨b0, b1, b2⟩ := hb z hz
    have hkz : ‖(k : ℂ) * σ z‖ ≤ k * B * ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, mul_assoc]
      exact mul_le_mul_of_nonneg_left (b0.trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le
        hB.le)) hk.le
    have c1 : ‖Complex.cos (k * σ z)‖ ≤ Real.exp (k * B * ρ) := (norm_cos_le_exp _).trans (Real.exp_le_exp.mpr hkz)
    have c2 : ‖Complex.sin (k * σ z)‖ ≤ Real.exp (k * B * ρ) := (norm_sin_le_exp _).trans (Real.exp_le_exp.mpr hkz)
    have hE := (Real.exp_pos (k * B * ρ)).le
    have t1 : ‖Complex.cos (k * σ z) * A z‖ ≤ Real.exp (k * B * ρ) * Λ := by
      rw [norm_mul]; exact mul_le_mul c1 b1 (norm_nonneg _) hE
    have t2 : ‖Complex.sin (k * σ z) * Bf z‖ ≤ Real.exp (k * B * ρ) * Λ := by
      rw [norm_mul]; exact mul_le_mul c2 b2 (norm_nonneg _) hE
    constructor
    · exact (norm_add_le _ _).trans (by rw [hM₀d]; nlinarith)
    · exact (norm_sub_le _ _).trans (by rw [hM₀d]; nlinarith)
  -- values at real points
  have hval : ∀ v : ℝ, |v| < ρ →
      Pp v = ((Real.cos (k * (v * t v)) * Ar v + Real.sin (k * (v * t v)) * Br v : ℝ) : ℂ) ∧
      Pm v = ((Real.cos (k * (v * t v)) * Ar v - Real.sin (k * (v * t v)) * Br v : ℝ) : ℂ) := by
    intro v hv
    obtain ⟨-, e0, e1, e2⟩ := hr v hv
    show Complex.cos ((k : ℂ) * σ v) * A v + Complex.sin ((k : ℂ) * σ v) * Bf v = _ ∧
      Complex.cos ((k : ℂ) * σ v) * A v - Complex.sin ((k : ℂ) * σ v) * Bf v = _
    rw [e0, e1, e2]
    push_cast; constructor <;> ring
  have hpos : ∀ v ∈ Icc (3 * a) (7 * a / 2), ‖Pp (v : ℂ)‖ ≤ K * ε := by
    intro v hv
    have hv0 : 0 < v := by linarith [hv.1]
    have hvρ : |v| < ρ := by rw [abs_of_pos hv0]; linarith [hv.2]
    rw [(hval v hvρ).1, Complex.norm_real, Real.norm_eq_abs]
    have := hH v (by rw [abs_of_pos hv0]; exact hv.1) (by rw [abs_of_pos hv0]; exact hv.2)
    rwa [abs_of_pos hv0] at this
  have hneg : ∀ v ∈ Icc (-(7 * a / 2)) (-(3 * a)), ‖Pm (v : ℂ)‖ ≤ K * ε := by
    intro v hv
    have hv0 : v < 0 := by linarith [hv.2]
    have hvρ : |v| < ρ := by rw [abs_of_neg hv0]; linarith [hv.1]
    rw [(hval v hvρ).2, Complex.norm_real, Real.norm_eq_abs]
    have := hH v (by rw [abs_of_neg hv0]; linarith [hv.2]) (by rw [abs_of_neg hv0]; linarith [hv.1])
    have e : v * t v = -(|v| * t v) := by rw [abs_of_neg hv0]; ring
    rw [e, mul_neg, Real.cos_neg, Real.sin_neg]
    rwa [show Real.cos (k * (|v| * t v)) * Ar v - -Real.sin (k * (|v| * t v)) * Br v =
      Real.cos (k * (|v| * t v)) * Ar v + Real.sin (k * (|v| * t v)) * Br v by ring]
  have hS := hst Pp Pm M₀ (K * ε) (dPp.mono hsub) (dPm.mono hsub) (fun z hz => hbd z (hsub hz)) hpos hneg u
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hSD : ‖Pp (u : ℂ)‖ + ‖Pm (u : ℂ)‖ ≤ D * ε ^ min β1 β2 := by
    refine hS.trans ?_
    have f1 : ∀ {Ci βi : ℝ}, 0 < Ci → 0 < βi → min β1 β2 ≤ βi →
        Ci * M₀ ^ (1 - βi) * (K * ε) ^ βi ≤ Ci * M₀ ^ (1 - βi) * K ^ βi * ε ^ min β1 β2 := by
      intro Ci βi hCi hβi hle
      rw [Real.mul_rpow hK hε0, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge' hε0 hε1 (lt_min hβ1 hβ2).le hle) (by positivity)
    rw [hDd, add_mul]
    exact add_le_add (f1 hC1 hβ1 (min_le_left _ _)) (f1 hC2 hβ2 (min_le_right _ _))
  -- separation
  have hu0 : 0 < u := ha.trans_le hu.1
  have huρ : |u| < ρ := by rw [abs_of_pos hu0]; linarith [hu.2]
  obtain ⟨ht, e0, -, -⟩ := hr u huρ
  have hrp : 0 < u * t u := mul_pos hu0 (hm.trans_le ht)
  have hrB : u * t u ≤ B * (2 * a) := by
    have hu' : (u : ℂ) ∈ ball (0 : ℂ) ρ := by rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    have h2 := (hb u hu').1
    rw [e0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hu0] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hu.2 hB.le)
  obtain ⟨v1, v2⟩ := hval u huρ
  rw [v1, v2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hSD
  set x := k * (u * t u)
  have hx0 : 0 < x := mul_pos hk hrp
  have hx1 : x ≤ 1 := (mul_le_mul_of_nonneg_left hrB hk.le).trans hkB
  have hxs : s0 ≤ x := mul_le_mul_of_nonneg_left (mul_le_mul hu.1 ht hm.le hu0.le) hk.le
  have hcos : 1 / 2 ≤ Real.cos x := by
    have h := Real.one_sub_sq_div_two_le_cos (x := x); nlinarith
  have hsin : x / 2 ≤ Real.sin x := by
    have h := Real.sin_gt_sub_cube hx0
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have hx3 : x ^ 3 ≤ x := by nlinarith [mul_le_mul_of_nonneg_left hx2 hx0.le]
    linarith
  set Sε := D * ε ^ min β1 β2 with hSd
  have hS0 : 0 ≤ Sε := by positivity
  have hA : |Ar u| ≤ Sε := by
    have h1 : |2 * Real.cos x * Ar u| ≤ Sε := by
      have := abs_add_le (Real.cos x * Ar u + Real.sin x * Br u) (Real.cos x * Ar u - Real.sin x * Br u)
      rw [show Real.cos x * Ar u + Real.sin x * Br u + (Real.cos x * Ar u - Real.sin x * Br u) =
        2 * Real.cos x * Ar u by ring] at this
      linarith
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.cos x)] at h1
    nlinarith [abs_nonneg (Ar u)]
  have hBr : |Br u| ≤ Sε / s0 := by
    have h1 : |2 * Real.sin x * Br u| ≤ Sε := by
      have := abs_add_le (Real.cos x * Ar u + Real.sin x * Br u) (-(Real.cos x * Ar u - Real.sin x * Br u))
      rw [abs_neg, show Real.cos x * Ar u + Real.sin x * Br u + -(Real.cos x * Ar u - Real.sin x * Br u) =
        2 * Real.sin x * Br u by ring] at this
      linarith
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.sin x)] at h1
    rw [le_div_iff₀ hs0]
    nlinarith [abs_nonneg (Br u)]
  calc |Ar u| + |Br u| ≤ Sε + Sε / s0 := add_le_add hA hBr
    _ = (1 + 1 / s0) * Sε := by ring
    _ = _ := by rw [hSd]; ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.mline
