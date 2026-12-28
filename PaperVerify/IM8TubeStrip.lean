import Mathlib

/-!
# Tubular neighborhood ⇒ strip along a great circle

The paper uses in several places that column combinations extend holomorphically along great circles to a strip of
fixed width (lem:trace, Step 1; th:phase; lem:rotation). This is reduced here to being holomorphic and bounded in a
complex tubular neighborhood of the real great circle:
* `cos_dev`, `sin_dev`: `|cos θ − cos(Re θ)|, |sin θ − sin(Re θ)| ≤ e^{|Im θ|} − 1`;
* `gc a b r θ = r(cos θ·a + sin θ·b) ∈ ℂ³` (`a, b` real), `gc_dev`:
  `‖gc θ − gc(Re θ)‖ ≤ |r|(‖a‖+‖b‖)(e^{|Im θ|} − 1)`; `gc_differentiable`: `gc` is entire;
* **`tube_to_strip`**: `F` complex differentiable with `‖F‖ ≤ M` on `{z : ∃ x ∈ ℝ, ‖z − gc x‖ < d}` and
  `|r|(‖a‖+‖b‖)(e^δ − 1) < d` ⇒ `θ ↦ F(gc θ)` is complex differentiable and `≤ M` on the strip `|Im θ| ≤ δ`.
(`ℂ³` carries the sup norm.)
-/

open Complex

namespace PaperVerify.IM8

theorem dev_core (x y : ℝ) :
    Real.cosh y - 1 + |Real.sinh y| = Real.exp |y| - 1 := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
    have := Real.cosh_add_sinh y; linarith
  · rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h)]
    have := Real.cosh_add_sinh (-y); rw [Real.cosh_neg, Real.sinh_neg] at this; linarith

theorem cos_dev (θ : ℂ) : ‖Complex.cos θ - Complex.cos θ.re‖ ≤ Real.exp |θ.im| - 1 := by
  set x := θ.re; set y := θ.im
  have h : Complex.cos θ = Complex.cos x * Complex.cosh y - Complex.sin x * Complex.sinh y * I := by
    rw [← Complex.cos_add_mul_I]; congr 1; exact (Complex.re_add_im θ).symm
  rw [h, show Complex.cos x * Complex.cosh y - Complex.sin x * Complex.sinh y * I - Complex.cos x =
      Complex.cos x * (Complex.cosh y - 1) - Complex.sin x * Complex.sinh y * I by ring]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  have hc1 : 1 ≤ Real.cosh y := Real.one_le_cosh y
  calc ‖(Real.cos x : ℂ) * ((Real.cosh y : ℂ) - 1) - (Real.sin x : ℂ) * (Real.sinh y : ℂ) * I‖
      ≤ ‖(Real.cos x : ℂ) * ((Real.cosh y : ℂ) - 1)‖ + ‖(Real.sin x : ℂ) * (Real.sinh y : ℂ) * I‖ :=
        norm_sub_le _ _
    _ = |Real.cos x| * (Real.cosh y - 1) + |Real.sin x| * |Real.sinh y| := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (show (0:ℝ) ≤ Real.cosh y - 1 by linarith)]
    _ ≤ 1 * (Real.cosh y - 1) + 1 * |Real.sinh y| := by
        have h1 := Real.abs_cos_le_one x; have h2 := Real.abs_sin_le_one x
        have h3 : (0:ℝ) ≤ Real.cosh y - 1 := by linarith
        nlinarith [mul_le_mul_of_nonneg_right h1 h3,
          mul_le_mul_of_nonneg_right h2 (abs_nonneg (Real.sinh y))]
    _ = Real.exp |y| - 1 := by rw [one_mul, one_mul]; exact dev_core x y

theorem sin_dev (θ : ℂ) : ‖Complex.sin θ - Complex.sin θ.re‖ ≤ Real.exp |θ.im| - 1 := by
  set x := θ.re; set y := θ.im
  have h : Complex.sin θ = Complex.sin x * Complex.cosh y + Complex.cos x * Complex.sinh y * I := by
    rw [← Complex.sin_add_mul_I]; congr 1; exact (Complex.re_add_im θ).symm
  rw [h, show Complex.sin x * Complex.cosh y + Complex.cos x * Complex.sinh y * I - Complex.sin x =
      Complex.sin x * (Complex.cosh y - 1) + Complex.cos x * Complex.sinh y * I by ring]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  have hc1 : 1 ≤ Real.cosh y := Real.one_le_cosh y
  calc ‖(Real.sin x : ℂ) * ((Real.cosh y : ℂ) - 1) + (Real.cos x : ℂ) * (Real.sinh y : ℂ) * I‖
      ≤ ‖(Real.sin x : ℂ) * ((Real.cosh y : ℂ) - 1)‖ + ‖(Real.cos x : ℂ) * (Real.sinh y : ℂ) * I‖ :=
        norm_add_le _ _
    _ = |Real.sin x| * (Real.cosh y - 1) + |Real.cos x| * |Real.sinh y| := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (show (0:ℝ) ≤ Real.cosh y - 1 by linarith)]
    _ ≤ 1 * (Real.cosh y - 1) + 1 * |Real.sinh y| := by
        have h1 := Real.abs_cos_le_one x; have h2 := Real.abs_sin_le_one x
        have h3 : (0:ℝ) ≤ Real.cosh y - 1 := by linarith
        nlinarith [mul_le_mul_of_nonneg_right h2 h3,
          mul_le_mul_of_nonneg_right h1 (abs_nonneg (Real.sinh y))]
    _ = Real.exp |y| - 1 := by rw [one_mul, one_mul]; exact dev_core x y

/-- The great circle `θ ↦ r(cos θ·a + sin θ·b)`. -/
noncomputable def gc (a b : Fin 3 → ℝ) (r : ℝ) (θ : ℂ) : Fin 3 → ℂ :=
  fun i => (r : ℂ) * (Complex.cos θ * a i + Complex.sin θ * b i)

theorem gc_differentiable (a b : Fin 3 → ℝ) (r : ℝ) : Differentiable ℂ (gc a b r) := by
  intro θ
  rw [differentiableAt_pi]
  intro i
  unfold gc
  fun_prop

theorem gc_dev (a b : Fin 3 → ℝ) (r : ℝ) (θ : ℂ) :
    ‖gc a b r θ - gc a b r θ.re‖ ≤ |r| * (‖a‖ + ‖b‖) * (Real.exp |θ.im| - 1) := by
  have he : 0 ≤ Real.exp |θ.im| - 1 := by
    have := Real.add_one_le_exp |θ.im|; linarith [abs_nonneg θ.im]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  simp only [gc, Pi.sub_apply]
  have ha : |a i| ≤ ‖a‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm a i
  have hb : |b i| ≤ ‖b‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm b i
  have e : (r : ℂ) * (Complex.cos θ * a i + Complex.sin θ * b i) -
      (r : ℂ) * (Complex.cos θ.re * a i + Complex.sin θ.re * b i) =
      (r : ℂ) * ((Complex.cos θ - Complex.cos θ.re) * a i + (Complex.sin θ - Complex.sin θ.re) * b i) := by
    ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have key : ‖(Complex.cos θ - Complex.cos θ.re) * a i + (Complex.sin θ - Complex.sin θ.re) * b i‖
      ≤ (‖a‖ + ‖b‖) * (Real.exp |θ.im| - 1) := by
    calc ‖(Complex.cos θ - Complex.cos θ.re) * a i + (Complex.sin θ - Complex.sin θ.re) * b i‖
        ≤ ‖Complex.cos θ - Complex.cos θ.re‖ * |a i| + ‖Complex.sin θ - Complex.sin θ.re‖ * |b i| := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs]
      _ ≤ (Real.exp |θ.im| - 1) * ‖a‖ + (Real.exp |θ.im| - 1) * ‖b‖ :=
          add_le_add (mul_le_mul (cos_dev θ) ha (abs_nonneg _) he)
            (mul_le_mul (sin_dev θ) hb (abs_nonneg _) he)
      _ = (‖a‖ + ‖b‖) * (Real.exp |θ.im| - 1) := by ring
  calc |r| * ‖(Complex.cos θ - Complex.cos θ.re) * a i + (Complex.sin θ - Complex.sin θ.re) * b i‖
      ≤ |r| * ((‖a‖ + ‖b‖) * (Real.exp |θ.im| - 1)) := mul_le_mul_of_nonneg_left key (abs_nonneg r)
    _ = |r| * (‖a‖ + ‖b‖) * (Real.exp |θ.im| - 1) := by ring

/-- **Tubular neighborhood ⇒ strip**. -/
theorem tube_to_strip (a b : Fin 3 → ℝ) (r : ℝ) {F : (Fin 3 → ℂ) → ℂ} {d M δ : ℝ}
    (hF : ∀ z, (∃ x : ℝ, ‖z - gc a b r x‖ < d) → DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ M)
    (hδ : |r| * (‖a‖ + ‖b‖) * (Real.exp δ - 1) < d) {θ : ℂ} (hθ : |θ.im| ≤ δ) :
    DifferentiableAt ℂ (fun θ => F (gc a b r θ)) θ ∧ ‖F (gc a b r θ)‖ ≤ M := by
  have hin : ∃ x : ℝ, ‖gc a b r θ - gc a b r x‖ < d := by
    refine ⟨θ.re, lt_of_le_of_lt (gc_dev a b r θ) (lt_of_le_of_lt ?_ hδ)⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [Real.exp_le_exp.mpr hθ]
  obtain ⟨hd, hb⟩ := hF _ hin
  exact ⟨hd.comp θ (gc_differentiable a b r θ), hb⟩

end PaperVerify.IM8

#print axioms PaperVerify.IM8.gc_dev
#print axioms PaperVerify.IM8.tube_to_strip
