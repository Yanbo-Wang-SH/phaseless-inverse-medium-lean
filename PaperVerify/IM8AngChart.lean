import PaperVerify.IM8TubeStrip

/-!
# Angular coordinates on the complex sphere (steerlem, step 3: two successive rotations about
perpendicular tangent axes give analytic coordinates on the complex unit sphere)

`φ(α,β) = r[cos β(cos α·u + sin α·v) + sin β·w] ∈ ℂ³` (`u, v, w` real), an entire function.
* `cos_abs_le`, `sin_abs_le`: `|cos θ|, |sin θ| ≤ e^{|Im θ|}`;
* `prod_dev`: the deviation of a product of two factors is `≤ e^{|y₁|+|y₂|} − 1`;
* `ang_dev`: `‖φ(α,β) − φ(Re α, Re β)‖ ≤ |r|(‖u‖+‖v‖+‖w‖)(e^{|Im α|+|Im β|} − 1)`;
* **`tube_to_polydisk`**: if `F` is complex differentiable and `≤ M` in
  `{z : ∃ real (x₁,x₂), ‖z − φ(x₁,x₂)‖ < d}` and `|r|(‖u‖+‖v‖+‖w‖)(e^{2δ} − 1) < d`, then
  `(α,β) ↦ F(φ(α,β))` is complex differentiable and `≤ M` on `|Im α|, |Im β| ≤ δ`.
  In particular this contains the polydisk of radius `δ` about any point (with arbitrary real parts), i.e. the
  polydisk hypothesis of lem:trace and (eq:grid).
-/

open Complex

namespace PaperVerify.IM8

theorem cos_abs_le (θ : ℂ) : ‖Complex.cos θ‖ ≤ Real.exp |θ.im| := by
  have h := cos_dev θ
  have h0 : ‖Complex.cos (θ.re : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  calc ‖Complex.cos θ‖ ≤ ‖Complex.cos θ - Complex.cos θ.re‖ + ‖Complex.cos (θ.re : ℂ)‖ :=
        norm_le_norm_sub_add _ _
    _ ≤ Real.exp |θ.im| := by linarith

theorem sin_abs_le (θ : ℂ) : ‖Complex.sin θ‖ ≤ Real.exp |θ.im| := by
  have h := sin_dev θ
  have h0 : ‖Complex.sin (θ.re : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  calc ‖Complex.sin θ‖ ≤ ‖Complex.sin θ - Complex.sin θ.re‖ + ‖Complex.sin (θ.re : ℂ)‖ :=
        norm_le_norm_sub_add _ _
    _ ≤ Real.exp |θ.im| := by linarith

/-- If `|X − X₀| ≤ e^{s}−1`, `|Y − Y₀| ≤ e^{t}−1`, `|Y| ≤ e^t`, `|X₀| ≤ 1`, then `|YX − Y₀X₀| ≤ e^{s+t} − 1`. -/
theorem prod_dev {X X₀ Y Y₀ : ℂ} {s t : ℝ} (hX : ‖X - X₀‖ ≤ Real.exp s - 1)
    (hY : ‖Y - Y₀‖ ≤ Real.exp t - 1) (hYb : ‖Y‖ ≤ Real.exp t) (hX₀ : ‖X₀‖ ≤ 1) :
    ‖Y * X - Y₀ * X₀‖ ≤ Real.exp (s + t) - 1 := by
  have e : Y * X - Y₀ * X₀ = Y * (X - X₀) + (Y - Y₀) * X₀ := by ring
  rw [e, Real.exp_add]
  have hs : 0 ≤ Real.exp s - 1 := (norm_nonneg _).trans hX
  calc ‖Y * (X - X₀) + (Y - Y₀) * X₀‖ ≤ ‖Y‖ * ‖X - X₀‖ + ‖Y - Y₀‖ * ‖X₀‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    _ ≤ Real.exp t * (Real.exp s - 1) + (Real.exp t - 1) * 1 :=
        add_le_add (mul_le_mul hYb hX (norm_nonneg _) (Real.exp_pos _).le)
          (mul_le_mul hY hX₀ (norm_nonneg _) ((norm_nonneg _).trans hY))
    _ = Real.exp s * Real.exp t - 1 := by ring

/-- Angular coordinates. -/
noncomputable def ang (u v w : Fin 3 → ℝ) (r : ℝ) (p : ℂ × ℂ) : Fin 3 → ℂ :=
  fun i => (r : ℂ) * (Complex.cos p.2 * (Complex.cos p.1 * u i + Complex.sin p.1 * v i) +
    Complex.sin p.2 * w i)

theorem ang_differentiable (u v w : Fin 3 → ℝ) (r : ℝ) : Differentiable ℂ (ang u v w r) := by
  intro p
  rw [differentiableAt_pi]
  intro i
  unfold ang
  fun_prop

theorem ang_dev (u v w : Fin 3 → ℝ) (r : ℝ) (p : ℂ × ℂ) :
    ‖ang u v w r p - ang u v w r ((p.1.re : ℂ), (p.2.re : ℂ))‖ ≤
      |r| * (‖u‖ + ‖v‖ + ‖w‖) * (Real.exp (|p.1.im| + |p.2.im|) - 1) := by
  set s := |p.1.im|; set t := |p.2.im|
  have hes : 0 ≤ Real.exp s - 1 := by have := Real.add_one_le_exp s; linarith [abs_nonneg p.1.im]
  have het : 0 ≤ Real.exp t - 1 := by have := Real.add_one_le_exp t; linarith [abs_nonneg p.2.im]
  have hest : Real.exp t - 1 ≤ Real.exp (s + t) - 1 := by
    have := Real.exp_le_exp.mpr (show t ≤ s + t by linarith [abs_nonneg p.1.im]); linarith
  have c1 := cos_dev p.1; have s1 := sin_dev p.1
  have c2 := cos_dev p.2; have s2 := sin_dev p.2
  have c2b := cos_abs_le p.2
  have hc0 : ‖Complex.cos ((p.1.re : ℝ) : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have hs0 : ‖Complex.sin ((p.1.re : ℝ) : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  have d1 := prod_dev c1 c2 c2b hc0
  have d2 := prod_dev s1 c2 c2b hs0
  have d3 : ‖Complex.sin p.2 - Complex.sin (p.2.re : ℂ)‖ ≤ Real.exp (s + t) - 1 := s2.trans hest
  have hE : 0 ≤ Real.exp (s + t) - 1 := het.trans hest
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  simp only [ang, Pi.sub_apply]
  have hu : |u i| ≤ ‖u‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm u i
  have hv : |v i| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v i
  have hw : |w i| ≤ ‖w‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm w i
  have e : (r : ℂ) * (Complex.cos p.2 * (Complex.cos p.1 * u i + Complex.sin p.1 * v i) +
        Complex.sin p.2 * w i) -
      (r : ℂ) * (Complex.cos (p.2.re : ℂ) * (Complex.cos (p.1.re : ℂ) * u i +
        Complex.sin (p.1.re : ℂ) * v i) + Complex.sin (p.2.re : ℂ) * w i) =
      (r : ℂ) * ((Complex.cos p.2 * Complex.cos p.1 - Complex.cos (p.2.re : ℂ) * Complex.cos (p.1.re : ℂ)) * u i +
        (Complex.cos p.2 * Complex.sin p.1 - Complex.cos (p.2.re : ℂ) * Complex.sin (p.1.re : ℂ)) * v i +
        (Complex.sin p.2 - Complex.sin (p.2.re : ℂ)) * w i) := by ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have key : ‖(Complex.cos p.2 * Complex.cos p.1 - Complex.cos (p.2.re : ℂ) * Complex.cos (p.1.re : ℂ)) * u i +
        (Complex.cos p.2 * Complex.sin p.1 - Complex.cos (p.2.re : ℂ) * Complex.sin (p.1.re : ℂ)) * v i +
        (Complex.sin p.2 - Complex.sin (p.2.re : ℂ)) * w i‖ ≤
      (‖u‖ + ‖v‖ + ‖w‖) * (Real.exp (s + t) - 1) := by
    refine (norm_add₃_le).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have := mul_le_mul d1 hu (abs_nonneg _) hE
    have := mul_le_mul d2 hv (abs_nonneg _) hE
    have := mul_le_mul d3 hw (abs_nonneg _) hE
    nlinarith
  calc |r| * _ ≤ |r| * ((‖u‖ + ‖v‖ + ‖w‖) * (Real.exp (s + t) - 1)) :=
        mul_le_mul_of_nonneg_left key (abs_nonneg r)
    _ = _ := by ring

/-- **Tubular neighbourhood ⇒ strip/polydisk in angular coordinates**. -/
theorem tube_to_polydisk (u v w : Fin 3 → ℝ) (r : ℝ) {F : (Fin 3 → ℂ) → ℂ} {d M δ : ℝ}
    (hF : ∀ z, (∃ x₁ x₂ : ℝ, ‖z - ang u v w r ((x₁ : ℂ), (x₂ : ℂ))‖ < d) →
      DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ M)
    (hδ : |r| * (‖u‖ + ‖v‖ + ‖w‖) * (Real.exp (2 * δ) - 1) < d) {p : ℂ × ℂ}
    (h1 : |p.1.im| ≤ δ) (h2 : |p.2.im| ≤ δ) :
    DifferentiableAt ℂ (fun p => F (ang u v w r p)) p ∧ ‖F (ang u v w r p)‖ ≤ M := by
  have hin : ∃ x₁ x₂ : ℝ, ‖ang u v w r p - ang u v w r ((x₁ : ℂ), (x₂ : ℂ))‖ < d := by
    refine ⟨p.1.re, p.2.re, lt_of_le_of_lt (ang_dev u v w r p) (lt_of_le_of_lt ?_ hδ)⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := Real.exp_le_exp.mpr (show |p.1.im| + |p.2.im| ≤ 2 * δ by linarith)
    linarith
  obtain ⟨hd, hb⟩ := hF _ hin
  exact ⟨hd.comp p (ang_differentiable u v w r p), hb⟩

end PaperVerify.IM8

#print axioms PaperVerify.IM8.ang_dev
#print axioms PaperVerify.IM8.tube_to_polydisk
