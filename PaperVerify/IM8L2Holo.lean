import PaperVerify.IM8HoloRem2

/-!
# Pointwise holomorphic and uniformly bounded ⇒ `L²`-valued holomorphic

`μ` is a finite measure, `F : E → α → ℂ`, `U ⊆ E` is open; for every `y`, `F y` is strongly measurable; for
every `x`, `y ↦ F y x` is holomorphic on `U`; `|F y x| ≤ M` (`y ∈ U`). Then `y ↦ [F y] ∈ L²(μ)` is holomorphic
on `U` and `‖[F y]‖ ≤ μ(α)^{1/2} M`. The derivative is `h ↦ [x ↦ D_y F(·,x) h]`, and the remainder is
controlled uniformly by `multi_rem`.
-/

open MeasureTheory Metric Set Filter Topology Asymptotics

namespace PaperVerify.IM8

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

open Classical in
/-- `y ↦ [F y]` (set to 0 when `F y ∉ L²`). -/
noncomputable def L2lift (μ : Measure α) (F : E → α → ℂ) (y : E) : Lp ℂ 2 μ :=
  if h : MemLp (F y) 2 μ then h.toLp (F y) else 0

theorem L2lift_eq {F : E → α → ℂ} {y : E} (h : MemLp (F y) 2 μ) : L2lift μ F y = h.toLp (F y) :=
  dif_pos h

/-- The components of the derivative are measurable: pointwise limits of sequences of difference quotients. -/
theorem deriv_sm {F : E → α → ℂ} (hmeas : ∀ y, StronglyMeasurable (F y)) {y : E} {r : ℝ}
    (hr : 0 < r) (hd : ∀ x, DifferentiableOn ℂ (fun w => F w x) (ball y r)) (h : E) :
    StronglyMeasurable fun x => fderiv ℂ (fun w => F w x) y h := by
  set u : ℕ → ℂ := fun n => ((n : ℂ) + 1)⁻¹
  have hu0 : Tendsto u atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => ?_⟩
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      have e : ∀ n : ℕ, ‖u n‖ = 1 / ((n : ℝ) + 1) := by
        intro n
        simp only [u, norm_inv, one_div]
        congr 1
        have : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_natCast]; push_cast; ring
      simp_rw [e]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    · exact inv_ne_zero (Nat.cast_add_one_ne_zero n)
  clear_value u
  have hfm : ∀ n : ℕ, StronglyMeasurable ((u n)⁻¹ • (F (y + (0 + u n) • h) - F (y + (0 : ℂ) • h))) :=
    fun n => ((hmeas _).sub (hmeas _)).const_smul _
  have hlim : ∀ x, Tendsto (fun n : ℕ => ((u n)⁻¹ • (F (y + (0 + u n) • h) - F (y + (0 : ℂ) • h))) x)
      atTop (𝓝 (fderiv ℂ (fun w => F w x) y h)) := by
    intro x
    have := ((line_deriv hr (hd x) h).tendsto_slope_zero).comp hu0
    exact this
  exact stronglyMeasurable_of_tendsto atTop hfm (tendsto_pi_nhds.mpr hlim)

variable {F : E → α → ℂ} {U : Set E}

theorem memLp_of_U (hmeas : ∀ y, StronglyMeasurable (F y)) {M : ℝ}
    (hM : ∀ y ∈ U, ∀ x, ‖F y x‖ ≤ M) {y : E} (hy : y ∈ U) : MemLp (F y) 2 μ :=
  MemLp.of_bound (hmeas y).aestronglyMeasurable M (ae_of_all _ (hM y hy))

theorem L2lift_norm_le (hmeas : ∀ y, StronglyMeasurable (F y)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y ∈ U, ∀ x, ‖F y x‖ ≤ M) {y : E} (hy : y ∈ U) :
    ‖L2lift μ F y‖ ≤ (measureUnivNNReal μ : ℝ) ^ ((2 : ENNReal).toReal)⁻¹ * M := by
  have hm := memLp_of_U (μ := μ) hmeas hM hy
  rw [L2lift_eq hm]
  refine Lp.norm_le_of_ae_bound hM0 ?_
  filter_upwards [MemLp.coeFn_toLp hm] with x hx
  rw [hx]; exact hM y hy x

/-- **Pointwise holomorphic ⇒ `L²`-valued holomorphic**. -/
theorem L2lift_differentiableOn (hU : IsOpen U) (hmeas : ∀ y, StronglyMeasurable (F y))
    (hd : ∀ x, DifferentiableOn ℂ (fun y => F y x) U) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y ∈ U, ∀ x, ‖F y x‖ ≤ M) : DifferentiableOn ℂ (L2lift μ F) U := by
  intro y hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU y hy
  have hdb : ∀ x, DifferentiableOn ℂ (fun w => F w x) (ball y r) := fun x => (hd x).mono hball
  have hMb : ∀ x, ∀ w ∈ ball y r, ‖F w x‖ ≤ M := fun x w hw => hM w (hball hw) x
  set D : α → E →L[ℂ] ℂ := fun x => fderiv ℂ (fun w => F w x) y
  have hDb : ∀ x h, ‖D x h‖ ≤ 2 * M / r * ‖h‖ := fun x h => fderiv_bound hr (hdb x) (hMb x) h
  have hDm : ∀ h, MemLp (fun x => D x h) 2 μ := fun h =>
    MemLp.of_bound (deriv_sm hmeas hr hdb h).aestronglyMeasurable _ (ae_of_all _ fun x => hDb x h)
  set K : ℝ := (measureUnivNNReal μ : ℝ) ^ ((2 : ENNReal).toReal)⁻¹
  have hK0 : 0 ≤ K := by positivity
  let ψL : E →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun h => (hDm h).toLp _
      map_add' := fun h1 h2 => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => by simp [map_add])
      map_smul' := fun c h => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => by simp [map_smul]) }
  have hψb : ∀ h, ‖ψL h‖ ≤ K * (2 * M / r) * ‖h‖ := by
    intro h
    show ‖(hDm h).toLp _‖ ≤ _
    rw [mul_assoc]
    refine Lp.norm_le_of_ae_bound (by positivity) ?_
    filter_upwards [MemLp.coeFn_toLp (hDm h)] with x hx
    rw [hx]; exact hDb x h
  let ψ : E →L[ℂ] Lp ℂ 2 μ := LinearMap.mkContinuous ψL _ hψb
  refine (HasFDerivAt.differentiableAt (f' := ψ) ?_).differentiableWithinAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine IsBigO.trans_isLittleO (g := fun h : E => ‖h‖ ^ 2) ?_ (isLittleO_norm_pow_id one_lt_two)
  refine IsBigO.of_bound (K * (4 * M / r ^ 2)) ?_
  filter_upwards [ball_mem_nhds (0 : E) hr] with h hh
  rw [mem_ball, dist_zero_right] at hh
  have hyh : y + h ∈ U := hball (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hh)
  have m1 := memLp_of_U (μ := μ) hmeas hM hyh
  have m0 := memLp_of_U (μ := μ) hmeas hM hy
  rw [L2lift_eq m1, L2lift_eq m0, norm_pow, norm_norm, mul_assoc]
  refine Lp.norm_le_of_ae_bound (by positivity) ?_
  have hψ : (ψ h : α → ℂ) = (hDm h).toLp _ := rfl
  filter_upwards [Lp.coeFn_sub (m1.toLp _ - m0.toLp _) (ψ h), Lp.coeFn_sub (m1.toLp _) (m0.toLp _),
    MemLp.coeFn_toLp m1, MemLp.coeFn_toLp m0, MemLp.coeFn_toLp (hDm h)] with x e1 e2 e3 e4 e5
  rw [e1, Pi.sub_apply, e2, Pi.sub_apply, e3, e4, hψ, e5]
  exact multi_rem hr (hdb x) (hMb x) hh

end PaperVerify.IM8

#print axioms PaperVerify.IM8.L2lift_differentiableOn
#print axioms PaperVerify.IM8.L2lift_norm_le
