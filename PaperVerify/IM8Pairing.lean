import PaperVerify.IM8IntOp3

/-!
# The symmetric bilinear pairing `B(u,v) = ∫ u v` on `L²(μ)` and bounded multiplication operators

* `pair μ : L² →L L² →L ℂ`, `‖B(u,v)‖ ≤ ‖u‖‖v‖`, `pair_symm`;
* `mulOp μ g`: the multiplication operator of a bounded strongly measurable `g`, `‖g·‖ ≤ C`; `mulOp_pair`:
  multiplication operators are `B`-symmetric; `mulOp_sub_le`: `|g − g'| ≤ ε ⇒ ‖(M_g − M_{g'})u‖ ≤ ε‖u‖`.
-/

open MeasureTheory ENNReal

namespace PaperVerify.IM8

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]

theorem integrable_mul_L2 (u v : Lp ℂ 2 μ) : Integrable (fun x => u x * v x) μ := by
  refine ⟨(Lp.aestronglyMeasurable u).mul (Lp.aestronglyMeasurable v), ?_⟩
  show ∫⁻ x, ‖u x * v x‖ₑ ∂μ < ∞
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (Lp.aestronglyMeasurable u).enorm (Lp.aestronglyMeasurable v).enorm
  have e : (fun x => ‖u x * v x‖ₑ) = (fun x => ‖u x‖ₑ) * fun x => ‖v x‖ₑ := by
    funext x; simp [eNorm_mul]
  rw [e]
  refine lt_of_le_of_lt h2 (ENNReal.mul_lt_top ?_ ?_)
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lint_f2 μ u)
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lint_f2 μ v)

theorem norm_pair_le (u v : Lp ℂ 2 μ) : ‖∫ x, u x * v x ∂μ‖ ≤ ‖u‖ * ‖v‖ := by
  have h1 : ‖∫ x, u x * v x ∂μ‖ₑ ≤ eLpNorm u 2 μ * eLpNorm v 2 μ := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (Lp.aestronglyMeasurable u).enorm (Lp.aestronglyMeasurable v).enorm
    rw [eLpNorm_two μ _ (Lp.aestronglyMeasurable u), eLpNorm_two μ _ (Lp.aestronglyMeasurable v)]
    calc ∫⁻ x, ‖u x * v x‖ₑ ∂μ = ∫⁻ x, ((fun x => ‖u x‖ₑ) * fun x => ‖v x‖ₑ) x ∂μ := by
          congr 1; funext x; simp [eNorm_mul]
      _ ≤ _ := by simpa using h2
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul, ← toReal_eNorm]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u) (Lp.eLpNorm_ne_top v)) h1

/-- The bilinear pairing (as a linear map). -/
noncomputable def pairL : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun u v => ∫ x, u x * v x ∂μ)
    (fun u1 u2 v => by
      rw [← integral_add (integrable_mul_L2 μ u1 v) (integrable_mul_L2 μ u2 v)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add u1 u2] with x hx
      rw [hx, Pi.add_apply, add_mul])
    (fun c u v => by
      rw [smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c u] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc])
    (fun u v1 v2 => by
      rw [← integral_add (integrable_mul_L2 μ u v1) (integrable_mul_L2 μ u v2)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add v1 v2] with x hx
      rw [hx, Pi.add_apply, mul_add])
    (fun c u v => by
      rw [smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c v] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]; ring)

/-- The symmetric bilinear pairing `B(u,v) = ∫ u v`. -/
noncomputable def pair : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂ (pairL μ) 1 (fun u v => by
    show ‖∫ x, u x * v x ∂μ‖ ≤ 1 * ‖u‖ * ‖v‖
    rw [one_mul]; exact norm_pair_le μ u v)

theorem pair_apply (u v : Lp ℂ 2 μ) : pair μ u v = ∫ x, u x * v x ∂μ := rfl

theorem pair_symm (u v : Lp ℂ 2 μ) : pair μ u v = pair μ v u := by
  rw [pair_apply, pair_apply]; congr 1; funext x; ring

section Mul

variable {g : α → ℂ} (hg : StronglyMeasurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C)

include hg hC in
theorem memLp_mul (u : Lp ℂ 2 μ) : MemLp (fun x => g x * u x) 2 μ :=
  (Lp.memLp u).of_le_mul (c := C) (hg.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
    (ae_of_all _ fun x => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

/-- The multiplication operator (as a linear map). -/
noncomputable def mulOpL : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun u := (memLp_mul μ hg hC u).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add u v] with x hx
    rw [hx, Pi.add_apply, Pi.add_apply, mul_add]
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul c u] with x hx
    rw [hx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring

theorem mulOpL_norm_le (u : Lp ℂ 2 μ) : ‖mulOpL μ hg hC u‖ ≤ C * ‖u‖ := by
  show ‖(memLp_mul μ hg hC u).toLp _‖ ≤ _
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_mul μ hg hC u)] with x hx
  rw [hx, norm_mul]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- The bounded multiplication operator `M_g`. -/
noncomputable def mulOp : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous (mulOpL μ hg hC) C (mulOpL_norm_le μ hg hC)

theorem mulOp_ae (u : Lp ℂ 2 μ) : (mulOp μ hg hC u : α → ℂ) =ᵐ[μ] fun x => g x * u x :=
  MemLp.coeFn_toLp (memLp_mul μ hg hC u)

theorem mulOp_pair (u v : Lp ℂ 2 μ) :
    pair μ (mulOp μ hg hC u) v = pair μ u (mulOp μ hg hC v) := by
  rw [pair_apply, pair_apply]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_ae μ hg hC u, mulOp_ae μ hg hC v] with x h1 h2
  rw [h1, h2]; ring

end Mul

theorem mulOp_sub_le {g g' : α → ℂ} (hg : StronglyMeasurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C)
    (hg' : StronglyMeasurable g') {C' : ℝ} (hC' : ∀ x, ‖g' x‖ ≤ C') {ε : ℝ}
    (hε : ∀ x, ‖g x - g' x‖ ≤ ε) (u : Lp ℂ 2 μ) :
    ‖mulOp μ hg hC u - mulOp μ hg' hC' u‖ ≤ ε * ‖u‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (mulOp μ hg hC u) (mulOp μ hg' hC' u), mulOp_ae μ hg hC u,
    mulOp_ae μ hg' hC' u] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, ← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (hε x) (norm_nonneg _)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.pair_symm
#print axioms PaperVerify.IM8.mulOp_pair
#print axioms PaperVerify.IM8.mulOp_sub_le
