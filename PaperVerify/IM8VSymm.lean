import PaperVerify.IM8Pairing

/-!
# The integral operator of a symmetric kernel is symmetric with respect to `B`

`k(x,z) = k(z,x)` ⇒ `B(Vu, v) = B(u, Vv)`. Both sides equal `∫∫ k(x,z) u(z) v(x)` (Fubini;
integrability by Cauchy–Schwarz for the product measure: `∫∫|k||u(z)||v(x)| ≤ ‖k‖_{L²}‖u‖‖v‖`).
-/

open MeasureTheory ENNReal

namespace PaperVerify.IM8

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] {k : α × α → ℂ}

theorem integrable_kuv (hk : StronglyMeasurable k)
    (hK : ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) ≠ ∞) (u v : Lp ℂ 2 μ) :
    Integrable (fun p : α × α => k p * u p.2 * v p.1) (μ.prod μ) := by
  have hu : AEStronglyMeasurable (fun p : α × α => u p.2) (μ.prod μ) :=
    (Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hv : AEStronglyMeasurable (fun p : α × α => v p.1) (μ.prod μ) :=
    (Lp.aestronglyMeasurable v).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  refine ⟨(hk.aestronglyMeasurable.mul hu).mul hv, ?_⟩
  show ∫⁻ p, ‖k p * u p.2 * v p.1‖ₑ ∂(μ.prod μ) < ∞
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.prod μ) Real.HolderConjugate.two_two
    hk.aestronglyMeasurable.enorm (hu.mul hv).enorm
  have e : (fun p : α × α => ‖k p * u p.2 * v p.1‖ₑ) =
      (fun p => ‖k p‖ₑ) * fun p => ‖u p.2 * v p.1‖ₑ := by
    funext p; simp [eNorm_mul, mul_assoc]
  rw [e]
  refine lt_of_le_of_lt h2 (ENNReal.mul_lt_top ?_ ?_)
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hK
  · refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    have e2 : (fun p : α × α => ‖u p.2 * v p.1‖ₑ ^ (2 : ℝ)) =
        fun p => ‖v p.1‖ₑ ^ (2 : ℝ) * ‖u p.2‖ₑ ^ (2 : ℝ) := by
      funext p; rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_comm]
    simp only [Pi.mul_apply]
    rw [e2, lintegral_prod_mul ((Lp.aestronglyMeasurable v).enorm.pow_const _)
      ((Lp.aestronglyMeasurable u).enorm.pow_const _)]
    exact ENNReal.mul_ne_top (lint_f2 μ v) (lint_f2 μ u)

/-- **`V` is symmetric with respect to `B`** (symmetric kernel). -/
theorem Vop_pair_symm (hk : StronglyMeasurable k)
    (hK : ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) ≠ ∞) (hsym : ∀ x z, k (x, z) = k (z, x))
    (u v : Lp ℂ 2 μ) :
    pair μ (Vop μ hk hK u) v = pair μ u (Vop μ hk hK v) := by
  have hI := integrable_kuv μ hk hK u v
  rw [pair_apply, pair_apply]
  have hL : ∫ x, (Vop μ hk hK u) x * v x ∂μ = ∫ p, k p * u p.2 * v p.1 ∂(μ.prod μ) := by
    rw [integral_prod _ hI]
    refine integral_congr_ae ?_
    filter_upwards [Vop_apply_ae μ hk hK u] with x hx
    rw [hx]
    simp only [Vfun]
    rw [← integral_mul_const]
  have hR : ∫ z, u z * (Vop μ hk hK v) z ∂μ = ∫ p, k p * u p.2 * v p.1 ∂(μ.prod μ) := by
    rw [integral_prod_symm _ hI]
    refine integral_congr_ae ?_
    filter_upwards [Vop_apply_ae μ hk hK v] with z hz
    rw [hz]
    simp only [Vfun]
    rw [← integral_const_mul]
    congr 1; funext x; rw [hsym]; ring
  rw [hL, hR]

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Vop_pair_symm
