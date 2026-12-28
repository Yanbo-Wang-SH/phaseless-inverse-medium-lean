import PaperVerify.IM8Interp
import PaperVerify.IM8E3

/-!
# Basic definitions (modelling conventions)

* `E3 = EuclideanSpace ℝ (Fin 3)`.
* The square of the `H^t` norm is `hsNormSq t f = ∫⁻ (1 + 4π²|η|²)^t |𝓕f(η)|² dη`, `f ∈ L²(ℝ³; ℂ)`,
  where `𝓕` is Mathlib's Fourier transform on `L²` (`e^{−2πi x·η}`, an isometry). After the substitution `ξ = 2πη`
  it is exactly `‖(1+|ξ|²)^{t/2} v̂(ξ)‖²_{L²_ξ}` as in the paper (which uses the unitary Fourier transform with
  `e^{−i x·ξ}`), so it is **equal** to the norm in the paper, not merely equivalent. Mathlib's
  `BesselPotentialSpace` uses the weight `(1 + |η|²)^{t/2}`, which differs from this one by a bounded factor
  `(2π)^t`.
* The class `𝒦` (`classK`): `q` real-valued, support contained in `K*`, `‖q‖²_{H^s} ≤ M²` (in the almost
  everywhere sense).

Proved here: `hsNormSq_mono` (monotone in `t`), `hsNormSq_interp`
(`‖·‖²_{H^t} ≤ (‖·‖²_{H^0})^{1−t/s}(‖·‖²_{H^s})^{t/s}`, used at the end of th:upper), `hsNormSq_mid` (used in
lem:size and in Step 3 of th:sample).
-/

open MeasureTheory FourierTransform
open scoped ENNReal

namespace PaperVerify.IM8

/-- The weight `1 + 4π²|η|²` (with values in `ℝ≥0∞`). -/
noncomputable def sobWeight (η : E3) : ℝ≥0∞ := ENNReal.ofReal (1 + 4 * Real.pi ^ 2 * ‖η‖ ^ 2)

/-- `‖f‖²_{H^t}` (same normalization as in the paper). -/
noncomputable def hsNormSq (t : ℝ) (f : Lp ℂ 2 (volume : Measure E3)) : ℝ≥0∞ :=
  ∫⁻ η, sobWeight η ^ t * ‖(𝓕 f : Lp ℂ 2 (volume : Measure E3)) η‖ₑ ^ (2 : ℝ)

/-- The class `𝒦`. -/
def classK (Kstar : Set E3) (s M : ℝ) : Set (Lp ℂ 2 (volume : Measure E3)) :=
  {q | (∀ᵐ x ∂volume, ((q : E3 → ℂ) x).im = 0) ∧
    (∀ᵐ x ∂volume, x ∉ Kstar → (q : E3 → ℂ) x = 0) ∧
    hsNormSq s q ≤ ENNReal.ofReal (M ^ 2)}

lemma one_le_sobWeight (η : E3) : 1 ≤ sobWeight η := by
  unfold sobWeight
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ‖η‖, Real.pi_pos])

lemma measurable_sobWeight : Measurable sobWeight := by
  unfold sobWeight
  exact ENNReal.measurable_ofReal.comp (by fun_prop)

lemma aemeasurable_fourierSq (f : Lp ℂ 2 (volume : Measure E3)) :
    AEMeasurable (fun η => ‖(𝓕 f : Lp ℂ 2 (volume : Measure E3)) η‖ₑ ^ (2 : ℝ)) volume :=
  ((Lp.aestronglyMeasurable _).eNorm).pow_const _

/-- Monotone in `t`. -/
theorem hsNormSq_mono {t t' : ℝ} (h : t ≤ t') (f : Lp ℂ 2 (volume : Measure E3)) :
    hsNormSq t f ≤ hsNormSq t' f := by
  unfold hsNormSq
  refine lintegral_mono fun η => ?_
  gcongr
  exact one_le_sobWeight η

/-- **Interpolation** (end of th:upper). -/
theorem hsNormSq_interp (f : Lp ℂ 2 (volume : Measure E3)) {t s : ℝ} (ht : 0 < t) (hts : t < s) :
    hsNormSq t f ≤ hsNormSq 0 f ^ (1 - t / s) * hsNormSq s f ^ (t / s) := by
  have h := interp_Ht volume measurable_sobWeight.aemeasurable (aemeasurable_fourierSq f) ht hts
  unfold hsNormSq
  simpa only [ENNReal.rpow_zero, one_mul] using h

/-- **Interpolation** (lem:size, Step 3 of th:sample). -/
theorem hsNormSq_mid (f : Lp ℂ 2 (volume : Measure E3)) {t s : ℝ} (ht : 0 ≤ t) (hts : t < s) :
    hsNormSq s f ≤ hsNormSq t f ^ (s / (2 * s - t)) *
      hsNormSq (2 * s) f ^ ((s - t) / (2 * s - t)) :=
  interp_Hs_mid volume measurable_sobWeight.aemeasurable (aemeasurable_fourierSq f) ht hts

end PaperVerify.IM8

#print axioms PaperVerify.IM8.hsNormSq_mono
#print axioms PaperVerify.IM8.hsNormSq_interp
#print axioms PaperVerify.IM8.hsNormSq_mid
