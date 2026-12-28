import PaperVerify.IM8Sample
import PaperVerify.IM8IntOp2

/-!
# The `L²` and integral Fourier transforms agree on admissible functions

* **`four_L2`**: `p` continuous and compactly supported ⇒ Mathlib's `L²` Fourier transform equals
  `∫p e^{−2πi⟨·,ξ⟩}` a.e.;
* `planch`: `∫|𝓕p|² = ∫|p|²`.
-/

open MeasureTheory SchwartzMap Set FourierTransform Filter
open scoped Real ENNReal RealInnerProductSpace ContDiff

namespace PaperVerify.IM8

variable {K : Set E3} {p : E3 → ℂ}

theorem Adm.memLp (hp : Adm K p) (hK : IsCompact K) : MemLp p 2 volume :=
  hp.cont.memLp_of_hasCompactSupport (HasCompactSupport.intro hK hp.supp)

theorem four_L2 (hp : Adm K p) (hK : IsCompact K) :
    ((𝓕 ((hp.memLp hK).toLp p) : Lp ℂ 2 (volume : Measure E3)) : E3 → ℂ) =ᵐ[volume] 𝓕 p := by
  set P := (hp.memLp hK).toLp p
  have hpi := hp.int hK
  have hFc : Continuous (𝓕 p) := fourier_cont_of_int hpi
  have hl1 : LocallyIntegrable ((𝓕 P : Lp ℂ 2 (volume : Measure E3)) : E3 → ℂ) volume :=
    (Lp.memLp _).locallyIntegrable (by norm_num)
  refine ae_eq_of_integral_contDiff_smul_eq hl1 hFc.locallyIntegrable fun g hg hgs => ?_
  have h1 : ContDiff ℝ ∞ fun x => ((g x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hg
  have h2 : HasCompactSupport fun x => ((g x : ℝ) : ℂ) :=
    hgs.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  set φ : 𝓢(E3, ℂ) := h2.toSchwartzMap h1
  have hφ : ∀ x, φ x = ((g x : ℝ) : ℂ) := fun x => rfl
  have e := congrArg (fun T : 𝓢'(E3, ℂ) => T φ) (Lp.fourier_toTemperedDistribution_eq P)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at e
  have e1 : ∫ x, g x • ((𝓕 P : Lp ℂ 2 (volume : Measure E3)) : E3 → ℂ) x =
      ∫ x, φ x • ((𝓕 P : Lp ℂ 2 (volume : Measure E3)) : E3 → ℂ) x :=
    integral_congr_ae (Eventually.of_forall fun x => by
      show g x • _ = φ x • _
      rw [hφ, Complex.real_smul, smul_eq_mul])
  rw [e1, ← e]
  have e2 : ∫ x, (𝓕 φ : 𝓢(E3, ℂ)) x • (P : E3 → ℂ) x = ∫ x, (𝓕 (φ : E3 → ℂ)) x * p x := by
    refine integral_congr_ae ?_
    filter_upwards [(hp.memLp hK).coeFn_toLp] with x hx
    rw [hx, SchwartzMap.fourier_coe, smul_eq_mul]
  rw [e2]
  have e3 := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := (volume : Measure E3))
    (ν := (volume : Measure E3)) (L := innerₗ E3) (e := Real.fourierChar) Real.continuous_fourierChar
    (by exact continuous_inner) (f := (φ : E3 → ℂ)) (g := p) φ.integrable hpi
  have e4 : (innerₗ E3).flip = innerₗ E3 := by ext x y; simp [real_inner_comm]
  rw [e4] at e3
  refine Eq.trans e3 ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show φ x • 𝓕 p x = g x • 𝓕 p x
  rw [hφ, Complex.real_smul, smul_eq_mul]

theorem planch (hp : Adm K p) (hK : IsCompact K) :
    ∫⁻ ξ, ‖𝓕 p ξ‖ₑ ^ (2 : ℝ) = ∫⁻ x, ‖p x‖ₑ ^ (2 : ℝ) := by
  set P := (hp.memLp hK).toLp p
  have h : ∀ f : Lp ℂ 2 (volume : Measure E3), ∫⁻ x, ‖(f : E3 → ℂ) x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ‖f‖ ^ (2 : ℝ) := by
    intro f
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f), eLpNorm_two _ _ (Lp.aestronglyMeasurable f),
      ← ENNReal.rpow_mul]
    norm_num
  have h1 := h (𝓕 P)
  have h2 := h P
  rw [Lp.norm_fourier_eq] at h1
  have h3 := h1.trans h2.symm
  have a1 : ∫⁻ ξ, ‖𝓕 p ξ‖ₑ ^ (2 : ℝ) = ∫⁻ x, ‖((𝓕 P : Lp ℂ 2 (volume : Measure E3)) : E3 → ℂ) x‖ₑ ^ (2 : ℝ) := by
    refine lintegral_congr_ae ?_
    filter_upwards [four_L2 hp hK] with x hx; rw [hx]
  have a2 : ∫⁻ ξ, ‖p ξ‖ₑ ^ (2 : ℝ) = ∫⁻ x, ‖(P : E3 → ℂ) x‖ₑ ^ (2 : ℝ) := by
    refine lintegral_congr_ae ?_
    filter_upwards [(hp.memLp hK).coeFn_toLp] with x hx; rw [hx]
  rw [a1, a2, h3]

end PaperVerify.IM8

#print axioms PaperVerify.IM8.four_L2
#print axioms PaperVerify.IM8.planch
