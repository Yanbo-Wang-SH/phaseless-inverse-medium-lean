import PaperVerify.IM8KFourier

/-!
# The parameter set `𝒦` and its closedness

`𝒦 = {q ∈ C_b(V;ℂ) : q = 0 outside K, ∫ (1+|ξ|²)^s |𝓕q|² ≤ M²}` (`K` compact).
In the paper, (eq:class): `q ∈ H^s(ℝ³;ℝ)`, `supp q ⊂ K_*`, `‖q‖_{H^s} ≤ M`, `s ≥ 2`. For `s > 3/2`, functions in
`H^s` have continuous representatives, so taking continuous functions loses no generality. Mathlib's `𝓕` uses
`e^{−2πi⟨x,ξ⟩}` and differs from the paper's unitary Fourier transform by the dilation `ξ ↦ 2πξ`; the norms are
equivalent (constants depending only on `s`). Real values are replaced by complex values (more general).
* `Kq_integrable`, `Kq_fourier_cont`, `Kq_Hs`: elements of `𝒦` satisfy all hypotheses of `IM8KFourier`;
* `fourier_diff_le`: `‖𝓕q₁(ξ) − 𝓕q₂(ξ)‖ ≤ |K| · ‖q₁ − q₂‖_∞`;
* **`Kset_closed`**: `𝒦` is closed in `C_b` (Fatou's lemma), i.e. uniform limits retain the support condition
  and the norm bound.
-/

open MeasureTheory Complex FourierTransform Filter Topology
open scoped Real RealInnerProductSpace BoundedContinuousFunction ENNReal

namespace PaperVerify.IM8

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V]

noncomputable def wFun (s : ℝ) (q : V →ᵇ ℂ) (ξ : V) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (q : V → ℂ) ξ‖ ^ 2)

def Kset (K : Set V) (s M : ℝ) : Set (V →ᵇ ℂ) :=
  {q | (∀ x, x ∉ K → q x = 0) ∧ ∫⁻ ξ, wFun s q ξ ≤ ENNReal.ofReal (M ^ 2)}

theorem supp_integrable {K : Set V} (hK : IsCompact K) {q : V →ᵇ ℂ} (hq : ∀ x, x ∉ K → q x = 0) :
    Integrable (q : V → ℂ) :=
  q.continuous.integrable_of_hasCompactSupport (HasCompactSupport.intro hK hq)

theorem fourier_cont_of_int {f : V → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

theorem fourier_sub_eq {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : V) :
    𝓕 f ξ - 𝓕 g ξ = 𝓕 (f - g) ξ := by
  have h := VectorFourier.fourierIntegral_add (μ := volume) (L := innerₗ V) Real.continuous_fourierChar
    (by exact continuous_inner) (hf.sub hg) hg
  have h' := congrFun h ξ
  simp only [sub_add_cancel, Pi.add_apply] at h'
  change 𝓕 f ξ = 𝓕 (f - g) ξ + 𝓕 g ξ at h'
  rw [h']; ring

theorem Kq_Hs {K : Set V} {s M : ℝ} {q : V →ᵇ ℂ} (hK : IsCompact K) (hq : q ∈ Kset K s M) :
    Integrable (fun ξ : V => (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (q : V → ℂ) ξ‖ ^ 2) ∧
      ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (q : V → ℂ) ξ‖ ^ 2 ≤ M ^ 2 := by
  have hcont : Continuous (fun ξ : V => (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (q : V → ℂ) ξ‖ ^ 2) :=
    (Continuous.rpow_const (by fun_prop) fun _ => Or.inl (by positivity)).mul
      ((fourier_cont_of_int (supp_integrable hK hq.1)).norm.pow 2)
  have hnn : 0 ≤ᵐ[volume] (fun ξ : V => (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (q : V → ℂ) ξ‖ ^ 2) :=
    Eventually.of_forall fun ξ => by positivity
  have hlt : ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (q : V → ℂ) ξ‖ ^ 2) < ∞ :=
    lt_of_le_of_lt hq.2 ENNReal.ofReal_lt_top
  refine ⟨⟨hcont.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr hlt⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hcont.aestronglyMeasurable]
  calc (∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (q : V → ℂ) ξ‖ ^ 2)).toReal
      ≤ (ENNReal.ofReal (M ^ 2)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hq.2
    _ = M ^ 2 := ENNReal.toReal_ofReal (sq_nonneg M)

theorem fourier_diff_le {K : Set V} (hK : IsCompact K) {q₁ q₂ : V →ᵇ ℂ}
    (h₁ : ∀ x, x ∉ K → q₁ x = 0) (h₂ : ∀ x, x ∉ K → q₂ x = 0) (ξ : V) :
    ‖𝓕 (q₁ : V → ℂ) ξ - 𝓕 (q₂ : V → ℂ) ξ‖ ≤ (volume K).toReal * dist q₁ q₂ := by
  have i1 := supp_integrable hK h₁
  have i2 := supp_integrable hK h₂
  rw [fourier_sub_eq i1 i2]
  refine (Real.norm_fourier_le_integral_norm _ ξ).trans ?_
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hpt : ∀ v, ‖((q₁ : V → ℂ) - q₂) v‖ ≤ K.indicator (fun _ => dist q₁ q₂) v := by
    intro v
    by_cases hv : v ∈ K
    · rw [Set.indicator_of_mem hv, Pi.sub_apply, ← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist v
    · rw [Set.indicator_of_notMem hv, Pi.sub_apply, h₁ v hv, h₂ v hv, sub_zero, norm_zero]
  have hind : Integrable (K.indicator (fun _ : V => dist q₁ q₂)) :=
    (integrable_indicator_iff hKm).mpr (integrableOn_const hK.measure_lt_top.ne)
  calc ∫ v, ‖((q₁ : V → ℂ) - q₂) v‖ ≤ ∫ v, K.indicator (fun _ => dist q₁ q₂) v :=
        integral_mono (i1.sub i2).norm hind hpt
    _ = (volume K).toReal * dist q₁ q₂ := by
        rw [integral_indicator_const _ hKm, smul_eq_mul, measureReal_def]

/-- **`𝒦` is closed**. -/
theorem Kset_closed {K : Set V} (hK : IsCompact K) (s M : ℝ) : IsClosed (Kset K s M) := by
  refine IsSeqClosed.isClosed fun {qn} {q} hqn hlim => ?_
  have hd : Tendsto (fun n => dist (qn n) q) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.mp hlim
  -- support
  have hsupp : ∀ x, x ∉ K → q x = 0 := by
    intro x hx
    have ht : Tendsto (fun n => qn n x) atTop (𝓝 (q x)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun n => dist_nonneg)
        (fun n => BoundedContinuousFunction.dist_coe_le_dist x) hd
    have h0 : (fun n => qn n x) = fun _ => (0 : ℂ) := funext fun n => (hqn n).1 x hx
    rw [h0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  refine ⟨hsupp, ?_⟩
  -- pointwise convergence of the Fourier transforms
  have hF : ∀ ξ, Tendsto (fun n => 𝓕 (qn n : V → ℂ) ξ) atTop (𝓝 (𝓕 (q : V → ℂ) ξ)) := by
    intro ξ
    rw [tendsto_iff_dist_tendsto_zero]
    have hb : Tendsto (fun n => (volume K).toReal * dist (qn n) q) atTop (𝓝 0) := by
      simpa using hd.const_mul ((volume K).toReal)
    exact squeeze_zero (fun n => dist_nonneg)
      (fun n => by rw [dist_eq_norm]; exact fourier_diff_le hK (hqn n).1 hsupp ξ) hb
  have hw : ∀ ξ, Tendsto (fun n => wFun s (qn n) ξ) atTop (𝓝 (wFun s q ξ)) := by
    intro ξ
    refine ENNReal.tendsto_ofReal ?_
    exact ((hF ξ).norm.pow 2).const_mul _
  have hmeas : ∀ n, Measurable (wFun s (qn n)) := by
    intro n
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    exact (Continuous.rpow_const (by fun_prop) fun _ => Or.inl (by positivity)).mul
      ((fourier_cont_of_int (supp_integrable hK (hqn n).1)).norm.pow 2)
  calc ∫⁻ ξ, wFun s q ξ = ∫⁻ ξ, liminf (fun n => wFun s (qn n) ξ) atTop := by
        congr 1; funext ξ; exact ((hw ξ).liminf_eq).symm
    _ ≤ liminf (fun n => ∫⁻ ξ, wFun s (qn n) ξ) atTop := lintegral_liminf_le hmeas
    _ ≤ ENNReal.ofReal (M ^ 2) :=
        liminf_le_of_frequently_le' (Frequently.of_forall fun n => (hqn n).2)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Kq_Hs
#print axioms PaperVerify.IM8.fourier_diff_le
#print axioms PaperVerify.IM8.Kset_closed
