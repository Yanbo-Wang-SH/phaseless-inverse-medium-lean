import Mathlib

/-!
# lem:patch, Step 1: choosing a direction by polar integration

`E` is finite-dimensional, `μ` is a Haar measure, and `F ⊆ B̄(0,D)` is measurable. Put
`ℓ_F(v) = |{r > 0 : rv ∈ F}|` (`v` on the unit sphere).
* `polar_le`: `μ F ≤ D^{d−1} ∫ ℓ_F dσ`, `σ = μ.toSphere`, `d = dim E`.
* `exists_direction`: there is a unit vector `v` with `μ F ≤ D^{d−1} σ(S) ℓ_F(v)`.
This is the step of the paper where polar integration about `z`, with `r³ ≤ D³`, gives a direction `v` for which
`{r ∈ [0,D] : z+rv ∈ F}` has length at least `a > 0` (here `z = 0`, `d = 4`, `a = |F|/(D³σ(S))`; translation
invariance is treated separately).
-/

open MeasureTheory Metric Set ENNReal

namespace PaperVerify.IM8

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The set of positive radii in the direction `v` that fall in `F`. -/
def lineSet (F : Set E) (v : sphere (0 : E) 1) : Set ℝ := {r | 0 < r ∧ r • (v : E) ∈ F}

theorem lineSet_subset {F : Set E} {D : ℝ} (hFD : F ⊆ closedBall 0 D) (v : sphere (0 : E) 1) :
    lineSet F v ⊆ Ioc 0 D := by
  intro r hr
  refine ⟨hr.1, ?_⟩
  have h := hFD hr.2
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1,
    norm_eq_of_mem_sphere v, mul_one] at h
  exact h

theorem polar_le {F : Set E} (hF : MeasurableSet F) {D : ℝ} (hD : 0 ≤ D)
    (hFD : F ⊆ closedBall 0 D) :
    μ F ≤ ENNReal.ofReal (D ^ (Module.finrank ℝ E - 1)) *
      ∫⁻ v, volume (lineSet F v) ∂μ.toSphere := by
  set Φ := homeomorphUnitSphereProd E
  set T : Set (sphere (0 : E) 1 × Ioi (0 : ℝ)) := {p | (p.2 : ℝ) • (p.1 : E) ∈ F} with hTdef
  have hmeas : Measurable fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => (p.2 : ℝ) • (p.1 : E) :=
    (measurable_subtypeVal.comp measurable_snd).smul (measurable_subtypeVal.comp measurable_fst)
  have hT : MeasurableSet T := hF.preimage hmeas
  have hpre : Φ ⁻¹' T = ((↑) : ({0}ᶜ : Set E) → E) ⁻¹' F := by
    ext x
    have hx : (x : E) ≠ 0 := x.property
    have hn : ‖(x : E)‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    simp only [hTdef, mem_preimage, mem_setOf_eq, Φ, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have h0 : MeasurableSet ({0}ᶜ : Set E) := (measurableSet_singleton 0).compl
  have step1 : μ F ≤ μ (F ∩ {0}ᶜ) := by
    calc μ F ≤ μ (F ∩ {0}ᶜ ∪ {0}) := measure_mono (fun x hx => by
          by_cases h : x = 0
          · exact Or.inr h
          · exact Or.inl ⟨hx, h⟩)
      _ ≤ μ (F ∩ {0}ᶜ) + μ {0} := measure_union_le _ _
      _ = μ (F ∩ {0}ᶜ) := by rw [measure_singleton, add_zero]
  have step2 : μ (F ∩ {0}ᶜ) = (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) T := by
    have e1 : μ (F ∩ {0}ᶜ) = μ.comap (↑) (((↑) : ({0}ᶜ : Set E) → E) ⁻¹' F) := by
      rw [comap_subtypeVal_apply h0, Subtype.image_preimage_coe, inter_comm]
    rw [e1, ← hpre]
    exact (Measure.measurePreserving_homeomorphUnitSphereProd μ).measure_preimage hT.nullMeasurableSet
  have step3 : ∀ v : sphere (0 : E) 1,
      Measure.volumeIoiPow (Module.finrank ℝ E - 1) (Prod.mk v ⁻¹' T) ≤
        ENNReal.ofReal (D ^ (Module.finrank ℝ E - 1)) * volume (lineSet F v) := by
    intro v
    have hS : MeasurableSet (Prod.mk v ⁻¹' T) := measurable_prodMk_left hT
    have himg : ((↑) : Ioi (0 : ℝ) → ℝ) '' (Prod.mk v ⁻¹' T) = lineSet F v := by
      ext r
      simp only [mem_image, mem_preimage, hTdef, mem_setOf_eq, lineSet]
      constructor
      · rintro ⟨⟨s, hs⟩, h1, rfl⟩; exact ⟨hs, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨r, h1⟩, h2, rfl⟩
    rw [Measure.volumeIoiPow, withDensity_apply _ hS,
      setLIntegral_subtype measurableSet_Ioi _ (fun a : ℝ => ENNReal.ofReal (a ^ _)), himg]
    calc ∫⁻ a in lineSet F v, ENNReal.ofReal (a ^ (Module.finrank ℝ E - 1))
        ≤ ∫⁻ _a in lineSet F v, ENNReal.ofReal (D ^ (Module.finrank ℝ E - 1)) := by
          apply setLIntegral_mono measurable_const
          intro r hr
          have h := lineSet_subset hFD v hr
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h.1.le h.2 _)
      _ = ENNReal.ofReal (D ^ (Module.finrank ℝ E - 1)) * volume (lineSet F v) := by
          rw [setLIntegral_const]
  calc μ F ≤ μ (F ∩ {0}ᶜ) := step1
    _ = (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) T := step2
    _ = ∫⁻ v, Measure.volumeIoiPow (Module.finrank ℝ E - 1) (Prod.mk v ⁻¹' T) ∂μ.toSphere :=
        Measure.prod_apply hT
    _ ≤ ∫⁻ v, ENNReal.ofReal (D ^ (Module.finrank ℝ E - 1)) * volume (lineSet F v) ∂μ.toSphere :=
        lintegral_mono step3
    _ = ENNReal.ofReal (D ^ (Module.finrank ℝ E - 1)) * ∫⁻ v, volume (lineSet F v) ∂μ.toSphere :=
        lintegral_const_mul' _ _ ofReal_ne_top

theorem exists_direction {F : Set E} (hF : MeasurableSet F) {D : ℝ} (hD : 0 ≤ D)
    (hFD : F ⊆ closedBall 0 D) :
    ∃ v : sphere (0 : E) 1, μ F ≤ ENNReal.ofReal (D ^ (Module.finrank ℝ E - 1)) *
      (μ.toSphere univ * volume (lineSet F v)) := by
  have hne : μ.toSphere ≠ 0 := Measure.toSphere_ne_zero μ
  have hfin : μ.toSphere univ ≠ ∞ := by
    rw [Measure.toSphere_apply_univ]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne
  have hint : ∫⁻ v, volume (lineSet F v) ∂μ.toSphere ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _v, ENNReal.ofReal D ∂μ.toSphere) ?_ ?_
    · rw [lintegral_const]; exact ENNReal.mul_ne_top ofReal_ne_top hfin
    · refine lintegral_mono fun v => ?_
      calc volume (lineSet F v) ≤ volume (Ioc (0 : ℝ) D) := measure_mono (lineSet_subset hFD v)
        _ = ENNReal.ofReal D := by rw [Real.volume_Ioc, sub_zero]
  obtain ⟨v, hv⟩ := exists_laverage_le hne hint
  rw [laverage_eq, ENNReal.div_le_iff (Measure.measure_univ_ne_zero.mpr hne) hfin] at hv
  refine ⟨v, (polar_le μ hF hD hFD).trans ?_⟩
  gcongr
  rw [mul_comm]
  exact hv

/-- Version for an arbitrary center `z` (translation invariance of Haar measure). -/
theorem exists_direction_at (z : E) {F : Set E} (hF : MeasurableSet F) {D : ℝ} (hD : 0 ≤ D)
    (hFD : F ⊆ closedBall z D) :
    ∃ v : sphere (0 : E) 1, μ F ≤ ENNReal.ofReal (D ^ (Module.finrank ℝ E - 1)) *
      (μ.toSphere univ * volume {r : ℝ | 0 < r ∧ z + r • (v : E) ∈ F}) := by
  set G := (fun x => z + x) ⁻¹' F with hG
  have hGm : MeasurableSet G := hF.preimage (measurable_const_add z)
  have hGD : G ⊆ closedBall 0 D := by
    intro x hx
    have h := hFD hx
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left] at h
    rwa [mem_closedBall_zero_iff]
  have hμ : μ G = μ F := measure_preimage_add μ z F
  obtain ⟨v, hv⟩ := exists_direction μ hGm hD hGD
  exact ⟨v, hμ ▸ hv⟩

end PaperVerify.IM8

#print axioms PaperVerify.IM8.polar_le
#print axioms PaperVerify.IM8.exists_direction
#print axioms PaperVerify.IM8.exists_direction_at
