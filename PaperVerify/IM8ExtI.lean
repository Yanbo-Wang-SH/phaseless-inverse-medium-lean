import PaperVerify.IM8ExtH
import PaperVerify.IM8PhaseFull

/-!
# Exterior estimate I: `L²` sources and geometric data

* `ext_big`: `Ω` open, connected, unbounded, `∂Ω ⊆ Γ ⊆ B_R` ⇒ `{|x| > R} ⊆ Ω`;
* `surf_null`: the analytic surface `Γ` has volume 0;
* `apx_src`: an `L²(D)` source is approximated by smooth sources in a small neighbourhood of `D`, and the fields
  converge uniformly on sets separated from `D`;
* **`ext_est_L2`**: `ext_est` holds for `L²(D)` sources.
-/

open MeasureTheory Metric Set Filter Laplacian InnerProductSpace
open PaperVerify.PDE
open scoped Real ENNReal NNReal RealInnerProductSpace ContDiff Topology ComplexConjugate Manifold

namespace PaperVerify.IM8

theorem ext_big {Ω Γ : Set E3} (hΩ : IsOpen Ω) (hu : ∀ r : ℝ, ∃ x ∈ Ω, r < ‖x‖) (hfr : frontier Ω ⊆ Γ) {R : ℝ} (hR : 0 ≤ R)
    (hΓ : Γ ⊆ closedBall 0 R) : ∀ x : E3, R < ‖x‖ → x ∈ Ω := by
  have hr : 1 < Module.rank ℝ E3 := by
    rw [← Module.finrank_eq_rank, fr3]; norm_num
  have hc : IsPreconnected (closedBall (0 : E3) R)ᶜ := by
    have h1 := ((isPreconnected_sphere hr (0 : E3) 1).prod (isPreconnected_Ioi (a := R))).image
      (fun p : E3 × ℝ => p.2 • p.1) (by fun_prop)
    refine (congrArg IsPreconnected ?_).mp h1
    ext x
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    constructor
    · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
      have ht' : R < t := ht
      have hu' : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      show R < ‖t • u‖
      rw [norm_smul, hu', mul_one, Real.norm_eq_abs]; exact ht'.trans_le (le_abs_self t)
    · intro hx
      have h0 : 0 < ‖x‖ := hR.trans_lt hx
      refine ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨?_, hx⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
      · show ‖x‖ • (‖x‖⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
  obtain ⟨x0, hx0, hx0R⟩ := hu R
  have h := hc.subset_of_closure_inter_subset hΩ
    ⟨x0, by rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact hx0R, hx0⟩ fun x hx => by
      by_contra hn
      exact hx.2 (hΓ (hfr (by rw [hΩ.frontier_eq]; exact ⟨hx.1, hn⟩)))
  exact fun x hx => h (by rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact hx)

theorem surf_null {Γ : Set E3} (hΓ : AnalyticSurface Γ) : volume Γ = 0 := by
  have hf := (dens_finite hΓ (hausdorff_dens Γ)).measure_univ_lt_top
  have h1 : (Measure.hausdorffMeasure 2 : Measure E3) Γ < ⊤ := by
    have h2 := (isometry_subtype_coe (s := Γ)).hausdorffMeasure_image (d := 2) (Or.inl (by norm_num)) (univ : Set Γ)
    rw [image_univ, Subtype.range_coe] at h2
    rw [h2]; exact hf
  have h3 : dimH Γ ≤ ((2 : ℝ≥0) : ℝ≥0∞) := dimH_le_of_hausdorffMeasure_ne_top (by exact_mod_cast h1.ne)
  haveI : (Measure.hausdorffMeasure ((3 : ℝ≥0) : ℝ) : Measure E3).IsAddHaarMeasure := by
    have := MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := E3)
    rw [fr3] at this
    exact_mod_cast this
  refine measure_zero_of_dimH_lt (d := 3) (Measure.absolutelyContinuous_isAddHaarMeasure volume
    (Measure.hausdorffMeasure ((3 : ℝ≥0) : ℝ) : Measure E3)) ?_
  exact h3.trans_lt (by exact_mod_cast (by norm_num : (2 : ℝ≥0) < 3))

theorem L1_L2 {A : Set E3} (hA : volume A ≠ ⊤) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E3 → ℂ) (ε : ℝ), 0 ≤ ε →
    AEStronglyMeasurable f volume → eLpNorm f 2 volume ≤ ENNReal.ofReal ε → ∫ x in A, ‖f x‖ ≤ C * ε := by
  haveI : IsFiniteMeasure ((volume : Measure E3).restrict A) := isFiniteMeasure_restrict.mpr hA
  set V : ℝ≥0∞ := ((volume : Measure E3).restrict A univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  refine ⟨V.toReal, ENNReal.toReal_nonneg, fun f ε hε hf h => ?_⟩
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := (volume : Measure E3).restrict A) (p := 1) (q := 2)
    (by norm_num) hf.restrict
  have h2 : eLpNorm f 1 ((volume : Measure E3).restrict A) ≤ ENNReal.ofReal ε * V :=
    h1.trans (mul_le_mul_left ((eLpNorm_mono_measure f Measure.restrict_le_self).trans h) _)
  rw [integral_norm_eq_lintegral_enorm hf.restrict, ← eLpNorm_one_eq_lintegral_enorm hf.restrict]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV) h2).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε, mul_comm]

theorem PhiK_meas' (k : ℝ) (x : E3) : Measurable fun z : E3 => PhiK k (x, z) := by
  have : (fun z : E3 => PhiK k (x, z)) = fun z => Phic k (embC z) (embC x) := by
    funext z; rw [Phic_embC, PhiK_symm]
  rw [this]; exact Phic_measurable k _

/-- At points at positive distance from the source, the integrand of the field is integrable. -/
theorem pot_int {k d : ℝ} (hd : 0 < d) {A : Set E3} (hA : volume A ≠ ⊤) (hAm : MeasurableSet A) {f : E3 → ℂ}
    (hf : MemLp f 2) (hf0 : ∀ z, z ∉ A → f z = 0) {x : E3} (hx : ∀ z ∈ A, d ≤ ‖x - z‖) :
    Integrable (fun z => PhiK k (x, z) * f z) ∧ ‖potF k f x‖ ≤ (4 * π * d)⁻¹ * ∫ z in A, ‖f z‖ := by
  haveI : IsFiniteMeasure ((volume : Measure E3).restrict A) := isFiniteMeasure_restrict.mpr hA
  have h1 : IntegrableOn f A := (hf.restrict A).integrable (by norm_num)
  have hb : ∀ z ∈ A, ‖PhiK k (x, z) * f z‖ ≤ (4 * π * d)⁻¹ * ‖f z‖ := fun z hz => by
    rw [norm_mul, norm_PhiK_eq]
    have := hx z hz
    gcongr
  have h2 : IntegrableOn (fun z => PhiK k (x, z) * f z) A :=
    Integrable.mono' (h1.norm.const_mul _) ((PhiK_meas' k x).aestronglyMeasurable.mul h1.aestronglyMeasurable)
      ((ae_restrict_iff' hAm).mpr (Eventually.of_forall hb))
  have h0 : ∀ z, z ∉ A → PhiK k (x, z) * f z = 0 := fun z hz => by rw [hf0 z hz, mul_zero]
  refine ⟨(integrableOn_iff_integrable_of_support_subset fun z hz => ?_).mp h2, ?_⟩
  · by_contra hc; exact hz (h0 z hc)
  · unfold potF
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (h1.norm.const_mul _) ((ae_restrict_iff' hAm).mpr (Eventually.of_forall hb))

/-- **Approximation by smooth sources**. -/
theorem apx_src (k : ℝ) {D Fc : Set E3} (hD : Bornology.IsBounded D) {d : ℝ} (hd : 0 < d)
    (hsep : ∀ x ∈ Fc, ∀ z ∈ thickening d (closure D), d ≤ ‖x - z‖) {g : E3 → ℂ} (hg : MemLp g 2)
    (hg0 : ∀ z, z ∉ D → g z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g1 : E3 → ℂ, ContDiff ℝ 3 g1 ∧ HasCompactSupport g1 ∧ (∀ z, z ∉ thickening d (closure D) → g1 z = 0) ∧
      ∀ x ∈ Fc, ‖potF k g x - potF k g1 x‖ ≤ ε := by
  set P := thickening d (closure D)
  have hPo : IsOpen P := isOpen_thickening
  have hPf : volume P ≠ ⊤ := (hD.closure.thickening (δ := d)).measure_lt_top.ne
  obtain ⟨C, hC, hL⟩ := L1_L2 hPf
  set δ := ε / ((4 * π * d)⁻¹ * (C + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨g', hg'c, hg's, hg'e⟩ := hg.exist_eLpNorm_sub_le (by norm_num) (by norm_num) hδ
  have hdis : Disjoint Pᶜ (closure D) := by
    rw [disjoint_compl_left_iff_subset]; exact self_subset_thickening hd _
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, E3)
    hPo.isClosed_compl isClosed_closure hdis
  have hfc : ContDiff ℝ ∞ (f : E3 → ℝ) := f.contMDiff.contDiff
  set ψ : E3 → ℂ := fun x => ((f x : ℝ) : ℂ)
  have hψ : ContDiff ℝ 3 ψ := by
    exact_mod_cast contDiff_infty.mp (Complex.ofRealCLM.contDiff.comp hfc) 3
  have hψn : ∀ x, ‖ψ x‖ ≤ 1 := fun x => by
    simp only [ψ]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf01 x).1]; exact (hf01 x).2
  have hg'3 : ContDiff ℝ 3 g' := by exact_mod_cast contDiff_infty.mp hg's 3
  set g1 : E3 → ℂ := fun z => ψ z * g' z
  have hg1c : HasCompactSupport g1 := hg'c.mul_left
  have hg1s : ContDiff ℝ 3 g1 := hψ.mul hg'3
  have hg10 : ∀ z, z ∉ P → g1 z = 0 := fun z hz => by
    have : f z = 0 := hf0 hz
    simp only [g1, ψ, this, Complex.ofReal_zero, zero_mul]
  refine ⟨g1, hg1s, hg1c, hg10, fun x hx => ?_⟩
  have hg1L : MemLp g1 2 := hg1s.continuous.memLp_of_hasCompactSupport hg1c
  have hgP : ∀ z, z ∉ P → g z = 0 := fun z hz => hg0 z fun h => hz (self_subset_thickening hd _ (subset_closure h))
  have hdiff : ∀ z, g z - g1 z = ψ z * (g z - g' z) := fun z => by
    by_cases hz : z ∈ D
    · have : f z = 1 := hf1 (subset_closure hz)
      simp only [g1, ψ, this, Complex.ofReal_one]; ring
    · simp only [g1, hg0 z hz]; ring
  have hPm := hPo.measurableSet
  have i1 := (pot_int (k := k) hd hPf hPm hg hgP (hsep x hx)).1
  have i2 := (pot_int (k := k) hd hPf hPm hg1L hg10 (hsep x hx)).1
  have e : potF k g x - potF k g1 x = potF k (fun z => g z - g1 z) x := by
    unfold potF; rw [← integral_sub i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show PhiK k (x, z) * g z - PhiK k (x, z) * g1 z = PhiK k (x, z) * (g z - g1 z)
    ring
  have h3 := (pot_int (k := k) hd hPf hPm (hg.sub hg1L)
    (fun z hz => by rw [Pi.sub_apply, hgP z hz, hg10 z hz, sub_zero]) (hsep x hx)).2
  rw [e]
  refine h3.trans ?_
  have hsm : AEStronglyMeasurable (g - g') volume := hg.aestronglyMeasurable.sub hg'3.continuous.aestronglyMeasurable
  have h4 : ∫ z in P, ‖(g - g1) z‖ ≤ C * δ := by
    refine le_trans ?_ (hL (g - g') δ hδ.le hsm hg'e)
    haveI : IsFiniteMeasure ((volume : Measure E3).restrict P) := isFiniteMeasure_restrict.mpr hPf
    have hg'L : MemLp g' 2 := hg'3.continuous.memLp_of_hasCompactSupport hg'c
    refine integral_mono (((hg.sub hg1L).restrict P).integrable (by norm_num)).norm
      (((hg.sub hg'L).restrict P).integrable (by norm_num)).norm fun z => ?_
    show ‖g z - g1 z‖ ≤ ‖g z - g' z‖
    rw [hdiff, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hψn z)
  have hc : 0 < (4 * π * d)⁻¹ := by positivity
  calc _ ≤ (4 * π * d)⁻¹ * (C * δ) := mul_le_mul_of_nonneg_left h4 hc.le
    _ ≤ (4 * π * d)⁻¹ * ((C + 1) * δ) := by
        refine mul_le_mul_of_nonneg_left ?_ hc.le; nlinarith
    _ = ε := by simp only [δ]; field_simp

/-- **Exterior estimate for `L²(D)` sources**. -/
theorem ext_est_L2 {k : ℝ} (hk : 0 < k) {Ω Γ D : Set E3} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) {R0 : ℝ}
    (hbig : ∀ x : E3, R0 < ‖x‖ → x ∈ Ω) (hΓ : IsCompact Γ) (hΓ0 : volume Γ = 0)
    (hfr : frontier Ω ⊆ Γ) (hD : Bornology.IsBounded D) (hDΩ : Disjoint Ω (closure D))
    (hDΓ : Disjoint Γ (closure D)) (ρ0 : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : E3 → ℂ) (ε : ℝ), MemLp g 2 → (∀ x, x ∉ D → g x = 0) →
      0 ≤ ε → (∀ x ∈ Γ, ‖potF k g x‖ ≤ ε) → ∀ x ∈ Ω, ‖x‖ ≤ ρ0 → ‖potF k g x‖ ≤ C * ε := by
  set Fc := closure Ω ∪ Γ
  have hFc : IsClosed Fc := isClosed_closure.union hΓ.isClosed
  have hDc : IsCompact (closure D) := hD.isCompact_closure
  have hdis : Disjoint (closure D) Fc := by
    rw [Set.disjoint_left]
    rintro x hx (h1 | h1)
    · by_cases h2 : x ∈ Ω
      · exact Set.disjoint_left.mp hDΩ h2 hx
      · exact Set.disjoint_left.mp hDΓ (hfr (by rw [hΩ.frontier_eq]; exact ⟨h1, h2⟩)) hx
    · exact Set.disjoint_left.mp hDΓ h1 hx
  obtain ⟨d, hd, hdd⟩ := hdis.exists_thickenings hDc hFc
  have hsep : ∀ x ∈ Fc, ∀ z ∈ thickening d (closure D), d ≤ ‖x - z‖ := by
    intro x hx z hz
    by_contra hc
    refine Set.disjoint_left.mp hdd hz (mem_thickening_iff.mpr ⟨x, hx, ?_⟩)
    rw [dist_comm, dist_eq_norm]; exact not_le.mp hc
  obtain ⟨R1, hR1⟩ := (hΓ.isBounded.union (hD.closure.thickening (δ := d))).subset_ball (0 : E3)
  set R2 := max (max R0 R1) 0
  have hsub : ball (0 : E3) R1 ⊆ ball 0 R2 := ball_subset_ball ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨C, hC, h⟩ := ext_est hk hΩ hΩc (R0 := R2) (le_max_right _ _)
    (fun x hx => hbig x (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hx)) hΓ hΓ0
    ((subset_union_left.trans hR1).trans hsub) hfr (P := thickening d (closure D))
    ((subset_union_right.trans hR1).trans hsub)
    (Set.disjoint_left.mpr fun x h1 h2 => by
      have := hsep x (Or.inl (subset_closure h1)) x h2
      rw [sub_self, norm_zero] at this; linarith) ρ0
  refine ⟨C, hC, fun g ε hg hg0 hε hb x hx hxρ => ?_⟩
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨g1, a1, a2, a3, a4⟩ := apx_src k hD hd hsep hg hg0 (ε := η / (C + 1)) (by positivity)
  have h1 := h g1 (ε + η / (C + 1)) a1 a2 a3 (by positivity) (fun y hy => by
    have h2 := a4 y (Or.inr hy)
    have h3 : ‖potF k g1 y‖ ≤ ‖potF k g y‖ + ‖potF k g y - potF k g1 y‖ := by
      have := norm_sub_le (potF k g y) (potF k g y - potF k g1 y)
      simpa using this
    linarith [hb y hy]) x hx hxρ
  have h2 := a4 x (Or.inl (subset_closure hx))
  have h3 : ‖potF k g x‖ ≤ ‖potF k g x - potF k g1 x‖ + ‖potF k g1 x‖ := by
    simpa using norm_add_le (potF k g x - potF k g1 x) (potF k g1 x)
  have h4 : (C + 1) * (η / (C + 1)) = η := by field_simp
  nlinarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.surf_null
#print axioms PaperVerify.IM8.ext_est_L2
