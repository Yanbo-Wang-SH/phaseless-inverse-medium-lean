import PaperVerify.IM8ExtB
import PaperVerify.IM8SignFull
import PaperVerify.IM8TruncA

/-!
# Exterior estimate F: weak limits

* `weak_sub`: a bounded sequence in `L²(μ)` has a weakly convergent subsequence (sequential Banach-Alaoglu for
  separable spaces);
* **`rell_seq`**: if the sources are bounded and the far fields tend to 0 in `L²(S²)`, then the fields tend to 0
  pointwise outside the sources;
* **`loc_seq`**: if a sequence of solutions uniformly bounded in a ball tends to 0 near one point, then it tends
  to 0 near the centre of the ball.
-/

open MeasureTheory Metric Set Filter Laplacian InnerProductSpace
open PaperVerify.PDE
open scoped Real ENNReal RealInnerProductSpace ContDiff Topology ComplexConjugate

namespace PaperVerify.IM8

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩

theorem weak_sub {μ : Measure E3} [IsFiniteMeasure μ] (u : ℕ → Lp ℂ 2 μ) {B : ℝ} (hB : ∀ n, ‖u n‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (U : Lp ℂ 2 μ), StrictMono φ ∧
      ∀ v : Lp ℂ 2 μ, Tendsto (fun n => pair μ v (u (φ n))) atTop (𝓝 (pair μ v U)) := by
  have hsc := WeakDual.isSeqCompact_closedBall ℂ (Lp ℂ 2 μ) (0 : StrongDual ℂ (Lp ℂ 2 μ)) B
  set x : ℕ → WeakDual ℂ (Lp ℂ 2 μ) := fun n => StrongDual.toWeakDual (pair μ (u n))
  have hx : ∀ n, x n ∈ (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℂ (Lp ℂ 2 μ)) B) := by
    intro n
    show pair μ (u n) ∈ closedBall (0 : StrongDual ℂ (Lp ℂ 2 μ)) B
    rw [mem_closedBall_zero_iff]
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hB n)) fun v => ?_
    refine (norm_pair_le μ (u n) v).trans ?_
    exact mul_le_mul_of_nonneg_right (hB n) (norm_nonneg _)
  obtain ⟨a, -, φ, hφ, hlim⟩ := hsc hx
  -- the limit is represented by an `L²` function
  set a' : StrongDual ℂ (Lp ℂ 2 μ) := WeakDual.toStrongDual a
  set U0 : Lp ℂ 2 μ := (toDual ℂ (Lp ℂ 2 μ)).symm a'
  have hU0 : ∀ v : Lp ℂ 2 μ, a' v = inner ℂ U0 v := fun v => by
    simp only [U0, toDual_symm_apply]
  have hUm : MemLp (fun z => conj (U0 z)) 2 μ := (Lp.memLp U0).star
  refine ⟨φ, hUm.toLp _, hφ, fun v => ?_⟩
  have h1 : Tendsto (fun n => (x (φ n)) v) atTop (𝓝 (a v)) :=
    ((WeakDual.eval_continuous v).tendsto a).comp hlim
  have e1 : ∀ n, pair μ v (u (φ n)) = (x (φ n)) v := fun n => pair_symm μ _ _
  have e2 : pair μ v (hUm.toLp _) = a v := by
    have : a v = a' v := rfl
    rw [this, hU0, L2.inner_def, pair_apply]
    refine integral_congr_ae ?_
    filter_upwards [hUm.coeFn_toLp] with z hz
    show v z * (hUm.toLp _ : Lp ℂ 2 μ) z = inner ℂ (U0 z) (v z)
    rw [hz, RCLike.inner_apply]
  rw [e2]; exact h1.congr fun n => (e1 n).symm

/-- Bounded functions on a set of finite measure give elements of `L²` with uniformly bounded norms. -/
theorem bdd_Lp {A : Set E3} (hA : volume A ≠ ⊤) (H : ℝ) : ∃ B : ℝ, ∀ f : E3 → ℂ, (hf : AEStronglyMeasurable f volume) →
    (∀ z, ‖f z‖ ≤ H) → ∃ h : MemLp f 2 ((volume : Measure E3).restrict A), ‖h.toLp f‖ ≤ B := by
  haveI : IsFiniteMeasure ((volume : Measure E3).restrict A) := isFiniteMeasure_restrict.mpr hA
  refine ⟨(((volume : Measure E3).restrict A) univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal H).toReal, fun f hf hH => ?_⟩
  have h : MemLp f 2 ((volume : Measure E3).restrict A) := MemLp.of_bound hf.restrict H (Eventually.of_forall hH)
  refine ⟨h, ?_⟩
  rw [Lp.norm_toLp]
  refine ENNReal.toReal_mono ?_ (eLpNorm_le_of_ae_bound hf.restrict (Eventually.of_forall hH))
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)) ENNReal.ofReal_ne_top

/-- **Far fields tend to zero ⇒ fields tend to zero**. -/
theorem rell_seq {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 ≤ R) {h : ℕ → E3 → ℂ} {H : ℝ}
    (hm : ∀ n, AEStronglyMeasurable (h n) volume) (hb : ∀ n z, ‖h n z‖ ≤ H)
    (hs : ∀ n z, z ∉ ball (0 : E3) R → h n z = 0)
    (hfar : Tendsto (fun n => ∫ η : S2, ‖farG k (h n) η‖ ^ 2 ∂sigma2) atTop (𝓝 0)) {x : E3} (hx : R < ‖x‖) :
    Tendsto (fun n => potF k (h n) x) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  set A := ball (0 : E3) R
  set μ := (volume : Measure E3).restrict A
  have hAf : volume A ≠ ⊤ := measure_ball_lt_top.ne
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hAf
  have hAm : MeasurableSet A := measurableSet_ball
  obtain ⟨B, hB⟩ := bdd_Lp hAf H
  choose hL hLB using fun n => hB (h (ns n)) (hm _) (hb _)
  obtain ⟨φ, U, hφ, hlim⟩ := weak_sub (fun n => (hL n).toLp _) hLB
  refine ⟨φ, ?_⟩
  -- test function
  have htest : ∀ ψ : E3 → ℂ, AEStronglyMeasurable ψ μ → (∃ C : ℝ, ∀ z ∈ A, ‖ψ z‖ ≤ C) →
      Tendsto (fun n => ∫ z, ψ z * h (ns (φ n)) z) atTop (𝓝 (∫ z, ψ z * A.indicator U z)) := by
    rintro ψ hψ ⟨C, hC⟩
    have hψL : MemLp ψ 2 μ := MemLp.of_bound hψ C ((ae_restrict_iff' hAm).mpr (Eventually.of_forall hC))
    have h1 := hlim (hψL.toLp ψ)
    have e1 : ∀ n, pair μ (hψL.toLp ψ) ((hL (φ n)).toLp _) = ∫ z, ψ z * h (ns (φ n)) z := by
      intro n
      rw [pair_apply]
      have : ∫ z, ψ z * h (ns (φ n)) z = ∫ z in A, ψ z * h (ns (φ n)) z :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hs _ z hz, mul_zero]).symm
      rw [this]
      refine integral_congr_ae ?_
      filter_upwards [hψL.coeFn_toLp, (hL (φ n)).coeFn_toLp] with z h2 h3
      rw [h2, h3]
    have e2 : pair μ (hψL.toLp ψ) U = ∫ z, ψ z * A.indicator U z := by
      rw [pair_apply]
      have : ∀ z, ψ z * A.indicator U z = A.indicator (fun z => ψ z * U z) z := fun z => by
        by_cases hz : z ∈ A
        · rw [indicator_of_mem hz, indicator_of_mem hz]
        · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]
      simp_rw [this]
      rw [integral_indicator hAm]
      refine integral_congr_ae ?_
      filter_upwards [hψL.coeFn_toLp] with z h2
      rw [h2]
    rw [e2] at h1; exact h1.congr e1
  set g : E3 → ℂ := A.indicator U
  have hg : MemLp g 2 := (memLp_indicator_iff_restrict hAm.nullMeasurableSet).mpr (Lp.memLp U)
  have hgs : ∀ z, z ∉ ball (0 : E3) R → g z = 0 := fun z hz => indicator_of_notMem hz _
  have hfl : ∀ η : E3, Tendsto (fun n => farG k (h (ns (φ n))) η) atTop (𝓝 (farG k g η)) := fun η =>
    htest (fun z => pwb k η z) (pwb_cont k continuous_const continuous_id).aestronglyMeasurable
      ⟨1, fun z _ => (pwb_norm k η z).le⟩
  -- the far field is zero
  have hhi : ∀ n, Integrable (h n) := fun n => by
    have h1 : MemLp (h n) 2 := by
      have h2 := (hB (h n) (hm n) (hb n)).choose
      have h3 := (memLp_indicator_iff_restrict hAm.nullMeasurableSet).mpr h2
      refine h3.ae_eq (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ A
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz, hs n z hz]
    exact g_int h1 (hs n)
  have hfb : ∀ n (η : S2), ‖farG k (h n) η‖ ≤ H * (volume A).toReal := by
    intro n η
    have : farG k (h n) η = ∫ z in A, pwb k η z * h n z :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hs _ z hz, mul_zero]).symm
    rw [this]
    refine norm_setIntegral_le_of_norm_le_const hAf.lt_top fun z _ => ?_
    rw [norm_mul, pwb_norm, one_mul]; exact hb n z
  have hint0 : ∫ η : S2, ‖farG k g η‖ ^ 2 ∂sigma2 = 0 := by
    refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence
      (F := fun n (η : S2) => ‖farG k (h (ns (φ n))) η‖ ^ 2) (fun _ => (H * (volume A).toReal) ^ 2)
      (fun n => ((farG_cont (hhi _)).norm.pow 2).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun η => ?_)
      (Eventually.of_forall fun η => ((hfl η).norm.pow 2))) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hfb _ η) 2
    · exact (hfar.comp hns).comp hφ.tendsto_atTop
  have hgc : Continuous fun η : S2 => ‖farG k g η‖ ^ 2 := ((farG_cont (g_int hg hgs)).norm.pow 2)
  have hzero : ∀ η : S2, farG k g η = 0 := by
    haveI : Measure.IsOpenPosMeasure sigma2 := by unfold sigma2; infer_instance
    have hc := hgc.ae_eq_iff_eq sigma2 (g := fun _ => (0 : ℝ)) continuous_const
    have h1 : (fun η : S2 => ‖farG k g η‖ ^ 2) =ᵐ[sigma2] fun _ => (0 : ℝ) :=
      (integral_eq_zero_iff_of_nonneg (fun η => by positivity)
        (hgc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hint0
    intro η
    have h2 := congrFun (hc.mp h1) η
    simpa using h2
  have h0 := rellich_zero hk hg hgs (U := fun x => ∫ z, PhiK k (x, z) * g z) (fun _ => rfl) hzero hR hx
  have hPm : Measurable fun z : E3 => PhiK k (x, z) := by
    have : (fun z : E3 => PhiK k (x, z)) = fun z => Phic k (embC z) (embC x) := by
      funext z; rw [Phic_embC, PhiK_symm]
    rw [this]; exact Phic_measurable k _
  have h2 := htest (fun z => PhiK k (x, z)) hPm.aestronglyMeasurable
    ⟨(4 * π * (‖x‖ - R))⁻¹, fun z hz => by
      rw [norm_PhiK_eq]
      have h3 := mem_ball_zero_iff.mp hz
      have h4 := norm_sub_norm_le x z
      have h5 : 0 < ‖x‖ - R := by linarith
      gcongr; linarith⟩
  have h3 : ∫ z, PhiK k (x, z) * g z = 0 := h0
  rw [h3] at h2
  exact h2

end PaperVerify.IM8

#print axioms PaperVerify.IM8.weak_sub
#print axioms PaperVerify.IM8.rell_seq
