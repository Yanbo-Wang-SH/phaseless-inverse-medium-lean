import PaperVerify.IM8Field
import PaperVerify.IM8Minimax
import PaperVerify.IM8PatchFull

/-!
# The inequality of cor:minimax for the two data maps of (eq:data)

* `WΓ_unif`: `q ↦ W_q|_{Γ²}` is continuous for the supremum norm;
* `dataC`, `dataM`: `𝒞_U(q) = W_q|_U`, `ℳ_U(q) = (|G_q| − |Φ|)|_U`, with values in `L²(U)`; both are continuous;
* `minimax_abstract`: `P` compact, `A : P → Y` continuous ⇒ a minimizer of the residual exists, and
  `½ω(2ε) ≤ ℜ(ε) ≤ ω(2ε)`;
* **`cor_minimax_full`**: this holds for both data maps. The norm on the parameter space is given by an arbitrary
  normed space `H` and an injective map `ι : 𝒦 → H` (`H = H^t` is the case of the paper).
-/

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal BoundedContinuousFunction

namespace PaperVerify.IM8

theorem minimax_abstract {P H Y : Type*} [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ι : P → H} (hι : Function.Injective ι) {A : P → Y} (hA : Continuous A) (ε : ℝ) :
    invMod (range ι) (Function.extend ι A 0) (2 * ε) / 2 ≤
        minimaxRisk (range ι) (Function.extend ι A 0) ε ∧
      minimaxRisk (range ι) (Function.extend ι A 0) ε ≤
        invMod (range ι) (Function.extend ι A 0) (2 * ε) := by
  refine cor_minimax_cond _ _ ε fun y => ?_
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    ((hA.sub continuous_const).norm.continuousOn (s := univ) : ContinuousOn (fun p => ‖A p - y‖) univ)
  refine ⟨ι p, mem_range_self p, ?_⟩
  rintro _ ⟨p', rfl⟩
  rw [hι.extend_apply, hι.extend_apply]
  exact hp (mem_univ p')

namespace Setup
variable (S : Setup)

theorem WΓ_unif (q0 : S.KK) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 q0, ∀ x, ‖S.WΓ q x - S.WΓ q0 x‖ ≤ ε := by
  obtain ⟨d, hd, hdd⟩ := S.sep
  obtain ⟨B, hB⟩ := S.hΓ.compact.isBounded.exists_norm_le
  obtain ⟨η, hη, hsm⟩ := exists_eta (d0 := d) (CD := |B| + |S.R|) hd (by positivity)
  have hdist : ∀ e ∈ S.Γ, ∀ x ∈ S.D, d ≤ ‖e - x‖ ∧ ‖e - x‖ ≤ |B| + |S.R| := fun e he x hx => by
    refine ⟨hdd e he x hx, (norm_sub_le e x).trans (add_le_add ((hB e he).trans (le_abs_self B)) ?_)⟩
    exact (mem_ball_zero_iff.mp (S.hD hx)).le.trans (le_abs_self S.R)
  obtain ⟨Λ, -, -, -, a4⟩ :=
    lem_analytic_full (M := S.M) S.hk S.hDm S.hD hd hη hdist hsm S.hK S.hs
  filter_upwards [a4 q0 ε hε] with q hq x
  exact hq _ (S.mem_E hη x.1.2) _ (S.mem_E hη x.2.2)

variable (m : Measure (S.Γ × S.Γ)) [IsFiniteMeasure m]

theorem dataC_mem (q : S.KK) : MemLp (S.WΓ q) 2 m := by
  haveI : CompactSpace S.Γ := isCompact_iff_compactSpace.mp S.hΓ.compact
  obtain ⟨Λ, -, h⟩ := S.WΓ_bound
  exact MemLp.of_bound (S.WΓ_cont q).aestronglyMeasurable Λ (Eventually.of_forall (h q))

/-- `|G_q| − |Φ|`. -/
noncomputable def MΓ (q : S.KK) (x : S.Γ × S.Γ) : ℝ := ‖S.GΓ q x‖ - ‖PhiK S.k (x.1, x.2)‖

theorem MΓ_meas (q : S.KK) : Measurable (S.MΓ q) := by
  have h1 : Measurable fun x : S.Γ × S.Γ => ((x.1 : EuclideanSpace ℝ (Fin 3)), (x.2 : EuclideanSpace ℝ (Fin 3))) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd)
  exact (S.GΓ_meas q).norm.sub ((PhiK_measurable S.k).measurable.comp h1).norm

theorem dataM_mem (q : S.KK) : MemLp (S.MΓ q) 2 m := by
  obtain ⟨Λ, -, h⟩ := S.WΓ_bound
  refine MemLp.of_bound (S.MΓ_meas q).aestronglyMeasurable Λ (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have : S.GΓ q x - PhiK S.k (x.1, x.2) = S.WΓ q x := by unfold GΓ; ring
  rw [this]; exact h q x

/-- `𝒞_U`. -/
noncomputable def dataC (q : S.KK) : Lp ℂ 2 m := (S.dataC_mem m q).toLp _
/-- `ℳ_U`. -/
noncomputable def dataM (q : S.KK) : Lp ℝ 2 m := (S.dataM_mem m q).toLp _

theorem lp_cont {P F : Type*} [TopologicalSpace P] [NormedAddCommGroup F] {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : P → α → F} (hf : ∀ p, MemLp (f p) 2 μ)
    (h : ∀ p0, ∀ ε > 0, ∀ᶠ p in 𝓝 p0, ∀ x, ‖f p x - f p0 x‖ ≤ ε) :
    Continuous fun p => (hf p).toLp (f p) := by
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  rw [continuous_iff_continuousAt]
  intro p0
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  set T := (μ univ).toReal ^ (1 / 2 : ℝ)
  have hT : 0 ≤ T := by positivity
  filter_upwards [h p0 (ε / (2 * (T + 1))) (by positivity)] with p hp
  rw [dist_eq_norm, ← MemLp.toLp_sub]
  have h1 := Lp.norm_le_of_ae_bound (p := 2) (μ := μ) (f := ((hf p).sub (hf p0)).toLp _)
    (C := ε / (2 * (T + 1))) (by positivity) (by
      filter_upwards [((hf p).sub (hf p0)).coeFn_toLp] with x hx
      rw [hx]; exact hp x)
  refine h1.trans_lt ?_
  have e : ((measureUnivNNReal μ : ℝ)) ^ (2 : ℝ≥0∞).toReal⁻¹ = T := by
    simp only [T, measureUnivNNReal]
    norm_num
    rfl
  have h2 : ((measureUnivNNReal μ : ℝ)) ^ (2 : ℝ≥0∞).toReal⁻¹ * (ε / (2 * (T + 1))) < ε := by
    rw [e, mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  exact_mod_cast h2

theorem dataC_cont : Continuous (S.dataC m) :=
  lp_cont (S.dataC_mem m) fun q0 _ hε => S.WΓ_unif q0 hε

theorem dataM_cont : Continuous (S.dataM m) := by
  refine lp_cont (S.dataM_mem m) fun q0 ε hε => ?_
  filter_upwards [S.WΓ_unif q0 hε] with q hq x
  have h1 := abs_norm_sub_norm_le (S.GΓ q x) (S.GΓ q0 x)
  have h2 : S.GΓ q x - S.GΓ q0 x = S.WΓ q x - S.WΓ q0 x := by unfold GΓ; ring
  have h3 : S.MΓ q x - S.MΓ q0 x = ‖S.GΓ q x‖ - ‖S.GΓ q0 x‖ := by unfold MΓ; ring
  rw [h2] at h1
  rw [h3, Real.norm_eq_abs]; exact h1.trans (hq x)

/-- **The inequality of cor:minimax**. -/
theorem cor_minimax_full [Nonempty S.KK] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : S.KK → H} (hι : Function.Injective ι) (ε : ℝ) :
    (invMod (range ι) (Function.extend ι (S.dataM m) 0) (2 * ε) / 2 ≤
        minimaxRisk (range ι) (Function.extend ι (S.dataM m) 0) ε ∧
      minimaxRisk (range ι) (Function.extend ι (S.dataM m) 0) ε ≤
        invMod (range ι) (Function.extend ι (S.dataM m) 0) (2 * ε)) ∧
    (invMod (range ι) (Function.extend ι (S.dataC m) 0) (2 * ε) / 2 ≤
        minimaxRisk (range ι) (Function.extend ι (S.dataC m) 0) ε ∧
      minimaxRisk (range ι) (Function.extend ι (S.dataC m) 0) ε ≤
        invMod (range ι) (Function.extend ι (S.dataC m) 0) (2 * ε)) := by
  haveI : CompactSpace S.KK := isCompact_iff_compactSpace.mp (KsetR_compact S.hK S.hs)
  exact ⟨minimax_abstract hι (S.dataM_cont m) ε, minimax_abstract hι (S.dataC_cont m) ε⟩

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.cor_minimax_full
