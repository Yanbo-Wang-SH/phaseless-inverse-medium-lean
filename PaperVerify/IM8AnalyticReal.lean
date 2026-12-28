import PaperVerify.IM8AnalyticK

/-!
# lem:analytic on the **real-valued** parameter set

The parameter set of `IM8AnalyticK.lem_analytic_K` allows complex-valued `q`, for which hypothesis (b)
(`I − VQ_q` injective) may fail. The `𝒦` of the paper is real-valued; here we take
`KsetR = 𝒦 ∩ {q real-valued}` (closed, compact), and hypothesis (b) is imposed only for real-valued `q`.
* `KsetR_compact`; **`lem_analytic_KR`**: the four conclusions hold for all real-valued `q ∈ 𝒦`.
  This is the version used in the sequel.
-/

open MeasureTheory Metric Topology Filter
open scoped BoundedContinuousFunction

local notation "R3" => EuclideanSpace ℝ (Fin 3)

namespace PaperVerify.IM8

/-- The set `𝒦` of the paper (real-valued). -/
noncomputable def KsetR (K : Set R3) (s M : ℝ) : Set (R3 →ᵇ ℂ) := Kset K s M ∩ {q | ∀ x, (q x).im = 0}

theorem KsetR_compact {K : Set R3} (hK : IsCompact K) {s M : ℝ} (hs : 2 ≤ s) :
    IsCompact (KsetR K s M) := by
  have h1 : IsCompact (Kset K s M) := by
    haveI := Kset_compactSpace (M := M) hK hs
    exact isCompact_iff_compactSpace.mpr inferInstance
  have h2 : IsClosed {q : R3 →ᵇ ℂ | ∀ x, (q x).im = 0} := by
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun x => ?_
    have hc : Continuous fun q : R3 →ᵇ ℂ => (q x).im :=
      Complex.continuous_im.comp (continuous_eval_const x)
    exact isClosed_eq hc continuous_const
  exact h1.inter_right h2

/-- **lem:analytic (real-valued `𝒦`, assuming (b))**. -/
theorem lem_analytic_KR (kk : ℝ) {D Er : Set R3} (hDm : MeasurableSet D) {R : ℝ}
    (hD : D ⊆ ball 0 R) {d0 CD η : ℝ} (hd0 : 0 < d0) (hη : 0 < η)
    (hdist : ∀ e ∈ Er, ∀ x ∈ D, d0 ≤ ‖e - x‖ ∧ ‖e - x‖ ≤ CD)
    (hsmall : 4 * CD * η + 4 * η ^ 2 ≤ d0 ^ 2 / 2)
    {K : Set R3} (hK : IsCompact K) {s M : ℝ} (hs : 2 ≤ s)
    (hinj : ∀ q ∈ KsetR K s M, ∀ v, Vc kk hDm hD (Qmul D q v) = v → v = 0) :
    ∃ Λ0 : ℝ,
      (∀ q ∈ KsetR K s M, DifferentiableOn ℂ
        (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => Wq kk hDm hD q p.1 p.2)
        (Eeta Er η ×ˢ Eeta Er η)) ∧
      (∀ q ∈ KsetR K s M, ∀ x ∈ Eeta Er η, ∀ y ∈ Eeta Er η, ‖Wq kk hDm hD q x y‖ ≤ Λ0) ∧
      (∀ q ∈ KsetR K s M, ∀ x y, Wq kk hDm hD q x y = Wq kk hDm hD q y x) ∧
      (∀ q0 : KsetR K s M, ∀ ε > 0, ∀ᶠ q in 𝓝 q0, ∀ x ∈ Eeta Er η, ∀ y ∈ Eeta Er η,
        ‖Wq kk hDm hD q.1 x y - Wq kk hDm hD q0.1 x y‖ ≤ ε) := by
  haveI : CompactSpace (KsetR K s M) := isCompact_iff_compactSpace.mp (KsetR_compact hK hs)
  obtain ⟨Λ, h1, h2, h3, h4⟩ := lem_analytic_concrete kk hDm hD hd0 hη hdist hsmall
    (fun q : KsetR K s M => q.1) continuous_subtype_val (fun q v hv => hinj q.1 q.2 v hv)
  exact ⟨Λ, fun q hq => h1 ⟨q, hq⟩, fun q hq => h2 ⟨q, hq⟩, fun q hq => h3 ⟨q, hq⟩, h4⟩

end PaperVerify.IM8

#print axioms PaperVerify.IM8.KsetR_compact
#print axioms PaperVerify.IM8.lem_analytic_KR
