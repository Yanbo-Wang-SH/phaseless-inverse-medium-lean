import PaperVerify.IM8KCompact
import PaperVerify.IM8AnalyticConcrete

/-!
# lem:analytic on the parameter set `𝒦` ((d) proved)

`IM8AnalyticConcrete.lem_analytic_concrete` requires the parameters to lie in a compact space. Take `P = 𝒦`
(`IM8KClosed.Kset`, `V = ℝ³`, `s ≥ 2`); `IM8KCompact.Kset_compact` (`θ = 1/4`) gives compactness, and
the parameter map is the inclusion `𝒦 ↪ C_b(ℝ³;ℂ)`.
* **`lem_analytic_K`**: for all `q ∈ 𝒦`, `W_q` is holomorphic on `ℰ_η × ℰ_η`, `|W_q| ≤ Λ₀` (independent of `q`),
  `W_q(x,y) = W_q(y,x)`, and `W_q` is uniformly continuous in `q` (`C⁰` topology). The only remaining
  hypothesis is (b) (`I − VQ_q` injective).
-/

open MeasureTheory Metric Topology Filter
open scoped BoundedContinuousFunction

local notation "R3" => EuclideanSpace ℝ (Fin 3)

namespace PaperVerify.IM8

theorem Kset_compactSpace {K : Set R3} (hK : IsCompact K) {s M : ℝ} (hs : 2 ≤ s) :
    CompactSpace (Kset K s M) := by
  have hd : (Module.finrank ℝ R3 : ℝ) < 2 * (s - 1 / 4) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]; push_cast; linarith
  exact isCompact_iff_compactSpace.mp (Kset_compact hK (by norm_num) (by norm_num) hd)

/-- **lem:analytic (on `𝒦`, assuming (b))**. -/
theorem lem_analytic_K (kk : ℝ) {D Er : Set R3} (hDm : MeasurableSet D) {R : ℝ}
    (hD : D ⊆ ball 0 R) {d0 CD η : ℝ} (hd0 : 0 < d0) (hη : 0 < η)
    (hdist : ∀ e ∈ Er, ∀ x ∈ D, d0 ≤ ‖e - x‖ ∧ ‖e - x‖ ≤ CD)
    (hsmall : 4 * CD * η + 4 * η ^ 2 ≤ d0 ^ 2 / 2)
    {K : Set R3} (hK : IsCompact K) {s M : ℝ} (hs : 2 ≤ s)
    (hinj : ∀ q : Kset K s M, ∀ v, Vc kk hDm hD (Qmul D q.1 v) = v → v = 0) :
    ∃ Λ0 : ℝ,
      (∀ q : Kset K s M, DifferentiableOn ℂ
        (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => Wq kk hDm hD q.1 p.1 p.2)
        (Eeta Er η ×ˢ Eeta Er η)) ∧
      (∀ q : Kset K s M, ∀ x ∈ Eeta Er η, ∀ y ∈ Eeta Er η, ‖Wq kk hDm hD q.1 x y‖ ≤ Λ0) ∧
      (∀ q : Kset K s M, ∀ x y, Wq kk hDm hD q.1 x y = Wq kk hDm hD q.1 y x) ∧
      (∀ q0 : Kset K s M, ∀ ε > 0, ∀ᶠ q in 𝓝 q0, ∀ x ∈ Eeta Er η, ∀ y ∈ Eeta Er η,
        ‖Wq kk hDm hD q.1 x y - Wq kk hDm hD q0.1 x y‖ ≤ ε) := by
  haveI := Kset_compactSpace (M := M) hK hs
  exact lem_analytic_concrete kk hDm hD hd0 hη hdist hsmall (fun q : Kset K s M => q.1)
    continuous_subtype_val hinj

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Kset_compactSpace
#print axioms PaperVerify.IM8.lem_analytic_K
