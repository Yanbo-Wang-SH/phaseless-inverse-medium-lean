import Mathlib

/-!
# th:phase / lem:patch, step 1: selecting a set by Chebyshev's inequality

In the paper, `‖H‖_{L²} ≤ Cδ` on the intersection, and Chebyshev's inequality gives a measurable subset `F` of
volume at least `c > 0` on which `|H| ≤ Cδ` pointwise, also when `δ = 0`, after discarding a null set.
* **`cheb_set`**: `U` measurable, `m₀ ≤ μ(U)` (`m₀ > 0`), `∫_U |H|² ≤ ε` (`ε ≥ 0`) ⇒
  `m₀/2 ≤ μ(U ∩ {|H|² ≤ 2ε/m₀})`. For `ε = 0` the set is `U ∩ {H = 0}`, of measure `= μ(U)`.
-/

open MeasureTheory

namespace PaperVerify.IM8

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem cheb_set {U : Set α} (hU : MeasurableSet U) {H : α → ℝ}
    (hH : AEMeasurable (fun x => ENNReal.ofReal (H x ^ 2)) (μ.restrict U)) {m₀ ε : ℝ} (hm : 0 < m₀)
    (hε : 0 ≤ ε) (hmU : ENNReal.ofReal m₀ ≤ μ U)
    (hint : ∫⁻ x in U, ENNReal.ofReal (H x ^ 2) ∂μ ≤ ENNReal.ofReal ε) :
    ENNReal.ofReal (m₀ / 2) ≤ μ (U ∩ {x | H x ^ 2 ≤ 2 * ε / m₀}) := by
  set f : α → ENNReal := fun x => ENNReal.ofReal (H x ^ 2) with hf
  have hm2 : ENNReal.ofReal m₀ = ENNReal.ofReal (m₀ / 2) + ENNReal.ofReal (m₀ / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  -- the bad set has measure ≤ m₀/2
  have hbad : μ (U ∩ {x | 2 * ε / m₀ < H x ^ 2}) ≤ ENNReal.ofReal (m₀ / 2) := by
    rcases hε.lt_or_eq with hεp | hε0
    · set t : ENNReal := ENNReal.ofReal (2 * ε / m₀) with ht
      have ht0 : t ≠ 0 := by rw [ht]; simp; positivity
      have htt : t ≠ ⊤ := ENNReal.ofReal_ne_top
      have hmk := meas_ge_le_lintegral_div hH ht0 htt
      have hsub : U ∩ {x | 2 * ε / m₀ < H x ^ 2} ⊆ {x | t ≤ f x} ∩ U := by
        intro x ⟨hxU, hx⟩
        refine ⟨?_, hxU⟩
        simp only [Set.mem_setOf_eq, hf, ht]
        exact ENNReal.ofReal_le_ofReal hx.le
      calc μ (U ∩ {x | 2 * ε / m₀ < H x ^ 2}) ≤ μ ({x | t ≤ f x} ∩ U) := measure_mono hsub
        _ = μ.restrict U {x | t ≤ f x} := (Measure.restrict_apply' hU).symm
        _ ≤ (∫⁻ x in U, f x ∂μ) / t := hmk
        _ ≤ ENNReal.ofReal ε / t := ENNReal.div_le_div_right hint _
        _ = ENNReal.ofReal (m₀ / 2) := by
            rw [ht, ← ENNReal.ofReal_div_of_pos (by positivity)]
            congr 1; field_simp
    · subst hε0
      have hz : ∫⁻ x in U, f x ∂μ = 0 := le_antisymm (by simpa using hint) zero_le
      have hae := (lintegral_eq_zero_iff' hH).mp hz
      have hnull : μ.restrict U {x | f x ≠ 0} = 0 := by
        have := ae_iff.mp hae
        simpa [Pi.zero_apply] using this
      have hsub : U ∩ {x | 2 * 0 / m₀ < H x ^ 2} ⊆ {x | f x ≠ 0} ∩ U := by
        intro x ⟨hxU, hx⟩
        refine ⟨?_, hxU⟩
        simp only [Set.mem_setOf_eq, hf, ne_eq, ENNReal.ofReal_eq_zero, not_le]
        simpa using hx
      calc μ (U ∩ {x | 2 * 0 / m₀ < H x ^ 2}) ≤ μ ({x | f x ≠ 0} ∩ U) := measure_mono hsub
        _ = μ.restrict U {x | f x ≠ 0} := (Measure.restrict_apply' hU).symm
        _ = 0 := hnull
        _ ≤ _ := zero_le
  have hcover : μ U ≤ μ (U ∩ {x | H x ^ 2 ≤ 2 * ε / m₀}) + μ (U ∩ {x | 2 * ε / m₀ < H x ^ 2}) := by
    calc μ U = μ ((U ∩ {x | H x ^ 2 ≤ 2 * ε / m₀}) ∪ (U ∩ {x | 2 * ε / m₀ < H x ^ 2})) := by
          congr 1; ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
          constructor
          · intro hx; rcases le_or_gt (H x ^ 2) (2 * ε / m₀) with h | h
            · exact Or.inl ⟨hx, h⟩
            · exact Or.inr ⟨hx, h⟩
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      _ ≤ _ := measure_union_le _ _
  have h1 : ENNReal.ofReal (m₀ / 2) + ENNReal.ofReal (m₀ / 2) ≤
      μ (U ∩ {x | H x ^ 2 ≤ 2 * ε / m₀}) + ENNReal.ofReal (m₀ / 2) := by
    rw [← hm2]; exact hmU.trans (hcover.trans (add_le_add le_rfl hbad))
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h1

end PaperVerify.IM8

#print axioms PaperVerify.IM8.cheb_set
