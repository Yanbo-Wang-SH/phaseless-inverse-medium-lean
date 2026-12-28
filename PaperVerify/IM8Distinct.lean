import Mathlib

/-!
# th:sample, Step 1: choosing distinct points in sets of positive measure for an atomless measure

Used for neighbourhoods of positive measure under the atomless measure ν: `μ` atomless (Mathlib's
`NullSingletonClass`: singletons are null), `μ S > 0`, `F` finite (the points already chosen) ⇒ for every `k`
there are `k` distinct points of `S` not in `F`.
-/

open MeasureTheory

namespace PaperVerify.IM8

theorem exists_finset_avoid {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [NullSingletonClass μ]
    {S : Set α} (hS : 0 < μ S) (F : Finset α) (k : ℕ) :
    ∃ T : Finset α, T.card = k ∧ (T : Set α) ⊆ S ∧ Disjoint T F := by
  have hpos : 0 < μ (S \ F) := by
    have h0 : μ (F : Set α) = 0 := (F.finite_toSet).measure_zero μ
    have : μ S ≤ μ (S \ F) + μ F := by
      calc μ S ≤ μ ((S \ F) ∪ F) := measure_mono (fun x hx => by
            by_cases h : x ∈ (F : Set α)
            · exact Or.inr h
            · exact Or.inl ⟨hx, h⟩)
        _ ≤ μ (S \ F) + μ F := measure_union_le _ _
    rw [h0, add_zero] at this
    exact lt_of_lt_of_le hS this
  have hinf : (S \ (F : Set α)).Infinite := fun hfin => by
    rw [hfin.measure_zero μ] at hpos; exact lt_irrefl _ hpos
  obtain ⟨T, hT, hcard⟩ := hinf.exists_subset_card_eq k
  refine ⟨T, hcard, fun x hx => (hT hx).1, ?_⟩
  rw [Finset.disjoint_left]
  intro x hx hxF
  exact (hT hx).2 hxF

end PaperVerify.IM8

#print axioms PaperVerify.IM8.exists_finset_avoid
