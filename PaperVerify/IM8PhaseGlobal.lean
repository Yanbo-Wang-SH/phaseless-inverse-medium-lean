import PaperVerify.IM8PatchGlobal

/-!
# th:phase, Step 3: Hölder bound on all of `Γ²`

* **`phase_global`**: `X` (that is, `Γ²`) is compact and connected, every point has the local propagation
  property, and the bound holds on some nonempty open set (the pairs from Step 2 whose endpoints lie in one
  chart and satisfy the strict inequalities) ⇒ the bound holds on all of `X`, with an exponent `≤ 1`;
* **`extend_delta`**: `|F| ≤ Cδ^β` for `δ ≤ 1`, and `|F| ≤ M` always (lem:analytic) ⇒ for all `δ ≥ 0`,
  `|F| ≤ max(C, M) δ^β` (for `δ > 1` the paper also uses lem:analytic directly).
-/

namespace PaperVerify.IM8

variable {X Θ : Type*} [TopologicalSpace X] {H : Θ → X → ℝ} {δ : Θ → ℝ}

theorem phase_global [CompactSpace X] [PreconnectedSpace X] (hδ : ∀ θ, 0 ≤ δ θ ∧ δ θ ≤ 1)
    (hloc : LocalProp H δ Set.univ)
    (hstart : ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ Good H δ Set.univ V) :
    ∃ C β : ℝ, 0 < β ∧ β ≤ 1 ∧ ∀ θ x, |H θ x| ≤ C * δ θ ^ β := by
  obtain ⟨C, β, hβ, hb⟩ := good_compact hδ hloc hstart isCompact_univ
  refine ⟨max C 0, min β 1, lt_min hβ one_pos, min_le_right _ _, fun θ x => ?_⟩
  exact weaken hδ (lt_min hβ one_pos) (min_le_left _ _) (le_max_left _ _) (le_max_right _ _) θ
    (hb θ trivial x trivial)

theorem extend_delta {F d C M β : ℝ} (hd : 0 ≤ d) (hβ : 0 ≤ β)
    (hsmall : d ≤ 1 → |F| ≤ C * d ^ β) (hM : |F| ≤ M) : |F| ≤ max C M * d ^ β := by
  have hM0 : 0 ≤ M := (abs_nonneg F).trans hM
  rcases le_or_gt d 1 with h1 | h1
  · have h0 : 0 ≤ d ^ β := Real.rpow_nonneg hd _
    exact (hsmall h1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)
  · have hone : 1 ≤ d ^ β := Real.one_le_rpow h1.le hβ
    calc |F| ≤ M := hM
      _ ≤ max C M := le_max_right _ _
      _ = max C M * 1 := (mul_one _).symm
      _ ≤ max C M * d ^ β := mul_le_mul_of_nonneg_left hone (hM0.trans (le_max_right _ _))

end PaperVerify.IM8

#print axioms PaperVerify.IM8.phase_global
#print axioms PaperVerify.IM8.extend_delta
