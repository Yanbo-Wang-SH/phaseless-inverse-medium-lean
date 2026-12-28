import Mathlib

/-!
# Global part of lem:patch: from one box to the compact set `E`

Abstract form. `H θ : X → ℝ`, `δ θ ∈ [0,1]` (`θ` ranges over `q₁, q₂, U`),
`Good T S`: there are `C, β > 0` independent of `θ ∈ T` such that `|H θ| ≤ C δ(θ)^β` on `S`.
* `good_union`, `good_union_param`, `good_biUnion`, `good_biUnion_param`: finite unions (take the largest `C` and
  the smallest `β`; this uses `δ ≤ 1`);
* **`good_everywhere`**: `X` is connected, every point has an open neighborhood `W` such that if some nonempty open
  subset of `W` is good then `W` is good (Step 2 in the paper: propagation within a box), and some nonempty open
  set is good (Step 1) ⇒ every point has a good open neighborhood.
  The proof shows that the set of good points is open and closed, in place of the paper's path covered by a finite
  chain of coordinate boxes;
* **`good_compact`**: the compact set `E` is good (finite subcover, with the smallest resulting exponent);
* **`lem_patch_global`**: the parameters are divided into finitely many classes (only finitely many starting cubes
  are possible), each with its own starting open set ⇒ `E` is good for all parameters.
-/

namespace PaperVerify.IM8

variable {X Θ : Type*} [TopologicalSpace X] (H : Θ → X → ℝ) (δ : Θ → ℝ)

def Good (T : Set Θ) (S : Set X) : Prop :=
  ∃ C β : ℝ, 0 < β ∧ ∀ θ ∈ T, ∀ x ∈ S, |H θ x| ≤ C * δ θ ^ β

variable {H δ}

theorem good_mono {T T' : Set Θ} {S S' : Set X} (hT : T' ⊆ T) (hS : S' ⊆ S) (h : Good H δ T S) :
    Good H δ T' S' := by
  obtain ⟨C, β, hβ, hb⟩ := h
  exact ⟨C, β, hβ, fun θ hθ x hx => hb θ (hT hθ) x (hS hx)⟩

theorem good_empty (T : Set Θ) : Good H δ T (∅ : Set X) := ⟨0, 1, one_pos, by simp⟩

theorem good_empty_param (S : Set X) : Good H δ (∅ : Set Θ) S := ⟨0, 1, one_pos, by simp⟩

/-- Passing to a larger `C` and a smaller `β`. -/
theorem weaken (hδ : ∀ θ, 0 ≤ δ θ ∧ δ θ ≤ 1) {C C' β β' : ℝ} (hβ' : 0 < β') (hββ : β' ≤ β)
    (hCC : C ≤ C') (hC' : 0 ≤ C') (θ : Θ) {a : ℝ} (ha : a ≤ C * δ θ ^ β) :
    a ≤ C' * δ θ ^ β' := by
  have h1 : δ θ ^ β ≤ δ θ ^ β' :=
    Real.rpow_le_rpow_of_exponent_ge' (hδ θ).1 (hδ θ).2 hβ'.le hββ
  have h0 : 0 ≤ δ θ ^ β := Real.rpow_nonneg (hδ θ).1 _
  calc a ≤ C * δ θ ^ β := ha
    _ ≤ C' * δ θ ^ β := mul_le_mul_of_nonneg_right hCC h0
    _ ≤ C' * δ θ ^ β' := mul_le_mul_of_nonneg_left h1 hC'

theorem good_union (hδ : ∀ θ, 0 ≤ δ θ ∧ δ θ ≤ 1) {T : Set Θ} {S₁ S₂ : Set X}
    (h₁ : Good H δ T S₁) (h₂ : Good H δ T S₂) : Good H δ T (S₁ ∪ S₂) := by
  obtain ⟨C₁, β₁, hβ₁, hb₁⟩ := h₁
  obtain ⟨C₂, β₂, hβ₂, hb₂⟩ := h₂
  refine ⟨max (max C₁ C₂) 0, min β₁ β₂, lt_min hβ₁ hβ₂, fun θ hθ x hx => ?_⟩
  rcases hx with hx | hx
  · exact weaken hδ (lt_min hβ₁ hβ₂) (min_le_left _ _)
      ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _) θ (hb₁ θ hθ x hx)
  · exact weaken hδ (lt_min hβ₁ hβ₂) (min_le_right _ _)
      ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _) θ (hb₂ θ hθ x hx)

theorem good_union_param (hδ : ∀ θ, 0 ≤ δ θ ∧ δ θ ≤ 1) {T₁ T₂ : Set Θ} {S : Set X}
    (h₁ : Good H δ T₁ S) (h₂ : Good H δ T₂ S) : Good H δ (T₁ ∪ T₂) S := by
  obtain ⟨C₁, β₁, hβ₁, hb₁⟩ := h₁
  obtain ⟨C₂, β₂, hβ₂, hb₂⟩ := h₂
  refine ⟨max (max C₁ C₂) 0, min β₁ β₂, lt_min hβ₁ hβ₂, fun θ hθ x hx => ?_⟩
  rcases hθ with hθ | hθ
  · exact weaken hδ (lt_min hβ₁ hβ₂) (min_le_left _ _)
      ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _) θ (hb₁ θ hθ x hx)
  · exact weaken hδ (lt_min hβ₁ hβ₂) (min_le_right _ _)
      ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _) θ (hb₂ θ hθ x hx)

theorem good_biUnion (hδ : ∀ θ, 0 ≤ δ θ ∧ δ θ ≤ 1) {ι : Type*} (t : Finset ι) (S : ι → Set X)
    {T : Set Θ} (h : ∀ i ∈ t, Good H δ T (S i)) : Good H δ T (⋃ i ∈ t, S i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using good_empty T
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert]
    exact good_union hδ (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem good_biUnion_param (hδ : ∀ θ, 0 ≤ δ θ ∧ δ θ ≤ 1) {ι : Type*} (t : Finset ι)
    (T : ι → Set Θ) {S : Set X} (h : ∀ i ∈ t, Good H δ (T i) S) : Good H δ (⋃ i ∈ t, T i) S := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using good_empty_param S
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert]
    exact good_union_param hδ (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Propagation within each open set (Step 2 in the paper). -/
def LocalProp (H : Θ → X → ℝ) (δ : Θ → ℝ) (T : Set Θ) : Prop :=
  ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
    ∀ V : Set X, IsOpen V → V ⊆ W → V.Nonempty → Good H δ T V → Good H δ T W

theorem good_everywhere [PreconnectedSpace X] {T : Set Θ} (hloc : LocalProp H δ T)
    (hstart : ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ Good H δ T V) :
    ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ Good H δ T W := by
  set G : Set X := {x | ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ Good H δ T W} with hG
  have hopen : IsOpen G := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨W, hWo, hxW, hWg⟩
    exact ⟨W, fun y hy => ⟨W, hWo, hy, hWg⟩, hWo, hxW⟩
  have hclosed : IsClosed G := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    obtain ⟨W, hWo, hxW, hprop⟩ := hloc x
    obtain ⟨y, hyW, ⟨V, hVo, hyV, hVg⟩⟩ := mem_closure_iff.mp hx W hWo hxW
    have hgood : Good H δ T (V ∩ W) := good_mono le_rfl Set.inter_subset_left hVg
    exact ⟨W, hWo, hxW, hprop (V ∩ W) (hVo.inter hWo) Set.inter_subset_right ⟨y, hyV, hyW⟩ hgood⟩
  obtain ⟨V, hVo, ⟨v, hv⟩, hVg⟩ := hstart
  have hne : G.Nonempty := ⟨v, V, hVo, hv, hVg⟩
  have huniv := (IsClopen.eq_univ ⟨hclosed, hopen⟩ hne)
  intro x
  have : x ∈ G := by rw [huniv]; trivial
  exact this

theorem good_compact [PreconnectedSpace X] (hδ : ∀ θ, 0 ≤ δ θ ∧ δ θ ≤ 1) {T : Set Θ}
    (hloc : LocalProp H δ T) (hstart : ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ Good H δ T V)
    {E : Set X} (hE : IsCompact E) : Good H δ T E := by
  have hall := good_everywhere hloc hstart
  choose W hWo hxW hWg using hall
  obtain ⟨t, ht⟩ := hE.elim_finite_subcover W hWo (fun x _ => Set.mem_iUnion.mpr ⟨x, hxW x⟩)
  exact good_mono le_rfl ht (good_biUnion hδ t W (fun i _ => hWg i))

/-- **Global assembly of lem:patch**: the parameters are divided into finitely many classes, each with a starting
open set. -/
theorem lem_patch_global [PreconnectedSpace X] (hδ : ∀ θ, 0 ≤ δ θ ∧ δ θ ≤ 1) {ι : Type*}
    (t : Finset ι) (T : ι → Set Θ) (hcover : ∀ θ : Θ, ∃ i ∈ t, θ ∈ T i)
    (hloc : ∀ i ∈ t, LocalProp H δ (T i))
    (hstart : ∀ i ∈ t, ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ Good H δ (T i) V)
    {E : Set X} (hE : IsCompact E) : Good H δ Set.univ E := by
  have h := good_biUnion_param hδ t T (fun i hi => good_compact hδ (hloc i hi) (hstart i hi) hE)
  refine good_mono (fun θ _ => ?_) le_rfl h
  obtain ⟨i, hi, hθ⟩ := hcover θ
  exact Set.mem_biUnion hi hθ

end PaperVerify.IM8

#print axioms PaperVerify.IM8.good_everywhere
#print axioms PaperVerify.IM8.good_compact
#print axioms PaperVerify.IM8.lem_patch_global
