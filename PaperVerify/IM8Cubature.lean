import Mathlib

/-!
# th:sample, step 1: positive cubature (Carathéodory)

In the paper, a positive cubature [BT, Theorem 2] gives `J ≤ d_n` nodes `z_j* ∈ supp ν` and positive weights
with sum 1 that integrate all polynomials of degree ≤ n exactly; this also follows from Carathéodory's convex
hull theorem applied to the vector of nonconstant monomials.

Here the general form is proved: if `ν` is a probability measure concentrated almost everywhere on a compact set
`K` and `φ_1, …, φ_M` are continuous and integrable, then there are `J ≤ M + 1` nodes `z_j ∈ K` and positive
weights `w_j` with sum 1 such that `Σ_j w_j φ_k(z_j) = ∫ φ_k dν` for all `k`.
Taking for `φ` the `d_n − 1` nonconstant monomials gives `J ≤ d_n`; constants are covered by `Σ w_j = 1` and
linear combinations by linearity.

* `isCompact_convexHull_of_isCompact`: the convex hull of a compact set in a finite-dimensional space is compact
  (Mathlib has only the case of finite sets);
* `pos_cubature`: the statement above;
* `rounding_bound`, `rounding_count`: the two inequalities used when the weights are rounded to `⌈m w_j/2⌉` points.
-/

open MeasureTheory Set Finset

namespace PaperVerify.IM8

section Hull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The convex hull of a compact set in a finite-dimensional space is compact. -/
theorem isCompact_convexHull_of_isCompact {S : Set E} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  classical
  rcases S.eq_empty_or_nonempty with h0 | ⟨s0, hs0⟩
  · rw [h0, convexHull_empty]; exact isCompact_empty
  set n := Module.finrank ℝ E + 1 with hn
  set Ψ : (Fin n → ℝ) × (Fin n → E) → E := fun p => ∑ i, p.1 i • p.2 i with hΨ
  have hΨc : Continuous Ψ := by
    simp only [hΨ]
    fun_prop
  set A1 : Set (Fin n → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} with hA1
  have hA1c : IsCompact A1 := by
    refine (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      ?_ ?_
    · have h1 : IsClosed {w : Fin n → ℝ | ∀ i, 0 ≤ w i} := by
        simp only [Set.setOf_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {w : Fin n → ℝ | ∑ i, w i = 1} :=
        isClosed_eq (by fun_prop) continuous_const
      exact h1.inter h2
    · intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      rw [← hw.2]
      exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
  set A := A1 ×ˢ Set.pi univ (fun _ : Fin n => S) with hA
  have hAc : IsCompact A := IsCompact.prod hA1c (isCompact_univ_pi fun _ => hS)
  have heq : convexHull ℝ S = Ψ '' A := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι, _, z, w, hzS, hind, hwpos, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ Fintype.card (Fin n) := by
        rw [Fintype.card_fin]
        have h1 := hind.card_le_finrank_succ
        have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
        omega
      obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
      set w' : Fin n → ℝ := Function.extend f w 0 with hw'
      set z' : Fin n → E := Function.extend f z (fun _ => s0) with hz'
      have hw'f : ∀ i, w' (f i) = w i := fun i => f.injective.extend_apply w 0 i
      have hz'f : ∀ i, z' (f i) = z i := fun i => f.injective.extend_apply z _ i
      have hw'0 : ∀ j, (¬∃ i, f i = j) → w' j = 0 := fun j hj => by
        rw [hw', Function.extend_apply' _ _ _ hj]; rfl
      have hz'0 : ∀ j, (¬∃ i, f i = j) → z' j = s0 := fun j hj => by
        rw [hz', Function.extend_apply' _ _ _ hj]
      have hsum : ∀ g : Fin n → E, (∀ j, (¬∃ i, f i = j) → g j = 0) →
          ∑ j, g j = ∑ i, g (f i) := by
        intro g hg
        rw [← Finset.sum_map univ f g]
        refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hg j ?_).symm
        rintro ⟨i, rfl⟩
        exact hj (Finset.mem_map_of_mem f (Finset.mem_univ i))
      have hsumR : ∀ g : Fin n → ℝ, (∀ j, (¬∃ i, f i = j) → g j = 0) →
          ∑ j, g j = ∑ i, g (f i) := by
        intro g hg
        rw [← Finset.sum_map univ f g]
        refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hg j ?_).symm
        rintro ⟨i, rfl⟩
        exact hj (Finset.mem_map_of_mem f (Finset.mem_univ i))
      refine ⟨(w', z'), ⟨⟨fun j => ?_, ?_⟩, fun j _ => ?_⟩, ?_⟩
      · show 0 ≤ w' j
        by_cases hj : ∃ i, f i = j
        · obtain ⟨i, rfl⟩ := hj; rw [hw'f]; exact (hwpos i).le
        · rw [hw'0 j hj]
      · show ∑ j, w' j = 1
        rw [hsumR w' hw'0]; simp only [hw'f]; exact hw1
      · show z' j ∈ S
        by_cases hj : ∃ i, f i = j
        · obtain ⟨i, rfl⟩ := hj; rw [hz'f]; exact hzS ⟨i, rfl⟩
        · rw [hz'0 j hj]; exact hs0
      · show ∑ j, w' j • z' j = x
        rw [hsum (fun j => w' j • z' j) (fun j hj => by rw [hw'0 j hj, zero_smul])]
        simp only [hw'f, hz'f]
        exact hwz
    · rintro _ ⟨⟨w, z⟩, ⟨⟨hw0, hw1⟩, hz⟩, rfl⟩
      exact (convex_convexHull ℝ S).sum_mem (fun i _ => hw0 i) hw1
        (fun i _ => subset_convexHull ℝ S (hz i (Set.mem_univ i)))
  rw [heq]
  exact hAc.image hΨc

end Hull

/-- **Positive cubature** (Carathéodory proof of [BT, Theorem 2]). -/
theorem pos_cubature {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {K : Set X} (hK : IsCompact K) (hKν : ∀ᵐ x ∂ν, x ∈ K) {M : ℕ}
    (φ : Fin M → X → ℝ) (hφ : ∀ k, Continuous (φ k)) (hint : ∀ k, Integrable (φ k) ν) :
    ∃ (ι : Type) (_ : Fintype ι) (z : ι → X) (w : ι → ℝ),
      Fintype.card ι ≤ M + 1 ∧ (∀ i, z i ∈ K) ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      ∀ k, ∑ i, w i * φ k (z i) = ∫ x, φ k x ∂ν := by
  classical
  set Φ : X → (Fin M → ℝ) := fun x k => φ k x with hΦ
  have hΦc : Continuous Φ := continuous_pi hφ
  have hΦi : Integrable Φ ν := Integrable.of_eval hint
  set S := Φ '' K with hS
  have hSc : IsCompact S := hK.image hΦc
  have hC : IsClosed (convexHull ℝ S) := (isCompact_convexHull_of_isCompact hSc).isClosed
  have hmem : ∫ x, Φ x ∂ν ∈ convexHull ℝ S :=
    (convex_convexHull ℝ S).integral_mem hC
      (hKν.mono fun x hx => subset_convexHull ℝ S ⟨x, hx, rfl⟩) hΦi
  obtain ⟨ι, _, y, w, hyS, hind, hwpos, hw1, hwy⟩ := eq_pos_convex_span_of_mem_convexHull hmem
  have hpre : ∀ i, ∃ x ∈ K, Φ x = y i := fun i => hyS ⟨i, rfl⟩
  choose z hzK hzy using hpre
  have hcard : Fintype.card ι ≤ M + 1 := by
    have h1 := hind.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range y))
    rw [Module.finrank_fin_fun] at h2
    omega
  -- reduce to the universe Type
  obtain ⟨e⟩ : Nonempty (ι ≃ Fin (Fintype.card ι)) := ⟨Fintype.equivFin ι⟩
  refine ⟨Fin (Fintype.card ι), inferInstance, fun j => z (e.symm j), fun j => w (e.symm j),
    by simpa using hcard, fun j => hzK _, fun j => hwpos _, ?_, fun k => ?_⟩
  · rw [← hw1]; exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  · have hk := congrFun hwy k
    rw [Finset.sum_apply] at hk
    have hcomp : (∫ x, Φ x ∂ν) k = ∫ x, φ k x ∂ν :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) k).integral_comp_comm
        hΦi).symm
    rw [hcomp] at hk
    rw [← hk]
    refine Fintype.sum_equiv e.symm _ _ fun j => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← hzy]

/-- Rounding: `Σ_j w_j a_j ≤ (2/m) Σ_j ⌈m w_j/2⌉ a_j` for `a_j ≥ 0`. -/
theorem rounding_bound {ι : Type*} [Fintype ι] {m : ℕ} (hm : 0 < m) (w a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    ∑ i, w i * a i ≤ 2 / m * ∑ i, (⌈m * w i / 2⌉₊ : ℝ) * a i := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : m * w i / 2 ≤ (⌈m * w i / 2⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : w i ≤ 2 / m * (⌈m * w i / 2⌉₊ : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm']; linarith
  calc w i * a i ≤ 2 / m * (⌈m * w i / 2⌉₊ : ℝ) * a i := mul_le_mul_of_nonneg_right h2 (ha i)
    _ = 2 / m * ((⌈m * w i / 2⌉₊ : ℝ) * a i) := by ring

/-- Count: `Σ_j ⌈m w_j/2⌉ ≤ m/2 + J` for nonnegative weights with sum 1. -/
theorem rounding_count {ι : Type*} [Fintype ι] (m : ℕ) (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) :
    ∑ i, (⌈m * w i / 2⌉₊ : ℝ) ≤ m / 2 + Fintype.card ι := by
  have h : ∀ i, (⌈m * w i / 2⌉₊ : ℝ) ≤ m * w i / 2 + 1 := fun i =>
    (Nat.ceil_lt_add_one (by have := hw0 i; positivity)).le
  calc ∑ i, (⌈m * w i / 2⌉₊ : ℝ) ≤ ∑ i, (m * w i / 2 + 1) := Finset.sum_le_sum fun i _ => h i
    _ = m / 2 * ∑ i, w i + Fintype.card ι := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]; simp; ring_nf
    _ = m / 2 + Fintype.card ι := by rw [hw1, mul_one]

end PaperVerify.IM8

#print axioms PaperVerify.IM8.isCompact_convexHull_of_isCompact
#print axioms PaperVerify.IM8.pos_cubature
#print axioms PaperVerify.IM8.rounding_bound
#print axioms PaperVerify.IM8.rounding_count
