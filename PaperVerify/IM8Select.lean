import PaperVerify.IM8Cubature

/-!
# th:sample, Step 1: choice of points and Lipschitz perturbation

For each node `j` choose `⌈mw_j/2⌉` distinct points (the sets for different nodes are disjoint, all lie in the
design `Z`, and `#Z ≤ m`) at which `H²(z*_j) ≤ H²(z) + η` (`η = L·4^{−n}`, from the bound for the first
derivatives of H²). Then `∑_j w_j H²(z*_j) ≤ (2/m)∑_{z∈Z} H²(z) + 2η`, which is the passage from the quadrature
formula to the design in the bound `∫H²dν ≤ (2/m)∑_i H(z_i)² + C4^{−n}` of the paper.
-/

open Finset

namespace PaperVerify.IM8

theorem select_bound {ι P : Type*} [Fintype ι] [DecidableEq P] {m : ℕ} (hm : 0 < m)
    (w a : ι → ℝ) (ha : ∀ j, 0 ≤ a j) (g : P → ℝ) (hg : ∀ z, 0 ≤ g z) {η : ℝ} (hη : 0 ≤ η)
    (pts : ι → Finset P) (hcard : ∀ j, (pts j).card = ⌈m * w j / 2⌉₊)
    (hdisj : Set.PairwiseDisjoint (Set.univ : Set ι) pts)
    (Z : Finset P) (hZ : ∀ j, pts j ⊆ Z) (hZm : Z.card ≤ m)
    (hpt : ∀ j, ∀ z ∈ pts j, a j ≤ g z + η) :
    ∑ j, w j * a j ≤ 2 / m * ∑ z ∈ Z, g z + 2 * η := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1 := rounding_bound hm w a ha
  have h2 : ∀ j, (⌈m * w j / 2⌉₊ : ℝ) * a j ≤ ∑ z ∈ pts j, (g z + η) := by
    intro j
    rw [← hcard j, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun z hz => hpt j z hz
  set U := Finset.univ.biUnion pts with hU
  have hUZ : U ⊆ Z := Finset.biUnion_subset.mpr fun j _ => hZ j
  have hsumU : ∑ j, ∑ z ∈ pts j, (g z + η) = ∑ z ∈ U, (g z + η) := by
    rw [hU, Finset.sum_biUnion]
    intro i _ j _ hij
    exact hdisj (Set.mem_univ i) (Set.mem_univ j) hij
  have h3 : ∑ z ∈ U, (g z + η) ≤ ∑ z ∈ Z, g z + m * η := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hg' : ∑ z ∈ U, g z ≤ ∑ z ∈ Z, g z :=
      Finset.sum_le_sum_of_subset_of_nonneg hUZ fun z _ _ => hg z
    have hc : (U.card : ℝ) ≤ m := by exact_mod_cast (Finset.card_le_card hUZ).trans hZm
    nlinarith
  calc ∑ j, w j * a j ≤ 2 / m * ∑ j, (⌈m * w j / 2⌉₊ : ℝ) * a j := h1
    _ ≤ 2 / m * ∑ j, ∑ z ∈ pts j, (g z + η) := by
        gcongr with j; exact h2 j
    _ = 2 / m * ∑ z ∈ U, (g z + η) := by rw [hsumU]
    _ ≤ 2 / m * (∑ z ∈ Z, g z + m * η) := by gcongr
    _ = 2 / m * ∑ z ∈ Z, g z + 2 * η := by field_simp

end PaperVerify.IM8

#print axioms PaperVerify.IM8.select_bound
