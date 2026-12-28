import Mathlib

/-!
# Symmetric matrices: Frobenius norm and supremum of the quadratic form
(end of lem:decay, and the bound `|v₀ᵗΛv₀| ≥ 1/√r`)

Only polarization is used, not the spectral theorem:
* `polar_bound`: `Λ` symmetric, `|vᵗΛv| ≤ M‖v‖²` ⇒ `‖Λw‖² ≤ M²‖w‖²`.
* `frob_le_card_mul`: under the same conditions `‖Λ‖_F² ≤ r M²` (in the paper: the Frobenius norm is at most
  `√d` times the supremum of the absolute quadratic form on unit vectors).
* `exists_unit_quad_ge`: `Λ` symmetric, `‖Λ‖_F = 1` ⇒ there is a unit vector `v₀` with `r (v₀ᵗΛv₀)² ≥ 1`,
  that is, `|v₀ᵗΛv₀| ≥ 1/√r`.
-/

open Matrix

namespace PaperVerify.IM8

variable {r : Type*} [Fintype r] [DecidableEq r]

theorem polar_bound (Λ : Matrix r r ℝ) (hΛ : Λᵀ = Λ) {M : ℝ}
    (hM : ∀ v : r → ℝ, |v ⬝ᵥ (Λ *ᵥ v)| ≤ M * (v ⬝ᵥ v)) (w : r → ℝ) :
    (Λ *ᵥ w) ⬝ᵥ (Λ *ᵥ w) ≤ M ^ 2 * (w ⬝ᵥ w) := by
  set c := Λ *ᵥ w with hc
  set S := c ⬝ᵥ c with hS
  set b := w ⬝ᵥ w with hb
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hsym : w ⬝ᵥ (Λ *ᵥ c) = S := by
    rw [dotProduct_mulVec, show w ᵥ* Λ = c by rw [hc, ← vecMul_transpose, hΛ]]
  have hwc : w ⬝ᵥ c = c ⬝ᵥ w := dotProduct_comm _ _
  have key : ∀ α : ℝ, (α • c + w) ⬝ᵥ (Λ *ᵥ (α • c + w)) - (α • c - w) ⬝ᵥ (Λ *ᵥ (α • c - w))
      = 4 * α * S := by
    intro α
    simp only [mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct, dotProduct_add,
      sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]
    rw [← hc]; ring
  have nrm : ∀ α : ℝ, (α • c + w) ⬝ᵥ (α • c + w) + (α • c - w) ⬝ᵥ (α • c - w)
      = 2 * α ^ 2 * S + 2 * b := by
    intro α
    simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hwc]
    ring
  have bound : ∀ α : ℝ, 4 * α * S ≤ M * (2 * α ^ 2 * S + 2 * b) := by
    intro α
    rw [← key, ← nrm, mul_add]
    have h1 := hM (α • c + w)
    have h2 := hM (α • c - w)
    have := le_abs_self ((α • c + w) ⬝ᵥ (Λ *ᵥ (α • c + w)))
    have := neg_abs_le ((α • c - w) ⬝ᵥ (Λ *ᵥ (α • c - w)))
    linarith
  rcases le_or_gt M 0 with hM0 | hM0
  · have h := bound 1
    have : M * (2 * 1 ^ 2 * S + 2 * b) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hM0 (by positivity)
    have hS' : S = 0 := by linarith
    rw [hS']; positivity
  · have h := bound (1 / M)
    have e : M * (2 * (1 / M) ^ 2 * S + 2 * b) = 2 * S / M + 2 * M * b := by
      field_simp
    rw [e] at h
    have h' : 4 * (1 / M) * S - 2 * S / M = 2 * S / M := by field_simp; ring
    have : 2 * S / M ≤ 2 * M * b := by linarith
    rw [div_le_iff₀ hM0] at this
    nlinarith

theorem frob_le_card_mul (Λ : Matrix r r ℝ) (hΛ : Λᵀ = Λ) {M : ℝ}
    (hM : ∀ v : r → ℝ, |v ⬝ᵥ (Λ *ᵥ v)| ≤ M * (v ⬝ᵥ v)) :
    ∑ i, ∑ j, Λ i j ^ 2 ≤ Fintype.card r * M ^ 2 := by
  have col : ∀ j, ∑ i, Λ i j ^ 2 ≤ M ^ 2 := by
    intro j
    have h := polar_bound Λ hΛ hM (Pi.single j 1)
    have e1 : Λ *ᵥ Pi.single j 1 = fun i => Λ i j := by
      ext i; simp [mulVec, dotProduct, Pi.single_apply]
    have e2 : (Pi.single j 1 : r → ℝ) ⬝ᵥ Pi.single j 1 = 1 := by simp
    rw [e1, e2, mul_one] at h
    simpa [dotProduct, sq] using h
  rw [Finset.sum_comm]
  calc ∑ j, ∑ i, Λ i j ^ 2 ≤ ∑ _j : r, M ^ 2 := Finset.sum_le_sum fun j _ => col j
    _ = Fintype.card r * M ^ 2 := by simp

theorem exists_unit_quad_ge [Nonempty r] (Λ : Matrix r r ℝ) (hΛ : Λᵀ = Λ)
    (h1 : ∑ i, ∑ j, Λ i j ^ 2 = 1) :
    ∃ v0 : r → ℝ, v0 ⬝ᵥ v0 = 1 ∧ 1 ≤ Fintype.card r * (v0 ⬝ᵥ (Λ *ᵥ v0)) ^ 2 := by
  classical
  set K : Set (r → ℝ) := {v | v ⬝ᵥ v = 1} with hK
  have hcont : Continuous fun v : r → ℝ => v ⬝ᵥ v := by
    simp only [dotProduct]; fun_prop
  have hq : Continuous fun v : r → ℝ => |v ⬝ᵥ (Λ *ᵥ v)| := by
    simp only [dotProduct, mulVec]; fun_prop
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded (isClosed_eq hcont continuous_const)
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have : v i * v i ≤ v ⬝ᵥ v :=
      Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    rw [hv] at this
    rw [Real.norm_eq_abs]
    nlinarith [abs_mul_abs_self (v i), abs_nonneg (v i)]
  obtain ⟨i0⟩ := ‹Nonempty r›
  have hne : K.Nonempty := ⟨Pi.single i0 1, by simp [hK]⟩
  obtain ⟨v0, hv0, hmax⟩ := hKc.exists_isMaxOn hne hq.continuousOn
  set M := |v0 ⬝ᵥ (Λ *ᵥ v0)| with hMdef
  have hM : ∀ v : r → ℝ, |v ⬝ᵥ (Λ *ᵥ v)| ≤ M * (v ⬝ᵥ v) := by
    intro v
    have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rcases hvv.eq_or_lt with h0 | hpos
    · have hv : v = 0 := dotProduct_self_eq_zero.mp h0.symm
      simp [hv]
    · set s := Real.sqrt (v ⬝ᵥ v)
      have hs : 0 < s := Real.sqrt_pos.mpr hpos
      have hs2 : s ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hvv
      set u := s⁻¹ • v
      have hu : u ∈ K := by
        show u ⬝ᵥ u = 1
        simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← hs2]
        field_simp
      have hqu : u ⬝ᵥ (Λ *ᵥ u) = s⁻¹ ^ 2 * (v ⬝ᵥ (Λ *ᵥ v)) := by
        simp only [u, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      have := hmax hu
      simp only [Set.mem_setOf_eq] at this
      rw [hqu, abs_mul, abs_of_nonneg (by positivity)] at this
      rw [← hs2]
      have hs' : |v ⬝ᵥ (Λ *ᵥ v)| = s ^ 2 * (s⁻¹ ^ 2 * |v ⬝ᵥ (Λ *ᵥ v)|) := by
        field_simp
      rw [hs']
      nlinarith [sq_nonneg s]
  have := frob_le_card_mul Λ hΛ hM
  rw [h1, hMdef, sq_abs] at this
  exact ⟨v0, hv0, this⟩

end PaperVerify.IM8

#print axioms PaperVerify.IM8.polar_bound
#print axioms PaperVerify.IM8.frob_le_card_mul
#print axioms PaperVerify.IM8.exists_unit_quad_ge
