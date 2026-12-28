import Mathlib

/-!
# th:phase, step 1: complex analytic extension of the chord length `σ(u) = u√Q(u)`

The case of real `u` is proved in `IM8Chord`: `x(u) − y = u∫₀¹dχ(p+τuv)v dτ`, `|x(u)−y| = |σ(u)|`. Write
`Q(u) = (∫…)·(∫…)` (bilinear, no conjugation), `Q(0) = q₀ > 0`.
* **`chord_holo`**: `Q` complex differentiable at `u` and `|Q(u) − q₀| ≤ q₀/2` ⇒ `u ↦ u·Q(u)^{1/2}` is complex
  differentiable at `u`, and `(u·Q(u)^{1/2})² = u²Q(u)`;
* **`chord_real`**: `u` real and `Q(u)` a positive real ⇒ `u·Q(u)^{1/2} = u√Q(u)`, which is real with the sign
  of `u`.
-/

open Complex

namespace PaperVerify.IM8

theorem chord_holo {Q : ℂ → ℂ} {q0 : ℝ} (hq0 : 0 < q0) {u : ℂ} (hQ : DifferentiableAt ℂ Q u)
    (hnear : ‖Q u - q0‖ ≤ q0 / 2) :
    DifferentiableAt ℂ (fun u => u * Q u ^ ((2 : ℂ)⁻¹)) u ∧
      (u * Q u ^ ((2 : ℂ)⁻¹)) ^ 2 = u ^ 2 * Q u := by
  have hre : q0 / 2 ≤ (Q u).re := by
    have h1 : |(Q u - q0).re| ≤ ‖Q u - q0‖ := Complex.abs_re_le_norm _
    have h2 : (Q u - q0).re = (Q u).re - q0 := by simp
    rw [h2] at h1
    have := (abs_le.mp (h1.trans hnear)).1
    linarith
  have hslit : Q u ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by linarith))
  refine ⟨?_, ?_⟩
  · exact differentiableAt_id.mul (hQ.cpow (differentiableAt_const _) hslit)
  · have h := cpow_nat_inv_pow (Q u) (n := 2) (by norm_num)
    push_cast at h
    rw [mul_pow, h]

theorem chord_real {Q : ℂ → ℂ} {u : ℝ} {q : ℝ} (hq : 0 < q) (hQu : Q u = q) :
    (u : ℂ) * Q u ^ ((2 : ℂ)⁻¹) = ((u * Real.sqrt q : ℝ) : ℂ) ∧
      (0 < u → 0 < u * Real.sqrt q) ∧ (u < 0 → u * Real.sqrt q < 0) := by
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  refine ⟨?_, fun h => mul_pos h hs, fun h => mul_neg_of_neg_of_pos h hs⟩
  rw [hQu, show ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hq.le,
    Real.sqrt_eq_rpow, show ((2 : ℝ)⁻¹) = 1 / 2 by norm_num]
  push_cast; ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.chord_holo
#print axioms PaperVerify.IM8.chord_real
