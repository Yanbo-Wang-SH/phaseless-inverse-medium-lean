import Mathlib

/-!
# lem:inner, Step 2: `Ψ_j = A_j + e^{ijt}B_j` and the fixed strip bound for the two envelopes

* `psi_split`: a finite Fourier sum `Ψ(t) = Σ_{u∈S} k_u e^{iut}` is split according to `|u| ≤ |j−u|`
  (ties go to `A_j`) as `A_j(t) + e^{ijt}B_j(t)`, `B_j(t) = Σ k_u e^{i(u−j)t}`.
* `gammaSum`: `Γ(a) = Σ_{n∈ℤ} e^{−a|n|}` (summable for `a > 0`, `gamma_summable`).
* **`envelope_bound`**: `|k_u| ≤ Ce^{−c|u−u₀|}`, `|Im t| ≤ δ < c` ⇒ `|Σ_{u∈S} k_u e^{i(u−u₀)t}| ≤ CΓ(c−δ)`,
  independently of `S` and `u₀`. Taking `u₀ = 0` gives `A_j` and `u₀ = j` gives `B_j`: this is the fixed strip
  bound for both envelopes obtained in the paper from (angular) (`C = poly E₁₁E₁₂`).
-/

open Complex Finset

namespace PaperVerify.IM8

theorem psi_split (S : Finset ℤ) (j : ℤ) (k : ℤ → ℂ) (t : ℂ) :
    ∑ u ∈ S, k u * exp (I * u * t) =
      ∑ u ∈ S.filter (fun u => |u| ≤ |j - u|), k u * exp (I * u * t) +
        exp (I * j * t) * ∑ u ∈ S.filter (fun u => ¬ |u| ≤ |j - u|), k u * exp (I * (u - j) * t) := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun u => |u| ≤ |j - u|), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2; ring

noncomputable def gammaSum (a : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-a * |(n : ℝ)|)

theorem gamma_summable {a : ℝ} (ha : 0 < a) : Summable fun n : ℤ => Real.exp (-a * |(n : ℝ)|) := by
  have hg : Summable fun n : ℕ => Real.exp (-a) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le ((Real.exp_lt_exp.mpr (by linarith : -a < 0)).trans_eq Real.exp_zero)
  apply Summable.of_nat_of_neg
  · refine hg.congr fun n => ?_
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; rw [abs_of_nonneg (by positivity)]; ring
  · refine hg.congr fun n => ?_
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]; ring

theorem envelope_bound (S : Finset ℤ) (u₀ : ℤ) (k : ℤ → ℂ) {C c δ : ℝ} (hC : 0 ≤ C) (hδ : δ < c)
    (hk : ∀ u ∈ S, ‖k u‖ ≤ C * Real.exp (-c * |((u - u₀ : ℤ) : ℝ)|)) {t : ℂ} (ht : |t.im| ≤ δ) :
    ‖∑ u ∈ S, k u * exp (I * (u - u₀) * t)‖ ≤ C * gammaSum (c - δ) := by
  have hcd : 0 < c - δ := by linarith
  have hS := gamma_summable hcd
  have hterm : ∀ u ∈ S, ‖k u * exp (I * (u - u₀) * t)‖ ≤
      C * Real.exp (-(c - δ) * |((u - u₀ : ℤ) : ℝ)|) := by
    intro u hu
    rw [norm_mul, Complex.norm_exp]
    have hre : (I * (u - u₀) * t).re = -(((u - u₀ : ℤ) : ℝ)) * t.im := by
      simp [Complex.mul_re, Complex.mul_im]; ring
    rw [hre]
    have h1 : -(((u - u₀ : ℤ) : ℝ)) * t.im ≤ |((u - u₀ : ℤ) : ℝ)| * δ := by
      calc -(((u - u₀ : ℤ) : ℝ)) * t.im ≤ |-(((u - u₀ : ℤ) : ℝ)) * t.im| := le_abs_self _
        _ = |((u - u₀ : ℤ) : ℝ)| * |t.im| := by rw [abs_mul, abs_neg]
        _ ≤ |((u - u₀ : ℤ) : ℝ)| * δ := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
    calc ‖k u‖ * Real.exp (-(((u - u₀ : ℤ) : ℝ)) * t.im)
        ≤ (C * Real.exp (-c * |((u - u₀ : ℤ) : ℝ)|)) * Real.exp (|((u - u₀ : ℤ) : ℝ)| * δ) :=
          mul_le_mul (hk u hu) (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le
            (mul_nonneg hC (Real.exp_pos _).le)
      _ = C * Real.exp (-(c - δ) * |((u - u₀ : ℤ) : ℝ)|) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  calc ‖∑ u ∈ S, k u * exp (I * (u - u₀) * t)‖
      ≤ ∑ u ∈ S, C * Real.exp (-(c - δ) * |((u - u₀ : ℤ) : ℝ)|) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = C * ∑ n ∈ S.map (Equiv.subRight u₀).toEmbedding, Real.exp (-(c - δ) * |(n : ℝ)|) := by
        rw [Finset.mul_sum, Finset.sum_map]; rfl
    _ ≤ C * gammaSum (c - δ) := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact hS.sum_le_tsum _ (fun _ _ => (Real.exp_pos _).le)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.psi_split
#print axioms PaperVerify.IM8.envelope_bound
