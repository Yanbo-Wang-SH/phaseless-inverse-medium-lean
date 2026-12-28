import PaperVerify.IM8Patch
import PaperVerify.IM8Polar
import PaperVerify.IM8OptM

/-!
# Assembly of Step 1 of lem:patch: the estimate at a point

`E` is finite-dimensional (in the paper, a coordinate cube in `E = ℝ⁴`), `H : E → ℂ`. Suppose that
* `F ⊆ B̄(z,D)` is measurable and `|H| ≤ δ` on `F` (the subset obtained from Chebyshev, see `IM8Cheb`);
* `μF ≥ D^{d−1} σ(S) a` (`a > 0`, lower bound for the volume);
* for every unit direction `v`, `w ↦ H(z+wv)` extends to a holomorphic function on `|w| < 4D`, `≤ M` on `|w| = 4D`.
Then `|H(z)| ≤ 3(A+M+1)δ^α`, `A = 8eD/a`, `α = log 3/log(3A)`, `0 < δ ≤ 1`.
This combines `exists_direction_at` (choice of direction in polar coordinates), `patch_step` (interpolation at
nodes and contour remainder) and `optimize_m` (choice of m) into the pointwise form of the bound
`sup_Q|H| ≤ Cδ^α` of Step 1 in the paper.
-/

open MeasureTheory Metric Set

namespace PaperVerify.IM8

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem patch_point (H : E → ℂ) (z : E) {F : Set E} (hF : MeasurableSet F) {D a M δ : ℝ}
    (hD : 0 < D) (ha : 0 < a) (hM : 0 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hFD : F ⊆ closedBall z D) (hHF : ∀ x ∈ F, ‖H x‖ ≤ δ)
    (hvol : ENNReal.ofReal (D ^ (Module.finrank ℝ E - 1)) *
      (μ.toSphere univ * ENNReal.ofReal a) ≤ μ F)
    (hext : ∀ v : sphere (0 : E) 1, ∃ f : ℂ → ℂ, DiffContOnCl ℂ f (ball (0 : ℂ) (4 * D)) ∧
      (∀ w ∈ sphere (0 : ℂ) (4 * D), ‖f w‖ ≤ M) ∧
      ∀ r : ℝ, 0 ≤ r → r ≤ D → f r = H (z + r • (v : E))) :
    ‖H z‖ ≤ 3 * (8 * Real.exp 1 * D / a + M + 1) *
      δ ^ (Real.log 3 / Real.log (3 * (8 * Real.exp 1 * D / a))) := by
  obtain ⟨v, hv⟩ := exists_direction_at μ z hF hD.le hFD
  set S := {r : ℝ | 0 < r ∧ z + r • (v : E) ∈ F} with hSdef
  have hSsub : S ⊆ Icc 0 D := by
    intro r hr
    refine ⟨hr.1.le, ?_⟩
    have h := hFD hr.2
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr.1, norm_eq_of_mem_sphere v, mul_one] at h
    exact h
  -- volume ≥ a
  have hK0 : ENNReal.ofReal (D ^ (Module.finrank ℝ E - 1)) * μ.toSphere univ ≠ 0 := by
    refine mul_ne_zero ?_ (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero μ))
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hKt : ENNReal.ofReal (D ^ (Module.finrank ℝ E - 1)) * μ.toSphere univ ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [Measure.toSphere_apply_univ]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne
  have hSvol : ENNReal.ofReal a ≤ volume S := by
    have h := hvol.trans hv
    rw [← mul_assoc, ← mul_assoc] at h
    exact (ENNReal.mul_le_mul_iff_right hK0 hKt).mp h
  have haD : a ≤ D := by
    have : volume S ≤ ENNReal.ofReal D := by
      calc volume S ≤ volume (Icc (0 : ℝ) D) := measure_mono hSsub
        _ = ENNReal.ofReal D := by rw [Real.volume_Icc, sub_zero]
    exact (ENNReal.ofReal_le_ofReal_iff hD.le).mp (hSvol.trans this)
  obtain ⟨f, hf, hfM, hfH⟩ := hext v
  set A := 8 * Real.exp 1 * D / a with hAdef
  have hA : 1 ≤ A := by
    rw [hAdef, le_div_iff₀ ha]
    have : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    nlinarith
  set m := max 1 ⌊Real.log (1 / δ) / Real.log (3 * A)⌋₊ with hmdef
  have hm : 1 ≤ m := le_max_left _ _
  have hS : ∀ t ∈ S, ‖f (t : ℂ)‖ ≤ δ := by
    intro t ht
    have := hSsub ht
    rw [hfH t this.1 this.2]
    exact hHF _ ht.2
  have hstep := patch_step hD ha hf hfM hSsub hSvol hS hm
  have h0 : f 0 = H z := by
    have := hfH 0 le_rfl hD.le
    simpa using this
  rw [← h0]
  refine hstep.trans ?_
  have hopt := optimize_m hA hM hδ0 hδ1
  exact hopt

end PaperVerify.IM8

#print axioms PaperVerify.IM8.patch_point
