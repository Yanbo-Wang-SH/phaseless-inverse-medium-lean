import PaperVerify.IM8Kernel
import PaperVerify.IM8L2Holo

/-!
# Input (c) of lem:analytic: the free kernel as a bounded holomorphic `L²(D)`-valued function of the endpoint

`D ⊆ ℝ³` is measurable with finite measure; `U ⊆ ℂ³` is open, and on `U × D` we have `c₀ ≤ Re((x−y)·(x−y))` and
`|(x−y)·(x−y)| ≤ M_w` (given by `re_csq_pos` when the endpoints have positive distance from `D`). Then
`y ↦ Φ(·,y)|_D ∈ L²(D)` is holomorphic and bounded on `U`.
(The function is 0 outside `D`, i.e. `D.indicator` is used; in `L²(volume.restrict D)` this equals the restriction.)
-/

open MeasureTheory Set

namespace PaperVerify.IM8

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `ℝ³ ↪ ℂ³`. -/
noncomputable def embC (x : R3) : Fin 3 → ℂ := fun i => ((EuclideanSpace.proj i x : ℝ) : ℂ)

theorem csq_symm (x z : Fin 3 → ℂ) : csq x z = csq z x := by
  unfold csq; exact Finset.sum_congr rfl fun i _ => by ring

theorem Phic_symm (k : ℝ) (x z : Fin 3 → ℂ) : Phic k x z = Phic k z x := by
  unfold Phic; rw [csq_symm]

theorem Phic_measurable (k : ℝ) (y : Fin 3 → ℂ) : Measurable fun x : R3 => Phic k (embC x) y := by
  unfold Phic csq embC
  fun_prop

/-- The kernel `Φ(·,y)` at the endpoint `y`, set to 0 outside `D`. -/
noncomputable def PhiD (k : ℝ) (D : Set R3) (y : Fin 3 → ℂ) (x : R3) : ℂ :=
  D.indicator (fun x => Phic k (embC x) y) x

/-- **Input (c) of lem:analytic**. -/
theorem lem_analytic_c (k : ℝ) {D : Set R3} (hDm : MeasurableSet D) (hDf : volume D ≠ ⊤)
    {U : Set (Fin 3 → ℂ)} (hU : IsOpen U) {c0 Mw : ℝ} (hc0 : 0 < c0)
    (hre : ∀ y ∈ U, ∀ x ∈ D, c0 ≤ (csq (embC x) y).re)
    (hMw : ∀ y ∈ U, ∀ x ∈ D, ‖csq (embC x) y‖ ≤ Mw) :
    DifferentiableOn ℂ (L2lift (volume.restrict D) (PhiD k D)) U ∧
      ∃ C, ∀ y ∈ U, ‖L2lift (volume.restrict D) (PhiD k D) y‖ ≤ C := by
  haveI : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  set B : ℝ := Real.exp (|k| * Mw ^ (1 / 2 : ℝ)) / (4 * Real.pi * c0 ^ (1 / 2 : ℝ))
  have hB0 : 0 ≤ B := by positivity
  have hmeas : ∀ y, StronglyMeasurable (PhiD k D y) := fun y =>
    ((Phic_measurable k y).indicator hDm).stronglyMeasurable
  have hM : ∀ y ∈ U, ∀ x, ‖PhiD k D y x‖ ≤ B := by
    intro y hy x
    by_cases hx : x ∈ D
    · simp only [PhiD, indicator_of_mem hx]
      exact norm_Phic_le k hc0 (hre y hy x hx) (hMw y hy x hx)
    · simp only [PhiD, indicator_of_notMem hx, norm_zero]; exact hB0
  have hd : ∀ x, DifferentiableOn ℂ (fun y => PhiD k D y x) U := by
    intro x
    by_cases hx : x ∈ D
    · simp only [PhiD, indicator_of_mem hx]
      intro y hy
      have hpos : 0 < (csq y (embC x)).re := by
        rw [csq_symm]; exact hc0.trans_le (hre y hy x hx)
      have := differentiableAt_Phic k (z := embC x) hpos
      simp_rw [Phic_symm k (embC x)]
      exact this.differentiableWithinAt
    · simp only [PhiD, indicator_of_notMem hx]
      exact differentiableOn_const 0
  exact ⟨L2lift_differentiableOn hU hmeas hd hB0 hM, _, fun y hy => L2lift_norm_le hmeas hB0 hM hy⟩

end PaperVerify.IM8

#print axioms PaperVerify.IM8.lem_analytic_c
