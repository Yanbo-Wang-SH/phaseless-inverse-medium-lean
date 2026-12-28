import PaperVerify.IM8KernelL2

/-!
# Combining input (c) of lem:analytic with `ℰ_η`

The set of real endpoints is `ℰ ⊆ ℝ³`, `D ⊆ ℝ³`, and `d₀ ≤ |e − x| ≤ C_D` for `e ∈ ℰ`, `x ∈ D` (`d₀ > 0`).
Put `ℰ_η = ⋃_{e∈ℰ} B(e, η)` (balls in the supremum norm of `ℂ³`, an open set; the paper uses the Euclidean
norm, and the two are equivalent).
For small `η` (`4C_Dη + 4η² ≤ d₀²/2`; `exists_eta` provides such an `η`), on `ℰ_η × D` we have
`d₀²/2 ≤ Re((x−y)·(x−y))` and `|(x−y)·(x−y)| ≤ 3(C_D+η)²`, so `lem_analytic_c` applies:
`y ↦ Φ(·,y)|_D` is a bounded holomorphic `L²(D)`-valued function on `ℰ_η`.
-/

open MeasureTheory Set Metric

namespace PaperVerify.IM8

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The complex neighborhood `ℰ_η` of the endpoints. -/
noncomputable def Eeta (Er : Set R3) (η : ℝ) : Set (Fin 3 → ℂ) := ⋃ e ∈ Er, ball (embC e) η

theorem Eeta_open (Er : Set R3) (η : ℝ) : IsOpen (Eeta Er η) :=
  isOpen_biUnion fun _ _ => isOpen_ball

theorem norm_R3 (e x : R3) :
    ‖e - x‖ = Real.sqrt (∑ i, (EuclideanSpace.proj i e - EuclideanSpace.proj i x) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

theorem coord_le (e x : R3) (i : Fin 3) :
    |EuclideanSpace.proj i e - EuclideanSpace.proj i x| ≤ ‖e - x‖ := by
  rw [norm_R3]
  refine Real.abs_le_sqrt ?_
  exact Finset.single_le_sum (f := fun j => (EuclideanSpace.proj j e - EuclideanSpace.proj j x) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem exists_eta {d0 CD : ℝ} (hd0 : 0 < d0) (hCD : 0 ≤ CD) :
    ∃ η > 0, 4 * CD * η + 4 * η ^ 2 ≤ d0 ^ 2 / 2 := by
  set η := min 1 (d0 ^ 2 / (8 * (CD + 1)))
  have hpos : 0 < η := lt_min one_pos (by positivity)
  have h1 : η ≤ 1 := min_le_left _ _
  have h2 : η ≤ d0 ^ 2 / (8 * (CD + 1)) := min_le_right _ _
  refine ⟨η, hpos, ?_⟩
  have h3 : η * (8 * (CD + 1)) ≤ d0 ^ 2 := by
    rwa [le_div_iff₀ (by positivity)] at h2
  nlinarith

theorem csq_bounds_eta {Er D : Set R3} {d0 CD η : ℝ} (hd0 : 0 < d0) (hη : 0 < η)
    (hdist : ∀ e ∈ Er, ∀ x ∈ D, d0 ≤ ‖e - x‖ ∧ ‖e - x‖ ≤ CD)
    (hsmall : 4 * CD * η + 4 * η ^ 2 ≤ d0 ^ 2 / 2) :
    ∀ y ∈ Eeta Er η, ∀ x ∈ D, d0 ^ 2 / 2 ≤ (csq (embC x) y).re ∧
      ‖csq (embC x) y‖ ≤ 3 * (CD + η) ^ 2 := by
  intro y hy x hx
  simp only [Eeta, mem_iUnion, mem_ball, dist_eq_norm] at hy
  obtain ⟨e, he, hye⟩ := hy
  obtain ⟨hlo, hhi⟩ := hdist e he x hx
  set x0 : Fin 3 → ℝ := fun i => EuclideanSpace.proj i e
  set z : Fin 3 → ℝ := fun i => EuclideanSpace.proj i x
  set h : Fin 3 → ℂ := y - embC e
  have hhi' : ∀ i, ‖h i‖ < η := fun i => (norm_le_pi_norm h i).trans_lt hye
  have hy' : y = fun i => (x0 i : ℂ) + h i := by
    funext i; simp [h, x0, embC]
  have hx' : embC x = fun i => (z i : ℂ) := rfl
  have hn : ‖e - x‖ = Real.sqrt (∑ i, (x0 i - z i) ^ 2) := norm_R3 e x
  constructor
  · rw [csq_symm, hy', hx']
    have hH : Real.sqrt (∑ i, ‖h i‖ ^ 2) ≤ 2 * η := by
      rw [Real.sqrt_le_left (by positivity)]
      calc ∑ i, ‖h i‖ ^ 2 ≤ ∑ _i : Fin 3, η ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hhi' i).le 2
        _ = 3 * η ^ 2 := by simp
        _ ≤ (2 * η) ^ 2 := by nlinarith
    exact re_csq_pos x0 z h (hn ▸ hlo) hd0.le (hn ▸ hhi) hH (by nlinarith)
  · unfold csq
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖(embC x i - y i) ^ 2‖ ≤ ∑ _i : Fin 3, (CD + η) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_pow]
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          have e1 : embC x i - y i = ((z i - x0 i : ℝ) : ℂ) - h i := by
            rw [hy', hx']; push_cast; ring
          rw [e1]
          refine (norm_sub_le _ _).trans (add_le_add ?_ (hhi' i).le)
          rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          exact (coord_le e x i).trans hhi
      _ = 3 * (CD + η) ^ 2 := by simp

/-- **Input (c) of lem:analytic, `ℰ_η` form**. -/
theorem lem_analytic_c_eta (k : ℝ) {D Er : Set R3} (hDm : MeasurableSet D) (hDf : volume D ≠ ⊤)
    {d0 CD η : ℝ} (hd0 : 0 < d0) (hη : 0 < η)
    (hdist : ∀ e ∈ Er, ∀ x ∈ D, d0 ≤ ‖e - x‖ ∧ ‖e - x‖ ≤ CD)
    (hsmall : 4 * CD * η + 4 * η ^ 2 ≤ d0 ^ 2 / 2) :
    DifferentiableOn ℂ (L2lift (volume.restrict D) (PhiD k D)) (Eeta Er η) ∧
      ∃ C, ∀ y ∈ Eeta Er η, ‖L2lift (volume.restrict D) (PhiD k D) y‖ ≤ C := by
  have hb := csq_bounds_eta hd0 hη hdist hsmall
  exact lem_analytic_c k hDm hDf (Eeta_open Er η) (by positivity : (0 : ℝ) < d0 ^ 2 / 2)
    (fun y hy x hx => (hb y hy x hx).1) (fun y hy x hx => (hb y hy x hx).2)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.lem_analytic_c_eta
#print axioms PaperVerify.IM8.exists_eta
