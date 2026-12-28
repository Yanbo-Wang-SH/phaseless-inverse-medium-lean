import PaperVerify.IM8Grid2

/-!
# The covering condition `hcov` in (eq:net), from the charts and the covering radius of the net

In the paper the charts and their inverses are uniformly Lipschitz, and maximality of the net gives covering radius
`n^{-10}` in space, so every point of `Q` is within `C n^{-10}` of a node in `Q`; near an edge or corner the
coordinates are first moved inward, to distance twice the coordinate covering radius from the boundary.

Abstract form: a chart `φ : ℝ² → X` with inverse `ψ` (`ψ ∘ φ = id` on `Q`), where `ψ` enlarges distances by a factor
at most `L` on the `ε`-neighbourhood of `φ(Q)` (stated in terms of coordinate differences); the net `N` has covering
radius `ε` for `φ(Q)`, and `Lε ≤ s`. Then for each point of `Q` there is a node with coordinates `g ∈ ψ(N) ∩ Q` such
that both coordinate differences are `≤ 2Lε` (`hcov_of_chart`). `eq_grid_chart`: substitution into `eq_grid`.
-/

open Set

namespace PaperVerify.IM8

/-- Clamping to `[lo, hi]`. -/
def clampR (lo hi x : ℝ) : ℝ := max lo (min x hi)

theorem clampR_mem {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) : clampR lo hi x ∈ Icc lo hi :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

theorem clampR_dist {lo hi x d : ℝ} (hd : 0 ≤ d) (h : lo ≤ hi) (hlo : lo - d ≤ x) (hhi : x ≤ hi + d) :
    |x - clampR lo hi x| ≤ d := by
  unfold clampR
  rw [abs_le]
  rcases le_total x hi with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total lo x with h2 | h2
    · rw [max_eq_right h2]; constructor <;> linarith
    · rw [max_eq_left h2]; constructor <;> linarith
  · rw [min_eq_right h1, max_eq_right h]; constructor <;> linarith

theorem hcov_of_chart {X : Type*} [PseudoMetricSpace X] {φ : ℝ × ℝ → X} {ψ : X → ℝ × ℝ}
    {c1 c2 s ε L : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hLs : L * ε ≤ s)
    (hlip : ∀ z ∈ sq (c1 - s) (c2 - s) (2 * s), ∀ x, dist x (φ z) ≤ ε →
      |(ψ x).1 - z.1| ≤ L * ε ∧ |(ψ x).2 - z.2| ≤ L * ε)
    (N : Set X) (hnet : ∀ z ∈ sq (c1 - s) (c2 - s) (2 * s), ∃ w ∈ N, dist w (φ z) ≤ ε) :
    ∀ z ∈ sq (c1 - s) (c2 - s) (2 * s), ∃ g ∈ ψ '' N, g ∈ sq (c1 - s) (c2 - s) (2 * s) ∧
      |z.1 - g.1| ≤ 2 * (L * ε) ∧ |z.2 - g.2| ≤ 2 * (L * ε) := by
  rintro z ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  set d := L * ε
  have hd : 0 ≤ d := mul_nonneg hL hε
  have l1 : c1 - s + d ≤ c1 + s - d := by linarith
  have l2 : c2 - s + d ≤ c2 + s - d := by linarith
  set a1 := clampR (c1 - s + d) (c1 + s - d) z.1
  set a2 := clampR (c2 - s + d) (c2 + s - d) z.2
  have m1 : a1 ∈ Icc (c1 - s + d) (c1 + s - d) := clampR_mem l1 z.1
  have m2 : a2 ∈ Icc (c2 - s + d) (c2 + s - d) := clampR_mem l2 z.2
  have d1 : |z.1 - a1| ≤ d := clampR_dist (x := z.1) hd l1 (by linarith) (by linarith)
  have d2 : |z.2 - a2| ≤ d := clampR_dist (x := z.2) hd l2 (by linarith) (by linarith)
  have hz' : ((a1, a2) : ℝ × ℝ) ∈ sq (c1 - s) (c2 - s) (2 * s) := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only <;> linarith [m1.1, m1.2, m2.1, m2.2]
  obtain ⟨w, hwN, hw⟩ := hnet _ hz'
  obtain ⟨e1, e2⟩ := hlip _ hz' w hw
  dsimp only at e1 e2
  rw [abs_le] at e1 e2 d1 d2
  refine ⟨ψ w, mem_image_of_mem ψ hwN, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · linarith [m1.1]
  · linarith [m1.2]
  · linarith [m2.1]
  · linarith [m2.2]
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-- (eq:grid), with the nodes taken to be the coordinates of the net points. -/
theorem eq_grid_chart {G : ℂ → ℂ → ℂ} {c1 c2 s ϱ Mϱ m : ℝ} {a : ℕ} (ha : 1 ≤ a) (hs : 0 < s)
    (hsϱ : 4 * s ≤ ϱ)
    (hG1 : ∀ y : ℝ, |y - c2| ≤ s →
      DifferentiableOn ℂ (fun z => G z y) (Metric.closedBall (c1 : ℂ) ϱ) ∧
        ∀ z ∈ Metric.closedBall (c1 : ℂ) ϱ, ‖G z y‖ ≤ Mϱ)
    (hG2 : ∀ x : ℝ, |x - c1| ≤ s →
      DifferentiableOn ℂ (fun w => G x w) (Metric.closedBall (c2 : ℂ) ϱ) ∧
        ∀ w ∈ Metric.closedBall (c2 : ℂ) ϱ, ‖G x w‖ ≤ Mϱ)
    {X : Type*} [PseudoMetricSpace X] {φ : ℝ × ℝ → X} {ψ : X → ℝ × ℝ} {ε L : ℝ}
    (hL : 0 ≤ L) (hε : 0 ≤ ε) (hLs : L * ε ≤ s)
    (hlip : ∀ z ∈ sq (c1 - s) (c2 - s) (2 * s), ∀ x, dist x (φ z) ≤ ε →
      |(ψ x).1 - z.1| ≤ L * ε ∧ |(ψ x).2 - z.2| ≤ L * ε)
    (N : Set X) (hnet : ∀ z ∈ sq (c1 - s) (c2 - s) (2 * s), ∃ w ∈ N, dist w (φ z) ≤ ε)
    (hδ : 16 * (a : ℝ) ^ 2 * (2 * (L * ε)) ≤ 2 * s)
    (hval : ∀ w ∈ N, ψ w ∈ sq (c1 - s) (c2 - s) (2 * s) → ‖G (ψ w).1 (ψ w).2‖ ≤ m) :
    ∀ z ∈ sq (c1 - s) (c2 - s) (2 * s),
      ‖G z.1 z.2‖ ≤ 2 * m + 9 * Mϱ * (8 * s / ϱ) ^ (a + 1) :=
  eq_grid ha hs hsϱ hG1 hG2 (ψ '' N) (hcov_of_chart hL hε hLs hlip N hnet) hδ
    (by rintro g ⟨w, hw, rfl⟩ hg; exact hval w hw hg)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.hcov_of_chart
#print axioms PaperVerify.IM8.eq_grid_chart
