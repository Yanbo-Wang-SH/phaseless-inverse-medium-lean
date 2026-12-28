import PaperVerify.IM8GridChart

/-!
# Charts on the sphere: the concrete form of the Lipschitz condition in `hcov`

At a point `c` of the sphere take an orthonormal frame `e₁, e₂, n` (`n` the normal) and the projection
coordinates `φ(t) = c + t₁e₁ + t₂e₂ + (√(r² − t₁² − t₂²) − r) n`, with inverse `ψ(x) = (⟨x−c,e₁⟩, ⟨x−c,e₂⟩)`.
`ψ` is a linear projection, each coordinate is 1-Lipschitz, and `ψ ∘ φ = id`; hence the hypothesis `hlip` of
`hcov_of_chart` holds with `L = 1` (`proj_hlip`), and `eq_grid_sphere` gives (eq:grid) with the net points as nodes.
Difference from the paper: the paper uses geodesic coordinates; here projection coordinates are used
(also real analytic on `|t| < r`, and the Lipschitz constant of ψ is 1).
-/

open RealInnerProductSpace

namespace PaperVerify.IM8

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The projection chart. -/
noncomputable def projChart (c e1 e2 n : R3) (r : ℝ) (t : ℝ × ℝ) : R3 :=
  c + t.1 • e1 + t.2 • e2 + (Real.sqrt (r ^ 2 - t.1 ^ 2 - t.2 ^ 2) - r) • n

/-- Its inverse: a linear projection. -/
noncomputable def projInv (c e1 e2 : R3) (x : R3) : ℝ × ℝ := (⟪x - c, e1⟫, ⟪x - c, e2⟫)

variable {c e1 e2 n : R3}

theorem projInv_chart (h11 : ⟪e1, e1⟫ = 1) (h22 : ⟪e2, e2⟫ = 1) (h12 : ⟪e1, e2⟫ = 0)
    (h21 : ⟪e2, e1⟫ = 0) (hn1 : ⟪n, e1⟫ = 0) (hn2 : ⟪n, e2⟫ = 0) (r : ℝ) (t : ℝ × ℝ) :
    projInv c e1 e2 (projChart c e1 e2 n r t) = t := by
  simp only [projInv, projChart]
  generalize Real.sqrt (r ^ 2 - t.1 ^ 2 - t.2 ^ 2) - r = u
  have e : c + t.1 • e1 + t.2 • e2 + u • n - c = t.1 • e1 + t.2 • e2 + u • n := by abel
  rw [e]
  simp only [inner_add_left, real_inner_smul_left, h11, h22, h12, h21, hn1, hn2]
  ext <;> simp

theorem proj_hlip (h11 : ⟪e1, e1⟫ = 1) (h22 : ⟪e2, e2⟫ = 1) (h12 : ⟪e1, e2⟫ = 0)
    (h21 : ⟪e2, e1⟫ = 0) (hn1 : ⟪n, e1⟫ = 0) (hn2 : ⟪n, e2⟫ = 0) (r ε : ℝ) (z : ℝ × ℝ) (x : R3)
    (hx : dist x (projChart c e1 e2 n r z) ≤ ε) :
    |(projInv c e1 e2 x).1 - z.1| ≤ 1 * ε ∧ |(projInv c e1 e2 x).2 - z.2| ≤ 1 * ε := by
  have hz := projInv_chart (c := c) h11 h22 h12 h21 hn1 hn2 r z
  set y := projChart c e1 e2 n r z
  have e1n : ‖e1‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, h11, Real.sqrt_one]
  have e2n : ‖e2‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, h22, Real.sqrt_one]
  rw [dist_eq_norm] at hx
  have k1 : (projInv c e1 e2 x).1 - z.1 = ⟪x - y, e1⟫ := by
    have : z.1 = ⟪y - c, e1⟫ := by rw [← hz]; rfl
    rw [this]; simp only [projInv, ← inner_sub_left]; congr 1; abel
  have k2 : (projInv c e1 e2 x).2 - z.2 = ⟪x - y, e2⟫ := by
    have : z.2 = ⟪y - c, e2⟫ := by rw [← hz]; rfl
    rw [this]; simp only [projInv, ← inner_sub_left]; congr 1; abel
  rw [k1, k2, one_mul]
  constructor
  · calc |⟪x - y, e1⟫| ≤ ‖x - y‖ * ‖e1‖ := abs_real_inner_le_norm _ _
      _ ≤ ε := by rw [e1n, mul_one]; exact hx
  · calc |⟪x - y, e2⟫| ≤ ‖x - y‖ * ‖e2‖ := abs_real_inner_le_norm _ _
      _ ≤ ε := by rw [e2n, mul_one]; exact hx

/-- **(eq:grid) on the sphere**: projection coordinates, net covering radius `ε ≤ s`, `32a²ε ≤ 2s`. -/
theorem eq_grid_sphere {G : ℂ → ℂ → ℂ} {c1 c2 s ϱ Mϱ m : ℝ} {a : ℕ} (ha : 1 ≤ a) (hs : 0 < s)
    (hsϱ : 4 * s ≤ ϱ)
    (hG1 : ∀ y : ℝ, |y - c2| ≤ s →
      DifferentiableOn ℂ (fun z => G z y) (Metric.closedBall (c1 : ℂ) ϱ) ∧
        ∀ z ∈ Metric.closedBall (c1 : ℂ) ϱ, ‖G z y‖ ≤ Mϱ)
    (hG2 : ∀ x : ℝ, |x - c1| ≤ s →
      DifferentiableOn ℂ (fun w => G x w) (Metric.closedBall (c2 : ℂ) ϱ) ∧
        ∀ w ∈ Metric.closedBall (c2 : ℂ) ϱ, ‖G x w‖ ≤ Mϱ)
    (h11 : ⟪e1, e1⟫ = 1) (h22 : ⟪e2, e2⟫ = 1) (h12 : ⟪e1, e2⟫ = 0)
    (h21 : ⟪e2, e1⟫ = 0) (hn1 : ⟪n, e1⟫ = 0) (hn2 : ⟪n, e2⟫ = 0) {r ε : ℝ} (hε : 0 ≤ ε)
    (hεs : ε ≤ s) (N : Set R3)
    (hnet : ∀ z ∈ sq (c1 - s) (c2 - s) (2 * s), ∃ w ∈ N, dist w (projChart c e1 e2 n r z) ≤ ε)
    (hδ : 16 * (a : ℝ) ^ 2 * (2 * (1 * ε)) ≤ 2 * s)
    (hval : ∀ w ∈ N, projInv c e1 e2 w ∈ sq (c1 - s) (c2 - s) (2 * s) →
      ‖G (projInv c e1 e2 w).1 (projInv c e1 e2 w).2‖ ≤ m) :
    ∀ z ∈ sq (c1 - s) (c2 - s) (2 * s),
      ‖G z.1 z.2‖ ≤ 2 * m + 9 * Mϱ * (8 * s / ϱ) ^ (a + 1) :=
  eq_grid_chart ha hs hsϱ hG1 hG2 (φ := projChart c e1 e2 n r) (ψ := projInv c e1 e2)
    zero_le_one hε (by linarith) (fun z _ x hx => proj_hlip h11 h22 h12 h21 hn1 hn2 r ε z x hx)
    N hnet hδ hval

end PaperVerify.IM8

#print axioms PaperVerify.IM8.eq_grid_sphere
