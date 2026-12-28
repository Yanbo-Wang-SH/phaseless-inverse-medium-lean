import PaperVerify.IM8Grid2
import PaperVerify.IM8Prop
import PaperVerify.IM8GridSphere

/-!
# lem:trace, Step 1: grid → radial interpolation → propagation along great circles

* `radial_interp`: `F` is holomorphic on `B(0,D)` with `|F| ≤ M`, and `|F| ≤ λ` on the real interval `[−h,h]`
  (`h ≤ r_* < D`). Interpolation at `m+1` equidistant nodes of `[−h,h]`, with the node factors and the Hermite
  remainder, gives for `|x| ≤ r_*`
  `|F(x)| ≤ λ(2e(r_*+h)/(2h))^m + DM(r_*+h)^{m+1}/((D−h)^{m+1}(D−r_*))`
  (in the paper `2(Cr_*/ρ)^a E^{-1} + poly E₁(Cr_*)^a`; the factor `ρ^{-a}` compensates the small scale).
* `circle_prop`: lem:prop then propagates from `[−r_*, r_*]` to the whole parameter interval `[−π, π]` of the great
  circle; the constants `C, β` depend only on `r_*` and the strip width `ρ₀`, not on `h, m, λ, M`.
* `trace_step1_circle`: puts `eq_grid_sphere` (values at net points ⇒ bound on a square) in front:
  in projection coordinates the great circle is `θ ↦ (r sin θ, 0)`, so the bound on the square gives the bound
  on `|θ| ≤ h`.
-/

open Metric Set Finset Polynomial

namespace PaperVerify.IM8

theorem radial_interp {F : ℂ → ℂ} {D M h rs lam : ℝ} {m : ℕ} (hm : 1 ≤ m) (hh : 0 < h)
    (hhr : h ≤ rs) (hrD : rs < D) (hF : DiffContOnCl ℂ F (ball 0 D))
    (hM : ∀ z ∈ sphere (0 : ℂ) D, ‖F z‖ ≤ M)
    (hlam : ∀ t : ℝ, |t| ≤ h → ‖F t‖ ≤ lam) (x : ℝ) (hx : |x| ≤ rs) :
    ‖F x‖ ≤ lam * (2 * Real.exp 1 * (rs + h) / (2 * h)) ^ m +
      D * M * (rs + h) ^ (m + 1) / ((D - h) ^ (m + 1) * (D - rs)) := by
  set s : Finset ℕ := range (m + 1)
  set v := eqNode (-h) (2 * h) m
  have hvs : Set.InjOn v s := eqNode_inj hh hm
  have hvt : ∀ j ∈ s, v j = ((-h + j * (2 * h / m) : ℝ) : ℂ) := fun j _ => rfl
  have hvabs : ∀ j ∈ s, |-h + j * (2 * h / m)| ≤ h := fun j hj =>
    eqNode_abs hh hm (Nat.lt_succ_iff.mp (mem_range.mp hj))
  have hD : 0 < D := by linarith
  have hA : ∀ j ∈ s, ‖(x : ℂ) - v j‖ ≤ rs + h := by
    intro j hj
    rw [hvt j hj, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc |x - (-h + j * (2 * h / m))| ≤ |x| + |-h + j * (2 * h / m)| := abs_sub _ _
      _ ≤ rs + h := add_le_add hx (hvabs j hj)
  have hint := interpolate_bound hm (-h) (by positivity : (0 : ℝ) < 2 * h) hA
    (fun j => F (v j)) (lam := lam) (fun j hj => by
      rw [hvt j hj]; exact hlam _ (hvabs j hj))
  have hcard : #s = m + 1 := card_range _
  have hrem := hermite_remainder hvs ⟨0, mem_range.mpr (Nat.succ_pos m)⟩ hD hF
    (by linarith : (0 : ℝ) < D - h) (by linarith : (0 : ℝ) < D - rs) hM
    (fun z hz i hi => by
      rw [mem_sphere_zero_iff_norm] at hz
      have hv : ‖v i‖ ≤ h := by
        rw [hvt i hi, Complex.norm_real, Real.norm_eq_abs]; exact hvabs i hi
      have := norm_sub_norm_le z (v i)
      linarith)
    (fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      have hxn : ‖(x : ℂ)‖ ≤ rs := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx
      have := norm_sub_norm_le z (x : ℂ)
      linarith)
    (fun i hi => by
      rw [hvt i hi, Complex.norm_real, Real.norm_eq_abs]; linarith [hvabs i hi])
    (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith) hA
  rw [hcard] at hrem
  calc ‖F x‖ ≤ ‖(Lagrange.interpolate s v fun j => F (v j)).eval (x : ℂ)‖ +
        ‖F x - (Lagrange.interpolate s v fun j => F (v j)).eval (x : ℂ)‖ := by
        have := norm_add_le ((Lagrange.interpolate s v fun j => F (v j)).eval (x : ℂ))
          (F x - (Lagrange.interpolate s v fun j => F (v j)).eval (x : ℂ))
        simpa using this
    _ ≤ _ := add_le_add hint hrem

/-- **Propagation along a great circle**: the constants depend only on `r_*` and the strip width `ρ₀`. -/
theorem circle_prop {rs ρ0 : ℝ} (hrs : 0 < rs) (hrsπ : rs ≤ Real.pi) (hρ0 : 0 < ρ0) :
    ∃ C : ℝ, 0 < C ∧ ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ (F : ℂ → ℂ) (M D h lam : ℝ) (m : ℕ),
        DifferentiableOn ℂ F (nbhd (-Real.pi) Real.pi ρ0) →
        (∀ z ∈ nbhd (-Real.pi) Real.pi ρ0, ‖F z‖ ≤ M) →
        1 ≤ m → 0 < h → h ≤ rs → rs < D → D < ρ0 →
        (∀ t : ℝ, |t| ≤ h → ‖F t‖ ≤ lam) →
        ∀ x ∈ Icc (-Real.pi) Real.pi, ‖F x‖ ≤ C * M ^ (1 - β) *
          (lam * (2 * Real.exp 1 * (rs + h) / (2 * h)) ^ m +
            D * M * (rs + h) ^ (m + 1) / ((D - h) ^ (m + 1) * (D - rs))) ^ β := by
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨C, hC, β, hβ0, hβ1, hP⟩ :=
    lem_prop (A := -Real.pi) (B := Real.pi) (a := -rs) (b := rs) (ρ := ρ0)
      (by linarith) (by linarith) hrsπ hρ0
  refine ⟨C, hC, β, hβ0, hβ1, ?_⟩
  intro F M D h lam m hF hFM hm hh hhr hrD hDρ hlam x hx
  have h0 : (0 : ℝ) ∈ Icc (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
  have hball : closedBall (0 : ℂ) D ⊆ nbhd (-Real.pi) Real.pi ρ0 := by
    have := closedBall_subset_nbhd (A := -Real.pi) (B := Real.pi) (ρ := ρ0) (c := 0) (r := D) h0 hDρ
    simpa using this
  have hD : 0 < D := by linarith
  have hdc : DiffContOnCl ℂ F (ball 0 D) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball (0 : ℂ) hD.ne']
    exact hF.mono hball
  refine hP F M _ hF hFM (fun y hy => ?_) x hx
  exact radial_interp hm hh hhr hrD hdc
    (fun z hz => hFM z (hball (sphere_subset_closedBall hz))) hlam y (abs_le.mpr ⟨hy.1, hy.2⟩)

/-- **lem:trace, Step 1 (a single great circle)**: values `≤ μ` at the net points ⇒ a bound on the whole great circle.
`G` is the column combination in projection coordinates, `F` is its extension along the great circle through the
center (parameter `θ`), and `F(θ) = G(r sin θ, 0)` for small real `θ`. -/
theorem trace_step1_circle {rs ρ0 : ℝ} (hrs : 0 < rs) (hrsπ : rs ≤ Real.pi) (hρ0 : 0 < ρ0) :
    ∃ C : ℝ, 0 < C ∧ ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ (G : ℂ → ℂ → ℂ) (F : ℂ → ℂ) (s r ϱ Mϱ μ M D h : ℝ) (a m : ℕ),
        1 ≤ a → 0 < s → 4 * s ≤ ϱ →
        (∀ y : ℝ, |y - 0| ≤ s →
          DifferentiableOn ℂ (fun z => G z y) (closedBall ((0 : ℝ) : ℂ) ϱ) ∧
            ∀ z ∈ closedBall ((0 : ℝ) : ℂ) ϱ, ‖G z y‖ ≤ Mϱ) →
        (∀ x : ℝ, |x - 0| ≤ s →
          DifferentiableOn ℂ (fun w => G x w) (closedBall ((0 : ℝ) : ℂ) ϱ) ∧
            ∀ w ∈ closedBall ((0 : ℝ) : ℂ) ϱ, ‖G x w‖ ≤ Mϱ) →
        (∀ z ∈ sq (0 - s) (0 - s) (2 * s), ‖G z.1 z.2‖ ≤ 2 * μ + 9 * Mϱ * (8 * s / ϱ) ^ (a + 1)) →
        DifferentiableOn ℂ F (nbhd (-Real.pi) Real.pi ρ0) →
        (∀ z ∈ nbhd (-Real.pi) Real.pi ρ0, ‖F z‖ ≤ M) →
        0 < r → 1 ≤ m → 0 < h → h ≤ rs → rs < D → D < ρ0 → r * h ≤ s →
        (∀ θ : ℝ, |θ| ≤ h → F θ = G (r * Real.sin θ) 0) →
        ∀ x ∈ Icc (-Real.pi) Real.pi, ‖F x‖ ≤ C * M ^ (1 - β) *
          ((2 * μ + 9 * Mϱ * (8 * s / ϱ) ^ (a + 1)) * (2 * Real.exp 1 * (rs + h) / (2 * h)) ^ m +
            D * M * (rs + h) ^ (m + 1) / ((D - h) ^ (m + 1) * (D - rs))) ^ β := by
  obtain ⟨C, hC, β, hβ0, hβ1, hP⟩ := circle_prop hrs hrsπ hρ0
  refine ⟨C, hC, β, hβ0, hβ1, ?_⟩
  intro G F s r ϱ Mϱ μ M D h a m _ hs _ _ _ hsq hF hFM hr hm hh hhr hrD hDρ hrh hagree
  refine hP F M D h _ m hF hFM hm hh hhr hrD hDρ (fun t ht => ?_)
  rw [hagree t ht]
  have hsin : |r * Real.sin t| ≤ s := by
    rw [abs_mul, abs_of_pos hr]
    calc r * |Real.sin t| ≤ r * |t| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hr.le
      _ ≤ r * h := by gcongr
      _ ≤ s := hrh
  have hmem : ((r * Real.sin t, 0) : ℝ × ℝ) ∈ sq (0 - s) (0 - s) (2 * s) := by
    rw [abs_le] at hsin
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only <;> linarith
  have := hsq _ hmem
  simpa using this

end PaperVerify.IM8

#print axioms PaperVerify.IM8.radial_interp
#print axioms PaperVerify.IM8.circle_prop
#print axioms PaperVerify.IM8.trace_step1_circle
