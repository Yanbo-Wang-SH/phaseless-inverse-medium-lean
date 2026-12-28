import PaperVerify.IM8CgoMain
import PaperVerify.IM8ShellPair

/-!
# Preparation for prop:trunc: the cutoff function and the choice of frequencies

* `cut_src`: `χ = 1` on `B̄_{R+1}`, supported in `B̄_{R+2}`; the source of `χu` is `≤ e` outside the shell `Sh` and
  `≤ C_χ(e+U+U′)` on the shell;
* `zeta_data`: real form of (eq:zeta) and (eq:zetaid): `X₁+X₂ = −Λ`, `Y_{1,2} = ±T·Oe₁`, `X_j ⊥ Y_j`,
  `|X_j|²−|Y_j|² = k²`.
-/

open MeasureTheory Metric Set Filter Laplacian InnerProductSpace
open PaperVerify.PDE
open scoped Real ENNReal RealInnerProductSpace BoundedContinuousFunction ContDiff Topology

namespace PaperVerify.IM8

/-- The shell. -/
noncomputable def shl (R : ℝ) : Set E3 := closedBall 0 (R + 2) \ ball 0 (R + 1)

theorem shl_meas (R : ℝ) : MeasurableSet (shl R) := measurableSet_closedBall.diff measurableSet_ball
theorem shl_fin (R : ℝ) : volume (shl R) ≠ ⊤ :=
  ((measure_mono diff_subset).trans_lt measure_closedBall_lt_top).ne

theorem srcF_mul {k : ℝ} {q u χ : E3 → ℂ} (hχ : ContDiff ℝ 2 χ) (hu : ContDiff ℝ 2 u) (x : E3) :
    srcF k q (fun y => χ y * u y) x = -(χ x * (Δ u x + (k : ℂ) ^ 2 * u x + q x * u x) +
      2 * ∑ i, fderiv ℝ χ x (bas E3 i) * fderiv ℝ u x (bas E3 i) + Δ χ x * u x) := by
  unfold srcF
  rw [laplacian_mul (Eventually.of_forall fun y => hχ.contDiffAt) (Eventually.of_forall fun y => hu.contDiffAt)]
  ring

theorem cut_src {R : ℝ} (hR : 0 < R) : ∃ χ : E3 → ℂ, ContDiff ℝ 2 χ ∧ tsupport χ ⊆ closedBall 0 (R + 2) ∧
    (∀ x ∈ closedBall (0 : E3) (R + 1), χ x = 1) ∧ (∀ x, ‖χ x‖ ≤ 1) ∧ ∃ Cχ : ℝ, 0 ≤ Cχ ∧
    ∀ (k : ℝ) (q u : E3 → ℂ) (e U U' : ℝ), ContDiff ℝ 2 u → 0 ≤ e → 0 ≤ U → 0 ≤ U' →
      (∀ x ∈ closedBall (0 : E3) (R + 2), ‖Δ u x + (k : ℂ) ^ 2 * u x + q x * u x‖ ≤ e ∧ ‖u x‖ ≤ U ∧
        ∀ v, ‖fderiv ℝ u x v‖ ≤ U' * ‖v‖) →
      (∀ x, ‖srcF k q (fun y => χ y * u y) x‖ ≤ Cχ * (e + U + U')) ∧
      ∀ x ∉ shl R, ‖srcF k q (fun y => χ y * u y) x‖ ≤ e := by
  set f : ContDiffBump (0 : E3) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  set χ : E3 → ℂ := fun x => ((f x : ℝ) : ℂ)
  have hχ : ContDiff ℝ 2 χ := (Complex.ofRealCLM.contDiff.comp f.contDiff : ContDiff ℝ 2 fun x => ((f x : ℝ) : ℂ))
  have hts : tsupport χ ⊆ closedBall 0 (R + 2) := by
    have h1 : tsupport χ ⊆ tsupport f := closure_mono fun x hx => by
      rw [Function.mem_support] at hx ⊢
      intro h; exact hx (by simp only [χ, h, Complex.ofReal_zero])
    exact h1.trans (le_of_eq f.tsupport_eq)
  have h1 : ∀ x ∈ closedBall (0 : E3) (R + 1), χ x = 1 := fun x hx => by
    simp only [χ]; rw [f.one_of_mem_closedBall hx, Complex.ofReal_one]
  have hle : ∀ x, ‖χ x‖ ≤ 1 := fun x => by
    simp only [χ]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg f.nonneg]; exact f.le_one
  have hcs : HasCompactSupport χ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E3) (R + 2)) ((subset_tsupport χ).trans hts)
  obtain ⟨B1, hB1⟩ := (hcs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hχ.continuous_fderiv (by norm_num))
  obtain ⟨B2, hB2⟩ := (isCompact_closedBall (0 : E3) (R + 2)).exists_bound_of_continuousOn
    (IM3.continuous_laplacian_c hχ).continuousOn
  have hB1' : 0 ≤ B1 := (norm_nonneg _).trans (hB1 0)
  have hB2' : 0 ≤ B2 := (norm_nonneg _).trans (hB2 0 (mem_closedBall_self (by linarith)))
  set N : ℝ := (Fintype.card (Fin (Module.finrank ℝ E3)) : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hbas : ∀ i, ‖bas E3 i‖ = 1 := fun i => (bas E3).orthonormal.1 i
  refine ⟨χ, hχ, hts, h1, hle, 1 + 2 * (N * B1) + B2, by positivity, ?_⟩
  intro k q u e U U' hu he hU hU' hb
  have hout : ∀ x, x ∉ closedBall (0 : E3) (R + 2) → srcF k q (fun y => χ y * u y) x = 0 := by
    intro x hx
    have hx1 : x ∉ tsupport fun y => χ y * u y := fun h => hx (hts (tsupport_mul_subset_left h))
    have h2 : (fun y => χ y * u y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx1] with y hy
      exact image_eq_zero_of_notMem_tsupport (f := fun y => χ y * u y) hy
    have h3 : Δ (fun y => χ y * u y) x = 0 := by
      rw [laplacian_congr_nhds h2 |>.self_of_nhds]
      exact congrFun (laplacian_const (E := E3) (c := (0 : ℂ))) x
    have h4 : χ x * u x = 0 := h2.self_of_nhds
    show -(Δ (fun y => χ y * u y) x + (k : ℂ) ^ 2 * (χ x * u x) + q x * (χ x * u x)) = 0
    rw [h3, h4]; simp
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ closedBall (0 : E3) (R + 2)
    · obtain ⟨b1, b2, b3⟩ := hb x hx
      rw [srcF_mul hχ hu, norm_neg]
      have t1 : ‖χ x * (Δ u x + (k : ℂ) ^ 2 * u x + q x * u x)‖ ≤ 1 * e := by
        rw [norm_mul]; exact mul_le_mul (hle x) b1 (norm_nonneg _) zero_le_one
      have t2 : ‖∑ i, fderiv ℝ χ x (bas E3 i) * fderiv ℝ u x (bas E3 i)‖ ≤ N * (B1 * U') := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (B1 * U') fun i _ => ?_).trans ?_)
        · rw [norm_mul]
          have g1 := (fderiv ℝ χ x).le_opNorm (bas E3 i)
          rw [hbas, mul_one] at g1
          have g2 := b3 (bas E3 i)
          rw [hbas, mul_one] at g2
          exact mul_le_mul (g1.trans (hB1 x)) g2 (norm_nonneg _) hB1'
        · rw [Finset.card_univ, nsmul_eq_mul]
      have t3 : ‖Δ χ x * u x‖ ≤ B2 * U := by
        rw [norm_mul]; exact mul_le_mul (hB2 x hx) b2 (norm_nonneg _) hB2'
      have t4 : ‖(2 : ℂ) * ∑ i, fderiv ℝ χ x (bas E3 i) * fderiv ℝ u x (bas E3 i)‖ ≤ 2 * (N * (B1 * U')) := by
        rw [norm_mul]; have : ‖(2 : ℂ)‖ = 2 := by simp
        rw [this]; linarith
      have t5 := norm_add_le (χ x * (Δ u x + (k : ℂ) ^ 2 * u x + q x * u x) +
        2 * ∑ i, fderiv ℝ χ x (bas E3 i) * fderiv ℝ u x (bas E3 i)) (Δ χ x * u x)
      have t6 := norm_add_le (χ x * (Δ u x + (k : ℂ) ^ 2 * u x + q x * u x))
        (2 * ∑ i, fderiv ℝ χ x (bas E3 i) * fderiv ℝ u x (bas E3 i))
      have p1 : 0 ≤ N * B1 := mul_nonneg hN hB1'
      nlinarith [mul_nonneg p1 he, mul_nonneg p1 hU, mul_nonneg hB2' he, mul_nonneg hB2' hU']
    · rw [hout x hx, norm_zero]; positivity
  · by_cases hx2 : x ∈ closedBall (0 : E3) (R + 2)
    · have hx1 : x ∈ ball (0 : E3) (R + 1) := by
        by_contra h; exact hx ⟨hx2, h⟩
      obtain ⟨b1, -, -⟩ := hb x hx2
      have h2 : χ =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [isOpen_ball.mem_nhds hx1] with y hy; exact h1 y (ball_subset_closedBall hy)
      have h3 : Δ χ x = 0 := by
        rw [laplacian_congr_nhds h2 |>.self_of_nhds]
        exact congrFun (laplacian_const (E := E3) (c := (1 : ℂ))) x
      have h4 : fderiv ℝ χ x = 0 := by rw [h2.fderiv_eq]; simp
      rw [srcF_mul hχ hu, h3, h4, h1 x (ball_subset_closedBall hx1), norm_neg]
      simpa using b1
    · rw [hout x hx2, norm_zero]; exact he

/-- **Choice of frequencies**. -/
theorem zeta_data {k T : ℝ} (hT : 0 ≤ T) {Λ : E3} (hΛ : ‖Λ‖ ≤ T) :
    ∃ (O : E3 ≃ₗᵢ[ℝ] E3) (X1 X2 Y1 Y2 : E3), Y1 = ((1 : ℝ) * T) • O ee ∧ Y2 = ((-1 : ℝ) * T) • O ee ∧
      ⟪X1, Y1⟫ = 0 ∧ ⟪X2, Y2⟫ = 0 ∧ ‖X1‖ ^ 2 - ‖Y1‖ ^ 2 = k ^ 2 ∧ ‖X2‖ ^ 2 - ‖Y2‖ ^ 2 = k ^ 2 ∧
      X1 + X2 = -Λ ∧ ‖X1‖ ≤ T + |k| ∧ ‖X2‖ ≤ T + |k| ∧ ‖Y1‖ = T ∧ ‖Y2‖ = T := by
  set b : Fin 3 → E3 := fun i => EuclideanSpace.single i 1
  have hbn : ∀ i, ‖b i‖ = 1 := fun i => by simp [b]
  have hbo : ∀ i j, i ≠ j → ⟪b i, b j⟫ = 0 := fun i j h => by
    simp [b, EuclideanSpace.inner_single_left, PiLp.single_apply, h.symm, h]
  have hee : ee = b 0 := rfl
  obtain ⟨O, hO⟩ : ∃ O : E3 ≃ₗᵢ[ℝ] E3, Λ = ‖Λ‖ • O (b 2) := by
    rcases eq_or_ne Λ 0 with h | h
    · exact ⟨LinearIsometryEquiv.refl ℝ E3, by simp [h]⟩
    · have hn : ‖Λ‖ ≠ 0 := norm_ne_zero_iff.mpr h
      have h1 : ‖b 2‖ = ‖‖Λ‖⁻¹ • Λ‖ := by rw [hbn, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      refine ⟨(ℝ ∙ (b 2 - ‖Λ‖⁻¹ • Λ))ᗮ.reflection, ?_⟩
      rw [Submodule.reflection_sub h1, smul_smul, mul_inv_cancel₀ hn, one_smul]
  set s := Real.sqrt (T ^ 2 + k ^ 2 - ‖Λ‖ ^ 2 / 4)
  have hs : s ^ 2 = T ^ 2 + k ^ 2 - ‖Λ‖ ^ 2 / 4 := by
    refine Real.sq_sqrt ?_
    have := pow_le_pow_left₀ (norm_nonneg Λ) hΛ 2
    nlinarith [sq_nonneg k, sq_nonneg T]
  have i1 : ⟪Λ, O (b 1)⟫ = 0 := by
    rw [hO, inner_smul_left, O.inner_map_map, hbo 2 1 (by decide), mul_zero]
  have i0 : ⟪Λ, O (b 0)⟫ = 0 := by
    rw [hO, inner_smul_left, O.inner_map_map, hbo 2 0 (by decide), mul_zero]
  have i10 : ⟪O (b 1), O (b 0)⟫ = 0 := by rw [O.inner_map_map, hbo 1 0 (by decide)]
  have nb : ∀ i, ‖O (b i)‖ = 1 := fun i => by rw [O.norm_map, hbn]
  have nX : ∀ δ : ℝ, δ ^ 2 = 1 → ‖(-(1 / 2 : ℝ)) • Λ + (δ * s) • O (b 1)‖ ^ 2 = T ^ 2 + k ^ 2 := by
    intro δ hδ
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, i1, norm_smul, norm_smul, nb]
    simp only [Real.norm_eq_abs, mul_zero, mul_one, add_zero, mul_pow, sq_abs]
    rw [hδ, hs]; ring
  have nXle : ∀ X : E3, ‖X‖ ^ 2 = T ^ 2 + k ^ 2 → ‖X‖ ≤ T + |k| := fun X hX => by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hX]; nlinarith [mul_nonneg hT (abs_nonneg k), sq_abs k]
  have nY : ∀ δ : ℝ, |δ| = 1 → ‖(δ * T) • O ee‖ = T := fun δ hδ => by
    rw [norm_smul, hee, nb, Real.norm_eq_abs, abs_mul, hδ, abs_of_nonneg hT]; ring
  have hin : ∀ α β γ : ℝ, ⟪α • Λ + β • O (b 1), γ • O ee⟫ = 0 := fun α β γ => by
    rw [hee, inner_smul_right, inner_add_left, inner_smul_left, inner_smul_left, i0, i10]; simp
  refine ⟨O, (-(1 / 2 : ℝ)) • Λ + ((1 : ℝ) * s) • O (b 1), (-(1 / 2 : ℝ)) • Λ + ((-1 : ℝ) * s) • O (b 1),
    ((1 : ℝ) * T) • O ee, ((-1 : ℝ) * T) • O ee, rfl, rfl, hin _ _ _, hin _ _ _, ?_, ?_, ?_,
    nXle _ (nX 1 (by norm_num)), nXle _ (nX (-1) (by norm_num)), nY 1 (by norm_num), nY (-1) (by norm_num)⟩
  · rw [nX 1 (by norm_num), nY 1 (by norm_num)]; ring
  · rw [nX (-1) (by norm_num), nY (-1) (by norm_num)]; ring
  · module

end PaperVerify.IM8

#print axioms PaperVerify.IM8.cut_src
#print axioms PaperVerify.IM8.zeta_data
