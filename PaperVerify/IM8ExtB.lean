import PaperVerify.IM8ExtA

/-! # Exterior estimate B: the interior Lipschitz estimate `int_lip` -/

open MeasureTheory Metric Set Filter Laplacian InnerProductSpace
open PaperVerify.PDE
open scoped Real ENNReal RealInnerProductSpace ContDiff Topology ComplexConjugate

namespace PaperVerify.IM8

local notation "eb" => bas E3

theorem fd_tr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E3 → F) (a x : E3) :
    fderiv ℝ (fun y => f (y - a)) x = fderiv ℝ f (x - a) := by
  simp only [sub_eq_add_neg]
  exact fderiv_comp_add_right (-a)

theorem lap_mul_const {w : E3 → ℂ} (hw : ContDiff ℝ 2 w) (c : ℂ) (x : E3) :
    Δ (fun y => c * w y) x = c * Δ w x := laplacian_smul c hw.contDiffAt

theorem lap_translate {f : E3 → ℂ} (a x : E3) : Δ (fun y => f (y - a)) x = Δ f (x - a) := by
  simp only [laplacian_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : fderiv ℝ (fun y => f (y - a)) = fun y => fderiv ℝ f (y - a) := by
    funext y; exact fd_tr f a y
  rw [e, fd_tr (fderiv ℝ f) a x]

theorem Phi_lip {k c : ℝ} (hc : 0 < c) {y x0 : E3} {ρ : ℝ} (hy : ∀ x ∈ ball x0 ρ, c ≤ ‖y - x‖) {x x' : E3}
    (hx : x ∈ ball x0 ρ) (hx' : x' ∈ ball x0 ρ) :
    ‖Phi k (y - x) - Phi k (y - x')‖ ≤ (|k| + c⁻¹) * (4 * π * c)⁻¹ * ‖x - x'‖ := by
  have hne : ∀ z ∈ ball x0 ρ, y - z ≠ 0 := fun z hz => norm_pos_iff.mp (hc.trans_le (hy z hz))
  have hd : ∀ z ∈ ball x0 ρ, HasFDerivWithinAt (fun z => Phi k (y - z))
      (-(fderiv ℝ (Phi (E := E3) k) (y - z))) (ball x0 ρ) z := by
    intro z hz
    have h1 := (differentiableAt_Phi k (hne z hz)).hasFDerivAt
    have h2 : HasFDerivAt (fun z : E3 => y - z) (-(ContinuousLinearMap.id ℝ E3)) z :=
      (hasFDerivAt_id z).const_sub y
    have h3 := h1.comp z h2
    have e : (fderiv ℝ (Phi (E := E3) k) (y - z)).comp (-(ContinuousLinearMap.id ℝ E3)) =
        -(fderiv ℝ (Phi (E := E3) k) (y - z)) := by ext v; simp
    rw [e] at h3; exact h3.hasFDerivWithinAt
  have hb : ∀ z ∈ ball x0 ρ, ‖-(fderiv ℝ (Phi (E := E3) k) (y - z))‖ ≤ (|k| + c⁻¹) * (4 * π * c)⁻¹ := by
    intro z hz
    rw [norm_neg]
    refine (norm_fderiv_Phi_le k (hne z hz)).trans ?_
    have h1 := hy z hz
    have hpi := Real.pi_pos
    have h2 : ‖y - z‖⁻¹ ≤ c⁻¹ := inv_anti₀ hc h1
    have h3 : (4 * π * ‖y - z‖)⁻¹ ≤ (4 * π * c)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
    exact mul_le_mul (by linarith) h3 (by positivity) (by positivity)
  exact (convex_ball x0 ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb hx' hx

theorem int_lip1 (k : ℝ) {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x0 : E3) (w : E3 → ℂ), ContDiff ℝ 2 w →
    (∀ x ∈ ball x0 r, Δ w x + (k : ℂ) ^ 2 * w x = 0) → (∀ x ∈ ball x0 r, ‖w x‖ ≤ 1) →
    ∀ x ∈ ball x0 (r / 8), ∀ x' ∈ ball x0 (r / 8), ‖w x - w x'‖ ≤ C * ‖x - x'‖ := by
  set f : ContDiffBump (0 : E3) := ⟨r / 4, r / 2, by linarith, by linarith⟩
  set f2 : ContDiffBump (0 : E3) := ⟨r / 2, 3 * r / 4, by linarith, by linarith⟩
  have hf : ContDiff ℝ 2 (f : E3 → ℝ) := f.contDiff
  have hf2 : ContDiff ℝ 2 (f2 : E3 → ℝ) := f2.contDiff
  set χ : E3 → ℂ := fun x => ((f x : ℝ) : ℂ)
  have hχ : ContDiff ℝ 2 χ := Complex.ofRealCLM.contDiff.comp hf
  have hχcs : HasCompactSupport χ := f.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  obtain ⟨B1, hB1⟩ := (hχcs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hχ.continuous_fderiv (by norm_num))
  have hΔcs : HasCompactSupport (Δ χ) := by
    refine HasCompactSupport.intro hχcs fun x hx => ?_
    have h2 : χ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [laplacian_congr_nhds h2 |>.self_of_nhds]
    exact congrFun (laplacian_const (E := E3) (c := (0 : ℂ))) x
  obtain ⟨B2, hB2⟩ := hΔcs.exists_bound_of_continuous (IM3.continuous_laplacian_c hχ)
  have hB1' : 0 ≤ B1 := (norm_nonneg _).trans (hB1 0)
  have hB2' : 0 ≤ B2 := (norm_nonneg _).trans (hB2 0)
  set N : ℝ := (Fintype.card (Fin (Module.finrank ℝ E3)) : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set IP := ∫ x, (2 * k ^ 2 * f2 x ^ 2 + 4 * ∑ i, (fderiv ℝ (f2 : E3 → ℝ) x (eb i)) ^ 2)
  have hIP : 0 ≤ IP := integral_nonneg fun x => by positivity
  set Vol := (volume (ball (0 : E3) r)).toReal
  set S := (N * B1 ^ 2 + B2) * Vol + IP
  have hS : 0 ≤ S := by positivity
  have hpi := Real.pi_pos
  set CL := (|k| + (r / 8)⁻¹) * (4 * π * (r / 8))⁻¹
  have hCL : 0 ≤ CL := by positivity
  refine ⟨CL * S, by positivity, fun x0 w hw h0 hb x hx x' hx' => ?_⟩
  -- translation
  set χ0 : E3 → ℂ := fun y => χ (y - x0)
  set g : E3 → ℝ := fun y => f2 (y - x0)
  have hχ0 : ContDiff ℝ 2 χ0 := hχ.comp (contDiff_id.sub contDiff_const)
  have hg : ContDiff ℝ 2 g := hf2.comp (contDiff_id.sub contDiff_const)
  have hts : ∀ {h : E3 → ℝ} {R : ℝ}, (∀ z, z ∉ closedBall (0 : E3) R → h z = 0) →
      tsupport (fun y => h (y - x0)) ⊆ closedBall x0 R := by
    intro h R hh
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    by_contra hc
    refine hy (hh _ fun hm => hc ?_)
    rw [mem_closedBall_zero_iff] at hm; rwa [mem_closedBall, dist_eq_norm]
  have f0 : ∀ z, z ∉ closedBall (0 : E3) (r / 2) → f z = 0 := fun z hz =>
    f.zero_of_le_dist (by rw [mem_closedBall, not_le] at hz; exact hz.le)
  have f20 : ∀ z, z ∉ closedBall (0 : E3) (3 * r / 4) → f2 z = 0 := fun z hz =>
    f2.zero_of_le_dist (by rw [mem_closedBall, not_le] at hz; exact hz.le)
  have hgs : tsupport g ⊆ closedBall x0 (3 * r / 4) := hts f20
  have hχs : tsupport χ0 ⊆ closedBall x0 (r / 2) := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    by_contra hc
    refine hy ?_
    show ((f (y - x0) : ℝ) : ℂ) = 0
    rw [f0 _ fun hm => hc (by rw [mem_closedBall_zero_iff] at hm; rwa [mem_closedBall, dist_eq_norm]), Complex.ofReal_zero]
  have hgc : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x0 _)
    ((subset_tsupport g).trans hgs)
  have hsub1 : closedBall x0 (3 * r / 4) ⊆ ball x0 r := closedBall_subset_ball (by linarith)
  have hsub2 : closedBall x0 (r / 2) ⊆ ball x0 r := closedBall_subset_ball (by linarith)
  have hcac := cacc (k := k) (M := 1) zero_le_one hg hgc hw (fun y hy => h0 y (hsub1 (hgs hy)))
    (fun y hy => hb y (hsub1 (hgs hy)))
  have hIPe : ∫ y, (2 * k ^ 2 * g y ^ 2 + 4 * ∑ i, (fderiv ℝ g y (eb i)) ^ 2) = IP := by
    have e : ∀ y, fderiv ℝ g y = fderiv ℝ (f2 : E3 → ℝ) (y - x0) := fun y => fd_tr _ x0 y
    simp only [e]
    exact integral_sub_right_eq_self
      (fun y => 2 * k ^ 2 * f2 y ^ 2 + 4 * ∑ i, (fderiv ℝ (f2 : E3 → ℝ) y (eb i)) ^ 2) x0
  rw [hIPe, one_pow, one_mul] at hcac
  -- `H`
  set v : E3 → ℂ := fun y => χ0 y * w y
  have hv : ContDiff ℝ 2 v := hχ0.mul hw
  have hvc : HasCompactSupport v := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x0 (r / 2))
    ((subset_tsupport v).trans (tsupport_mul_subset_left.trans hχs))
  set H : E3 → ℂ := fun y => Δ v y + (k : ℂ) ^ 2 * v y
  have hHc : Continuous H := (IM3.continuous_laplacian_c hv).add (continuous_const.mul hv.continuous)
  have hfd : ∀ y, fderiv ℝ χ0 y = fderiv ℝ χ (y - x0) := fun y => fd_tr χ x0 y
  have hHeq : ∀ y ∈ ball x0 r, H y = 2 * ∑ i, fderiv ℝ χ0 y (eb i) * fderiv ℝ w y (eb i) + Δ χ (y - x0) * w y := by
    intro y hy
    simp only [H, v]
    rw [laplacian_mul (Eventually.of_forall fun y => hχ0.contDiffAt) (Eventually.of_forall fun y => hw.contDiffAt),
      show Δ χ0 y = Δ χ (y - x0) from lap_translate x0 y]
    linear_combination (χ0 y) * h0 y hy
  have hHz : ∀ y, y ∉ closedBall x0 (r / 2) ∨ y ∈ ball x0 (r / 4) → H y = 0 := by
    intro y hy
    rcases hy with hy | hy
    · have hy1 : y ∉ tsupport v := fun h => hy (hχs (tsupport_mul_subset_left h))
      have h2 : v =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hy1] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      simp only [H]
      rw [laplacian_congr_nhds h2 |>.self_of_nhds, h2.self_of_nhds,
        congrFun (laplacian_const (E := E3) (c := (0 : ℂ))) y]
      simp
    · have h2 : v =ᶠ[𝓝 y] w := by
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz
        have : f (z - x0) = 1 := f.one_of_mem_closedBall (by
          rw [mem_closedBall_zero_iff, ← dist_eq_norm]; exact (mem_ball.mp hz).le)
        show ((f (z - x0) : ℝ) : ℂ) * w z = w z
        rw [this, Complex.ofReal_one, one_mul]
      simp only [H]
      rw [laplacian_congr_nhds h2 |>.self_of_nhds, h2.self_of_nhds]
      exact h0 y (ball_subset_ball (by linarith) hy)
  -- `∫|H| ≤ S`
  set G : E3 → ℝ := fun y => g y ^ 2 * ∑ i, ‖fderiv ℝ w y (eb i)‖ ^ 2
  have hGi : Integrable G := by
    refine Continuous.integrable_of_hasCompactSupport ((hg.continuous.pow 2).mul
      (continuous_finsetSum _ fun i _ => (d_cont hw i).norm.pow 2)) ?_
    exact (hgc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)).mul_right
  have hHle : ∀ y, ‖H y‖ ≤ (ball x0 r).indicator (fun _ => N * B1 ^ 2 + B2) y + G y := by
    intro y
    have hG0 : 0 ≤ G y := by simp only [G]; positivity
    by_cases hy : y ∈ closedBall x0 (r / 2)
    · have hy2 := hsub2 hy
      rw [indicator_of_mem hy2, hHeq y hy2]
      have hg1 : g y = 1 := f2.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, ← dist_eq_norm]; exact mem_closedBall.mp hy)
      have t1 : ‖Δ χ (y - x0) * w y‖ ≤ B2 := by
        rw [norm_mul]
        calc _ ≤ B2 * 1 := mul_le_mul (hB2 _) (hb y hy2) (norm_nonneg _) hB2'
          _ = B2 := mul_one _
      have t2 : ‖(2 : ℂ) * ∑ i, fderiv ℝ χ0 y (eb i) * fderiv ℝ w y (eb i)‖ ≤
          N * B1 ^ 2 + ∑ i, ‖fderiv ℝ w y (eb i)‖ ^ 2 := by
        rw [norm_mul]
        have h2 : ‖(2 : ℂ)‖ = 2 := by simp
        rw [h2]
        have h3 : ‖∑ i, fderiv ℝ χ0 y (eb i) * fderiv ℝ w y (eb i)‖ ≤
            ∑ i, (B1 ^ 2 + ‖fderiv ℝ w y (eb i)‖ ^ 2) / 2 := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [norm_mul, hfd]
          have g1 := (fderiv ℝ χ (y - x0)).le_opNorm (eb i)
          rw [eb_norm, mul_one] at g1
          have g2 := g1.trans (hB1 _)
          have g3 := mul_le_mul_of_nonneg_right g2 (norm_nonneg (fderiv ℝ w y (eb i)))
          nlinarith [sq_nonneg (B1 - ‖fderiv ℝ w y (eb i)‖)]
        rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
        linarith
      have t3 : G y = ∑ i, ‖fderiv ℝ w y (eb i)‖ ^ 2 := by simp only [G]; rw [hg1]; simp
      rw [t3]
      have := norm_add_le ((2 : ℂ) * ∑ i, fderiv ℝ χ0 y (eb i) * fderiv ℝ w y (eb i)) (Δ χ (y - x0) * w y)
      linarith
    · rw [hHz y (Or.inl hy), norm_zero]
      exact add_nonneg (indicator_nonneg (fun _ _ => by positivity) _) hG0
  have hind : Integrable ((ball x0 r).indicator fun _ : E3 => N * B1 ^ 2 + B2) :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have hHi : Integrable H := (hind.add hGi).mono' hHc.aestronglyMeasurable (Eventually.of_forall hHle)
  have hHS : ∫ y, ‖H y‖ ≤ S := by
    refine (integral_mono hHi.norm (hind.add hGi) hHle).trans ?_
    have e1 : ∫ y, ((ball x0 r).indicator (fun _ => N * B1 ^ 2 + B2) + G) y =
        (∫ y, (ball x0 r).indicator (fun _ => N * B1 ^ 2 + B2) y) + ∫ y, G y := integral_add hind hGi
    rw [e1, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul]
    have e2 : (volume : Measure E3).real (ball x0 r) = Vol := by
      simp only [Vol, Measure.real]; rw [Measure.addHaar_ball_center]
    rw [e2]; simp only [S]; linarith
  -- representation
  have hrep : ∀ z ∈ ball x0 (r / 8), w z = -∫ y, Phi k (y - z) * H y := by
    intro z hz
    have h1 := helm_rep fr3 k hv hvc z
    have h2 : v z = w z := by
      have : f (z - x0) = 1 := f.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, ← dist_eq_norm]; exact ((mem_ball.mp hz).trans (show r / 8 < r / 4 by linarith)).le)
      show ((f (z - x0) : ℝ) : ℂ) * w z = w z
      rw [this, Complex.ofReal_one, one_mul]
    rw [← h2, h1, neg_neg]
  have hPi : ∀ z ∈ ball x0 (r / 8), Integrable fun y => Phi k (y - z) * H y := by
    intro z _
    have hHcs : HasCompactSupport H := HasCompactSupport.intro (isCompact_closedBall x0 (r / 2))
      fun y hy => hHz y (Or.inl hy)
    exact integrable_conv_integrand' fr3 k hHc hHcs z
  rw [hrep x hx, hrep x' hx', neg_sub_neg, ← integral_sub (hPi x' hx') (hPi x hx)]
  have hdom : ∀ y, ‖Phi k (y - x') * H y - Phi k (y - x) * H y‖ ≤ CL * ‖x - x'‖ * ‖H y‖ := by
    intro y
    rw [← sub_mul, norm_mul]
    by_cases hy : y ∈ ball x0 (r / 4)
    · rw [hHz y (Or.inr hy)]; simp
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := Phi_lip (k := k) (c := r / 8) (y := y) (x0 := x0) (ρ := r / 8) (by linarith) (fun z hz => by
        rw [mem_ball, not_lt, dist_eq_norm] at hy
        rw [mem_ball, dist_eq_norm] at hz
        have h1 : ‖y - x0‖ ≤ ‖y - z‖ + ‖z - x0‖ := by simpa using norm_add_le (y - z) (z - x0)
        linarith) hx' hx
      rw [norm_sub_rev x x']; exact this
  refine (norm_integral_le_of_norm_le (hHi.norm.const_mul _) (Eventually.of_forall hdom)).trans ?_
  rw [integral_const_mul]
  calc _ ≤ CL * ‖x - x'‖ * S := mul_le_mul_of_nonneg_left hHS (by positivity)
    _ = _ := by ring

/-- **Interior estimate**. -/
theorem int_lip (k : ℝ) {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x0 : E3) (w : E3 → ℂ) (M : ℝ), 0 ≤ M →
    ContDiff ℝ 2 w → (∀ x ∈ ball x0 r, Δ w x + (k : ℂ) ^ 2 * w x = 0) → (∀ x ∈ ball x0 r, ‖w x‖ ≤ M) →
    (∀ x ∈ ball x0 (r / 8), ∀ x' ∈ ball x0 (r / 8), ‖w x - w x'‖ ≤ C * M * ‖x - x'‖) ∧
      ‖fderiv ℝ w x0‖ ≤ C * M := by
  obtain ⟨C, hC, h⟩ := int_lip1 k hr
  refine ⟨C, hC, fun x0 w M hM hw h0 hb => ?_⟩
  have key : ∀ x ∈ ball x0 (r / 8), ∀ x' ∈ ball x0 (r / 8), ‖w x - w x'‖ ≤ C * M * ‖x - x'‖ := by
    intro x hx x' hx'
    have hM1 : ∀ M' : ℝ, M < M' → ‖w x - w x'‖ ≤ M' * (C * ‖x - x'‖) := by
      intro M' hMM
      have hM' : 0 < M' := hM.trans_lt hMM
      set c : ℂ := ((M'⁻¹ : ℝ) : ℂ)
      have hc : ‖c‖ = M'⁻¹ := by
        simp only [c]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM')]
      have hs := h x0 (fun y => c * w y) (contDiff_const.mul hw) (fun y hy => by
        rw [lap_mul_const hw]; linear_combination c * h0 y hy) (fun y hy => by
        rw [norm_mul, hc, inv_mul_le_iff₀ hM', mul_one]; exact (hb y hy).trans hMM.le) x hx x' hx'
      rwa [← mul_sub, norm_mul, hc, inv_mul_le_iff₀ hM'] at hs
    have hlim : Tendsto (fun M' : ℝ => M' * (C * ‖x - x'‖)) (𝓝[>] M) (𝓝 (M * (C * ‖x - x'‖))) :=
      ((continuous_id.mul continuous_const).tendsto M).mono_left nhdsWithin_le_nhds
    have h5 := ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with M' hM'; exact hM1 M' hM')
    calc _ ≤ _ := h5
      _ = _ := by ring
  refine ⟨key, ?_⟩
  have hlip : LipschitzOnWith ⟨C * M, by positivity⟩ w (ball x0 (r / 8)) :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb' => by
      rw [dist_eq_norm, dist_eq_norm]; exact key a ha b hb'
  exact norm_fderiv_le_of_lipschitzOn ℝ (ball_mem_nhds x0 (by linarith)) hlip

end PaperVerify.IM8

#print axioms PaperVerify.IM8.int_lip
