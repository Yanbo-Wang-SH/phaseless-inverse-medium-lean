import PaperVerify.IM8ExtF

/-!
# Exterior estimate G: local propagation for sequences of solutions

* `Ts ζ w = 2∇ζ·∇w + wΔζ`, `src_cut`: `−(Δ+k²)(ζw) = −ζ(Δ+k²)w − Ts`;
* **`loc_seq`**: a sequence of solutions uniformly bounded in a ball and tending to 0 near one point tends to 0
  everywhere near the centre;
* **`unif_seq`**: pointwise convergence to zero on a compact set ⇒ uniform convergence to zero.
-/

open MeasureTheory Metric Set Filter Laplacian InnerProductSpace
open PaperVerify.PDE
open scoped Real ENNReal RealInnerProductSpace ContDiff Topology ComplexConjugate

namespace PaperVerify.IM8

local notation "eb" => bas E3

noncomputable def Ts (ζ w : E3 → ℂ) (x : E3) : ℂ :=
  2 * ∑ i, fderiv ℝ ζ x (eb i) * fderiv ℝ w x (eb i) + Δ ζ x * w x

theorem src_cut {k : ℝ} {ζ w : E3 → ℂ} (hζ : ContDiff ℝ 2 ζ) (hw : ContDiff ℝ 2 w) (x : E3) :
    srcF k (fun _ => 0) (fun y => ζ y * w y) x = -(ζ x * (Δ w x + (k : ℂ) ^ 2 * w x)) - Ts ζ w x := by
  rw [srcF_mul hζ hw]; unfold Ts; ring

theorem Ts_zero {ζ w : E3 → ℂ} {x : E3} {c : ℂ} (h : ζ =ᶠ[𝓝 x] fun _ => c) : Ts ζ w x = 0 := by
  have h1 : Δ ζ x = 0 := by
    rw [(laplacian_congr_nhds h).self_of_nhds]
    simpa using congrFun (laplacian_const (E := E3) (c := c)) x
  have h2 : fderiv ℝ ζ x = 0 := by rw [h.fderiv_eq]; simp
  unfold Ts; rw [h1, h2]; simp

theorem Ts_bd {ζ : E3 → ℂ} (hζ : ContDiff ℝ 2 ζ) (hζc : HasCompactSupport ζ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (w : E3 → ℂ) (x : E3) (B : ℝ), 0 ≤ B → ‖w x‖ ≤ B → ‖fderiv ℝ w x‖ ≤ B → ‖Ts ζ w x‖ ≤ C * B := by
  obtain ⟨C1, hC1⟩ := (hζc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hζ.continuous_fderiv (by norm_num))
  have hΔc : Continuous (Δ ζ) := IM3.continuous_laplacian_c hζ
  have hΔs : HasCompactSupport (Δ ζ) := by
    refine HasCompactSupport.intro hζc fun x hx => ?_
    have h2 : ζ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [(laplacian_congr_nhds h2).self_of_nhds]
    simpa using congrFun (laplacian_const (E := E3) (c := (0 : ℂ))) x
  obtain ⟨C2, hC2⟩ := hΔs.exists_bound_of_continuous hΔc
  have h1 : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
  have h2 : 0 ≤ C2 := (norm_nonneg _).trans (hC2 0)
  set N := ∑ i, ‖eb i‖ * ‖eb i‖
  have hN : 0 ≤ N := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨2 * (C1 * N) + C2, by positivity, fun w x B hB hw hdw => ?_⟩
  have h3 : ‖∑ i, fderiv ℝ ζ x (eb i) * fderiv ℝ w x (eb i)‖ ≤ C1 * N * B := by
    refine (norm_sum_le _ _).trans ?_
    rw [show C1 * N * B = ∑ i, C1 * B * (‖eb i‖ * ‖eb i‖) by rw [← Finset.mul_sum]; ring]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul]
    have a1 : ‖fderiv ℝ ζ x (eb i)‖ ≤ C1 * ‖eb i‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hC1 x) (norm_nonneg _))
    have a2 : ‖fderiv ℝ w x (eb i)‖ ≤ B * ‖eb i‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hdw (norm_nonneg _))
    calc _ ≤ (C1 * ‖eb i‖) * (B * ‖eb i‖) := mul_le_mul a1 a2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  unfold Ts
  calc _ ≤ ‖2 * ∑ i, fderiv ℝ ζ x (eb i) * fderiv ℝ w x (eb i)‖ + ‖Δ ζ x * w x‖ := norm_add_le _ _
    _ ≤ 2 * (C1 * N * B) + C2 * B := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        exact add_le_add (mul_le_mul_of_nonneg_left h3 zero_le_two)
          (mul_le_mul (hC2 x) hw (norm_nonneg _) h2)
    _ = _ := by ring

/-- **Local propagation**. -/
theorem loc_seq {k : ℝ} (x0 : E3) {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) {w : ℕ → E3 → ℂ}
    (hw : ∀ n, ContDiff ℝ 2 (w n)) (h0 : ∀ n, ∀ x ∈ ball x0 r, Δ (w n) x + (k : ℂ) ^ 2 * w n x = 0)
    (hb : ∀ n, ∀ x ∈ ball x0 r, ‖w n x‖ ≤ B) :
    ∃ ρ > 0, ∀ a ∈ ball x0 ρ, (∀ᶠ z in 𝓝 a, Tendsto (fun n => w n z) atTop (𝓝 0)) →
      ∀ x ∈ ball x0 ρ, Tendsto (fun n => w n x) atTop (𝓝 0) := by
  set f : ContDiffBump x0 := ⟨r / 4, r / 2, by linarith, by linarith⟩
  set χ : E3 → ℂ := fun x => ((f x : ℝ) : ℂ)
  have hχ : ContDiff ℝ 2 χ := (Complex.ofRealCLM.contDiff.comp f.contDiff : ContDiff ℝ 2 fun x => ((f x : ℝ) : ℂ))
  have hχc : HasCompactSupport χ := f.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  have hin : ∀ x ∈ ball x0 (r / 4), χ =ᶠ[𝓝 x] fun _ => 1 := fun x hx => by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    show ((f y : ℝ) : ℂ) = 1
    rw [f.one_of_mem_closedBall (ball_subset_closedBall hy), Complex.ofReal_one]
  have hout : ∀ x, x ∉ closedBall x0 (r / 2) → χ =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    show ((f y : ℝ) : ℂ) = 0
    rw [f.zero_of_le_dist (by rw [mem_compl_iff, mem_closedBall, not_le] at hy; exact hy.le), Complex.ofReal_zero]
  obtain ⟨C0, hC0, hlip⟩ := int_lip k (half_pos hr)
  obtain ⟨C1, hC1, hT⟩ := Ts_bd hχ hχc
  set A : Set E3 := closedBall x0 (r / 2) \ ball x0 (r / 4)
  have hAm : MeasurableSet A := measurableSet_closedBall.diff measurableSet_ball
  have hAf : volume A ≠ ⊤ := ((measure_mono diff_subset).trans_lt measure_closedBall_lt_top).ne
  set μ := (volume : Measure E3).restrict A
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hAf
  set F : ℕ → E3 → ℂ := fun n => srcF k (fun _ => 0) (fun y => χ y * w n y)
  have hFc : ∀ n, Continuous (F n) := fun n => srcF_cont continuous_const (hχ.mul (hw n))
  have hF0 : ∀ n x, x ∉ A → F n x = 0 := by
    intro n x hx
    show srcF k (fun _ => 0) (fun y => χ y * w n y) x = 0
    rw [src_cut hχ (hw n)]
    by_cases h : x ∈ closedBall x0 (r / 2)
    · have h1 : x ∈ ball x0 (r / 4) := by by_contra h2; exact hx ⟨h, h2⟩
      rw [Ts_zero (hin x h1), h0 n x (ball_subset_ball (by linarith) h1)]; ring
    · rw [Ts_zero (hout x h), (hout x h).self_of_nhds]; ring
  have hFb : ∀ n x, ‖F n x‖ ≤ C1 * ((C0 + 1) * B) := by
    intro n x
    by_cases hx : x ∈ A
    · have h1 : x ∈ ball x0 r := closedBall_subset_ball (by linarith) hx.1
      show ‖srcF k (fun _ => 0) (fun y => χ y * w n y) x‖ ≤ _
      rw [src_cut hχ (hw n), h0 n x h1, mul_zero, neg_zero, zero_sub, norm_neg]
      have hsub : ball x (r / 2) ⊆ ball x0 r := ball_subset_ball' (by have := mem_closedBall.mp hx.1; linarith)
      have h2 := (hlip x (w n) B hB (hw n) (fun y hy => h0 n y (hsub hy)) fun y hy => hb n y (hsub hy)).2
      refine hT (w n) x _ (by positivity) ((hb n x h1).trans ?_) (h2.trans ?_)
      · nlinarith
      · nlinarith
    · rw [hF0 n x hx, norm_zero]; positivity
  obtain ⟨BL, hBL⟩ := bdd_Lp hAf (C1 * ((C0 + 1) * B))
  choose hL hLB using fun n => hBL (F n) (hFc n).aestronglyMeasurable (hFb n)
  -- holomorphic kernel
  obtain ⟨η, hη, hsm⟩ := exists_eta (d0 := r / 4) (CD := r / 2) (by positivity) (by positivity)
  have hdist : ∀ e ∈ ({x0} : Set E3), ∀ x ∈ A, r / 4 ≤ ‖e - x‖ ∧ ‖e - x‖ ≤ r / 2 := by
    intro e he x hx
    rw [mem_singleton_iff] at he; subst he
    have h1 := mem_closedBall.mp hx.1
    have h2 : ¬dist x e < r / 4 := hx.2
    rw [dist_eq_norm, norm_sub_rev] at h1 h2
    exact ⟨not_lt.mp h2, h1⟩
  have hhol := (lem_analytic_c_eta k hAm hAf (by positivity) hη hdist hsm).1
  have hball : ball (embC x0) η ⊆ Eeta {x0} η := fun ξ hξ => mem_iUnion₂.mpr ⟨x0, rfl, hξ⟩
  refine ⟨min η (r / 4), lt_min hη (by positivity), fun a ha hev x hx => ?_⟩
  -- representation
  have hPhi : ∀ z ∈ ball x0 (r / 4), ∃ h : MemLp (PhiD k A (embC z)) 2 μ, ∀ u : Lp ℂ 2 μ,
      pair μ (L2lift μ (PhiD k A) (embC z)) u = ∫ y in A, PhiK k (z, y) * u y := by
    intro z hz
    have hzx := mem_ball.mp hz
    obtain ⟨c, hc, hcA⟩ : ∃ c > 0, ∀ y ∈ A, c ≤ ‖z - y‖ := by
      refine ⟨r / 4 - dist z x0, by linarith, fun y hy => ?_⟩
      have h2 : ¬dist y x0 < r / 4 := hy.2
      have h3 := dist_triangle y z x0
      rw [dist_comm y z, dist_eq_norm z y] at h3
      linarith [not_lt.mp h2]
    have hm : MemLp (PhiD k A (embC z)) 2 μ := by
      refine MemLp.of_bound ((Phic_measurable k _).indicator hAm).aestronglyMeasurable (4 * π * c)⁻¹
        (Eventually.of_forall fun y => ?_)
      unfold PhiD
      by_cases hy : y ∈ A
      · rw [indicator_of_mem hy, Phic_embC, PhiK_symm, norm_PhiK_eq]
        have := hcA y hy
        gcongr
      · rw [indicator_of_notMem hy, norm_zero]; positivity
    refine ⟨hm, fun u => ?_⟩
    rw [L2lift_eq hm, pair_apply]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp, ae_restrict_mem hAm] with y h1 h2
    rw [h1]; unfold PhiD; rw [indicator_of_mem h2, Phic_embC, PhiK_symm]
  have hrep : ∀ z ∈ ball x0 (r / 4), ∀ n, w n z = pair μ (L2lift μ (PhiD k A) (embC z)) ((hL n).toLp _) := by
    intro z hz n
    obtain ⟨-, h1⟩ := hPhi z hz
    rw [h1]
    have hvc : HasCompactSupport fun y => χ y * w n y := hχc.mul_right
    have h2 := rep_v (k := k) (q := fun _ => 0) (hχ.mul (hw n)) hvc z
    have h3 : χ z * w n z = w n z := by rw [(hin z hz).self_of_nhds, one_mul]
    rw [h3] at h2
    rw [h2]
    unfold potF
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A) fun y hy => by
      show PhiK k (z, y) * (0 * (χ y * w n y) + F n y) = 0
      rw [hF0 n y hy]; ring]
    refine integral_congr_ae ?_
    filter_upwards [(hL n).coeFn_toLp] with y h4
    rw [h4]
    show PhiK k (z, y) * (0 * (χ y * w n y) + F n y) = _
    ring
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, U, hφ, hlim⟩ := weak_sub (fun n => (hL (ns n)).toLp _) fun n => hLB _
  refine ⟨φ, ?_⟩
  set Hh : (Fin 3 → ℂ) → ℂ := fun ξ => pair μ (L2lift μ (PhiD k A) ξ) U
  have hHd : DifferentiableOn ℂ Hh (ball (embC x0) (min η (r / 4))) := by
    have h1 : DifferentiableOn ℂ (L2lift μ (PhiD k A)) (ball (embC x0) (min η (r / 4))) :=
      hhol.mono ((ball_subset_ball (min_le_left _ _)).trans hball)
    exact ((pair μ).flip U).differentiable.comp_differentiableOn h1
  have hHl : ∀ z ∈ ball x0 (r / 4), Tendsto (fun n => w (ns (φ n)) z) atTop (𝓝 (Hh (embC z))) := by
    intro z hz
    have := hlim (L2lift μ (PhiD k A) (embC z))
    simp_rw [hrep z hz]; exact this
  have hr4 : ball x0 (min η (r / 4)) ⊆ ball x0 (r / 4) := ball_subset_ball (min_le_right _ _)
  have hza : ∀ᶠ z in 𝓝 a, Hh (embC z) = 0 := by
    filter_upwards [hev, isOpen_ball.mem_nhds ha] with z h1 h2
    exact tendsto_nhds_unique (hHl z (hr4 h2)) ((h1.comp hns).comp hφ.tendsto_atTop)
  have h5 := line_ext hHd (by rw [← dist_eq_norm]; exact ha) (by rw [← dist_eq_norm]; exact hx) hza
  have h6 := hHl x (hr4 hx)
  rw [h5] at h6; exact h6

/-- Uniform convergence to zero on compact sets. -/
theorem unif_seq {k : ℝ} {K : Set E3} (hK : IsCompact K) {O : Set E3} (hO : IsOpen O) (hKO : K ⊆ O) {M : ℝ}
    (hM : 0 ≤ M) {w : ℕ → E3 → ℂ} (hw : ∀ n, ContDiff ℝ 2 (w n))
    (h0 : ∀ n, ∀ x ∈ O, Δ (w n) x + (k : ℂ) ^ 2 * w n x = 0) (hb : ∀ n, ∀ x ∈ O, ‖w n x‖ ≤ M)
    (hlim : ∀ x ∈ O, Tendsto (fun n => w n x) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ‖w n x‖ ≤ ε := by
  refine hK.induction_on (p := fun s => ∀ᶠ n in atTop, ∀ x ∈ s, ‖w n x‖ ≤ ε) (by simp) ?_ ?_ ?_
  · intro s t hst ht
    filter_upwards [ht] with n hn x hx using hn x (hst hx)
  · intro s t hs ht
    filter_upwards [hs, ht] with n h1 h2 x hx
    exact hx.elim (h1 x) (h2 x)
  · intro p hp
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hO p (hKO hp)
    obtain ⟨C, hC, hlip⟩ := int_lip k hr
    set s := min (r / 8) (ε / (2 * (C * M + 1)))
    have hs : 0 < s := lt_min (by positivity) (by positivity)
    refine ⟨ball p s, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hs), ?_⟩
    have h1 := (hlim p (hKO hp)).norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < ε / 2 by simpa using half_pos hε))
    filter_upwards [h1] with n hn x hx
    have h2 := (hlip p (w n) M hM (hw n) (fun y hy => h0 n y (hsub hy)) fun y hy => hb n y (hsub hy)).1
      x (ball_subset_ball (min_le_left _ _) hx) p (mem_ball_self (by positivity))
    have h3 : ‖x - p‖ ≤ ε / (2 * (C * M + 1)) := by
      rw [← dist_eq_norm]; exact (mem_ball.mp hx).le.trans (min_le_right _ _)
    have h4 : C * M * ‖x - p‖ ≤ ε / 2 := by
      have h5 : 0 ≤ C * M := by positivity
      calc _ ≤ C * M * (ε / (2 * (C * M + 1))) := mul_le_mul_of_nonneg_left h3 h5
        _ ≤ ε / 2 := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    have h6 : ‖w n x‖ ≤ ‖w n x - w n p‖ + ‖w n p‖ := by simpa using norm_add_le (w n x - w n p) (w n p)
    linarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.loc_seq
#print axioms PaperVerify.IM8.unif_seq
