import PaperVerify.IM8BnWd
import PaperVerify.IM8TruncB

/-!
# lem:born-stab, step 2: Fourier coefficients

In the paper: `Ẇ[v]` satisfies (eq:transfer); take `q₁ = q₂ = 0` and the exact plane waves `u_j = e^{iζ_j·x}`.
Then `∫_{B₁} v u₁u₂ = ∫∫ Ẇ[v] f₁ f₂` with zero remainder, hence
`‖v‖_{L²} ≤ Ce^{C₁T}‖Ẇ[v]‖_{C(Γ²)} + CMT^{-s}`.

* `bn_shell_pair`: the linear shell pairing (`shell_pair` without the resolvent; the source vanishes outside
  the shell, so there is no remainder);
* `Setup.bn_mode`: `|𝓕v(ξ)| ≤ A e^{C₁T} sup_{shell²}|Ẇ[v]|` for `‖2πξ‖ ≤ T`.
-/

open MeasureTheory Metric Set Filter Laplacian InnerProductSpace FourierTransform
open PaperVerify.PDE
open scoped Real ENNReal RealInnerProductSpace BoundedContinuousFunction ContDiff Topology ComplexConjugate

namespace PaperVerify.IM8

/-- **Linear shell pairing**. -/
theorem bn_shell_pair {k : ℝ} (hk : 0 < k) {D : Set E3} (hDm : MeasurableSet D) {R : ℝ} (hR : 0 ≤ R)
    (hD : D ⊆ ball 0 R) {Sh : Set E3} (hSm : MeasurableSet Sh) (hSf : volume Sh ≠ ⊤) {d β : ℝ}
    (hd : 0 < d) (hβ : 0 ≤ β) (hdist : ∀ y ∈ Sh, ∀ x ∈ D, d ≤ ‖y - x‖)
    (p : E3 →ᵇ ℂ) (v1 v2 : E3 → ℂ) (H1 H2 F : ℝ) (hv1 : ContDiff ℝ 2 v1) (hv2 : ContDiff ℝ 2 v2)
    (hs1 : tsupport v1 ⊆ ball 0 β) (hs2 : tsupport v2 ⊆ ball 0 β) (hH1 : 0 ≤ H1) (hH2 : 0 ≤ H2)
    (a1 : ∀ x ∈ Sh, ‖srcF k 0 v1 x‖ ≤ H1) (a2 : ∀ x ∉ Sh, srcF k 0 v1 x = 0)
    (b1 : ∀ x ∈ Sh, ‖srcF k 0 v2 x‖ ≤ H2) (b2 : ∀ x ∉ Sh, srcF k 0 v2 x = 0)
    (hF : ∀ x ∈ Sh, ∀ y ∈ Sh, ‖pair (volume.restrict D) (L2lift (volume.restrict D) (PhiD k D) (embC x))
      (Qmul D p (L2lift (volume.restrict D) (PhiD k D) (embC y)))‖ ≤ F) :
    ‖∫ x in D, p x * (v1 x * v2 x)‖ ≤ (volume Sh).toReal ^ 2 * (H1 * H2) * F := by
  have hDf : volume D ≠ ⊤ := ((measure_mono hD).trans_lt measure_ball_lt_top).ne
  haveI : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  set μ := volume.restrict D
  set Q := Qmul D p
  have hQs : ∀ a b, pair μ (Q a) b = pair μ a (Q b) := fun a b =>
    mulOp_pair μ p.continuous.stronglyMeasurable (fun x => p.norm_coe_le_norm x) a b
  -- a single `v`
  have key : ∀ (v : E3 → ℂ) (H : ℝ), ContDiff ℝ 2 v → tsupport v ⊆ ball 0 β → 0 ≤ H →
      (∀ x ∈ Sh, ‖srcF k 0 v x‖ ≤ H) → (∀ x ∉ Sh, srcF k 0 v x = 0) →
      ∃ w : Lp ℂ 2 μ, (w : E3 → ℂ) =ᵐ[μ] v ∧ (w : E3 → ℂ) =ᵐ[μ] potF k (srcF k 0 v) ∧
        StronglyMeasurable (srcF k 0 v) ∧ ∀ z, ‖srcF k 0 v z‖ ≤ H := by
    intro v H hv hs hH ha hb
    have hsc := srcF_cont (k := k) (q := 0) continuous_const hv
    have hvc : HasCompactSupport v := HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E3) β) ((subset_tsupport v).trans (hs.trans ball_subset_closedBall))
    obtain ⟨Bv, hBv⟩ := hvc.exists_bound_of_continuous hv.continuous
    have hvm : MemLp v 2 μ := MemLp.of_bound hv.continuous.aestronglyMeasurable Bv (Eventually.of_forall hBv)
    have hrep : ∀ x, v x = potF k (srcF k 0 v) x := fun x => by
      rw [rep_v (k := k) (q := 0) hv hvc x]
      unfold potF
      congr 1; funext z; simp
    refine ⟨hvm.toLp v, hvm.coeFn_toLp, ?_, hsc.stronglyMeasurable, fun z => ?_⟩
    · filter_upwards [hvm.coeFn_toLp] with x hx; rw [hx, hrep x]
    · by_cases hz : z ∈ Sh
      · exact ha z hz
      · rw [hb z hz, norm_zero]; exact hH
  obtain ⟨w1, e1, f1, m1, n1⟩ := key v1 H1 hv1 hs1 hH1 a1 a2
  obtain ⟨w2, e2, f2, m2, n2⟩ := key v2 H2 hv2 hs2 hH2 b1 b2
  have hmain : ∫ x in D, p x * (v1 x * v2 x) = pair μ w1 (Q w2) := by
    rw [pair_apply]
    refine integral_congr_ae ?_
    filter_upwards [e1, e2, mulOp_ae μ p.continuous.stronglyMeasurable (fun x => p.norm_coe_le_norm x) w2]
      with x c1 c2 c3
    have c3' : (Q w2 : E3 → ℂ) x = p x * w2 x := c3
    rw [c3', c1, c2]; ring
  set φ := L2lift μ (PhiD k D)
  have hP2 : ∀ x ∈ Sh, ‖pair μ (φ (embC x)) (Q w2)‖ ≤ (volume Sh).toReal * H2 * F := by
    intro x hx
    rw [pair_symm, hQs]
    exact pot_pair hDm hD hk hSm hSf hd hdist m2 hH2 n2 b2 w2 _ f2 fun y hy => hF y hy x hx
  have hP1 := pot_pair hDm hD hk hSm hSf hd hdist m1 hH1 n1 a2 w1 (Q w2) f1 hP2
  rw [hmain]
  refine hP1.trans (le_of_eq ?_)
  ring

namespace Setup
variable {S : Setup}

/-- Bounds for the exact plane wave `e^{iζ·x}`. -/
theorem pw_bounds {X Y : E3} (hXY : ⟪X, Y⟫ = 0) (hk : ‖X‖ ^ 2 - ‖Y‖ ^ 2 = S.k ^ 2) (ρ : ℝ) :
    ∀ x ∈ closedBall (0 : E3) ρ,
      ‖Δ (eC (mu3 X Y 0)) x + (S.k : ℂ) ^ 2 * eC (mu3 X Y 0) x + (0 : E3 → ℂ) x * eC (mu3 X Y 0) x‖ ≤ 0 ∧
      ‖eC (mu3 X Y 0) x‖ ≤ Real.exp (‖Y‖ * ρ) ∧
      ∀ v, ‖fderiv ℝ (eC (mu3 X Y 0)) x v‖ ≤ (‖X‖ + ‖Y‖) * Real.exp (‖Y‖ * ρ) * ‖v‖ := by
  intro x hx
  have hxρ : ‖x‖ ≤ ρ := mem_closedBall_zero_iff.mp hx
  have hE : ‖eC (mu3 X Y 0) x‖ ≤ Real.exp (‖Y‖ * ρ) :=
    (eC_norm X Y 0 x).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxρ (norm_nonneg _)))
  refine ⟨?_, hE, fun v => ?_⟩
  · rw [eC_lap, mu3_sq hXY hk]
    have hs0 : sym X Y 0 = 0 := by unfold sym; simp
    rw [hs0]; simp
  · have h0 : HasFDerivAt (eC (mu3 X Y 0)) (eC (mu3 X Y 0) x • linC (mu3 X Y 0)) x :=
      (linC (mu3 X Y 0)).hasFDerivAt.cexp
    rw [h0.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul, norm_mul]
    have h1 := linC_norm X Y 0 v
    simp only [norm_zero, mul_zero, add_zero] at h1
    calc ‖eC (mu3 X Y 0) x‖ * ‖linC (mu3 X Y 0) v‖ ≤ Real.exp (‖Y‖ * ρ) * ((‖X‖ + ‖Y‖) * ‖v‖) :=
          mul_le_mul hE h1 (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring

/-- **Linearized Fourier coefficient bound**: `|𝓕p(ξ)| ≤ A e^{C₁T} F` for `‖2πξ‖ ≤ T`. -/
theorem bn_mode {R' : ℝ} (hR' : 0 < R') (hD' : S.D ⊆ ball 0 R') :
    ∃ A C1 : ℝ, 0 ≤ A ∧ 0 < C1 ∧ ∀ (p : E3 →ᵇ ℂ), (∀ x, x ∉ S.K → p x = 0) → ∀ F T : ℝ, 1 ≤ T →
      (∀ x ∈ shl R', ∀ y ∈ shl R', ‖S.Wd p (embC x) (embC y)‖ ≤ F) →
      ∀ ξ : E3, ‖(2 * π) • ξ‖ ≤ T → ‖𝓕 (fun x => p x) ξ‖ ≤ A * Real.exp (C1 * T) * F := by
  obtain ⟨χ, hχ, hχs, hχ1, hχle, Cχ, hCχ, hcut⟩ := cut_src hR'
  set vS := (volume (shl R')).toReal
  set Ak := Cχ * (|S.k| + 3)
  refine ⟨vS ^ 2 * Ak ^ 2, 2 * (R' + 4), by positivity, by positivity, fun p hpK F T hT hF ξ hξ => ?_⟩
  have hT0 : 0 ≤ T := by linarith
  obtain ⟨O, X1, X2, Y1, Y2, hY1, hY2, o1, o2, n1, n2, hX, bx1, bx2, by1, by2⟩ :=
    zeta_data (k := S.k) hT0 hξ
  set u1 := eC (mu3 X1 Y1 0)
  set u2 := eC (mu3 X2 Y2 0)
  set U := Real.exp (T * (R' + 2))
  have hU : 0 ≤ U := (Real.exp_pos _).le
  set U' := (2 * T + |S.k|) * U
  have hU' : 0 ≤ U' := by positivity
  have bb : ∀ {X Y : E3}, ⟪X, Y⟫ = 0 → ‖X‖ ^ 2 - ‖Y‖ ^ 2 = S.k ^ 2 → ‖X‖ ≤ T + |S.k| → ‖Y‖ = T →
      ∀ x ∈ closedBall (0 : E3) (R' + 2),
        ‖Δ (eC (mu3 X Y 0)) x + (S.k : ℂ) ^ 2 * eC (mu3 X Y 0) x + (0 : E3 → ℂ) x * eC (mu3 X Y 0) x‖ ≤ 0 ∧
        ‖eC (mu3 X Y 0) x‖ ≤ U ∧ ∀ v, ‖fderiv ℝ (eC (mu3 X Y 0)) x v‖ ≤ U' * ‖v‖ := by
    intro X Y hXY hk hXn hYn x hx
    obtain ⟨t1, t2, t3⟩ := pw_bounds (S := S) hXY hk (R' + 2) x hx
    rw [hYn] at t2 t3
    refine ⟨t1, t2, fun v => (t3 v).trans ?_⟩
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact mul_le_mul (by linarith) le_rfl (Real.exp_pos _).le (by positivity)
  obtain ⟨d1, d1'⟩ := hcut S.k 0 u1 0 U U' (eC_smooth _) le_rfl hU hU' (bb o1 n1 bx1 by1)
  obtain ⟨d2, d2'⟩ := hcut S.k 0 u2 0 U U' (eC_smooth _) le_rfl hU hU' (bb o2 n2 bx2 by2)
  set H := Cχ * (0 + U + U')
  have hH : 0 ≤ H := by positivity
  have hts : ∀ u : E3 → ℂ, tsupport (fun y => χ y * u y) ⊆ ball 0 (R' + 3) := fun u =>
    tsupport_mul_subset_left.trans (hχs.trans (closedBall_subset_ball (by linarith)))
  have hdist : ∀ y ∈ shl R', ∀ x ∈ S.D, (1 : ℝ) ≤ ‖y - x‖ := fun y hy x hx => by
    have g1 := mem_ball_zero_iff.mp (hD' hx)
    have g2 : R' + 1 ≤ ‖y‖ := by
      have := hy.2; rw [mem_ball_zero_iff, not_lt] at this; exact this
    linarith [norm_sub_norm_le y x]
  have hpair := bn_shell_pair S.hk S.hDm hR'.le hD' (shl_meas R') (shl_fin R') one_pos (by linarith : (0:ℝ) ≤ R' + 3)
    hdist p (fun y => χ y * u1 y) (fun y => χ y * u2 y) H H F (hχ.mul (eC_smooth _)) (hχ.mul (eC_smooth _))
    (hts u1) (hts u2) hH hH (fun x _ => d1 x) (fun x hx => norm_le_zero_iff.mp (d1' x hx))
    (fun x _ => d2 x) (fun x hx => norm_le_zero_iff.mp (d2' x hx)) hF
  -- the integral equals the Fourier coefficient
  have hY0 : Y1 + Y2 = 0 := by rw [hY1, hY2]; module
  have hint : ∫ x in S.D, p x * ((χ x * u1 x) * (χ x * u2 x)) = 𝓕 (fun x => p x) ξ := by
    rw [four_pw]
    have hzero : ∀ x, x ∉ S.D → p x * ((χ x * u1 x) * (χ x * u2 x)) = 0 := fun x hx => by
      rw [hpK x fun h => hx (S.hKD h), zero_mul]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show p x * ((χ x * u1 x) * (χ x * u2 x)) = conj (pwE ξ x) * p x
    by_cases hx : x ∈ S.K
    · have hx1 : χ x = 1 := hχ1 x (ball_subset_closedBall (ball_subset_ball (by linarith) (hD' (S.hKD hx))))
      rw [hx1, one_mul, one_mul, eC_prod hX hY0 x, pwE_conj]; ring
    · rw [hpK x hx]; ring
  rw [← hint]
  refine hpair.trans ?_
  -- constants
  have hF0 : 0 ≤ F := by
    have hne : (shl R').Nonempty := ⟨(R' + 3 / 2) • ee, by
      have hn : ‖(R' + 3 / 2) • ee‖ = R' + 3 / 2 := by
        rw [norm_smul, ee_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
      constructor
      · rw [mem_closedBall_zero_iff, hn]; linarith
      · rw [mem_ball_zero_iff, hn]; linarith⟩
    obtain ⟨x, hx⟩ := hne
    exact (norm_nonneg _).trans (hF x hx x hx)
  have hE : (1 + 2 * T) ≤ Real.exp (2 * T) := by linarith [Real.add_one_le_exp (2 * T)]
  have hHle : H ≤ Ak * Real.exp (T * (R' + 4)) := by
    have e1 : Real.exp (T * (R' + 4)) = U * Real.exp (2 * T) := by
      simp only [U]; rw [← Real.exp_add]; ring_nf
    rw [e1]
    show Cχ * (0 + U + (2 * T + |S.k|) * U) ≤ Cχ * (|S.k| + 3) * (U * Real.exp (2 * T))
    have hk0 := abs_nonneg S.k
    have : (0 + U + (2 * T + |S.k|) * U) ≤ (|S.k| + 3) * (U * Real.exp (2 * T)) := by
      have h3 : (1 + 2 * T + |S.k|) ≤ (|S.k| + 3) * Real.exp (2 * T) := by
        have h4 : 1 ≤ Real.exp (2 * T) := Real.one_le_exp (by linarith)
        nlinarith
      nlinarith
    calc Cχ * (0 + U + (2 * T + |S.k|) * U) ≤ Cχ * ((|S.k| + 3) * (U * Real.exp (2 * T))) :=
          mul_le_mul_of_nonneg_left this hCχ
      _ = _ := by ring
  have hH2 : H * H ≤ Ak ^ 2 * Real.exp (2 * (R' + 4) * T) := by
    have h5 := mul_le_mul hHle hHle hH (by positivity)
    have e2 : Real.exp (2 * (R' + 4) * T) = Real.exp (T * (R' + 4)) * Real.exp (T * (R' + 4)) := by
      rw [← Real.exp_add]; ring_nf
    rw [e2]; nlinarith
  calc vS ^ 2 * (H * H) * F ≤ vS ^ 2 * (Ak ^ 2 * Real.exp (2 * (R' + 4) * T)) * F :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH2 (sq_nonneg _)) hF0
    _ = _ := by ring

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.bn_shell_pair
#print axioms PaperVerify.IM8.Setup.bn_mode
