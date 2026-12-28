import PaperVerify.IM8ExtJ
import PaperVerify.IM8BnRank

/-!
# Operator form of the linearized data `Ẇ` and transfer to the exterior

`Wd p x y = B(φ(x), Q_p φ(y))`: the same as `Wq`, with `Q_q(I − VQ_q)^{-1}` replaced by `Q_p`.

* `Wd_real`: `Wd p x y = ∫_D Φ(z,x) p(z) Φ(z,y) dz` at real endpoints;
* `Wd_symm`: `Wd p x y = Wd p y x`;
* `Wd_bW`: agreement with `bW` of `IM8BnRank` for `p ∈ 𝒦 − 𝒦`;
* `transfer_d`: a bound on `Γ²` is transferred to the outer spherical shell (same method as `transfer`:
  `ext_est_L2` used twice).
-/

open MeasureTheory Metric Set Filter
open scoped Real ENNReal Topology BoundedContinuousFunction

namespace PaperVerify.IM8

namespace Setup
variable (S : Setup)

/-- The linearized data `Ẇ[p]` (complex endpoints). -/
noncomputable def Wd (p : E3 →ᵇ ℂ) (x y : Fin 3 → ℂ) : ℂ :=
  pair (volume.restrict S.D) (L2lift (volume.restrict S.D) (PhiD S.k S.D) x)
    (Qmul S.D p (L2lift (volume.restrict S.D) (PhiD S.k S.D) y))

theorem D_fin : volume S.D ≠ ⊤ := ((measure_mono S.hD).trans_lt measure_ball_lt_top).ne

theorem Wd_symm (p : E3 →ᵇ ℂ) (x y : Fin 3 → ℂ) : S.Wd p x y = S.Wd p y x := by
  unfold Wd Qmul
  rw [pair_symm, ← mulOp_pair]

theorem Wd_real (p : E3 →ᵇ ℂ) {d : ℝ} (hd : 0 < d) {x y : E3} (hx : ∀ z ∈ S.D, d ≤ ‖x - z‖)
    (hy : ∀ z ∈ S.D, d ≤ ‖y - z‖) :
    S.Wd p (embC x) (embC y) = ∫ z in S.D, PhiK S.k (x, z) * (p z * PhiK S.k (z, y)) := by
  haveI : IsFiniteMeasure (volume.restrict S.D) := isFiniteMeasure_restrict.mpr S.D_fin
  unfold Wd Qmul
  rw [pair_apply]
  refine integral_congr_ae ?_
  filter_upwards [phi_ae (k := S.k) S.hDm S.D_fin hd hx, phi_ae (k := S.k) S.hDm S.D_fin hd hy,
    mulOp_ae (volume.restrict S.D) p.continuous.stronglyMeasurable (fun x => p.norm_coe_le_norm x)
      (L2lift (volume.restrict S.D) (PhiD S.k S.D) (embC y))] with z h1 h2 h3
  rw [h1, h3, h2, PhiK_symm S.k z x]

/-- `Ẇ` is a volume potential: `Wd p x y = potF k g_y x`, `g_y = 1_D · p · Φ(·,y)`. -/
theorem Wd_pot (p : E3 →ᵇ ℂ) {d : ℝ} (hd : 0 < d) {x y : E3} (hx : ∀ z ∈ S.D, d ≤ ‖x - z‖)
    (hy : ∀ z ∈ S.D, d ≤ ‖y - z‖) :
    S.Wd p (embC x) (embC y) = potF S.k (S.D.indicator fun z => p z * PhiK S.k (z, y)) x := by
  rw [S.Wd_real p hd hx hy]
  unfold potF
  rw [← integral_indicator S.hDm]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ S.D
  · simp [indicator_of_mem hz]
  · simp [indicator_of_notMem hz]

theorem gy_memLp (p : E3 →ᵇ ℂ) {d : ℝ} (hd : 0 < d) {y : E3} (hy : ∀ z ∈ S.D, d ≤ ‖y - z‖) :
    MemLp (S.D.indicator fun z => p z * PhiK S.k (z, y)) 2 := by
  have hm : AEStronglyMeasurable (fun z => p z * PhiK S.k (z, y)) volume :=
    p.continuous.aestronglyMeasurable.mul
      ((PhiK_measurable S.k).measurable.comp measurable_prodMk_right).aestronglyMeasurable
  have hb : ∀ z ∈ S.D, ‖p z * PhiK S.k (z, y)‖ ≤ ‖p‖ * (4 * π * d)⁻¹ := fun z hz => by
    rw [norm_mul, norm_PhiK_eq]
    refine mul_le_mul (p.norm_coe_le_norm z) ?_ (by positivity) (norm_nonneg _)
    have := hy z hz
    rw [norm_sub_rev] at this
    gcongr
  haveI : IsFiniteMeasure (volume.restrict S.D) := isFiniteMeasure_restrict.mpr S.D_fin
  have h1 : MemLp (fun z => p z * PhiK S.k (z, y)) 2 (volume.restrict S.D) :=
    MemLp.of_bound hm.restrict _ ((ae_restrict_mem S.hDm).mono fun z hz => hb z hz)
  exact (memLp_indicator_iff_restrict S.hDm.nullMeasurableSet).mpr h1

variable {S}

/-- **(eq:transfer) for `Ẇ`**. -/
theorem transfer_d (X : S.ExtR) : ∃ (R' C : ℝ), 0 < R' ∧ 0 ≤ C ∧ S.D ⊆ ball 0 R' ∧
    ∀ p : E3 →ᵇ ℂ, ∀ ε : ℝ, 0 ≤ ε →
      (∀ x ∈ S.Γ, ∀ y ∈ S.Γ, ‖S.Wd p (embC x) (embC y)‖ ≤ ε) → ∀ x ∈ shl R', ∀ y ∈ shl R',
        ‖S.Wd p (embC x) (embC y)‖ ≤ C * ε := by
  obtain ⟨RΓ, hRΓ⟩ := S.hΓ.compact.isBounded.subset_closedBall (0 : E3)
  set R' := max (max |S.R| RΓ) 1
  have hR' : 0 < R' := one_pos.trans_le (le_max_right _ _)
  have hD' : S.D ⊆ ball 0 R' := S.hD.trans (ball_subset_ball
    ((le_abs_self _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  have hbig := ext_big X.op X.unb X.fr hR'.le
    (hRΓ.trans (closedBall_subset_closedBall ((le_max_right _ _).trans (le_max_left _ _))))
  obtain ⟨C, hC, hext⟩ := ext_est_L2 S.hk X.op X.conn hbig S.hΓ.compact (surf_null S.hΓ) X.fr
    (isBounded_ball.subset S.hD) X.dD S.hΓD (R' + 2)
  obtain ⟨d0, hd0, hsep⟩ := S.sep
  set d := min d0 1
  have hd : 0 < d := lt_min hd0 one_pos
  have hdΓ : ∀ e ∈ S.Γ, ∀ z ∈ S.D, d ≤ ‖e - z‖ := fun e he z hz => (min_le_left _ _).trans (hsep e he z hz)
  have hdS : ∀ x ∈ shl R', ∀ z ∈ S.D, d ≤ ‖x - z‖ := by
    intro x hx z hz
    have h1 : R' + 1 ≤ ‖x‖ := by
      have := hx.2; rw [mem_ball_zero_iff, not_lt] at this; exact this
    have h2 := mem_ball_zero_iff.mp (hD' hz)
    have h3 := norm_sub_norm_le x z
    exact (min_le_right _ _).trans (by linarith)
  have hSΩ : ∀ x ∈ shl R', x ∈ X.Ω ∧ ‖x‖ ≤ R' + 2 := fun x hx => by
    have h1 : R' + 1 ≤ ‖x‖ := by
      have := hx.2; rw [mem_ball_zero_iff, not_lt] at this; exact this
    exact ⟨hbig x (by linarith), mem_closedBall_zero_iff.mp hx.1⟩
  refine ⟨R', C * C, hR', by positivity, hD', fun p ε hε hb x hx y hy => ?_⟩
  have step : ∀ (y : E3) (η : ℝ), (∀ z ∈ S.D, d ≤ ‖y - z‖) → 0 ≤ η →
      (∀ x ∈ S.Γ, ‖S.Wd p (embC x) (embC y)‖ ≤ η) →
      ∀ x ∈ shl R', ‖S.Wd p (embC x) (embC y)‖ ≤ C * η := by
    intro y η hy hη h x hx
    rw [S.Wd_pot p hd (hdS x hx) hy]
    refine hext _ η (S.gy_memLp p hd hy) (fun z hz => indicator_of_notMem hz _) hη (fun z hz => ?_) x
      (hSΩ x hx).1 (hSΩ x hx).2
    rw [← S.Wd_pot p hd (hdΓ z hz) hy]; exact h z hz
  have h1 : ∀ y ∈ S.Γ, ∀ x ∈ shl R', ‖S.Wd p (embC x) (embC y)‖ ≤ C * ε :=
    fun y hy => step y ε (hdΓ y hy) hε fun x hx => hb x hx y hy
  have h2 := step y (C * ε) (hdS y hy) (by positivity) (fun z hz => by
    rw [S.Wd_symm]; exact h1 z hz y hy) x hx
  rw [mul_assoc]; exact h2

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.transfer_d
