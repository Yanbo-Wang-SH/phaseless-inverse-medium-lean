import PaperVerify.IM8ExtI

/-!
# Exterior estimate J: the difference on `Γ²` controls the difference on an outer shell

A substitute for (eq:transfer) in the paper: apply `ext_est_L2` in one endpoint, then, by reciprocity, once more in
the other endpoint.
`ExtR`: the data of `Ω_ext`; compared with `Ext` it also contains openness and `∂Ω ⊆ Γ` (automatic for the
unbounded connected component).
-/

open MeasureTheory Metric Set Filter
open scoped Real ENNReal Topology BoundedContinuousFunction

namespace PaperVerify.IM8

/-- The difference of the fields of two potentials is the volume potential of an `L²(D)` source. -/
theorem src_diff {k : ℝ} (hk : 0 < k) {D : Set E3} (hDm : MeasurableSet D) {R : ℝ} (hD : D ⊆ ball 0 R)
    {q1 q2 : E3 →ᵇ ℂ} (h1 : ∀ x, (q1 x).im = 0) (h2 : ∀ x, (q2 x).im = 0) (h1D : ∀ x, x ∉ D → q1 x = 0)
    (h2D : ∀ x, x ∉ D → q2 x = 0) {d : ℝ} (hd : 0 < d) {y : E3} (hy : ∀ x ∈ D, d ≤ ‖y - x‖) :
    ∃ g : E3 → ℂ, MemLp g 2 ∧ (∀ x, x ∉ D → g x = 0) ∧ ∀ x : E3, (∀ z ∈ D, d ≤ ‖x - z‖) →
      potF k g x = Wq k hDm hD q1 (embC x) (embC y) - Wq k hDm hD q2 (embC x) (embC y) := by
  have one : ∀ q : E3 →ᵇ ℂ, (∀ x, (q x).im = 0) → (∀ x, x ∉ D → q x = 0) → ∃ g : E3 → ℂ, MemLp g 2 ∧
      (∀ x, x ∉ D → g x = 0) ∧ ∀ x : E3, (∀ z ∈ D, d ≤ ‖x - z‖) →
        potF k g x = Wq k hDm hD q (embC x) (embC y) := by
    intro q hq hqD
    obtain ⟨w, ⟨g, hg, -, hgq, hw⟩, hW⟩ := scattered_exists hk hDm hD hq hqD hd hy
    have hae : D.indicator g =ᵐ[volume] g := by
      filter_upwards [hgq] with x hx
      by_cases hxD : x ∈ D
      · rw [indicator_of_mem hxD]
      · rw [indicator_of_notMem hxD, hx, hqD x hxD, zero_mul]
    refine ⟨D.indicator g, hg.ae_eq hae.symm, fun z hz => indicator_of_notMem hz _, fun x hx => ?_⟩
    rw [← hW x hx, hw x]
    unfold potF
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [hz]
  obtain ⟨g1, a1, a2, a3⟩ := one q1 h1 h1D
  obtain ⟨g2, b1, b2, b3⟩ := one q2 h2 h2D
  have hDf : volume D ≠ ⊤ := ((measure_mono hD).trans_lt measure_ball_lt_top).ne
  refine ⟨fun x => g1 x - g2 x, a1.sub b1, fun x hx => by show g1 x - g2 x = 0; rw [a2 x hx, b2 x hx, sub_zero], fun x hx => ?_⟩
  rw [← a3 x hx, ← b3 x hx]
  unfold potF
  rw [← integral_sub (pot_int hd hDf hDm a1 a2 hx).1 (pot_int hd hDf hDm b1 b2 hx).1]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show PhiK k (x, z) * (g1 z - g2 z) = PhiK k (x, z) * g1 z - PhiK k (x, z) * g2 z
  ring

namespace Setup
variable (S : Setup)

/-- The data of `Ω_ext` (open, boundary contained in `Γ`). -/
structure ExtR extends S.Ext where
  op : IsOpen Ω
  fr : frontier Ω ⊆ S.Γ

variable {S}

/-- **Substitute for (eq:transfer)**. -/
theorem transfer (X : S.ExtR) : ∃ (R' C : ℝ), 0 < R' ∧ 0 ≤ C ∧ ∃ hD' : S.D ⊆ ball 0 R', ∀ q1 q2 : S.KK, ∀ ε : ℝ,
    0 ≤ ε → (∀ x : S.Γ × S.Γ, ‖S.WΓ q1 x - S.WΓ q2 x‖ ≤ ε) → ∀ x ∈ shl R', ∀ y ∈ shl R',
      ‖Wq S.k S.hDm hD' q1.1 (embC x) (embC y) - Wq S.k S.hDm hD' q2.1 (embC x) (embC y)‖ ≤ C * ε := by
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
  refine ⟨R', C * C, hR', by positivity, hD', fun q1 q2 ε hε hb x hx y hy => ?_⟩
  have qD : ∀ q : S.KK, ∀ x, x ∉ S.D → q.1 x = 0 := fun q x hx => q.2.1.1 x fun h => hx (S.hKD h)
  -- symmetry
  have hsym : ∀ q : S.KK, ∀ x y, Wq S.k S.hDm hD' q.1 x y = Wq S.k S.hDm hD' q.1 y x := by
    obtain ⟨η, hη, hsm⟩ := exists_eta (d0 := 1) (CD := 1) one_pos zero_le_one
    obtain ⟨-, -, -, h, -⟩ := lem_analytic_full (M := S.M) S.hk S.hDm hD' one_pos hη
      (Er := ∅) (fun e he => absurd he (notMem_empty e)) hsm S.hK S.hs
    exact fun q => h q.1 q.2
  -- one endpoint
  have step : ∀ (y : E3) (η : ℝ), (∀ z ∈ S.D, d ≤ ‖y - z‖) → 0 ≤ η →
      (∀ x ∈ S.Γ, ‖Wq S.k S.hDm hD' q1.1 (embC x) (embC y) - Wq S.k S.hDm hD' q2.1 (embC x) (embC y)‖ ≤ η) →
      ∀ x ∈ shl R', ‖Wq S.k S.hDm hD' q1.1 (embC x) (embC y) - Wq S.k S.hDm hD' q2.1 (embC x) (embC y)‖ ≤ C * η := by
    intro y η hy hη h x hx
    obtain ⟨g, hg, hg0, hgW⟩ := src_diff S.hk S.hDm hD' q1.2.2 q2.2.2 (qD q1) (qD q2) hd hy
    rw [← hgW x (hdS x hx)]
    exact hext g η hg hg0 hη (fun z hz => by rw [hgW z (hdΓ z hz)]; exact h z hz) x (hSΩ x hx).1 (hSΩ x hx).2
  have h1 : ∀ y ∈ S.Γ, ∀ x ∈ shl R',
      ‖Wq S.k S.hDm hD' q1.1 (embC x) (embC y) - Wq S.k S.hDm hD' q2.1 (embC x) (embC y)‖ ≤ C * ε :=
    fun y hy => step y ε (hdΓ y hy) hε fun x hx => hb (⟨x, hx⟩, ⟨y, hy⟩)
  have h2 := step y (C * ε) (hdS y hy) (by positivity) (fun z hz => by
    rw [hsym q1, hsym q2]; exact h1 z hz y hy) x hx
  rw [mul_assoc]; exact h2

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.transfer
