import PaperVerify.IM8Injective

/-!
# Input (e) of lem:analytic: `W_q` is the scattered field

`IsScattered k q y w`: `w = Φ∗g`, `g ∈ L²` compactly supported, `g = q(Φ(·,y) + w)` a.e. (the Lippmann–Schwinger
equation, that is, the integral form of the outgoing solution `G = Φ(·,y) + w` of (eq:green)). For `k > 0`, `q`
real-valued, bounded, continuous and supported in `D`, and `y` at positive distance from `D`:
* `scattered_weak`: `∫w(Δ+k²)φ = −∫q(Φ(·,y)+w)φ` (`φ ∈ C²_c`), the weak form of `(Δ+k²+q)(Φ(·,y)+w) = −δ_y`;
* **`scattered_unique`**: the scattered field is unique;
* **`scattered_exists`**: it exists, and `w(x) = W_q(x,y)` ((eq:vol)) at points `x` at positive distance
  from `D`.
The outgoing condition is expressed by `w` being the volume potential of a compactly supported source. That every
solution satisfying the Sommerfeld condition has this integral representation is standard ([CK, Thm 8.3]) and is
not formalized here.
-/

open MeasureTheory Metric Set Filter Laplacian InnerProductSpace
open PaperVerify.PDE
open scoped Real RealInnerProductSpace BoundedContinuousFunction ContDiff

namespace PaperVerify.IM8

def IsScattered (k : ℝ) (q : E3 → ℂ) (y : E3) (w : E3 → ℂ) : Prop :=
  ∃ g : E3 → ℂ, MemLp g 2 ∧ (∃ R, ∀ z, z ∉ ball (0 : E3) R → g z = 0) ∧
    (∀ᵐ x, g x = q x * (PhiK k (x, y) + w x)) ∧ ∀ x, w x = ∫ z, PhiK k (x, z) * g z

theorem scattered_weak {k : ℝ} {q w : E3 → ℂ} {y : E3} (h : IsScattered k q y w) {φ : E3 → ℂ}
    (hφ : ContDiff ℝ 2 φ) (hφs : HasCompactSupport φ) :
    ∫ x, w x * (Δ φ x + (k : ℂ) ^ 2 * φ x) = -∫ x, q x * (PhiK k (x, y) + w x) * φ x := by
  obtain ⟨g, hg, ⟨R, hgs⟩, hgq, hw⟩ := h
  rw [weak_eq hg hgs hw hφ hφs]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hgq] with x hx
  rw [hx]

theorem inv_sq_ball (x : E3) (r : ℝ) :
    IntegrableOn (fun z : E3 => (‖x - z‖⁻¹) ^ 2) (ball x r) := by
  have hF : IntegrableOn (fun w : E3 => (‖w‖⁻¹) ^ 2) (ball (0 : E3) r) := by
    have hm : Measurable fun w : E3 => (‖w‖⁻¹) ^ 2 := (measurable_norm.inv).pow_const 2
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun w => sq_nonneg _)]
    have h := ball_rpow_fin (volume : Measure E3) (by simp) (α := 2) (by norm_num) (by simp; norm_num) r
    refine lt_top_iff_ne_top.mpr (ne_of_eq_of_ne (lintegral_congr fun w => ?_) h)
    congr 1
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two, inv_pow]
  have h1 := (hF.integrable_indicator measurableSet_ball).comp_sub_right x
  refine (integrable_indicator_iff measurableSet_ball).mp (h1.congr (Eventually.of_forall fun z => ?_))
  show (ball (0 : E3) r).indicator (fun w : E3 => (‖w‖⁻¹) ^ 2) (z - x) =
    (ball x r).indicator (fun z : E3 => (‖x - z‖⁻¹) ^ 2) z
  by_cases hz : z ∈ ball x r
  · have hz' : z - x ∈ ball (0 : E3) r := by rwa [mem_ball_zero_iff, ← dist_eq_norm, ← mem_ball]
    rw [indicator_of_mem hz, indicator_of_mem hz', norm_sub_rev]
  · have hz' : z - x ∉ ball (0 : E3) r := by rwa [mem_ball_zero_iff, ← dist_eq_norm, ← mem_ball]
    rw [indicator_of_notMem hz, indicator_of_notMem hz']

theorem scattered_unique {k Q : ℝ} (hk : 0 < k) {q : E3 → ℂ} (hq : ∀ x, (q x).im = 0)
    (hQ : ∀ x, ‖q x‖ ≤ Q) {y : E3} {w w' : E3 → ℂ} (h : IsScattered k q y w)
    (h' : IsScattered k q y w') : w = w' := by
  obtain ⟨g, hg, ⟨R, hgs⟩, hgq, hw⟩ := h
  obtain ⟨g', hg', ⟨R', hgs'⟩, hgq', hw'⟩ := h'
  set S := max (max R R') 0
  have a1 : ∀ z, z ∉ ball (0 : E3) S → g z = 0 := fun z hz => hgs z fun hc =>
    hz (ball_subset_ball ((le_max_left _ _).trans (le_max_left _ _)) hc)
  have a2 : ∀ z, z ∉ ball (0 : E3) S → g' z = 0 := fun z hz => hgs' z fun hc =>
    hz (ball_subset_ball ((le_max_right _ _).trans (le_max_left _ _)) hc)
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans (hQ 0)
  -- the kernel times a compactly supported `L²` function is integrable for almost every `x`
  have hint : ∀ {f : E3 → ℂ}, MemLp f 2 → (∀ z, z ∉ ball (0 : E3) S → f z = 0) →
      ∀ x, Integrable fun z => PhiK k (x, z) * f z := by
    intro f hf hf0 x
    have h1 := hf.restrict (ball (0 : E3) S)
    have hB : ball (0 : E3) S ⊆ ball x (S + ‖x‖ + 1) := fun z hz => by
      rw [mem_ball, dist_eq_norm]
      have := mem_ball_zero_iff.mp hz
      linarith [norm_sub_le z x]
    have h2 : MemLp (fun z => PhiK k (x, z)) 2 (volume.restrict (ball (0 : E3) S)) := by
      have hm : AEStronglyMeasurable (fun z => PhiK k (x, z)) (volume.restrict (ball (0 : E3) S)) :=
        ((PhiK_measurable k).measurable.comp measurable_prodMk_left).aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
      have h3 := (inv_sq_ball x (S + ‖x‖ + 1)).mono_set hB
      refine Integrable.mono' h3 (hm.norm.pow 2) (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h4 := pow_le_pow_left₀ (norm_nonneg _) (norm_PhiK_le k (x, z)) 2
      rwa [Real.rpow_neg_one] at h4
    have h5 : IntegrableOn (fun z => PhiK k (x, z) * f z) (ball (0 : E3) S) := h2.integrable_mul h1
    refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).mp h5
    by_contra hc; exact hz (by simp only [hf0 z hc, mul_zero])
  have hd : ∀ x, w x - w' x = ∫ z, PhiK k (x, z) * (g z - g' z) := by
    intro x
    rw [hw, hw', ← integral_sub (hint hg a1 x) (hint hg' a2 x)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show PhiK k (x, z) * g z - PhiK k (x, z) * g' z = PhiK k (x, z) * (g z - g' z)
    ring
  have hqd : ∀ᵐ x, g x - g' x = (((q x).re : ℝ) : ℂ) * (w x - w' x) := by
    filter_upwards [hgq, hgq'] with x h1 h2
    have h3 : (((q x).re : ℝ) : ℂ) = q x := Complex.ext rfl (by simpa using (hq x).symm)
    rw [h1, h2, h3]; ring
  have h0 := zero_of_eq (U := fun x => w x - w' x) (g := fun x => g x - g' x) hk (le_max_right _ _)
    hQ0 (fun x => (Complex.abs_re_le_norm _).trans (hQ x)) (hg.sub hg')
    (fun z hz => by rw [a1 z hz, a2 z hz, sub_zero]) hd hqd
  funext x
  have h6 : w x - w' x = 0 := by
    rw [hd]
    have : (fun z => PhiK k (x, z) * (g z - g' z)) =ᵐ[volume] fun _ => 0 := by
      filter_upwards [hqd, h0] with z e1 e2
      rw [e1, e2]; simp
    rw [integral_congr_ae this, integral_zero]
  exact sub_eq_zero.mp h6

theorem Phic_embC (k : ℝ) (x z : E3) : Phic k (embC x) (embC z) = PhiK k (x, z) := by
  have h := Phic_real k (fun i => x i) (fun i => z i)
  have hn : Real.sqrt (∑ i, (x i - z i) ^ 2) = ‖x - z‖ := by
    rw [EuclideanSpace.norm_eq]; congr 1
    exact Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]
  rw [hn] at h
  refine Eq.trans h ?_
  simp only [PhiK]
  congr 1
  · congr 1; push_cast; ring
  · push_cast; ring

/-- The incident field at points at positive distance from `D`. -/
theorem phi_ae {k d₀ : ℝ} {D : Set E3} (hDm : MeasurableSet D) (hDf : volume D ≠ ⊤) (hd : 0 < d₀)
    {y : E3} (hy : ∀ x ∈ D, d₀ ≤ ‖y - x‖) :
    haveI : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
    (L2lift (volume.restrict D) (PhiD k D) (embC y) : E3 → ℂ) =ᵐ[volume.restrict D]
      fun x => PhiK k (x, y) := by
  haveI : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  have hval : ∀ x ∈ D, PhiD k D (embC y) x = PhiK k (x, y) := fun x hx => by
    rw [PhiD, indicator_of_mem hx, Phic_embC]
  have hm : MemLp (PhiD k D (embC y)) 2 (volume.restrict D) := by
    refine MemLp.of_bound ((Phic_measurable k (embC y)).indicator hDm).aestronglyMeasurable d₀⁻¹
      (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ D
    · rw [hval x hx]
      refine (norm_PhiK_le k _).trans ?_
      rw [Real.rpow_neg_one, norm_sub_rev]
      exact inv_anti₀ hd (hy x hx)
    · rw [PhiD, indicator_of_notMem hx, norm_zero]; positivity
  rw [L2lift_eq hm]
  filter_upwards [hm.coeFn_toLp, ae_restrict_mem hDm] with x h1 h2
  rw [h1, hval x h2]

/-- **Existence of the scattered field, in agreement with (eq:vol)**. -/
theorem scattered_exists {k d₀ : ℝ} (hk : 0 < k) {D : Set E3} (hDm : MeasurableSet D) {R : ℝ}
    (hD : D ⊆ ball 0 R) {q : E3 →ᵇ ℂ} (hq : ∀ x, (q x).im = 0) (hqD : ∀ x, x ∉ D → q x = 0)
    (hd : 0 < d₀) {y : E3} (hy : ∀ x ∈ D, d₀ ≤ ‖y - x‖) :
    ∃ w, IsScattered k q y w ∧
      ∀ x : E3, (∀ z ∈ D, d₀ ≤ ‖x - z‖) → w x = Wq k hDm hD q (embC x) (embC y) := by
  have hDf : volume D ≠ ⊤ := ((measure_mono hD).trans_lt measure_ball_lt_top).ne
  haveI : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hVc : IsCompactOperator (Vc k hDm hD) := Vop_compact_sep _ _ _
  set A := Vc k hDm hD * Qmul D q
  have hAc : IsCompactOperator A := hVc.comp_clm (Qmul D q)
  have hU : IsUnit (1 - A) := isUnit_one_sub_of_injective hAc fun v hv => injective_b hk hDm hD hq hv
  set φ := L2lift (volume.restrict D) (PhiD k D) (embC y)
  set u : Lp ℂ 2 (volume.restrict D) := Ring.inverse (1 - A) φ
  have hu : u = φ + Vc k hDm hD (Qmul D q u) := by
    have h1 : ((1 - A) * Ring.inverse (1 - A)) φ = φ := by rw [Ring.mul_inverse_cancel _ hU]; rfl
    have h2 : u - Vc k hDm hD (Qmul D q u) = φ := h1
    exact eq_add_of_sub_eq h2
  set gL := Qmul D q u
  have hgae : (gL : E3 → ℂ) =ᵐ[volume.restrict D] fun x => q x * u x :=
    mulOp_ae (volume.restrict D) q.continuous.stronglyMeasurable (fun x => q.norm_coe_le_norm x) u
  set g : E3 → ℂ := D.indicator gL
  set w : E3 → ℂ := fun x => ∫ z, PhiK k (x, z) * g z
  have hwD : ∀ x, w x = ∫ z in D, PhiK k (x, z) * gL z := by
    intro x
    show ∫ z, PhiK k (x, z) * g z = _
    rw [← integral_indicator hDm]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show PhiK k (x, z) * g z = D.indicator (fun z => PhiK k (x, z) * gL z) z
    by_cases hz : z ∈ D
    · simp only [g, indicator_of_mem hz]
    · simp only [g, indicator_of_notMem hz, mul_zero]
  have hV := Vop_apply_ae (volume.restrict D) (PhiK_measurable k) (PhiK_L2_fin k hDm hD) gL
  have huae : ∀ᵐ x ∂(volume.restrict D), u x = PhiK k (x, y) + w x := by
    have h1 : (u : E3 → ℂ) =ᵐ[volume.restrict D] fun x => φ x + (Vc k hDm hD gL : E3 → ℂ) x := by
      have := Lp.coeFn_add φ (Vc k hDm hD gL)
      rw [← hu] at this; exact this
    filter_upwards [h1, phi_ae (k := k) hDm hDf hd hy, hV] with x e1 e2 e3
    rw [e1, e2, hwD]; congr 1
  refine ⟨w, ⟨g, (memLp_indicator_iff_restrict hDm.nullMeasurableSet).mpr (Lp.memLp gL),
    ⟨R, fun z hz => indicator_of_notMem (fun hc => hz (hD hc)) _⟩, ?_, fun x => rfl⟩, ?_⟩
  · filter_upwards [(ae_restrict_iff' hDm).mp (hgae.and huae)] with x hx
    by_cases hxD : x ∈ D
    · obtain ⟨a1, a2⟩ := hx hxD
      simp only [g, indicator_of_mem hxD]
      rw [a1, a2]
    · simp only [g, indicator_of_notMem hxD]
      rw [hqD x hxD, zero_mul]
  · intro x hx
    rw [hwD]
    show _ = pair (volume.restrict D) (L2lift (volume.restrict D) (PhiD k D) (embC x)) gL
    rw [pair_apply]
    refine integral_congr_ae ?_
    filter_upwards [phi_ae (k := k) hDm hDf hd hx] with z hz
    rw [hz, PhiK_symm]

end PaperVerify.IM8

#print axioms PaperVerify.IM8.scattered_weak
#print axioms PaperVerify.IM8.scattered_unique
#print axioms PaperVerify.IM8.scattered_exists
