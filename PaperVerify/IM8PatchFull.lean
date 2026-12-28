import PaperVerify.IM8Field
import PaperVerify.IM8Cheb

/-!
# lem:patch, full form

* `Obs S σ μ₀`: `(q₁,q₂,U,δ)`, `U ⊆ Γ²∖Δ` measurable, `|U| ≥ μ₀`, `‖|G₁|−|G₂|‖_{L²(U)} ≤ δ`, `0 ≤ δ ≤ 1`;
* `start_box`: every off-diagonal point has an open neighborhood `N` such that the observations with `|U ∩ N| ≥ c`
  are good on `N` (Step 1);
* `local_box`: Step 2;
* **`lem_patch_full`**: lem:patch, for any measure `σ` with an upper density bound (`surfMeas` satisfies this),
  with no unproved hypotheses.
-/

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal BoundedContinuousFunction

namespace PaperVerify.IM8

theorem dens_finite {Γ : Set (EuclideanSpace ℝ (Fin 3))} (hΓ : AnalyticSurface Γ) {σ : Measure Γ}
    (hσ : SurfDens σ) : IsFiniteMeasure σ := by
  haveI : CompactSpace Γ := isCompact_iff_compactSpace.mp hΓ.compact
  haveI : IsLocallyFiniteMeasure σ := by
    refine ⟨fun p => ?_⟩
    obtain ⟨c⟩ := hΓ.chart p p.2
    obtain ⟨r, hr, hrc, C, hC, h⟩ := hσ p p.2 c
    refine ⟨c.phiS p.2 '' ball 0 r, ?_, ?_⟩
    · exact (c.phiS_open p.2 (ball_subset_ball hrc) isOpen_ball).mem_nhds
        ⟨0, mem_ball_self hr, c.phiS_zero p.2⟩
    · exact (h _ le_rfl measurableSet_ball).trans_lt
        (ENNReal.mul_lt_top hC.lt_top measure_ball_lt_top)
  exact ⟨isCompact_univ.measure_lt_top⟩

namespace Setup
variable (S : Setup)

/-- An observation. -/
structure Obs (σ : Measure S.Γ) (μ₀ : ℝ) where
  q1 : S.KK
  q2 : S.KK
  U : Set (S.Γ × S.Γ)
  hU : MeasurableSet U
  hUX : U ⊆ OffDiag S.Γ
  hμ : ENNReal.ofReal μ₀ ≤ (σ.prod σ) U
  δ : ℝ
  h0 : 0 ≤ δ
  h1 : δ ≤ 1
  hint : ∫⁻ x in U, ENNReal.ofReal ((‖S.GΓ q1 x‖ - ‖S.GΓ q2 x‖) ^ 2) ∂(σ.prod σ) ≤ ENNReal.ofReal (δ ^ 2)

variable {S} {σ : Measure S.Γ} {μ₀ : ℝ}

noncomputable def Obs.H (o : S.Obs σ μ₀) (x : S.Γ × S.Γ) : ℝ := S.Hfun o.q1 o.q2 x

theorem local_box (hσf : IsFiniteMeasure σ) (T : Set (S.Obs σ μ₀)) : ∀ x ∈ OffDiag S.Γ,
    ∃ W : Set (S.Γ × S.Γ), IsOpen W ∧ x ∈ W ∧ ∀ V : Set (S.Γ × S.Γ), IsOpen V → V ⊆ W → V.Nonempty →
      Good Obs.H Obs.δ T V → Good Obs.H Obs.δ T W := by
  rintro ⟨x1, x2⟩ hx
  obtain ⟨c1⟩ := S.hΓ.chart x1 x1.2
  obtain ⟨c2⟩ := S.hΓ.chart x2 x2.2
  obtain ⟨r, hr, r1, r2, Λ, hΛ, f, hd, hb, hv, -⟩ :=
    S.H_pull c1 c2 x1.2 x2.2 fun h => hx (Subtype.ext h)
  refine ⟨psi c1 c2 x1.2 x2.2 '' ball 0 (r / 2),
    psi_open c1 c2 _ _ (by linarith) (by linarith) (by linarith),
    ⟨0, mem_ball_self (by linarith), psi_zero c1 c2 _ _⟩, fun V hVo hVW hVn hV => ?_⟩
  exact box_localProp (H := Obs.H) (δ := Obs.δ) (fun o => ⟨o.h0, o.h1⟩) hr hΛ
    (psi_cont c1 c2 x1.2 x2.2 hr r1 r2) (f := fun o => f o.q1 o.q2) (fun o => hd _ _)
    (fun o => hb _ _) (fun o => hv _ _) hVo hVW hVn hV

theorem start_box (hσ : SurfDens σ) (hσf : IsFiniteMeasure σ) : ∀ x ∈ OffDiag S.Γ,
    ∃ N : Set (S.Γ × S.Γ), IsOpen N ∧ x ∈ N ∧ ∀ c : ℝ, 0 < c →
      Good Obs.H Obs.δ {o : S.Obs σ μ₀ | ENNReal.ofReal c ≤ (σ.prod σ) (o.U ∩ N)} N := by
  rintro ⟨x1, x2⟩ hx
  obtain ⟨c1⟩ := S.hΓ.chart x1 x1.2
  obtain ⟨c2⟩ := S.hΓ.chart x2 x2.2
  obtain ⟨r, hr, r1, r2, Λ, hΛ, f, hd, hb, hv, hG⟩ :=
    S.H_pull c1 c2 x1.2 x2.2 fun h => hx (Subtype.ext h)
  obtain ⟨s1, hs1, -, C1, hC1, d1⟩ := hσ x1 x1.2 c1
  obtain ⟨s2, hs2, -, C2, hC2, d2⟩ := hσ x2 x2.2 c2
  set ρ := min r (min s1 s2)
  have hρ : 0 < ρ := lt_min hr (lt_min hs1 hs2)
  have l1 : ρ ≤ r := min_le_left _ _
  have l2 : ρ ≤ s1 := (min_le_right _ _).trans (min_le_left _ _)
  have l3 : ρ ≤ s2 := (min_le_right _ _).trans (min_le_right _ _)
  set ψ := psi c1 c2 x1.2 x2.2
  have hρ16 : 0 < ρ / 16 := by linarith
  have k1 : ρ / 16 ≤ c1.r := by linarith
  have k2 : ρ / 16 ≤ c2.r := by linarith
  have hNo : IsOpen (ψ '' ball 0 (ρ / 16)) := psi_open c1 c2 _ _ hρ16 k1 k2
  refine ⟨ψ '' ball 0 (ρ / 16), hNo, ⟨0, mem_ball_self hρ16, psi_zero c1 c2 _ _⟩, fun c hc => ?_⟩
  set A := (C1 * C2).toReal + 1
  have hA : 0 < A := by positivity
  have hAC : C1 * C2 ≤ ENNReal.ofReal A := by
    rw [← ENNReal.ofReal_toReal (ENNReal.mul_ne_top hC1 hC2)]
    exact ENNReal.ofReal_le_ofReal (by simp only [A]; linarith)
  haveI : Nonempty (Fin 4) := ⟨0⟩
  refine box_start (H := Obs.H) (δ := Obs.δ) (fun o => ⟨o.h0, o.h1⟩) hρ hΛ.le
    (f := fun o => f o.q1 o.q2) (fun o => (hd _ _).mono (ball_subset_ball l1))
    (fun o z hz => hb _ _ z (ball_subset_ball l1 hz)) (fun o u hu => hv _ _ u (ball_subset_ball l1 hu))
    (c := c / 2 / A) (C2 := Real.sqrt (2 / c) * (2 * Λ)) (by positivity)
    (mul_pos (Real.sqrt_pos.mpr (by positivity)) (by linarith)) fun o ho => ?_
  -- Chebyshev
  set P0 := o.U ∩ ψ '' ball 0 (ρ / 16)
  have hP0 : MeasurableSet P0 := o.hU.inter hNo.measurableSet
  set h : S.Γ × S.Γ → ℝ := fun x => ‖S.GΓ o.q1 x‖ - ‖S.GΓ o.q2 x‖
  have hm : Measurable h := (S.GΓ_meas o.q1).norm.sub (S.GΓ_meas o.q2).norm
  have hch := cheb_set (μ := σ.prod σ) hP0 (H := h) (hm.pow_const 2).ennreal_ofReal.aemeasurable hc
    (sq_nonneg o.δ) ho ((lintegral_mono_set inter_subset_left).trans o.hint)
  set P := P0 ∩ {x | h x ^ 2 ≤ 2 * o.δ ^ 2 / c}
  have hP : MeasurableSet P := hP0.inter (measurableSet_le (hm.pow_const 2) measurable_const)
  have hPs : P ⊆ (c1.phiS x1.2 '' ball 0 (ρ / 16)) ×ˢ (c2.phiS x2.2 '' ball 0 (ρ / 16)) := by
    rw [← psi_image c1 c2 x1.2 x2.2 hρ16]
    exact fun x hx => hx.1.2
  have b1 : ball (0 : Fin 2 → ℝ) (ρ / 16) ⊆ ball 0 s1 := ball_subset_ball (by linarith)
  have b2 : ball (0 : Fin 2 → ℝ) (ρ / 16) ⊆ ball 0 s2 := ball_subset_ball (by linarith)
  have hdens := prod_dens (σ := σ) hρ16 ((c1.phiS_cont x1.2).mono (ball_subset_ball k1))
    ((c2.phiS_cont x2.2).mono (ball_subset_ball k2)) hC2 (fun B hB => d1 B (hB.trans b1))
    (fun B hB => d2 B (hB.trans b2)) hP hPs
  refine ⟨ball 0 (ρ / 16) ∩ ψ ⁻¹' P, ?_, inter_subset_left, ?_, fun u hu => ?_⟩
  · exact pre_meas (psi_cont c1 c2 x1.2 x2.2 hρ16 k1 k2) hP
  · have h2 : ENNReal.ofReal (c / 2) ≤
        ENNReal.ofReal A * volume (ball (0 : Fin 4 → ℝ) (ρ / 16) ∩ ψ ⁻¹' P) :=
      hch.trans (hdens.trans (mul_le_mul_left hAC _))
    rw [ENNReal.ofReal_div_of_pos hA]
    refine ENNReal.div_le_of_le_mul ?_
    rwa [mul_comm]
  · have hur : u ∈ ball (0 : Fin 4 → ℝ) r := ball_subset_ball (by linarith) hu.1
    have g1 := hG o.q1 u hur
    have g2 := hG o.q2 u hur
    have h3 : h (ψ u) ^ 2 ≤ 2 * o.δ ^ 2 / c := hu.2.2
    have h4 : |h (ψ u)| ≤ Real.sqrt (2 / c) * o.δ := by
      refine Real.abs_le_sqrt h3 |>.trans (le_of_eq ?_)
      rw [show 2 * o.δ ^ 2 / c = 2 / c * o.δ ^ 2 by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq o.h0]
    have e : Obs.H o (ψ u) = h (ψ u) * (‖S.GΓ o.q1 (ψ u)‖ + ‖S.GΓ o.q2 (ψ u)‖) := by
      show ‖S.GΓ o.q1 (ψ u)‖ ^ 2 - ‖S.GΓ o.q2 (ψ u)‖ ^ 2 = _
      ring
    rw [e, abs_mul]
    have h5 : |‖S.GΓ o.q1 (ψ u)‖ + ‖S.GΓ o.q2 (ψ u)‖| ≤ 2 * Λ := by
      rw [abs_of_nonneg (by positivity)]; linarith
    calc _ ≤ Real.sqrt (2 / c) * o.δ * (2 * Λ) :=
          mul_le_mul h4 h5 (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) o.h0)
      _ = _ := by ring

/-- **lem:patch**. -/
theorem lem_patch_full (hσ : SurfDens σ) (hμ₀ : 0 < μ₀) {E : Set (S.Γ × S.Γ)} (hE : IsCompact E)
    (hEX : E ⊆ OffDiag S.Γ) :
    ∃ C β : ℝ, 0 < β ∧ ∀ o : S.Obs σ μ₀, ∀ x ∈ E, |S.Hfun o.q1 o.q2 x| ≤ C * o.δ ^ β := by
  classical
  have hσf : IsFiniteMeasure σ := dens_finite S.hΓ hσ
  haveI : CompactSpace S.Γ := isCompact_iff_compactSpace.mp S.hΓ.compact
  set m := σ.prod σ
  have hX : IsOpen (OffDiag S.Γ) := isOpen_ne_fun continuous_fst continuous_snd
  rcases isEmpty_or_nonempty (S.Obs σ μ₀) with he | ⟨⟨o0⟩⟩
  · exact ⟨0, 1, one_pos, fun o => he.elim o⟩
  have hXm : ENNReal.ofReal μ₀ ≤ m (OffDiag S.Γ) := o0.hμ.trans (measure_mono o0.hUX)
  -- compact set `Kc ⊆ X`, the rest has measure < μ₀/2
  obtain ⟨Kc, hKX, hKc, hKm⟩ : ∃ Kc ⊆ OffDiag S.Γ, IsCompact Kc ∧ 
      m (OffDiag S.Γ) < m Kc + ENNReal.ofReal (μ₀ / 2) := by
    have h1 : m (OffDiag S.Γ) - ENNReal.ofReal (μ₀ / 2) < m (OffDiag S.Γ) :=
      ENNReal.sub_lt_self (measure_ne_top _ _)
        ((ENNReal.ofReal_pos.mpr hμ₀).trans_le hXm).ne' (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    obtain ⟨Kc, h2, h3, h4⟩ := hX.exists_lt_isCompact h1
    refine ⟨Kc, h2, h3, ?_⟩
    have hle : ENNReal.ofReal (μ₀ / 2) ≤ m (OffDiag S.Γ) :=
      (ENNReal.ofReal_le_ofReal (by linarith)).trans hXm
    exact (ENNReal.sub_lt_iff_lt_right ENNReal.ofReal_ne_top hle).mp h4
  have hbig : ∀ o : S.Obs σ μ₀, ENNReal.ofReal (μ₀ / 2) ≤ m (o.U ∩ Kc) := by
    intro o
    by_contra hc
    have hc := not_le.mp hc
    have h1 : m o.U ≤ m (o.U ∩ Kc) + m (OffDiag S.Γ \ Kc) := by
      refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
      by_cases h : x ∈ Kc
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨o.hUX hx, h⟩
    have h2 : m (OffDiag S.Γ \ Kc) ≤ ENNReal.ofReal (μ₀ / 2) := by
      rw [measure_diff hKX hKc.measurableSet.nullMeasurableSet (measure_ne_top _ _)]
      exact tsub_le_iff_left.mpr hKm.le
    have h3 : ENNReal.ofReal μ₀ = ENNReal.ofReal (μ₀ / 2) + ENNReal.ofReal (μ₀ / 2) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
    have h4 := o.hμ.trans (h1.trans (add_le_add le_rfl h2))
    rw [h3] at h4
    exact absurd h4 (not_le.mpr (ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hc))
  -- finite cover
  have hsb := start_box (S := S) (μ₀ := μ₀) hσ hσf
  choose! N hNo hxN hNg using hsb
  obtain ⟨t, htK, htc⟩ := hKc.elim_nhds_subcover N fun x hx => (hNo x (hKX hx)).mem_nhds (hxN x (hKX hx))
  set c := μ₀ / 2 / (t.card + 1)
  have hc : 0 < c := by positivity
  set T : S.Γ × S.Γ → Set (S.Obs σ μ₀) := fun x => {o | ENNReal.ofReal c ≤ m (o.U ∩ N x)}
  have hcover : ∀ o : S.Obs σ μ₀, ∃ x ∈ t, o ∈ T x := by
    intro o
    by_contra hcon
    push_neg at hcon
    have h1 : m (o.U ∩ Kc) ≤ ∑ x ∈ t, m (o.U ∩ N x) := by
      refine (measure_mono fun y hy => ?_).trans (measure_biUnion_finset_le t _)
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (htc hy.2)
      exact mem_iUnion₂.mpr ⟨x, hx, hy.1, hyx⟩
    have h2 : ∑ x ∈ t, m (o.U ∩ N x) ≤ ∑ _x ∈ t, ENNReal.ofReal c :=
      Finset.sum_le_sum fun x hx => (not_le.mp (hcon x hx)).le
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at h2
    have h3 := (hbig o).trans (h1.trans h2)
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    have h4 : (t.card : ℝ) * c < μ₀ / 2 := by
      simp only [c]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hδ : ∀ o : S.Obs σ μ₀, 0 ≤ o.δ ∧ o.δ ≤ 1 := fun o => ⟨o.h0, o.h1⟩
  have hall : Good (Obs.H (S := S) (σ := σ) (μ₀ := μ₀)) Obs.δ (⋃ x ∈ t, T x) E := by
    refine good_biUnion_param hδ t T fun x hx => ?_
    have hxX := hKX (htK x hx)
    exact good_on_open hδ (offDiag_conn S.hΓ) (local_box hσf (T x))
      ⟨N x, hNo x hxX, ⟨x, hxX, hxN x hxX⟩, hNg x hxX c hc⟩ hE hEX
  obtain ⟨C, β, hβ, h⟩ := hall
  refine ⟨C, β, hβ, fun o x hx => h o ?_ x hx⟩
  obtain ⟨y, hy, hoy⟩ := hcover o
  exact mem_iUnion₂.mpr ⟨y, hy, hoy⟩

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.start_box
#print axioms PaperVerify.IM8.Setup.lem_patch_full
