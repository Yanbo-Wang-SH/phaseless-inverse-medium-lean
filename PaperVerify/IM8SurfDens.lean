import PaperVerify.IM8Surface
import PaperVerify.IM8HoloRem2

/-!
# Upper density bounds for surface measure in charts

* `sp1`, `sp2`: `ℝ⁴ → ℝ² × ℝ²`, measure preserving (`split_mp`);
* **`prod_dens`**: density upper bounds in each of two charts ⇒ `(σ×σ)(P) ≤ C₁C₂|ψ⁻¹P|`,
  `ψ(u) = (φ₁(u₀,u₁), φ₂(u₂,u₃))`;
* `SurfDens σ`: the measure on `Γ` has a density upper bound near the center of each chart;
* **`hausdorff_dens`**: two-dimensional Hausdorff measure satisfies `SurfDens`.
-/

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal NNReal

namespace PaperVerify.IM8

local notation "R3" => EuclideanSpace ℝ (Fin 3)

def sp1 {𝕜 : Type*} (u : Fin 4 → 𝕜) : Fin 2 → 𝕜 := fun i => u (Fin.castAdd 2 i)
def sp2 {𝕜 : Type*} (u : Fin 4 → 𝕜) : Fin 2 → 𝕜 := fun i => u (Fin.natAdd 2 i)

theorem split_mp : MeasurePreserving (fun u : Fin 4 → ℝ => (sp1 u, sp2 u)) volume volume := by
  have h1 := (volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => ℝ)
    (finSumFinEquiv (m := 2) (n := 2))).symm
  have h2 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ)
  exact h2.comp h1

theorem sp_ball {𝕜 : Type*} [NormedField 𝕜] {r : ℝ} (hr : 0 < r) (u : Fin 4 → 𝕜) :
    u ∈ ball (0 : Fin 4 → 𝕜) r ↔ sp1 u ∈ ball (0 : Fin 2 → 𝕜) r ∧ sp2 u ∈ ball (0 : Fin 2 → 𝕜) r := by
  simp only [mem_ball_zero_iff, pi_norm_lt_iff hr, sp1, sp2]
  constructor
  · intro h; exact ⟨fun i => h _, fun i => h _⟩
  · rintro ⟨h1, h2⟩ i
    refine Fin.addCases (m := 2) (n := 2) (motive := fun i => ‖u i‖ < r) (fun j => h1 j) (fun j => h2 j) i

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem pre_meas {n : ℕ} {φ : (Fin n → ℝ) → Y} {r : ℝ} (hφ : ContinuousOn φ (ball 0 r)) {S : Set Y}
    (hS : MeasurableSet S) : MeasurableSet (ball 0 r ∩ φ ⁻¹' S) := by
  have h1 : Measurable ((ball (0 : Fin n → ℝ) r).restrict φ) := hφ.restrict.measurable
  have h2 := measurableSet_ball.subtype_image (h1 hS)
  have e : (Subtype.val '' ((ball (0 : Fin n → ℝ) r).restrict φ ⁻¹' S)) = ball 0 r ∩ φ ⁻¹' S := by
    ext u; constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v.2, hv⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨u, h1⟩, h2, rfl⟩
  rwa [e] at h2

theorem dens_le {φ : (Fin 2 → ℝ) → Y} {r : ℝ} {C : ℝ≥0∞} {σ : Measure Y}
    (hφ : ContinuousOn φ (ball 0 r)) 
    (hd : ∀ A ⊆ ball (0 : Fin 2 → ℝ) r, MeasurableSet A → σ (φ '' A) ≤ C * volume A) :
    σ.restrict (φ '' ball 0 r) ≤ C • Measure.map φ (volume.restrict (ball 0 r)) := by
  have hae : AEMeasurable φ (volume.restrict (ball 0 r)) := hφ.aemeasurable measurableSet_ball
  refine Measure.le_iff.mpr fun S hS => ?_
  rw [Measure.restrict_apply hS, Measure.smul_apply, Measure.map_apply_of_aemeasurable hae hS,
    Measure.restrict_apply' measurableSet_ball, smul_eq_mul]
  have e : S ∩ φ '' ball 0 r = φ '' (ball 0 r ∩ φ ⁻¹' S) := by
    ext y; constructor
    · rintro ⟨h1, u, hu, rfl⟩; exact ⟨u, ⟨hu, h1⟩, rfl⟩
    · rintro ⟨u, ⟨hu, h1⟩, rfl⟩; exact ⟨h1, u, hu, rfl⟩
  rw [e, inter_comm (φ ⁻¹' S)]
  exact hd _ inter_subset_left (pre_meas hφ hS)

theorem prod_dens [SecondCountableTopology Y] {φ1 φ2 : (Fin 2 → ℝ) → Y} {r : ℝ} (hr : 0 < r)
    {C1 C2 : ℝ≥0∞} {σ : Measure Y} [IsFiniteMeasure σ]
    (h1 : ContinuousOn φ1 (ball 0 r)) (h2 : ContinuousOn φ2 (ball 0 r)) (hC2 : C2 ≠ ⊤)
    (d1 : ∀ A ⊆ ball (0 : Fin 2 → ℝ) r, MeasurableSet A → σ (φ1 '' A) ≤ C1 * volume A)
    (d2 : ∀ A ⊆ ball (0 : Fin 2 → ℝ) r, MeasurableSet A → σ (φ2 '' A) ≤ C2 * volume A)
    {P : Set (Y × Y)} (hP : MeasurableSet P) (hPs : P ⊆ (φ1 '' ball 0 r) ×ˢ (φ2 '' ball 0 r)) :
    (σ.prod σ) P ≤ C1 * C2 * volume (ball (0 : Fin 4 → ℝ) r ∩ (fun u => (φ1 (sp1 u), φ2 (sp2 u))) ⁻¹' P) := by
  have a1 := h1.aemeasurable (μ := volume) measurableSet_ball
  have a2 := h2.aemeasurable (μ := volume) measurableSet_ball
  set ν1 := Measure.map φ1 (volume.restrict (ball 0 r))
  set ν2 := Measure.map φ2 (volume.restrict (ball 0 r))
  haveI : IsFiniteMeasure ((volume : Measure (Fin 2 → ℝ)).restrict (ball 0 r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  haveI : IsFiniteMeasure (C2 • ν2) := Measure.smul_finite ν2 hC2
  have e1 : (σ.prod σ) P = ((σ.restrict (φ1 '' ball 0 r)).prod (σ.restrict (φ2 '' ball 0 r))) P := by
    rw [Measure.prod_restrict, Measure.restrict_apply hP, inter_eq_left.mpr hPs]
  have e2 : (ν1.prod ν2) P =
      volume (ball (0 : Fin 4 → ℝ) r ∩ (fun u => (φ1 (sp1 u), φ2 (sp2 u))) ⁻¹' P) := by
    have hm : AEMeasurable (Prod.map φ1 φ2)
        ((volume.restrict (ball 0 r)).prod (volume.restrict (ball 0 r))) := by
      rw [Measure.prod_restrict]
      exact (h1.prodMap h2).aemeasurable (measurableSet_ball.prod measurableSet_ball)
    have hc : ContinuousOn (Prod.map φ1 φ2) (ball 0 r ×ˢ ball 0 r) := h1.prodMap h2
    have hms : MeasurableSet ((ball 0 r ×ˢ ball 0 r) ∩ Prod.map φ1 φ2 ⁻¹' P) := by
      have hB : MeasurableSet ((ball (0 : Fin 2 → ℝ) r) ×ˢ (ball (0 : Fin 2 → ℝ) r)) :=
        measurableSet_ball.prod measurableSet_ball
      have h3 : Measurable (((ball (0 : Fin 2 → ℝ) r) ×ˢ (ball (0 : Fin 2 → ℝ) r)).restrict
        (Prod.map φ1 φ2)) := hc.restrict.measurable
      have h4 := hB.subtype_image (h3 hP)
      have e : (Subtype.val '' (((ball (0 : Fin 2 → ℝ) r) ×ˢ (ball (0 : Fin 2 → ℝ) r)).restrict
          (Prod.map φ1 φ2) ⁻¹' P)) = (ball 0 r ×ˢ ball 0 r) ∩ Prod.map φ1 φ2 ⁻¹' P := by
        ext u; constructor
        · rintro ⟨v, hv, rfl⟩; exact ⟨v.2, hv⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨u, h1⟩, h2, rfl⟩
      rwa [e] at h4
    rw [Measure.map_prod_map_of_aemeasurable _ _ a1 a2, Measure.map_apply_of_aemeasurable hm hP,
      Measure.prod_restrict, Measure.restrict_apply' (measurableSet_ball.prod measurableSet_ball),
      inter_comm, ← Measure.volume_eq_prod, ← split_mp.measure_preimage hms.nullMeasurableSet]
    congr 1
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_prod, sp_ball hr u, Prod.map]
  calc (σ.prod σ) P = _ := e1
    _ ≤ ((C1 • ν1).prod (C2 • ν2)) P := Measure.prod_mono (dens_le h1 d1) (dens_le h2 d2) P
    _ = C1 * C2 * (ν1.prod ν2) P := by
        rw [Measure.prod_smul_left, Measure.prod_smul_right]
        simp only [Measure.smul_apply, smul_eq_mul, mul_assoc]
    _ = _ := by rw [e2]

/-- The measure on `Γ` has a density upper bound near the center of each chart. -/
def SurfDens {Γ : Set R3} (σ : Measure Γ) : Prop :=
  ∀ (p : R3) (hp : p ∈ Γ) (c : SurfChart Γ p), ∃ r' > 0, r' ≤ c.r ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ A ⊆ ball (0 : Fin 2 → ℝ) r', MeasurableSet A → σ (c.phiS hp '' A) ≤ C * volume A

/-- A holomorphic map is Lipschitz on small balls. -/
theorem holo_lip {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    {χ : E → (Fin n → ℂ)} {r : ℝ} (hr : 0 < r) (h : DifferentiableOn ℂ χ (ball 0 r)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ ball (0 : E) (r / 8), ∀ y ∈ ball (0 : E) (r / 8),
      ‖χ y - χ x‖ ≤ L * ‖y - x‖ := by
  have hcb : closedBall (0 : E) (r / 2) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) (r / 2)).exists_bound_of_continuousOn
    (h.continuousOn.mono hcb)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self (by linarith)))
  refine ⟨2 * M / (r / 4), by positivity, fun x hx y hy => ?_⟩
  rw [mem_ball_zero_iff] at hx hy
  rcases eq_or_ne y x with rfl | hne
  · simp
  have hn : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hn2 : ‖y - x‖ < r / 4 := (norm_sub_le y x).trans_lt (by linarith)
  have hsub : ball x (r / 4) ⊆ closedBall 0 (r / 2) := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_closedBall_zero_iff]
    have := norm_add_le (z - x) x
    rw [sub_add_cancel] at this; linarith
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hd : DifferentiableOn ℂ (fun z => χ z i) (ball x (r / 4)) :=
    (differentiableOn_pi.mp h i).mono (hsub.trans hcb)
  obtain ⟨hmaps, hgd⟩ := line_setup hd hn
  have hρ : 0 < r / 4 / ‖y - x‖ := by positivity
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) (r / 4 / ‖y - x‖) := by
    rw [mem_ball_zero_iff, norm_one, one_lt_div hn]; exact hn2
  have hb := dslope_bound hρ hgd
    (fun t ht => (norm_le_pi_norm (χ _) i).trans (hM _ (hsub (hmaps t ht)))) 1 h1
  rw [dslope_of_ne _ one_ne_zero, slope_def_field] at hb
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel, sub_zero, div_one] at hb
  rw [Pi.sub_apply]
  refine hb.trans (le_of_eq ?_)
  field_simp

theorem norm_le_embC (a : R3) : ‖a‖ ≤ 3 * ‖embC a‖ := by
  have h1 : ‖a‖ ≤ ∑ i, |a i| := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
    simp only [Real.norm_eq_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
  refine h1.trans ?_
  have h2 : ∀ i, |a i| ≤ ‖embC a‖ := fun i => by
    have := norm_le_pi_norm (embC a) i
    rwa [show embC a i = ((a i : ℝ) : ℂ) from rfl, Complex.norm_real] at this
  calc ∑ i, |a i| ≤ ∑ _i : Fin 3, ‖embC a‖ := Finset.sum_le_sum fun i _ => h2 i
    _ = 3 * ‖embC a‖ := by simp

/-- Two-dimensional Hausdorff measure on `Γ`. -/
noncomputable def surfMeas (Γ : Set R3) : Measure Γ := (Measure.hausdorffMeasure 2 : Measure Γ)

theorem hausdorff_dens (Γ : Set R3) : SurfDens (surfMeas Γ) := by
  intro p hp c
  obtain ⟨L, hL, hl⟩ := holo_lip c.hr c.holo
  have hr8 : c.r / 8 ≤ c.r := by linarith [c.hr]
  set K : ℝ≥0 := ⟨3 * L, by positivity⟩
  have hlip : LipschitzOnWith K (c.phiS hp) (ball 0 (c.r / 8)) := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
    have hu' := ball_subset_ball hr8 hu
    have hv' := ball_subset_ball hr8 hv
    rw [Subtype.dist_eq, c.phiS_val hp hu', c.phiS_val hp hv', dist_eq_norm, dist_eq_norm]
    have e1 : embC (c.φ u - c.φ v) = c.χ (cpx u) - c.χ (cpx v) := by
      rw [c.real u hu', c.real v hv']; funext i; simp [embC]
    have e2 : cpx (u - v) = cpx u - cpx v := by funext i; simp [cpx]
    calc ‖c.φ u - c.φ v‖ ≤ 3 * ‖embC (c.φ u - c.φ v)‖ := norm_le_embC _
      _ ≤ 3 * (L * ‖cpx u - cpx v‖) := by
          rw [e1]; exact mul_le_mul_of_nonneg_left (hl _ (cpx_mem hv) _ (cpx_mem hu)) (by norm_num)
      _ = (K : ℝ) * ‖u - v‖ := by rw [← e2, cpx_norm]; show _ = 3 * L * _; ring
  refine ⟨c.r / 8, by linarith [c.hr], hr8, (K : ℝ≥0∞) ^ (2 : ℝ),
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top, fun A hA _ => ?_⟩
  have h1 := (hlip.mono hA).hausdorffMeasure_image_le (d := 2) (by norm_num)
  have h2 : (Measure.hausdorffMeasure 2 : Measure (Fin 2 → ℝ)) = volume := by
    have := hausdorffMeasure_pi_real (ι := Fin 2)
    simpa using this
  rw [h2] at h1
  exact h1

end PaperVerify.IM8

#print axioms PaperVerify.IM8.prod_dens
#print axioms PaperVerify.IM8.hausdorff_dens
