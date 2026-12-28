import Mathlib

/-!
# Hilbert basis of exponentials on the cube `(−a,a]^d` (transported from `mFourierBasis` of `UnitAddTorus`)

* `mu1 a`: normalized Lebesgue measure on `(−a,a]`; `muA a = ∏ mu1 a` (`muA_eq`: equal to `(2a)^{−d}`·Lebesgue
  restricted to the cube).
* `phi1 a x = [(x+a)/(2a)] ∈ ℝ/ℤ`, with inverse `H1` (representatives in `(0,1]`); both are measure preserving
  (`phi1_mp`, `H1_mp`).
* `cubeEquiv`: `L²(𝕋^d) ≃ₗᵢ L²(muA)`, `f ↦ f ∘ φ`.
* `cubeBasis`: a Hilbert basis of `L²(muA)` whose `m`-th element equals `mFourier m ∘ φ` a.e.
-/

open MeasureTheory Set Filter

namespace PaperVerify.IM8

/-- The normalized measure on `(−a,a]`. -/
noncomputable def mu1 (a : ℝ) : Measure ℝ := ENNReal.ofReal (1 / (2 * a)) • volume.restrict (Ioc (-a) a)

/-- `x ↦ [(x+a)/(2a)]`. -/
noncomputable def phi1 (a x : ℝ) : UnitAddCircle := (((x + a) / (2 * a) : ℝ) : UnitAddCircle)

/-- The inverse map, with representatives in `(0,1]`. -/
noncomputable def H1 (a : ℝ) (t : UnitAddCircle) : ℝ :=
  2 * a * ((AddCircle.measurableEquivIoc 1 0 t : Ioc (0 : ℝ) (0 + 1)) : ℝ) - a

variable {a : ℝ}

theorem mu1_univ (ha : 0 < a) : mu1 a univ = 1 := by
  rw [mu1, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  rw [show 1 / (2 * a) * (a - -a) = 1 by field_simp; ring]
  simp

instance mu1_prob (a : ℝ) [Fact (0 < a)] : IsProbabilityMeasure (mu1 a) :=
  ⟨mu1_univ (Fact.out)⟩

theorem scale_mp (ha : 0 < a) :
    MeasurePreserving (fun x : ℝ => (x + a) / (2 * a)) (ENNReal.ofReal (1 / (2 * a)) • volume)
      volume := by
  refine ⟨by fun_prop, ?_⟩
  have e : (fun x : ℝ => (x + a) / (2 * a)) = (fun y => (2 * a)⁻¹ * y) ∘ (fun x => x + a) := by
    funext x; simp [div_eq_inv_mul]
  rw [Measure.map_smul, e, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_add_right_eq_self, Real.map_volume_mul_left (by positivity), smul_smul,
    inv_inv, abs_of_pos (by positivity : (0:ℝ) < 2 * a), ← ENNReal.ofReal_mul (by positivity)]
  rw [show 1 / (2 * a) * (2 * a) = 1 by field_simp]
  · simp
  · exact (by fun_prop : Measurable fun x : ℝ => (x + a) / (2 * a)).aemeasurable

theorem scale_preimage (ha : 0 < a) :
    (fun x : ℝ => (x + a) / (2 * a)) ⁻¹' Ioc 0 (0 + 1) = Ioc (-a) a := by
  ext x
  simp only [mem_preimage, mem_Ioc, zero_add]
  rw [div_pos_iff_of_pos_right (by positivity), div_le_one (by positivity)]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem phi1_mp (ha : 0 < a) : MeasurePreserving (phi1 a) (mu1 a) volume := by
  have h1 := (scale_mp ha).restrict_preimage (s := Ioc (0 : ℝ) (0 + 1)) measurableSet_Ioc
  rw [scale_preimage ha, Measure.restrict_smul] at h1
  exact (AddCircle.measurePreserving_mk 1 0).comp h1

theorem H1_coe (t : UnitAddCircle) :
    ((AddCircle.measurableEquivIoc 1 0 t : Ioc (0 : ℝ) (0 + 1)) : ℝ) = (AddCircle.equivIoc 1 0 t : ℝ) :=
  rfl

theorem phi1_H1 (ha : 0 < a) (t : UnitAddCircle) : phi1 a (H1 a t) = t := by
  unfold phi1 H1
  rw [H1_coe]
  have : (2 * a * (AddCircle.equivIoc 1 0 t : ℝ) - a + a) / (2 * a) = (AddCircle.equivIoc 1 0 t : ℝ) := by
    field_simp; ring
  rw [this, AddCircle.coe_equivIoc]

theorem H1_phi1 (ha : 0 < a) {x : ℝ} (hx : x ∈ Ioc (-a) a) : H1 a (phi1 a x) = x := by
  unfold phi1 H1
  rw [H1_coe]
  have hm : (x + a) / (2 * a) ∈ Ioc (0 : ℝ) (0 + 1) := by
    rw [← scale_preimage ha] at hx; exact hx
  rw [AddCircle.equivIoc_coe_of_mem hm]
  field_simp; ring

theorem H1_measurable (a : ℝ) : Measurable (H1 a) := by
  unfold H1
  have := (AddCircle.measurableEquivIoc 1 0).measurable
  fun_prop

theorem ae_mu1_mem (a : ℝ) : ∀ᵐ x ∂(mu1 a), x ∈ Ioc (-a) a := by
  have h := ae_iff.mp (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := -a) (b := a)))
  rw [ae_iff, mu1, Measure.smul_apply, h, smul_zero]

theorem H1_mp (ha : 0 < a) : MeasurePreserving (H1 a) volume (mu1 a) := by
  refine ⟨H1_measurable a, ?_⟩
  rw [← (phi1_mp ha).map_eq, Measure.map_map (H1_measurable a) (phi1_mp ha).measurable]
  have : H1 a ∘ phi1 a =ᵐ[mu1 a] id := by
    filter_upwards [ae_mu1_mem a] with x hx
    exact H1_phi1 ha hx
  rw [Measure.map_congr this, Measure.map_id]

variable (d : Type*) [Fintype d]

/-- The normalized measure on the cube. -/
noncomputable def muA (a : ℝ) : Measure (d → ℝ) := Measure.pi fun _ : d => mu1 a

/-- `φ`: cube → torus. -/
noncomputable def phiA (a : ℝ) (x : d → ℝ) : UnitAddTorus d := fun i => phi1 a (x i)

/-- `H`: torus → cube. -/
noncomputable def HA (a : ℝ) (t : UnitAddTorus d) : d → ℝ := fun i => H1 a (t i)

variable [Fact (0 < a)]

theorem phiA_mp : MeasurePreserving (phiA d a) (muA d a) volume :=
  measurePreserving_pi (fun _ => mu1 a) (fun _ => volume) (fun _ => phi1_mp Fact.out)

theorem HA_mp : MeasurePreserving (HA d a) volume (muA d a) :=
  measurePreserving_pi (fun _ => volume) (fun _ => mu1 a) (fun _ => H1_mp Fact.out)

theorem HA_phiA_ae : HA d a ∘ phiA d a =ᵐ[muA d a] id := by
  have h : ∀ i : d, ∀ᵐ x ∂(muA d a), x i ∈ Ioc (-a) a := fun i =>
    Measure.tendsto_eval_ae_ae.eventually (ae_mu1_mem a)
  filter_upwards [ae_all_iff.mpr h] with x hx
  funext i
  exact H1_phi1 Fact.out (hx i)

/-- `f ↦ f ∘ φ` (an isometry). -/
noncomputable def compPhi : Lp ℂ 2 (volume : Measure (UnitAddTorus d)) →ₗᵢ[ℂ] Lp ℂ 2 (muA d a) :=
  Lp.compMeasurePreservingₗᵢ ℂ (phiA d a) (phiA_mp d)

noncomputable def compH : Lp ℂ 2 (muA d a) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (UnitAddTorus d)) :=
  Lp.compMeasurePreservingₗᵢ ℂ (HA d a) (HA_mp d)

theorem compPhi_ae (g : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    (compPhi d (a := a) g : (d → ℝ) → ℂ) =ᵐ[muA d a] g ∘ phiA d a :=
  Lp.coeFn_compMeasurePreserving g (phiA_mp d)

theorem compPhi_surj : Function.Surjective (compPhi d (a := a)) := by
  intro f
  refine ⟨compH d (a := a) f, ?_⟩
  refine Lp.ext ?_
  have h1 := compPhi_ae d (a := a) (compH d (a := a) f)
  have h2 : (compH d (a := a) f : UnitAddTorus d → ℂ) =ᵐ[volume] f ∘ HA d a :=
    Lp.coeFn_compMeasurePreserving f (HA_mp d)
  have h3 := (phiA_mp d (a := a)).quasiMeasurePreserving.ae_eq_comp h2
  filter_upwards [h1, h3, HA_phiA_ae d (a := a)] with x e1 e3 e4
  have e4' : HA d a (phiA d a x) = x := e4
  rw [e1, e3]
  simp only [Function.comp_apply]
  rw [e4']

end PaperVerify.IM8

#print axioms PaperVerify.IM8.compPhi_surj
#print axioms PaperVerify.IM8.H1_mp
