import PaperVerify.IM8CubeBasis
import PaperVerify.IM8Pairing

/-!
# Hilbert basis of antiperiodic exponentials on the cube (second part)

* `muA_eq`: `muA a = (2a)^{−d} · Lebesgue|_{(−a,a]^d}` (the normalized volume of the paper).
* `cubeBasis`: a Hilbert basis of `L²(muA)`; `cubeBasis_ae`: its `m`-th element equals `mFourier m ∘ φ` a.e.
* `unitMul`: multiplication by a measurable function of modulus 1 is an isometric isomorphism of `L²`.
* `twistBasis i0`: multiplying further by `u(x) = exp(iπ(x_{i0}+a)/(2a))` gives a Hilbert basis;
  `twistBasis_ae`: its `m`-th element equals `exp(i Σ_i π(m_i + δ_{i,i0}/2)(x_i + a)/a)` a.e.,
  i.e. the exponentials with the frequencies `(π/a)(m + e₁/2)` of the paper (up to the constant factor
  `e^{iλ_m·a𝟙}` of modulus 1).
-/

open MeasureTheory Set Filter UnitAddTorus

namespace PaperVerify.IM8

variable (d : Type*) [Fintype d] {a : ℝ} [Fact (0 < a)]

instance muA_prob : IsProbabilityMeasure (muA d a) := by unfold muA; infer_instance

theorem muA_eq : muA d a =
    ENNReal.ofReal (1 / (2 * a)) ^ Fintype.card d • volume.restrict (univ.pi fun _ : d => Ioc (-a) a) := by
  unfold muA
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib,
    volume_pi_pi, smul_eq_mul]
  simp only [mu1, Measure.smul_apply, Measure.restrict_apply (hs _), smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- The Haar probability measure on `UnitAddCircle` (as used by `mFourierBasis` in `AddCircleMulti`). -/
theorem volume_eq_haar : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

/-- The measure `∏ haarAddCircle` on the torus. -/
noncomputable abbrev torusM : Measure (UnitAddTorus d) :=
  Measure.pi fun _ : d => (AddCircle.haarAddCircle : Measure UnitAddCircle)

theorem phiA_mp' : MeasurePreserving (phiA d a) (muA d a) (torusM d) :=
  measurePreserving_pi (fun _ => mu1 a) (fun _ => AddCircle.haarAddCircle)
    (fun _ => volume_eq_haar ▸ phi1_mp Fact.out)

theorem HA_mp' : MeasurePreserving (HA d a) (torusM d) (muA d a) :=
  measurePreserving_pi (fun _ => AddCircle.haarAddCircle) (fun _ => mu1 a)
    (fun _ => volume_eq_haar ▸ H1_mp Fact.out)

/-- `f ↦ f ∘ φ`. -/
noncomputable def compPhi' : Lp ℂ 2 (torusM d) →ₗᵢ[ℂ] Lp ℂ 2 (muA d a) :=
  Lp.compMeasurePreservingₗᵢ ℂ (phiA d a) (phiA_mp' d)

noncomputable def compH' : Lp ℂ 2 (muA d a) →ₗᵢ[ℂ] Lp ℂ 2 (torusM d) :=
  Lp.compMeasurePreservingₗᵢ ℂ (HA d a) (HA_mp' d)

theorem compPhi'_ae (g : Lp ℂ 2 (torusM d)) :
    (compPhi' d (a := a) g : (d → ℝ) → ℂ) =ᵐ[muA d a] g ∘ phiA d a :=
  Lp.coeFn_compMeasurePreserving g (phiA_mp' d)

theorem compPhi'_surj : Function.Surjective (compPhi' d (a := a)) := by
  intro f
  refine ⟨compH' d (a := a) f, ?_⟩
  refine Lp.ext ?_
  have h1 := compPhi'_ae d (a := a) (compH' d (a := a) f)
  have h2 : (compH' d (a := a) f : UnitAddTorus d → ℂ) =ᵐ[torusM d] f ∘ HA d a :=
    Lp.coeFn_compMeasurePreserving f (HA_mp' d)
  have h3 := (phiA_mp' d (a := a)).quasiMeasurePreserving.ae_eq_comp h2
  filter_upwards [h1, h3, HA_phiA_ae d (a := a)] with x e1 e3 e4
  have e4' : HA d a (phiA d a x) = x := e4
  rw [e1, e3]
  simp only [Function.comp_apply]
  rw [e4']

/-- `L²(𝕋^d) ≃ₗᵢ L²(muA)`. -/
noncomputable def cubeEquiv : Lp ℂ 2 (torusM d) ≃ₗᵢ[ℂ] Lp ℂ 2 (muA d a) :=
  LinearIsometryEquiv.ofSurjective (compPhi' d (a := a)) (compPhi'_surj d (a := a))

/-- Hilbert basis on the cube (periodic exponentials). -/
noncomputable def cubeBasis : HilbertBasis (d → ℤ) ℂ (Lp ℂ 2 (muA d a)) :=
  HilbertBasis.ofRepr ((cubeEquiv d (a := a)).symm.trans (mFourierBasis (d := d)).repr)

theorem cubeBasis_apply (m : d → ℤ) :
    cubeBasis d (a := a) m = cubeEquiv d (a := a) (mFourierBasis m) := by
  apply (cubeBasis d (a := a)).repr.injective
  rw [HilbertBasis.repr_self]
  have : (cubeBasis d (a := a)).repr =
      (cubeEquiv d (a := a)).symm.trans (mFourierBasis (d := d)).repr := rfl
  rw [this, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
    HilbertBasis.repr_self]

theorem cubeBasis_ae (m : d → ℤ) :
    (cubeBasis d (a := a) m : (d → ℝ) → ℂ) =ᵐ[muA d a] fun x => mFourier m (phiA d a x) := by
  rw [cubeBasis_apply, show (mFourierBasis m : Lp ℂ 2 (torusM d)) = mFourierLp 2 m from
    congrFun coe_mFourierBasis m]
  have h1 := compPhi'_ae d (a := a) (mFourierLp 2 m)
  have h2 := (phiA_mp' d (a := a)).quasiMeasurePreserving.ae_eq_comp
    (coeFn_mFourierLp (d := d) 2 m)
  filter_upwards [h1, h2] with x e1 e2
  rw [show (cubeEquiv d (a := a) (mFourierLp 2 m) : (d → ℝ) → ℂ) x =
    (compPhi' d (a := a) (mFourierLp 2 m) : (d → ℝ) → ℂ) x from rfl, e1]
  exact e2

section Unit

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]

/-- Multiplication by `u` (`|u| = 1`). -/
noncomputable def mulU {u : α → ℂ} (hu : Measurable u) (h1 : ∀ x, ‖u x‖ = 1) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  mulOp μ hu.stronglyMeasurable (C := 1) (fun x => (h1 x).le)

theorem mulU_ae {u : α → ℂ} (hu : Measurable u) (h1 : ∀ x, ‖u x‖ = 1) (f : Lp ℂ 2 μ) :
    (mulU μ hu h1 f : α → ℂ) =ᵐ[μ] fun x => u x * f x :=
  mulOp_ae μ _ _ f

theorem mulU_norm {u : α → ℂ} (hu : Measurable u) (h1 : ∀ x, ‖u x‖ = 1) (f : Lp ℂ 2 μ) :
    ‖mulU μ hu h1 f‖ = ‖f‖ := by
  have h : ∀ᵐ x ∂μ, ‖(mulU μ hu h1 f : α → ℂ) x‖ = ‖(f : α → ℂ) x‖ := by
    filter_upwards [mulU_ae μ hu h1 f] with x hx
    rw [hx, norm_mul, h1, one_mul]
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) h]

theorem conj_unit {u : α → ℂ} (h1 : ∀ x, ‖u x‖ = 1) (x : α) : ‖(starRingEnd ℂ) (u x)‖ = 1 := by
  rw [RCLike.norm_conj, h1]

theorem mulU_surj {u : α → ℂ} (hu : Measurable u) (h1 : ∀ x, ‖u x‖ = 1) :
    Function.Surjective (mulU μ hu h1) := by
  intro f
  have hc : Measurable fun x => (starRingEnd ℂ) (u x) := Complex.continuous_conj.measurable.comp hu
  refine ⟨mulU μ hc (conj_unit h1) f, ?_⟩
  refine Lp.ext ?_
  filter_upwards [mulU_ae μ hu h1 (mulU μ hc (conj_unit h1) f),
    mulU_ae μ hc (conj_unit h1) f] with x e1 e2
  rw [e1, e2, ← mul_assoc, mul_comm (u x), Complex.conj_mul', h1]
  simp

/-- The isometric isomorphism given by multiplication by a unimodular function. -/
noncomputable def unitMul {u : α → ℂ} (hu : Measurable u) (h1 : ∀ x, ‖u x‖ = 1) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (mulU μ hu h1).toLinearMap, norm_map' := mulU_norm μ hu h1 }
    (mulU_surj μ hu h1)

end Unit

/-- The twist factor `u(x) = exp(iπ(x_{i0}+a)/(2a))`. -/
noncomputable def twistU (a : ℝ) {d : Type*} (i0 : d) (x : d → ℝ) : ℂ :=
  Complex.exp (((Real.pi * ((x i0 + a) / (2 * a)) : ℝ) : ℂ) * Complex.I)

theorem twistU_meas {d : Type*} (i0 : d) : Measurable (twistU a i0) := by
  unfold twistU; fun_prop

theorem twistU_norm {d : Type*} (i0 : d) (x : d → ℝ) : ‖twistU a i0 x‖ = 1 := by
  unfold twistU
  exact Complex.norm_exp_ofReal_mul_I _

/-- **Hilbert basis of antiperiodic exponentials**. -/
noncomputable def twistBasis (i0 : d) : HilbertBasis (d → ℤ) ℂ (Lp ℂ 2 (muA d a)) :=
  HilbertBasis.ofRepr ((unitMul (muA d a) (twistU_meas (a := a) i0) (twistU_norm (a := a) i0)).symm.trans
    (cubeBasis d (a := a)).repr)

theorem twist_exp (i0 : d) (m : d → ℤ) (x : d → ℝ) :
    twistU a i0 x * mFourier m (phiA d a x) =
      Complex.exp (Complex.I * ((Real.pi * ((x i0 + a) / (2 * a)) +
        ∑ i, Real.pi * (m i : ℝ) * (x i + a) / a : ℝ) : ℂ)) := by
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : 0 < a).ne'
  simp only [mFourier, ContinuousMap.coe_mk, phiA, phi1, AddCircle.fourier_coe_apply, twistU]
  rw [← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  rw [Complex.ofReal_add, Complex.ofReal_sum, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    field_simp

theorem twistBasis_ae (i0 : d) (m : d → ℤ) :
    (twistBasis d (a := a) i0 m : (d → ℝ) → ℂ) =ᵐ[muA d a] fun x =>
      Complex.exp (Complex.I * ((Real.pi * ((x i0 + a) / (2 * a)) +
        ∑ i, Real.pi * (m i : ℝ) * (x i + a) / a : ℝ) : ℂ)) := by
  have happ : twistBasis d (a := a) i0 m =
      unitMul (muA d a) (twistU_meas (a := a) i0) (twistU_norm (a := a) i0) (cubeBasis d (a := a) m) := by
    apply (twistBasis d (a := a) i0).repr.injective
    rw [HilbertBasis.repr_self]
    have : (twistBasis d (a := a) i0).repr =
        (unitMul (muA d a) (twistU_meas (a := a) i0) (twistU_norm (a := a) i0)).symm.trans
          (cubeBasis d (a := a)).repr := rfl
    rw [this, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
      HilbertBasis.repr_self]
  rw [happ]
  have h1 := mulU_ae (muA d a) (twistU_meas (a := a) i0) (twistU_norm (a := a) i0) (cubeBasis d (a := a) m)
  filter_upwards [h1, cubeBasis_ae d (a := a) m] with x e1 e2
  rw [show (unitMul (muA d a) (twistU_meas (a := a) i0) (twistU_norm (a := a) i0) (cubeBasis d (a := a) m) :
      (d → ℝ) → ℂ) x = (mulU (muA d a) (twistU_meas (a := a) i0) (twistU_norm (a := a) i0)
      (cubeBasis d (a := a) m) : (d → ℝ) → ℂ) x from rfl, e1, e2]
  exact twist_exp d (a := a) i0 m x

end PaperVerify.IM8

#print axioms PaperVerify.IM8.twistBasis_ae
#print axioms PaperVerify.IM8.muA_eq
