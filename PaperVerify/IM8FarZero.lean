import PaperVerify.IM8SphereExp
import PaperVerify.IM8IntOp5
import PaperVerify.IM3Split

/-!
# Input (b), first half: vanishing far field and Rellich's lemma

`g ∈ L²(ℝ³)` supported in `B_R`, `U(x) = ∫Φ(x,z)g(z)dz`, `k > 0`, `g = qU` a.e., `q` real-valued.
* `energy_real`: `∫U ḡ` is real; `im_kernel`: `Φ − Φ̄ = (ik/8π²)∫_{S²}e^{−ikη·(x−z)}dσ` (`x ≠ z`);
* **`far_zero`**: `∫e^{ikη·z}g(z)dz = 0` (`η ∈ S²`). This replaces the paper's use of Green's formula on a large
  ball (zero imaginary flux) and passage to infinity;
* **`rellich_zero`**: vanishing far field ⇒ `U(x) = 0` (`|x| > R`). This is [CK, Lemma 2.12] in the present case,
  proved from `IM3.layer_formula` (translation formula on the sphere) and `IM3.SH_dense` (density of the spherical
  harmonics), so it is not an external input.
-/

open MeasureTheory Metric Set Filter
open PaperVerify.PDE
open scoped Real RealInnerProductSpace ComplexConjugate

namespace PaperVerify.IM8

theorem PhiK_eq_Phi (k : ℝ) (x z : E3) : PhiK k (x, z) = Phi k (x - z) := by
  simp only [PhiK, Phi, Complex.exp_ofReal_mul_I]
  push_cast; ring

variable {k R : ℝ} {g h U : E3 → ℂ}

theorem Phi_memLp (k R : ℝ) :
    MemLp (PhiK k) 2 ((volume.restrict (ball (0 : E3) R)).prod (volume.restrict (ball (0 : E3) R))) := by
  have h := PhiK_L2_fin k (measurableSet_ball (x := (0 : E3)) (ε := R)) (R := R) subset_rfl
  rw [memLp_iff_eLpNorm_of_pos (by norm_num), eLpNorm_two _ _ (PhiK_measurable k).aestronglyMeasurable]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) h

theorem tensor_memLp {μ : Measure E3} [SFinite μ] (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    MemLp (fun p : E3 × E3 => g p.2 * h p.1) 2 (μ.prod μ) := by
  have hm : AEStronglyMeasurable (fun p : E3 × E3 => g p.2 * h p.1) (μ.prod μ) :=
    (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (hh.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  have h1 := (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
  have h2 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  refine (h1.mul_prod h2).congr (Eventually.of_forall fun p => ?_)
  simp only [norm_mul, mul_pow]; ring

/-- The bilinear integrand is integrable. -/
theorem pair_int (k : ℝ) (hg : MemLp g 2) (hh : MemLp h 2) (hgs : ∀ z, z ∉ ball (0 : E3) R → g z = 0)
    (hhs : ∀ z, z ∉ ball (0 : E3) R → h z = 0) :
    Integrable (fun p : E3 × E3 => PhiK k p * (g p.2 * h p.1)) (volume.prod volume) := by
  have h1 : Integrable (fun p : E3 × E3 => PhiK k p * (g p.2 * h p.1))
      ((volume.restrict (ball (0 : E3) R)).prod (volume.restrict (ball (0 : E3) R))) :=
    (Phi_memLp k R).integrable_mul (tensor_memLp (hg.restrict _) (hh.restrict _))
  rw [Measure.prod_restrict] at h1
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp h1
  intro p hp
  rw [Function.mem_support] at hp
  refine ⟨?_, ?_⟩
  · by_contra hc; exact hp (by rw [hhs p.1 hc]; ring)
  · by_contra hc; exact hp (by rw [hgs p.2 hc]; ring)

theorem pair_eq (k : ℝ) (hg : MemLp g 2) (hh : MemLp h 2) (hgs : ∀ z, z ∉ ball (0 : E3) R → g z = 0)
    (hhs : ∀ z, z ∉ ball (0 : E3) R → h z = 0) (hU : ∀ x, U x = ∫ z, PhiK k (x, z) * g z) :
    ∫ p : E3 × E3, PhiK k p * (g p.2 * h p.1) ∂(volume.prod volume) = ∫ x, U x * h x := by
  rw [integral_prod _ (pair_int k hg hh hgs hhs)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show ∫ z, PhiK k (x, z) * (g z * h x) = U x * h x
  rw [hU, ← integral_mul_const]
  congr 1; funext z; ring

theorem conj_memLp (hg : MemLp g 2) : MemLp (fun x => conj (g x)) 2 :=
  hg.of_le (Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (Eventually.of_forall fun x => by simp)

theorem energy_real {q : E3 → ℝ} (hqU : ∀ᵐ x, g x = (q x : ℂ) * U x) :
    conj (∫ x, U x * conj (g x)) = ∫ x, U x * conj (g x) := by
  rw [← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [hqU] with x hx
  rw [hx]; simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]; ring

theorem diff_zero {q : E3 → ℝ} (hg : MemLp g 2) (hgs : ∀ z, z ∉ ball (0 : E3) R → g z = 0)
    (hU : ∀ x, U x = ∫ z, PhiK k (x, z) * g z) (hqU : ∀ᵐ x, g x = (q x : ℂ) * U x) :
    ∫ p : E3 × E3, (PhiK k p - conj (PhiK k p)) * (g p.2 * conj (g p.1)) ∂(volume.prod volume) = 0 := by
  have hc := conj_memLp hg
  have hcs : ∀ z, z ∉ ball (0 : E3) R → conj (g z) = 0 := fun z hz => by rw [hgs z hz, map_zero]
  have hi := pair_int k hg hc hgs hcs
  have hsw : ∀ p : E3 × E3, conj (PhiK k p) * (g p.2 * conj (g p.1)) =
      conj (PhiK k p.swap * (g p.swap.2 * conj (g p.swap.1))) := fun p => by
    have : PhiK k p.swap = PhiK k p := by simp only [PhiK, Prod.fst_swap, Prod.snd_swap, norm_sub_rev]
    rw [this]; simp only [map_mul, Complex.conj_conj, Prod.fst_swap, Prod.snd_swap]; ring
  have hi2 : Integrable (fun p : E3 × E3 => conj (PhiK k p) * (g p.2 * conj (g p.1)))
      (volume.prod volume) := by
    simp_rw [hsw]
    exact (LinearIsometryEquiv.integrable_comp_iff Complex.conjLIE).mpr hi.swap
  have e : ∀ p : E3 × E3, (PhiK k p - conj (PhiK k p)) * (g p.2 * conj (g p.1)) =
      PhiK k p * (g p.2 * conj (g p.1)) - conj (PhiK k p) * (g p.2 * conj (g p.1)) := fun p => by ring
  simp_rw [e]
  rw [integral_sub hi hi2]
  simp_rw [hsw]
  rw [integral_conj, integral_prod_swap (f := fun p : E3 × E3 => PhiK k p * (g p.2 * conj (g p.1))),
    pair_eq k hg hc hgs hcs hU, energy_real hqU, sub_self]

/-- Plane wave phase. -/
noncomputable def pw (k : ℝ) (η z : E3) : ℂ := Complex.exp (-(Complex.I * ((k * ⟪η, z⟫ : ℝ) : ℂ)))

theorem pw_norm (k : ℝ) (η z : E3) : ‖pw k η z‖ = 1 := by
  unfold pw
  rw [show -(Complex.I * ((k * ⟪η, z⟫ : ℝ) : ℂ)) = ((-(k * ⟪η, z⟫) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

theorem pw_cont {X : Type*} [TopologicalSpace X] (k : ℝ) {a b : X → E3} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun x => pw k (a x) (b x) := by
  have h1 : Continuous fun x => ((k * ⟪a x, b x⟫ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.mul (ha.inner hb))
  exact Complex.continuous_exp.comp (continuous_const.mul h1).neg

/-- `e^{ikη·z}`. -/
noncomputable def pwb (k : ℝ) (η z : E3) : ℂ := conj (pw k η z)

theorem pwb_norm (k : ℝ) (η z : E3) : ‖pwb k η z‖ = 1 := by
  unfold pwb; rw [RCLike.norm_conj, pw_norm]

theorem pwb_cont {X : Type*} [TopologicalSpace X] (k : ℝ) {a b : X → E3} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun x => pwb k (a x) (b x) :=
  Complex.continuous_conj.comp (pw_cont k ha hb)

theorem pw_sub (k : ℝ) (η x z : E3) : pw k η (x - z) = conj (pwb k η x) * pwb k η z := by
  unfold pwb
  rw [Complex.conj_conj]
  unfold pw
  rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
  rw [inner_sub_right]
  simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring

theorem pwb_neg (k : ℝ) (η z : E3) : pw k η z = pwb k (-η) z := by
  unfold pwb pw
  rw [← Complex.exp_conj]; congr 1
  rw [inner_neg_left]
  simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring

theorem im_kernel (k : ℝ) {x z : E3} (hxz : x ≠ z) :
    PhiK k (x, z) - conj (PhiK k (x, z)) =
      (((k / (8 * π ^ 2) : ℝ) : ℂ) * Complex.I) * ∫ η : S2, pw k η (x - z) ∂sigma2 := by
  have hr : ‖x - z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxz)
  have hS := sphere_exp' k (x - z)
  unfold pw; rw [hS, PhiK_eq_Phi]
  simp only [Phi, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hs : k * Real.sinc (k * ‖x - z‖) = Real.sin (k * ‖x - z‖) / ‖x - z‖ := by
    by_cases hk : k = 0
    · subst hk; simp
    · rw [Real.sinc_of_ne_zero (mul_ne_zero hk hr)]; field_simp
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs' : (k : ℂ) * (Real.sinc (k * ‖x - z‖) : ℂ) =
      (Real.sin (k * ‖x - z‖) : ℂ) * (‖x - z‖ : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hs, div_eq_mul_inv]
  have e : (((k / (8 * π ^ 2) : ℝ) : ℂ) * Complex.I) * ((4 * π * Real.sinc (k * ‖x - z‖) : ℝ) : ℂ) =
      ((2 * π : ℂ))⁻¹ * Complex.I * ((k : ℂ) * (Real.sinc (k * ‖x - z‖) : ℂ)) := by
    push_cast; field_simp; ring
  rw [e, hs']
  push_cast; field_simp; ring

/-- The far field integral `∫e^{ikη·z}g(z)dz`. -/
noncomputable def farG (k : ℝ) (g : E3 → ℂ) (η : E3) : ℂ := ∫ z, pwb k η z * g z

theorem g_int (hg : MemLp g 2) (hgs : ∀ z, z ∉ ball (0 : E3) R → g z = 0) : Integrable g := by
  haveI : IsFiniteMeasure ((volume : Measure E3).restrict (ball 0 R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have h := (hg.restrict (ball (0 : E3) R)).integrable (by norm_num)
  refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).mp h
  by_contra hc; exact hz (hgs z hc)

theorem farG_cont (hgi : Integrable g) : Continuous fun η : S2 => farG k g η := by
  unfold farG
  refine continuous_of_dominated (bound := fun z => ‖g z‖) (fun η => ?_) (fun η => ?_) hgi.norm ?_
  · exact (pwb_cont k continuous_const continuous_id).aestronglyMeasurable.mul hgi.aestronglyMeasurable
  · exact Eventually.of_forall fun z => by rw [norm_mul, pwb_norm, one_mul]
  · exact Eventually.of_forall fun z =>
      (pwb_cont k continuous_subtype_val continuous_const).mul continuous_const

theorem ae_ne_prod : ∀ᵐ p : E3 × E3 ∂(volume.prod volume), p.1 ≠ p.2 := by
  have hm : MeasurableSet {p : E3 × E3 | p.1 = p.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have h0 : (volume.prod volume : Measure (E3 × E3)) {p : E3 × E3 | p.1 = p.2} = 0 := by
    rw [Measure.measure_prod_null hm]
    refine Eventually.of_forall fun x => ?_
    have h1 : Prod.mk x ⁻¹' {p : E3 × E3 | p.1 = p.2} = {x} := by ext z; simp [eq_comm]
    show volume (Prod.mk x ⁻¹' {p : E3 × E3 | p.1 = p.2}) = 0
    rw [h1]; exact measure_singleton x
  exact measure_eq_zero_iff_ae_notMem.mp h0

theorem conj_int {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ} (hf : Integrable f μ) :
    Integrable (fun x => conj (f x)) μ :=
  hf.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => by simp)

/-- Double tensor. -/
noncomputable def gg (g : E3 → ℂ) (p : E3 × E3) : ℂ := g p.2 * conj (g p.1)

theorem gg_int (hgi : Integrable g) : Integrable (gg g) (volume.prod volume) := by
  have h : Integrable (fun p : E3 × E3 => conj (g p.1) * g p.2) (volume.prod volume) :=
    (conj_int hgi).mul_prod hgi
  refine h.congr (Eventually.of_forall fun p => ?_)
  show conj (g p.1) * g p.2 = g p.2 * conj (g p.1)
  ring

theorem triple_int (hgi : Integrable g) (k : ℝ) :
    Integrable (fun w : (E3 × E3) × S2 => pw k w.2 (w.1.1 - w.1.2) * gg g w.1)
      ((volume.prod volume).prod sigma2) := by
  have h1 : Integrable (fun w : (E3 × E3) × S2 => gg g w.1) ((volume.prod volume).prod sigma2) :=
    (gg_int hgi).comp_fst sigma2
  have hc : Continuous fun w : (E3 × E3) × S2 => pw k w.2 (w.1.1 - w.1.2) :=
    pw_cont k (continuous_subtype_val.comp continuous_snd)
      ((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst))
  refine h1.norm.mono' (hc.aestronglyMeasurable.mul h1.aestronglyMeasurable)
    (Eventually.of_forall fun w => ?_)
  rw [norm_mul, pw_norm, one_mul]

theorem inner_sq (hgi : Integrable g) (k : ℝ) (η : S2) :
    ∫ p : E3 × E3, pw k η (p.1 - p.2) * gg g p ∂(volume.prod volume) =
      ((‖farG k g η‖ ^ 2 : ℝ) : ℂ) := by
  have e : (fun p : E3 × E3 => pw k η (p.1 - p.2) * gg g p) = fun p : E3 × E3 =>
      conj (pwb k η p.1 * g p.1) * (pwb k η p.2 * g p.2) := by
    funext p; rw [pw_sub, gg, map_mul]; ring
  rw [e, integral_prod_mul (fun x => conj (pwb k η x * g x)) (fun z => pwb k η z * g z), integral_conj]
  show conj (farG k g η) * farG k g η = _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem triple_zero {q : E3 → ℝ} (hk : 0 < k) (hg : MemLp g 2)
    (hgs : ∀ z, z ∉ ball (0 : E3) R → g z = 0)
    (hU : ∀ x, U x = ∫ z, PhiK k (x, z) * g z) (hqU : ∀ᵐ x, g x = (q x : ℂ) * U x) :
    ∫ p : E3 × E3, ∫ η : S2, pw k η (p.1 - p.2) * gg g p ∂sigma2 ∂(volume.prod volume) = 0 := by
  have hc : ((k / (8 * π ^ 2) : ℝ) : ℂ) * Complex.I ≠ 0 := by
    refine mul_ne_zero ?_ Complex.I_ne_zero
    have : (0 : ℝ) < k / (8 * π ^ 2) := by positivity
    exact_mod_cast this.ne'
  have h1 := diff_zero (k := k) hg hgs hU hqU
  have h2 : ∫ p : E3 × E3, (PhiK k p - conj (PhiK k p)) * (g p.2 * conj (g p.1)) ∂(volume.prod volume) =
      (((k / (8 * π ^ 2) : ℝ) : ℂ) * Complex.I) *
        ∫ p : E3 × E3, ∫ η : S2, pw k η (p.1 - p.2) * gg g p ∂sigma2 ∂(volume.prod volume) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_prod] with p hp
    have h3 : PhiK k p - conj (PhiK k p) = _ := im_kernel k hp
    rw [h3, integral_mul_const]
    show _ * gg g p = _
    ring
  rw [h2] at h1
  exact (mul_eq_zero.mp h1).resolve_left hc

/-- **The far field is zero**. -/
theorem far_zero {q : E3 → ℝ} (hk : 0 < k) (hg : MemLp g 2)
    (hgs : ∀ z, z ∉ ball (0 : E3) R → g z = 0)
    (hU : ∀ x, U x = ∫ z, PhiK k (x, z) * g z) (hqU : ∀ᵐ x, g x = (q x : ℂ) * U x) (η : S2) :
    farG k g η = 0 := by
  have hgi := g_int hg hgs
  have h2 := triple_zero hk hg hgs hU hqU
  rw [integral_integral_swap (triple_int hgi k)] at h2
  simp_rw [inner_sq hgi k] at h2
  have h3 : ((∫ η : S2, ‖farG k g η‖ ^ 2 ∂sigma2 : ℝ) : ℂ) = 0 := by
    rw [← integral_complex_ofReal]; exact h2
  have h4 : ∫ η : S2, ‖farG k g η‖ ^ 2 ∂sigma2 = 0 := by exact_mod_cast h3
  have hcont : Continuous fun η : S2 => ‖farG k g η‖ ^ 2 := (farG_cont hgi).norm.pow 2
  haveI : Measure.IsOpenPosMeasure sigma2 := by unfold sigma2; infer_instance
  have h5 := (integral_eq_zero_iff_of_nonneg (fun η => sq_nonneg _) (integrable_S2c hcont)).mp h4
  have h6 := (Continuous.ae_eq_iff_eq sigma2 hcont continuous_const).mp h5
  have h7 : ‖farG k g η‖ ^ 2 = 0 := congrFun h6 η
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h7)

/-! ## Rellich -/

theorem far_kernel_bound {r : ℝ} (hr : R < r) (k : ℝ) (η : S2) {z : E3} (hz : z ∈ ball (0 : E3) R) :
    ‖PhiK k (r • (η : E3), z)‖ ≤ (r - R)⁻¹ := by
  have hzR : ‖z‖ < R := mem_ball_zero_iff.mp hz
  have hr0 : 0 < r := (norm_nonneg z).trans_lt (hzR.trans hr)
  have h1 : r - R ≤ ‖r • (η : E3) - z‖ := by
    have h2 := norm_sub_norm_le (r • (η : E3)) z
    rw [norm_smul, mem_sphere_zero_iff_norm.mp η.2, mul_one, Real.norm_eq_abs, abs_of_pos hr0] at h2
    linarith
  refine (norm_PhiK_le k _).trans ?_
  rw [Real.rpow_neg_one]
  exact inv_anti₀ (by linarith) h1

theorem U_sphere_cont {r : ℝ} (hr : R < r) (hgi : Integrable g)
    (hgs : ∀ z, z ∉ ball (0 : E3) R → g z = 0) (hU : ∀ x, U x = ∫ z, PhiK k (x, z) * g z) :
    Continuous fun η : S2 => U (r • (η : E3)) := by
  simp_rw [hU]
  refine continuous_of_dominated (bound := fun z => (r - R)⁻¹ * ‖g z‖) (fun η => ?_) (fun η => ?_)
    (hgi.norm.const_mul _) ?_
  · exact ((PhiK_measurable k).measurable.comp measurable_prodMk_left).aestronglyMeasurable.mul hgi.1
  · refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ ball (0 : E3) R
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (far_kernel_bound hr k η hz) (norm_nonneg _)
    · rw [hgs z hz]; simp
  · refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ ball (0 : E3) R
    · have hzR : ‖z‖ < R := mem_ball_zero_iff.mp hz
      have hr0 : 0 < r := (norm_nonneg z).trans_lt (hzR.trans hr)
      have hne : ∀ η : S2, ((4 * Real.pi * ‖r • (η : E3) - z‖ : ℝ) : ℂ) ≠ 0 := fun η => by
        have h2 := norm_sub_norm_le (r • (η : E3)) z
        rw [norm_smul, mem_sphere_zero_iff_norm.mp η.2, mul_one, Real.norm_eq_abs, abs_of_pos hr0] at h2
        have : 0 < ‖r • (η : E3) - z‖ := by linarith
        exact_mod_cast (by positivity : (0 : ℝ) < 4 * Real.pi * ‖r • (η : E3) - z‖).ne'
      have hc : Continuous fun η : S2 => ‖r • (η : E3) - z‖ :=
        ((continuous_subtype_val.const_smul r).sub continuous_const).norm
      unfold PhiK
      refine (Continuous.div ?_ ?_ hne).mul continuous_const
      · fun_prop
      · fun_prop
    · simp only [hgs z hz, mul_zero]; exact continuous_const

/-- A bounded continuous factor times `g` is integrable on `S² × ℝ³`. -/
theorem prod_int {A : S2 × E3 → ℂ} {Y : S2 → ℂ} {C B : ℝ} (hgi : Integrable g)
    (hA : AEStronglyMeasurable A (sigma2.prod volume)) (hY : Continuous Y) (hC : 0 ≤ C)
    (hAb : ∀ w, g w.2 ≠ 0 → ‖A w‖ ≤ C) (hB : ∀ η, ‖Y η‖ ≤ B) :
    Integrable (fun w : S2 × E3 => A w * g w.2 * Y w.1) (sigma2.prod volume) := by
  have h1 : Integrable (fun w : S2 × E3 => g w.2) (sigma2.prod volume) := hgi.comp_snd sigma2
  refine (h1.norm.const_mul (C * B)).mono' ((hA.mul h1.aestronglyMeasurable).mul
    (hY.comp continuous_fst).aestronglyMeasurable) (Eventually.of_forall fun w => ?_)
  by_cases hw : g w.2 = 0
  · rw [hw]; simp
  · rw [norm_mul, norm_mul]
    calc _ ≤ C * ‖g w.2‖ * B :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hAb w hw) (norm_nonneg _)) (hB w.1) (norm_nonneg _)
            (mul_nonneg hC (norm_nonneg _))
      _ = _ := by ring

theorem layer_col {r : ℝ} (hk : 0 < k) {l : ℕ} {p : E3 → ℝ} (hp : IM3.SH l p) {z : E3}
    (hzr : ‖z‖ < r) (gz : ℂ) :
    ∫ η : S2, PhiK k (r • (η : E3), z) * gz * (IM3.res p η : ℂ) ∂sigma2 =
      (Complex.I ^ (l + 1) * k * IM3.hl l (k * r)) * ((((4 * π)⁻¹ : ℝ) : ℂ) *
        ∫ η : S2, pw k η z * gz * (IM3.res p η : ℂ) ∂sigma2) := by
  have h := IM3.layer_formula hk l hp hzr
  unfold IM3.aI at h
  have a1 : ∫ η : S2, PhiK k (r • (η : E3), z) * gz * (IM3.res p η : ℂ) ∂sigma2 =
      gz * ∫ η : S2, Phi k (r • (η : E3) - z) * (IM3.res p η : ℂ) ∂sigma2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    show PhiK k (r • (η : E3), z) * gz * _ = gz * (_ * _)
    rw [PhiK_eq_Phi]; ring
  have a2 : ∫ η : S2, IM3.pwv k η z * (IM3.res p η : ℂ) ∂sigma2 =
      (((4 * π)⁻¹ : ℝ) : ℂ) * ∫ η : S2, pw k η z * (IM3.res p η : ℂ) ∂sigma2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    show IM3.pwv k η z * _ = _ * (pw k η z * _)
    unfold IM3.pwv pw; ring
  have a3 : ∫ η : S2, pw k η z * gz * (IM3.res p η : ℂ) ∂sigma2 =
      gz * ∫ η : S2, pw k η z * (IM3.res p η : ℂ) ∂sigma2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    show pw k η z * gz * _ = gz * (pw k η z * _)
    ring
  rw [a1, h, a2, a3]; ring

/-- The projection onto every spherical harmonic is zero. -/
theorem proj_zero {r : ℝ} (hr : R < r) (hk : 0 < k) (hgi : Integrable g)
    (hgs : ∀ z, z ∉ ball (0 : E3) R → g z = 0) (hU : ∀ x, U x = ∫ z, PhiK k (x, z) * g z)
    (hfar : ∀ η : S2, farG k g η = 0) {l : ℕ} {p : E3 → ℝ} (hp : IM3.SH l p) :
    ∫ η : S2, U (r • (η : E3)) * (IM3.res p η : ℂ) ∂sigma2 = 0 := by
  have hpc : Continuous (IM3.res p) := hp.1.1.continuous.comp continuous_subtype_val
  have hY : Continuous fun η : S2 => (IM3.res p η : ℂ) := Complex.continuous_ofReal.comp hpc
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hY.continuousOn
  have hB' : ∀ η, ‖(IM3.res p η : ℂ)‖ ≤ B := fun η => hB η (mem_univ η)
  have hmem : ∀ z, g z ≠ 0 → z ∈ ball (0 : E3) R := fun z hz => by
    by_contra hc; exact hz (hgs z hc)
  have hm1 : AEStronglyMeasurable (fun w : S2 × E3 => PhiK k (r • (w.1 : E3), w.2))
      (sigma2.prod volume) := by
    have hc : Continuous fun w : S2 × E3 => (r • (w.1 : E3), w.2) :=
      ((continuous_subtype_val.comp continuous_fst).const_smul r).prodMk continuous_snd
    exact ((PhiK_measurable k).measurable.comp hc.measurable).aestronglyMeasurable
  have hint := prod_int (A := fun w : S2 × E3 => PhiK k (r • (w.1 : E3), w.2)) hgi hm1 hY
    (inv_nonneg.mpr (by linarith : 0 ≤ r - R))
    (fun w hw => far_kernel_bound hr k w.1 (hmem w.2 hw)) hB'
  have hint2 := prod_int (A := fun w : S2 × E3 => pw k w.1 w.2) hgi
    (pw_cont k (continuous_subtype_val.comp continuous_fst) continuous_snd).aestronglyMeasurable hY
    zero_le_one (fun w _ => (pw_norm k w.1 w.2).le) hB'
  have e1 : ∫ η : S2, U (r • (η : E3)) * (IM3.res p η : ℂ) ∂sigma2 =
      ∫ η : S2, (∫ z, PhiK k (r • (η : E3), z) * g z * (IM3.res p η : ℂ)) ∂sigma2 := by
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    show U (r • (η : E3)) * (IM3.res p η : ℂ) = ∫ z, PhiK k (r • (η : E3), z) * g z * (IM3.res p η : ℂ)
    rw [hU]; exact (integral_mul_const _ _).symm
  have e2 : ∀ z, ∫ η : S2, PhiK k (r • (η : E3), z) * g z * (IM3.res p η : ℂ) ∂sigma2 =
      (Complex.I ^ (l + 1) * k * IM3.hl l (k * r)) * ((((4 * π)⁻¹ : ℝ) : ℂ) *
        ∫ η : S2, pw k η z * g z * (IM3.res p η : ℂ) ∂sigma2) := by
    intro z
    by_cases hz : g z = 0
    · simp [hz]
    · exact layer_col hk hp ((mem_ball_zero_iff.mp (hmem z hz)).trans hr) (g z)
  have e3 : ∫ z, ∫ η : S2, pw k η z * g z * (IM3.res p η : ℂ) ∂sigma2 = 0 := by
    rw [← integral_integral_swap hint2]
    have h0 : ∀ η : S2, ∫ z, pw k η z * g z * (IM3.res p η : ℂ) = 0 := by
      intro η
      have h2 : ∫ z, pw k η z * g z = farG k g (sphRot (LinearIsometryEquiv.neg ℝ) η : S2) := by
        unfold farG
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        show pw k η z * g z = pwb k _ z * g z
        rw [pwb_neg, sphRot_val]; rfl
      calc ∫ z, pw k η z * g z * (IM3.res p η : ℂ) = (∫ z, pw k η z * g z) * (IM3.res p η : ℂ) :=
            integral_mul_const _ _
        _ = 0 := by rw [h2, hfar, zero_mul]
    simp only [h0, integral_zero]
  rw [e1, integral_integral_swap hint]
  simp only [e2]
  rw [integral_const_mul, integral_const_mul, e3, mul_zero, mul_zero]

/-- **Rellich's lemma (the present case)**. -/
theorem rellich_zero (hk : 0 < k) (hg : MemLp g 2) (hgs : ∀ z, z ∉ ball (0 : E3) R → g z = 0)
    (hU : ∀ x, U x = ∫ z, PhiK k (x, z) * g z) (hfar : ∀ η : S2, farG k g η = 0) (hR : 0 ≤ R)
    {x : E3} (hx : R < ‖x‖) : U x = 0 := by
  have hgi := g_int hg hgs
  set r := ‖x‖
  have hr0 : 0 < r := hR.trans_lt hx
  set u : S2 → ℂ := fun η => U (r • (η : E3))
  have huc : Continuous u := U_sphere_cont hx hgi hgs hU
  have hui : Integrable u sigma2 := integrable_S2c huc
  -- for SHspan
  have h1 : ∀ f ∈ IM3.SHspan, Continuous f → ∫ η, u η * (f η : ℂ) ∂sigma2 = 0 := by
    intro f hf _
    obtain ⟨N, p, hp, hfe⟩ := IM3.span_repr hf
    have hpi : ∀ l, Integrable (fun η => u η * (IM3.res (p l) η : ℂ)) sigma2 := fun l =>
      integrable_S2c (huc.mul (Complex.continuous_ofReal.comp
        ((hp l).1.1.continuous.comp continuous_subtype_val)))
    have e : ∀ η, u η * (f η : ℂ) = ∑ l ∈ Finset.range N, u η * (IM3.res (p l) η : ℂ) := by
      intro η; rw [hfe N le_rfl η]; simp [Finset.mul_sum]
    simp_rw [e]
    rw [integral_finsetSum _ fun l _ => hpi l]
    exact Finset.sum_eq_zero fun l _ => proj_zero hx hk hgi hgs hU hfar (hp l)
  -- for continuous functions
  have h2 : ∀ f : S2 → ℝ, Continuous f → ∫ η, u η * (f η : ℂ) ∂sigma2 = 0 := by
    intro f hf
    set A := ∫ η, ‖u η‖ ∂sigma2
    have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
    have hle : ∀ ε > 0, ‖∫ η, u η * (f η : ℂ) ∂sigma2‖ ≤ ε * A := by
      intro ε hε
      obtain ⟨h, hh, hhc, hhf⟩ := IM3.SH_dense hf hε
      have i1 : Integrable (fun η => u η * (f η : ℂ)) sigma2 :=
        integrable_S2c (huc.mul (Complex.continuous_ofReal.comp hf))
      have i2 : Integrable (fun η => u η * (h η : ℂ)) sigma2 :=
        integrable_S2c (huc.mul (Complex.continuous_ofReal.comp hhc))
      have e : ∫ η, u η * (f η : ℂ) ∂sigma2 = ∫ η, (u η * (f η : ℂ) - u η * (h η : ℂ)) ∂sigma2 := by
        rw [integral_sub i1 i2, h1 h hh hhc, sub_zero]
      rw [e, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hui.norm.const_mul ε) (Eventually.of_forall fun η => ?_)
      rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
        mul_comm]
      exact mul_le_mul_of_nonneg_right (hhf η).le (norm_nonneg _)
    have h0 : ‖∫ η, u η * (f η : ℂ) ∂sigma2‖ ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := hle (ε / (A + 1)) (by positivity)
      have h3 : ε / (A + 1) * A ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
      linarith
    exact norm_le_zero_iff.mp h0
  -- `∫|u|² = 0`
  have h3 : ∫ η, ‖u η‖ ^ 2 ∂sigma2 = 0 := by
    have r1 := h2 (fun η => (u η).re) (Complex.continuous_re.comp huc)
    have r2 := h2 (fun η => (u η).im) (Complex.continuous_im.comp huc)
    have i1 : Integrable (fun η => u η * ((u η).re : ℂ)) sigma2 :=
      integrable_S2c (huc.mul (Complex.continuous_ofReal.comp (Complex.continuous_re.comp huc)))
    have i2 : Integrable (fun η => Complex.I * (u η * ((u η).im : ℂ))) sigma2 :=
      (integrable_S2c (huc.mul (Complex.continuous_ofReal.comp
        (Complex.continuous_im.comp huc)))).const_mul _
    have e : ∀ η, ((‖u η‖ ^ 2 : ℝ) : ℂ) = u η * ((u η).re : ℂ) - Complex.I * (u η * ((u η).im : ℂ)) := by
      intro η
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      have : conj (u η) = ((u η).re : ℂ) - Complex.I * ((u η).im : ℂ) := by
        apply Complex.ext <;> simp
      rw [this]; ring
    have hC : ((∫ η, ‖u η‖ ^ 2 ∂sigma2 : ℝ) : ℂ) = 0 := by
      rw [← integral_complex_ofReal]
      calc ∫ η, ((‖u η‖ ^ 2 : ℝ) : ℂ) ∂sigma2
          = ∫ η, (u η * ((u η).re : ℂ) - Complex.I * (u η * ((u η).im : ℂ))) ∂sigma2 := by
            congr 1; funext η; exact e η
        _ = 0 := by rw [integral_sub i1 i2, r1, integral_const_mul, r2]; simp
    exact_mod_cast hC
  haveI : Measure.IsOpenPosMeasure sigma2 := by unfold sigma2; infer_instance
  have hcont : Continuous fun η : S2 => ‖u η‖ ^ 2 := huc.norm.pow 2
  have h5 := (integral_eq_zero_iff_of_nonneg (fun η => sq_nonneg _) (integrable_S2c hcont)).mp h3
  have h6 := (Continuous.ae_eq_iff_eq sigma2 hcont continuous_const).mp h5
  have hmem : r⁻¹ • x ∈ sphere (0 : E3) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr0.ne']
  have h7 : ‖u ⟨r⁻¹ • x, hmem⟩‖ ^ 2 = 0 := congrFun h6 _
  have h8 : u ⟨r⁻¹ • x, hmem⟩ = U x := by
    show U (r • (r⁻¹ • x)) = U x
    rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
  rw [← h8]
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h7)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.far_zero
#print axioms PaperVerify.IM8.rellich_zero
