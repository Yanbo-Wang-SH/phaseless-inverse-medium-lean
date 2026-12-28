import PaperVerify.IM8FarZero
import PaperVerify.IM8FourierUCWeak
import PaperVerify.IM8AnalyticReal

/-!
# Input (b) of lem:analytic: `I − VQ` is injective (`q` real-valued)

* `weak_eq`: `U = Φ∗g` ⇒ `∫U(Δ+k²)φ = −∫gφ` (`φ ∈ C²_c`; Fubini and `helm_rep`);
* `coef_eq`: if `U = 0` for `|x| > R`, this also holds for exponential functions (cut-off);
* **`injective_b`**: `k > 0`, `D ⊆ B_R` measurable, `q` bounded, continuous and real-valued ⇒
  `v = VQ_qv` has only the zero solution;
* **`lem_analytic_full`**: the four conclusions of lem:analytic on the real-valued class `𝒦`, with
  **no unproved hypotheses**.
-/

open MeasureTheory Metric Set Filter Laplacian InnerProductSpace
open PaperVerify.PDE
open scoped Real RealInnerProductSpace ComplexConjugate BoundedContinuousFunction ContDiff

namespace PaperVerify.IM8

variable {k R : ℝ} {g U : E3 → ℂ}

theorem weak_eq (hg : MemLp g 2) (hgs : ∀ z, z ∉ ball (0 : E3) R → g z = 0)
    (hU : ∀ x, U x = ∫ z, PhiK k (x, z) * g z) {φ : E3 → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hφs : HasCompactSupport φ) :
    ∫ x, U x * (Δ φ x + (k : ℂ) ^ 2 * φ x) = -∫ z, g z * φ z := by
  set h : E3 → ℂ := fun x => Δ φ x + (k : ℂ) ^ 2 * φ x
  have hc : Continuous h := (IM3.continuous_laplacian_c hφ).add (continuous_const.mul hφ.continuous)
  have h0 : ∀ x, x ∉ tsupport φ → h x = 0 := by
    intro x hx
    have hev : φ =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
        using image_eq_zero_of_notMem_tsupport hy
    have hL : Δ φ x = 0 := by
      rw [laplacian_eq_sum]
      have h1 : fderiv ℝ φ =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [hev.fderiv (𝕜 := ℝ)] with y hy
        rw [hy]; simp
      rw [h1.fderiv_eq]; simp
    show Δ φ x + _ = 0
    rw [hL, hev.eq_of_nhds]; simp
  have hhs : HasCompactSupport h := HasCompactSupport.intro hφs h0
  have hh2 : MemLp h 2 := hc.memLp_of_hasCompactSupport hhs
  obtain ⟨R1, hR1⟩ := hφs.isBounded.subset_ball (0 : E3)
  set R' := max R R1
  have hgs' : ∀ z, z ∉ ball (0 : E3) R' → g z = 0 := fun z hz =>
    hgs z fun hc => hz (ball_subset_ball (le_max_left _ _) hc)
  have hhs' : ∀ z, z ∉ ball (0 : E3) R' → h z = 0 := fun z hz =>
    h0 z fun hc => hz (ball_subset_ball (le_max_right _ _) (hR1 hc))
  have e1 := pair_eq k hg hh2 hgs' hhs' hU
  rw [← e1, integral_prod_symm _ (pair_int k hg hh2 hgs' hhs'), ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show ∫ x, PhiK k (x, z) * (g z * h x) = -(g z * φ z)
  have h3 := helm_rep (E := E3) (by simp) k hφ hφs z
  calc ∫ x, PhiK k (x, z) * (g z * h x) = g z * ∫ x, Phi k (x - z) * h x := by
        rw [← integral_const_mul]; congr 1; funext x; rw [PhiK_eq_Phi]; ring
    _ = g z * -φ z := by rw [show ∫ x, Phi k (x - z) * h x = -φ z from h3]
    _ = _ := by ring

/-- `−iμ·x` as an `ℝ`-linear map. -/
noncomputable def linC (μ : Fin 3 → ℂ) : E3 →L[ℝ] ℂ :=
  ∑ i, (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).smulRight (-Complex.I * μ i)

theorem linC_apply (μ : Fin 3 → ℂ) (x : E3) :
    linC μ x = -Complex.I * ∑ i, (x i : ℂ) * μ i := by
  rw [linC, ContinuousLinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (x i : ℝ) • (-Complex.I * μ i) = -Complex.I * ((x i : ℂ) * μ i)
  rw [Complex.real_smul]; ring

noncomputable def eC (μ : Fin 3 → ℂ) (x : E3) : ℂ := Complex.exp (linC μ x)

theorem eC_eq (μ : Fin 3 → ℂ) (x : E3) : eC μ x = expC μ (WithLp.ofLp x) := by
  rw [eC, expC, linC_apply, phaseC_apply]

theorem eC_smooth (μ : Fin 3 → ℂ) : ContDiff ℝ 2 (eC μ) := (linC μ).contDiff.cexp

theorem eC_lap (μ : Fin 3 → ℂ) (x : E3) : Δ (eC μ) x = -(∑ j, μ j ^ 2) * eC μ x := by
  have h1 : fderiv ℝ (eC μ) = fun y => eC μ y • linC μ := by
    funext y; exact ((linC μ).hasFDerivAt.cexp).fderiv
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  have h2 : ∀ v : E3, iteratedFDeriv ℝ 2 (eC μ) x ![v, v] = eC μ x * (linC μ v) ^ 2 := by
    intro v
    rw [iteratedFDeriv_two_apply, h1]
    have hd : HasFDerivAt (fun y => eC μ y • linC μ) ((eC μ x • linC μ).smulRight (linC μ)) x :=
      ((linC μ).hasFDerivAt.cexp).smul_const (linC μ)
    rw [hd.fderiv]
    simp [sq, mul_assoc]
  simp only [h2]
  have h3 : ∀ i, linC μ (EuclideanSpace.basisFun (Fin 3) ℝ i) = -Complex.I * μ i := by
    intro i
    rw [linC_apply]; congr 1
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, apply_ite, ite_mul]
  simp only [h3]
  rw [← Finset.mul_sum]
  have : ∀ i, (-Complex.I * μ i) ^ 2 = -(μ i ^ 2) := fun i => by
    rw [mul_pow, neg_sq, Complex.I_sq]; ring
  simp only [this, Finset.sum_neg_distrib]; ring

theorem coef_eq (hg : MemLp g 2) (hgs : ∀ z, z ∉ ball (0 : E3) R → g z = 0)
    (hU : ∀ x, U x = ∫ z, PhiK k (x, z) * g z) (hR : 0 ≤ R) (hU0 : ∀ x, R < ‖x‖ → U x = 0)
    (μ : Fin 3 → ℂ) :
    ((k : ℂ) ^ 2 - ∑ j, μ j ^ 2) * ∫ x, U x * eC μ x = -∫ z, g z * eC μ z := by
  let χ : ContDiffBump (0 : E3) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  have hχ1 : ∀ x, ‖x‖ < R + 1 → (fun y => ((χ y : ℝ) : ℂ) * eC μ y) =ᶠ[nhds x] eC μ := by
    intro x hx
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy)]; simp
  have hφ : ContDiff ℝ 2 (fun y => ((χ y : ℝ) : ℂ) * eC μ y) :=
    (Complex.ofRealCLM.contDiff.comp χ.contDiff).mul (eC_smooth μ)
  have hφs : HasCompactSupport (fun y => ((χ y : ℝ) : ℂ) * eC μ y) :=
    (χ.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)).mul_right
  have h := weak_eq (k := k) hg hgs hU hφ hφs
  have e1 : ∀ x, U x * (Δ (fun y => ((χ y : ℝ) : ℂ) * eC μ y) x +
      (k : ℂ) ^ 2 * (((χ x : ℝ) : ℂ) * eC μ x)) =
      ((k : ℂ) ^ 2 - ∑ j, μ j ^ 2) * (U x * eC μ x) := by
    intro x
    by_cases hx : R < ‖x‖
    · rw [hU0 x hx]; ring
    · have hev := hχ1 x (by linarith [not_lt.mp hx])
      have hL : Δ (fun y => ((χ y : ℝ) : ℂ) * eC μ y) x = Δ (eC μ) x := by
        rw [laplacian_eq_sum, laplacian_eq_sum, (hev.fderiv (𝕜 := ℝ)).fderiv_eq]
      have hv : ((χ x : ℝ) : ℂ) * eC μ x = eC μ x := hev.eq_of_nhds
      rw [hL, hv, eC_lap]; ring
  have e2 : ∀ z, g z * (((χ z : ℝ) : ℂ) * eC μ z) = g z * eC μ z := by
    intro z
    by_cases hz : z ∈ ball (0 : E3) R
    · have hv : ((χ z : ℝ) : ℂ) * eC μ z = eC μ z :=
        (hχ1 z (by linarith [mem_ball_zero_iff.mp hz])).eq_of_nhds
      rw [hv]
    · rw [hgs z hz]; ring
  simp_rw [e1, e2] at h
  rwa [integral_const_mul] at h

/-- `U ∈ L²` on every ball. -/
theorem U_memLp (hg : MemLp g 2) (hgs : ∀ z, z ∉ ball (0 : E3) R → g z = 0)
    (hU : ∀ x, U x = ∫ z, PhiK k (x, z) * g z) (hU0 : ∀ x, R < ‖x‖ → U x = 0) : MemLp U 2 := by
  set B := ball (0 : E3) (R + 1)
  have hK := PhiK_L2_fin k (measurableSet_ball (x := (0 : E3)) (ε := R + 1)) (R := R + 1) subset_rfl
  have hgB : MemLp g 2 (volume.restrict B) := hg.restrict _
  have h1 := memLp_Vf (volume.restrict B) (PhiK_measurable k) hK (hgB.toLp g)
  have h2 : Vfun (volume.restrict B) (PhiK k) (hgB.toLp g) = U := by
    funext x
    unfold Vfun
    rw [hU]
    have e : ∫ z, PhiK k (x, z) * (hgB.toLp g : E3 → ℂ) z ∂(volume.restrict B) =
        ∫ z in B, PhiK k (x, z) * g z := by
      refine integral_congr_ae ?_
      filter_upwards [hgB.coeFn_toLp] with z hz; rw [hz]
    rw [e]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    rw [hgs z fun hc => hz (ball_subset_ball (by linarith) hc), mul_zero]
  rw [h2] at h1
  have h3 := (memLp_indicator_iff_restrict (s := B) (measurableSet_ball).nullMeasurableSet).mpr h1
  have h4 : B.indicator U = U := by
    funext x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hU0 x]
      have := not_lt.mp fun hc => hx (mem_ball_zero_iff.mpr hc)
      linarith
  rwa [h4] at h3

/-- Null solutions of the volume potential equation. -/
theorem zero_of_eq {q : E3 → ℝ} {Q : ℝ} (hk : 0 < k) (hR : 0 ≤ R) (hQ0 : 0 ≤ Q) (hQ : ∀ x, |q x| ≤ Q)
    (hg : MemLp g 2) (hgs : ∀ z, z ∉ ball (0 : E3) R → g z = 0)
    (hU : ∀ x, U x = ∫ z, PhiK k (x, z) * g z) (hqU : ∀ᵐ x, g x = (q x : ℂ) * U x) :
    U =ᵐ[volume] 0 := by
  have hU0 : ∀ x, R < ‖x‖ → U x = 0 := fun x hx =>
    rellich_zero hk hg hgs hU (fun η => far_zero hk hg hgs hU hqU η) hR hx
  have hU2 := U_memLp (k := k) hg hgs hU hU0
  haveI : Fact (0 < R + 1) := ⟨by linarith⟩
  have hmp := PiLp.volume_preserving_toLp (Fin 3)
  have hme : MeasurableEmbedding (WithLp.toLp 2 : (Fin 3 → ℝ) → E3) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
  have hout : ∀ x : Fin 3 → ℝ, x ∉ univ.pi (fun _ : Fin 3 => Ioc (-(R + 1)) (R + 1)) →
      R < ‖(WithLp.toLp 2 x : E3)‖ := by
    intro x hx
    by_contra hc
    refine hx fun i _ => ?_
    have h1 : |x i| ≤ ‖(WithLp.toLp 2 x : E3)‖ := by
      have := PiLp.norm_apply_le (WithLp.toLp 2 x : E3) i
      simpa [Real.norm_eq_abs] using this
    have h2 := abs_le.mp (h1.trans (not_lt.mp hc))
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hres := fourier_uc_weak (a := R + 1) (k := k) (Qn := Q)
    (U := fun x => U (WithLp.toLp 2 x)) (G := fun x => g (WithLp.toLp 2 x))
    (hU2.comp_measurePreserving hmp) (hg.comp_measurePreserving hmp)
    (fun x hx => hU0 _ (hout x hx))
    (fun x hx => hgs _ fun hc => by
      have := hout x hx; have := mem_ball_zero_iff.mp hc; linarith)
    hQ0 ?_ ?_
  · have h5 := (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.ae_eq_comp hres
    filter_upwards [h5] with x hx
    simpa [Function.comp] using hx
  · have h6 := hmp.quasiMeasurePreserving.ae hqU
    filter_upwards [h6] with x hx
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hQ _) (norm_nonneg _)
  · intro μ
    have h7 := coef_eq (k := k) hg hgs hU hR hU0 μ
    rw [← hmp.integral_comp hme, ← hmp.integral_comp hme] at h7
    simpa only [eC_eq] using h7

/-- **Input (b)**. -/
theorem injective_b {kk : ℝ} (hk : 0 < kk) {D : Set E3} (hDm : MeasurableSet D) {R : ℝ}
    (hD : D ⊆ ball 0 R) {q : E3 →ᵇ ℂ} (hq : ∀ x, (q x).im = 0)
    {v : Lp ℂ 2 (volume.restrict D)} (hv : Vc kk hDm hD (Qmul D q v) = v) : v = 0 := by
  set w := Qmul D q v
  have hwae : (w : E3 → ℂ) =ᵐ[volume.restrict D] fun x => q x * v x :=
    mulOp_ae (volume.restrict D) q.continuous.stronglyMeasurable (fun x => q.norm_coe_le_norm x) v
  set g : E3 → ℂ := D.indicator w
  set U : E3 → ℂ := fun x => ∫ z, PhiK kk (x, z) * g z
  have hg : MemLp g 2 := (memLp_indicator_iff_restrict hDm.nullMeasurableSet).mpr (Lp.memLp w)
  have hR' : ∀ z, z ∉ ball (0 : E3) (max R 0) → g z = 0 := fun z hz =>
    indicator_of_notMem (fun hc => hz (ball_subset_ball (le_max_left _ _) (hD hc))) _
  have hUv : ∀ᵐ x ∂(volume.restrict D), v x = U x := by
    have h1 := Vop_apply_ae (volume.restrict D) (PhiK_measurable kk) (PhiK_L2_fin kk hDm hD) w
    filter_upwards [h1] with x hx
    have h2 : (v : E3 → ℂ) x = Vfun (volume.restrict D) (PhiK kk) w x := by
      rw [← hx]; exact congrArg (fun u : Lp ℂ 2 (volume.restrict D) => (u : E3 → ℂ) x) hv.symm
    rw [h2]
    show ∫ z in D, PhiK kk (x, z) * w z = ∫ z, PhiK kk (x, z) * g z
    rw [← integral_indicator hDm]
    congr 1; funext z
    by_cases hz : z ∈ D
    · simp only [g, indicator_of_mem hz]
    · simp only [g, indicator_of_notMem hz, mul_zero]
  have hqU : ∀ᵐ x, g x = ((D.indicator (fun x => (q x).re) x : ℝ) : ℂ) * U x := by
    have h1 := (ae_restrict_iff' hDm).mp (hwae.and hUv)
    filter_upwards [h1] with x hx
    by_cases hxD : x ∈ D
    · obtain ⟨a1, a2⟩ := hx hxD
      simp only [g, indicator_of_mem hxD]
      rw [a1, a2]; congr 1
      exact Complex.ext rfl (by simpa using hq x)
    · simp only [g, indicator_of_notMem hxD]; simp
  have hQ : ∀ x, |D.indicator (fun x => (q x).re) x| ≤ ‖q‖ := by
    intro x
    by_cases hxD : x ∈ D
    · rw [indicator_of_mem hxD]; exact (Complex.abs_re_le_norm _).trans (q.norm_coe_le_norm x)
    · rw [indicator_of_notMem hxD, abs_zero]; exact norm_nonneg _
  have h0 := zero_of_eq (k := kk) hk (le_max_right R 0) (norm_nonneg q) hQ hg hR' (fun x => rfl) hqU
  refine (Lp.eq_zero_iff_ae_eq_zero).mpr ?_
  filter_upwards [hUv, ae_restrict_of_ae h0] with x h1 h2
  rw [h1]; exact h2

/-- **The four conclusions of lem:analytic (real-valued `𝒦`), with no unproved hypotheses**.
`W_q` is defined by (eq:vol). -/
theorem lem_analytic_full {kk : ℝ} (hk : 0 < kk) {D Er : Set E3} (hDm : MeasurableSet D) {R : ℝ}
    (hD : D ⊆ ball 0 R) {d0 CD η : ℝ} (hd0 : 0 < d0) (hη : 0 < η)
    (hdist : ∀ e ∈ Er, ∀ x ∈ D, d0 ≤ ‖e - x‖ ∧ ‖e - x‖ ≤ CD)
    (hsmall : 4 * CD * η + 4 * η ^ 2 ≤ d0 ^ 2 / 2)
    {K : Set E3} (hK : IsCompact K) {s M : ℝ} (hs : 2 ≤ s) :
    ∃ Λ0 : ℝ,
      (∀ q ∈ KsetR K s M, DifferentiableOn ℂ
        (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => Wq kk hDm hD q p.1 p.2)
        (Eeta Er η ×ˢ Eeta Er η)) ∧
      (∀ q ∈ KsetR K s M, ∀ x ∈ Eeta Er η, ∀ y ∈ Eeta Er η, ‖Wq kk hDm hD q x y‖ ≤ Λ0) ∧
      (∀ q ∈ KsetR K s M, ∀ x y, Wq kk hDm hD q x y = Wq kk hDm hD q y x) ∧
      (∀ q0 : KsetR K s M, ∀ ε > 0, ∀ᶠ q in nhds q0, ∀ x ∈ Eeta Er η, ∀ y ∈ Eeta Er η,
        ‖Wq kk hDm hD q.1 x y - Wq kk hDm hD q0.1 x y‖ ≤ ε) :=
  lem_analytic_KR kk hDm hD hd0 hη hdist hsmall hK hs
    fun _ hq _ hv => injective_b hk hDm hD hq.2 hv

end PaperVerify.IM8

#print axioms PaperVerify.IM8.zero_of_eq
#print axioms PaperVerify.IM8.injective_b
#print axioms PaperVerify.IM8.lem_analytic_full
