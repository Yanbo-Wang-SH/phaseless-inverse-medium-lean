import PaperVerify.IM8FmWave
import PaperVerify.IM8WaveSphere
import PaperVerify.IM3Rad

/-!
# The Funk-Hecke formula and the addition formula for spherical waves (DLMF 10.60, 14.30.9)

* `gRad_diff`: `g_l` is entire; `uc k l p y = g_l(|y|²)p(y)` is smooth on all of `ℝ³` and equals `j_l(k|y|)Y(y/|y|)`;
* `lap_rad_SH`: `Δ(f(|y|)p) = (f″ + (2l+2)/r f′)p`;
* **`funk_hecke`**: `(4π)⁻¹∫e^{-ikη·z}Y(η)dσ = (-i)^l j_l(k|z|)Y(z/|z|)`;
* **`add_formula`**: `|z| < r` ⇒ `∫Φ(rη-z)Y(η)dσ = ik h_l(kr) j_l(k|z|)Y(z/|z|)`.
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian Complex
open PaperVerify.PDE PaperVerify.IM3
open scoped ContDiff

namespace PaperVerify.IM8

/-! ## The radial factor is entire -/

theorem gRad_diff (l : ℕ) (k : ℝ) : Differentiable ℂ (gRad l k) := by
  intro s
  set M : ℝ := ‖s‖ + 1
  have hM : 0 ≤ M := by positivity
  have hsum : Summable fun n : ℕ => |k| ^ l * ((|k| ^ 2 * M) ^ n / (n.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial _).mul_left _
  have h : DifferentiableOn ℂ (gRad l k) (ball 0 M) := by
    refine differentiableOn_tsum_of_summable_norm hsum (fun n => by fun_prop) isOpen_ball fun n w hw => ?_
    have hw' : ‖w‖ ≤ M := (mem_ball_zero_iff.mp hw).le
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := cK_abs l n
    calc |cK l n| * |k| ^ (l + 2 * n) * ‖w‖ ^ n ≤ 1 / (n.factorial : ℝ) * |k| ^ (l + 2 * n) * M ^ n := by gcongr
      _ = _ := by rw [mul_pow, pow_add, pow_mul]; ring
  exact h.differentiableAt (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; simp only [M]; linarith))

/-- The regular wave (in a form smooth everywhere). -/
noncomputable def uc (k : ℝ) (l : ℕ) (p : E3 → ℝ) (y : E3) : ℂ := gRad l k ((‖y‖ ^ 2 : ℝ) : ℂ) * (p y : ℂ)

theorem uc_smooth (k : ℝ) (l : ℕ) {p : E3 → ℝ} (hp : SH l p) : ContDiff ℝ ∞ (uc k l p) := by
  have h1 : ContDiff ℝ ∞ (gRad l k) := ((gRad_diff l k).contDiff (n := ∞)).restrict_scalars ℝ
  have h2 : ContDiff ℝ ∞ fun y : E3 => ((‖y‖ ^ 2 : ℝ) : ℂ) := ofRealCLM.contDiff.comp (contDiff_id.norm_sq ℝ)
  exact (h1.comp h2).mul (ofRealCLM.contDiff.comp hp.1.1)

theorem uc_eq_wS {k : ℝ} (l : ℕ) {p : E3 → ℝ} {y : E3} (hy : y ≠ 0) :
    uc k l p y = wS (fun l x => (sbj l x : ℂ)) k l p y := by
  have h0 : (0 : ℝ) < ‖y‖ := norm_pos_iff.mpr hy
  have h1 := sbjC_factor l k (‖y‖ : ℂ)
  have h2 : sbjC l ((k : ℂ) * (‖y‖ : ℂ)) = (sbj l (k * ‖y‖) : ℂ) := by
    rw [← sbjC_real]; push_cast; rfl
  rw [h2] at h1
  have h3 : ((‖y‖ : ℂ)) ^ l ≠ 0 := pow_ne_zero _ (by exact_mod_cast h0.ne')
  rw [uc, wS, rG]
  rw [h1]
  push_cast
  field_simp

theorem uc_eq_wav {k : ℝ} (l : ℕ) {p : E3 → ℝ} (hp : SH l p) (y : E3) : uc k l p y = (wav k l p y : ℂ) := by
  by_cases hy : y = 0
  · subst hy
    have h0 : wav k l p 0 = sbj l 0 * p 0 := by simp [wav]
    have h1 := sbjC_factor l k 0
    have h2 : sbjC l ((k : ℂ) * 0) = (sbj l 0 : ℂ) := by rw [mul_zero, ← Complex.ofReal_zero, sbjC_real]
    rw [h2] at h1
    rw [h0, uc]
    cases l with
    | zero => simp only [pow_zero, one_mul] at h1; push_cast; rw [h1]; simp
    | succ m =>
        have h3 : p 0 = 0 := by have := hp.1.2 0 0; simpa using this
        rw [h3]; simp
  · have h0 : (0 : ℝ) < ‖y‖ := norm_pos_iff.mpr hy
    rw [uc_eq_wS l hy, wS, rG, wav, hp.1.2]
    push_cast
    rw [inv_pow]; ring

/-! ## Laplacian of a radial function times a spherical harmonic -/

theorem lap_rad_SH {f f' : ℝ → ℂ} {f'' : ℂ} {l : ℕ} {p : E3 → ℝ} (hp : SH l p) {x : E3} (hx : x ≠ 0)
    (hfc : ∀ᶠ t in 𝓝 ‖x‖, ContDiffAt ℝ 2 f t) (hf : ∀ᶠ t in 𝓝 ‖x‖, HasDerivAt f (f' t) t) (hf2 : HasDerivAt f' f'' ‖x‖) :
    Δ (fun y => f ‖y‖ * (p y : ℂ)) x = (f'' + (((2 * l + 2) / ‖x‖ : ℝ) : ℂ) * f' ‖x‖) * p x := by
  have hx0 : (0 : ℝ) < ‖x‖ := norm_pos_iff.2 hx
  have hpc : ContDiff ℝ 2 fun y => (p y : ℂ) := ofRealCLM.contDiff.comp hp.1.c2
  have reg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (fun y : E3 => f ‖y‖) y := by
    filter_upwards [isOpen_ne.mem_nhds hx, continuous_norm.continuousAt.eventually hfc] with y hy h1
    exact h1.comp y (contDiffAt_norm ℝ hy)
  have hL := laplacian_radial (E := E3) (ψ := f) (ψ' := f') (ψ'' := fun _ => f'') hx hfc hf hf2
  have hΔp : Δ (fun y => (p y : ℂ)) x = 0 := by
    have : Δ (fun y => (p y : ℂ)) x = ((Δ p x : ℝ) : ℂ) := laplacian_clm_comp ofRealCLM hp.1.c2 x
    rw [this, hp.2]; simp
  have hd : ∀ v, fderiv ℝ (fun y => (p y : ℂ)) x v = ((fderiv ℝ p x v : ℝ) : ℂ) := fun v => by
    have := (ofRealCLM.hasFDerivAt.comp x (hp.1.c2.differentiable (by norm_num) x).hasFDerivAt).fderiv
    rw [show (fun y => (p y : ℂ)) = ofRealCLM ∘ p from rfl, this]; rfl
  have hs : ∑ i, ⟪x, bas E3 i⟫_ℝ * fderiv ℝ p x (bas E3 i) = l * p x := by
    rw [← hp.1.euler x]
    conv_rhs => rw [← (bas E3).sum_repr' x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, real_inner_comm]
    congr 2
    exact congrArg _ ((bas E3).sum_repr' x).symm
  have hf3 : ((finrank ℝ E3 : ℕ) : ℝ) = 3 := by rw [finE3]; norm_num
  rw [laplacian_mul reg (Eventually.of_forall fun y => hpc.contDiffAt), hΔp, hL, hf3]
  have hx' : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hs2 : ∑ i, fderiv ℝ (fun y : E3 => f ‖y‖) x (bas E3 i) *
      fderiv ℝ (fun y => (p y : ℂ)) x (bas E3 i) = ((l * p x / ‖x‖ : ℝ) : ℂ) * f' ‖x‖ := by
    simp_rw [fderiv_radial hx hf.self_of_nhds, hd, real_smul]
    rw [← hs, Finset.sum_div]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  rw [hs2]
  simp only [real_smul]
  push_cast
  field_simp
  ring

/-! ## Funk–Hecke -/

/-- Cutoff: 1 for `r ≤ r₁`, 0 for `r ≥ r₁+1`. -/
noncomputable def cut (r₁ r : ℝ) : ℝ := Real.smoothTransition (r₁ + 1 - r)

theorem cd_two {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (h : ContDiff ℝ ∞ f) : ContDiff ℝ 2 f := by
  have h2 := contDiff_infty.mp h 2
  first | exact h2 | exact_mod_cast h2 | simpa using h2

theorem cut_smooth (r₁ : ℝ) : ContDiff ℝ ∞ (cut r₁) := Real.smoothTransition.contDiff.comp (by fun_prop)
theorem cut_one {r₁ r : ℝ} (h : r ≤ r₁) : cut r₁ r = 1 := Real.smoothTransition.one_of_one_le (by linarith)
theorem cut_zero {r₁ r : ℝ} (h : r₁ + 1 ≤ r) : cut r₁ r = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

theorem nu_int (F : ℝ → ℂ) : ∫ r : Ioi (0 : ℝ), F r ∂νr = ∫ r in Ioi (0 : ℝ), ((r ^ 2 : ℝ) : ℂ) * F r := by
  have e2 : Module.finrank ℝ E3 - 1 = 2 := by simp
  unfold νr
  rw [e2, Measure.volumeIoiPow]
  have h0 := integral_withDensity_eq_integral_smul (μ := Measure.comap Subtype.val (volume : Measure ℝ)) (f := fun r : Ioi (0 : ℝ) => Real.toNNReal ((r : ℝ) ^ 2)) (by fun_prop) (fun r => F r)
  refine Eq.trans h0 ?_
  have h := integral_subtype_comap (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ))) (fun a : ℝ => Real.toNNReal (a ^ 2) • F a)
  refine h.trans (setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_)
  have hr' : (0 : ℝ) < r := hr
  show Real.toNNReal (r ^ 2) • F r = ((r ^ 2 : ℝ) : ℂ) * F r
  rw [NNReal.smul_def, Real.coe_toNNReal _ (by positivity), real_smul]

set_option maxHeartbeats 1000000 in
theorem funk_hecke {k : ℝ} (hk : 0 < k) (l : ℕ) {p : E3 → ℝ} (hp : SH l p) (z : E3) :
    uc k l p z = I ^ l * ∫ η : S2, pwv k η z * (res p η : ℂ) ∂sigma2 := by
  set c : ℂ := ∫ η : S2, pwv k η z * (res p η : ℂ) ∂sigma2 with hc
  obtain ⟨r₁, hr₁⟩ : ∃ r₁, r₁ = ‖z‖ + 1 := ⟨_, rfl⟩
  have hr0 : 0 < r₁ := by rw [hr₁]; positivity
  have hzr : ‖z‖ < r₁ := by rw [hr₁]; linarith
  set J : ℕ → ℝ → ℂ := fun l x => (sbj l x : ℂ) with hJ
  set χ := cut r₁ with hχ
  set χ' := deriv χ with hχ'
  set χ'' := deriv χ' with hχ''
  have sm : ContDiff ℝ ∞ χ := cut_smooth r₁
  have sm1 : ContDiff ℝ ∞ χ' := (contDiff_infty_iff_deriv.mp sm).2
  have dχ : ∀ r, HasDerivAt χ (χ' r) r := fun r => (sm.differentiable (by simp) r).hasDerivAt
  have dχ' : ∀ r, HasDerivAt χ' (χ'' r) r := fun r => (sm1.differentiable (by simp) r).hasDerivAt
  have cχ'' : Continuous χ'' := (contDiff_infty_iff_deriv.mp sm1).2.continuous
  set G := rG J k l with hG
  set G' : ℝ → ℂ := fun r => -(k : ℂ) * (((r ^ l : ℝ) : ℂ)⁻¹ * J (l + 1) (k * r)) with hG'
  set H := rG hl k l with hH
  set H' : ℝ → ℂ := fun r => -(k : ℂ) * (((r ^ l : ℝ) : ℂ)⁻¹ * hl (l + 1) (k * r)) with hH'
  have dG : ∀ r, 0 < r → HasDerivAt G (G' r) r := fun r hr => rG_der bseq_j hk l hr
  have dG' : ∀ r, 0 < r → HasDerivAt G' (-(k : ℂ) ^ 2 * G r - (((2 * l + 2) / r : ℝ) : ℂ) * G' r) r :=
    fun r hr => rG_der2 bseq_j hk l hr
  have dH : ∀ r, 0 < r → HasDerivAt H (H' r) r := fun r hr => rG_der bseq_h hk l hr
  have dH' : ∀ r, 0 < r → HasDerivAt H' (-(k : ℂ) ^ 2 * H r - (((2 * l + 2) / r : ℝ) : ℂ) * H' r) r :=
    fun r hr => rG_der2 bseq_h hk l hr
  set f : ℝ → ℂ := fun r => (χ r : ℂ) * G r with hf
  set f' : ℝ → ℂ := fun r => (χ' r : ℂ) * G r + (χ r : ℂ) * G' r with hf'
  set f'' : ℝ → ℂ := fun r => ((χ'' r : ℂ) * G r + (χ' r : ℂ) * G' r) + ((χ' r : ℂ) * G' r +
    (χ r : ℂ) * (-(k : ℂ) ^ 2 * G r - (((2 * l + 2) / r : ℝ) : ℂ) * G' r)) with hf''
  have df : ∀ r, 0 < r → HasDerivAt f (f' r) r := fun r hr => (dχ r).ofReal_comp.mul (dG r hr)
  have df' : ∀ r, 0 < r → HasDerivAt f' (f'' r) r := fun r hr =>
    ((dχ' r).ofReal_comp.mul (dG r hr)).add ((dχ r).ofReal_comp.mul (dG' r hr))
  -- source term
  set S : ℝ → ℂ := fun r => (χ'' r : ℂ) * G r + 2 * (χ' r : ℂ) * G' r + (((2 * l + 2) / r : ℝ) : ℂ) * (χ' r : ℂ) * G r with hS
  have hSf : ∀ r, 0 < r → f'' r + (((2 * l + 2) / r : ℝ) : ℂ) * f' r + (k : ℂ) ^ 2 * f r = S r := by
    intro r hr; simp only [hf, hf', hf'', hS]; ring
  -- compactly supported function
  set g : E3 → ℂ := fun y => (χ ‖y‖ : ℂ) * uc k l p y with hg
  have huc : ContDiff ℝ 2 (uc k l p) := cd_two (uc_smooth k l hp)
  have g_near : ∀ y : E3, ‖y‖ < r₁ → g =ᶠ[𝓝 y] uc k l p := by
    intro y hy
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with w hw
    simp only [hg, hχ]; rw [cut_one (le_of_lt hw)]; simp
  have g_far : ∀ y : E3, y ≠ 0 → g =ᶠ[𝓝 y] fun y => f ‖y‖ * (p y : ℂ) := by
    intro y hy
    filter_upwards [isOpen_ne.mem_nhds hy] with w hw
    simp only [hg, hf]; rw [uc_eq_wS l hw, wS, mul_assoc]
  have hgc : ContDiff ℝ 2 g := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y = 0
    · exact huc.contDiffAt.congr_of_eventuallyEq (g_near y (by rw [hy, norm_zero]; exact hr0))
    · have h1 : ContDiffAt ℝ 2 (fun y : E3 => (χ ‖y‖ : ℂ)) y :=
        ofRealCLM.contDiff.contDiffAt.comp y ((cd_two sm).contDiffAt.comp y (contDiffAt_norm ℝ hy))
      exact h1.mul huc.contDiffAt
  have hgs : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) (r₁ + 1)) fun y hy => ?_
    rw [mem_closedBall_zero_iff, not_le] at hy
    simp only [hg, hχ]; rw [cut_zero hy.le]; simp
  have hrep := helm_rep (E := E3) finE3 k hgc hgs z
  have hgz : g z = uc k l p z := (g_near z hzr).self_of_nhds
  have hcomm : ∀ y : E3, Phi k (y - z) = Phi k (y - z) := fun _ => rfl
  -- reduce the integral to a radial one
  have hsrc : ∀ y : E3, y ≠ 0 → Δ g y + (k : ℂ) ^ 2 * g y = S ‖y‖ * (p y : ℂ) := by
    intro y hy
    have hy0 : (0 : ℝ) < ‖y‖ := norm_pos_iff.mpr hy
    have hpos : ∀ᶠ t in 𝓝 ‖y‖, (0 : ℝ) < t := Ioi_mem_nhds hy0
    have h1 : Δ g y = Δ (fun y => f ‖y‖ * (p y : ℂ)) y := (laplacian_congr_nhds (g_far y hy)).self_of_nhds
    have hfc : ∀ᶠ t in 𝓝 ‖y‖, ContDiffAt ℝ 2 f t := hpos.mono fun t ht =>
      (ofRealCLM.contDiff.contDiffAt.comp t (cd_two sm).contDiffAt).mul (rG_cd bseq_j hk l ht)
    rw [h1, lap_rad_SH hp hy hfc (hpos.mono fun t ht => df t ht) (df' _ hy0), (g_far y hy).self_of_nhds, ← hSf _ hy0]
    ring
  -- χ′, χ″ vanish outside (r₁, r₁+1)
  have hχ1 : ∀ r, r < r₁ → χ' r = 0 ∧ χ'' r = 0 := by
    intro r hr
    have h1 : ∀ t, t < r₁ → χ' t = 0 := by
      intro t ht
      have : χ =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Iio_mem_nhds ht] with w hw using cut_one (le_of_lt hw)
      rw [hχ', this.deriv_eq, deriv_const]
    refine ⟨h1 r hr, ?_⟩
    have : χ' =ᶠ[𝓝 r] fun _ => 0 := by filter_upwards [Iio_mem_nhds hr] with w hw using h1 w hw
    rw [hχ'', this.deriv_eq, deriv_const]
  have hχ2 : ∀ r, r₁ + 1 < r → χ' r = 0 ∧ χ'' r = 0 := by
    intro r hr
    have h1 : ∀ t, r₁ + 1 < t → χ' t = 0 := by
      intro t ht
      have : χ =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds ht] with w hw using cut_zero (le_of_lt hw)
      rw [hχ', this.deriv_eq, deriv_const]
    refine ⟨h1 r hr, ?_⟩
    have : χ' =ᶠ[𝓝 r] fun _ => 0 := by filter_upwards [Ioi_mem_nhds hr] with w hw using h1 w hw
    rw [hχ'', this.deriv_eq, deriv_const]
  have cχ' : Continuous χ' := sm1.continuous
  have hχe1 : χ' r₁ = 0 := by
    have h1 : Tendsto χ' (𝓝[<] r₁) (𝓝 (χ' r₁)) := cχ'.continuousAt.continuousWithinAt
    have h2 : Tendsto χ' (𝓝[<] r₁) (𝓝 0) :=
      tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using ((hχ1 t ht).1).symm)
    exact tendsto_nhds_unique h1 h2
  have hχe2 : χ' (r₁ + 1) = 0 := by
    have h1 : Tendsto χ' (𝓝[>] (r₁ + 1)) (𝓝 (χ' (r₁ + 1))) := cχ'.continuousAt.continuousWithinAt
    have h2 : Tendsto χ' (𝓝[>] (r₁ + 1)) (𝓝 0) :=
      tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using ((hχ2 t ht).1).symm)
    exact tendsto_nhds_unique h1 h2
  have hS0 : ∀ r, r < r₁ ∨ r₁ + 1 < r → S r = 0 := by
    intro r hr
    obtain ⟨h1, h2⟩ : χ' r = 0 ∧ χ'' r = 0 := by
      rcases hr with h | h
      · exact hχ1 r h
      · exact hχ2 r h
    simp only [hS]; rw [h1, h2]; simp
  have cS : ∀ r, 0 < r → ContinuousAt S r := by
    intro r hr
    have a1 := (dG r hr).continuousAt
    have a2 := (dG' r hr).continuousAt
    have a3 : ContinuousAt (fun r => (χ'' r : ℂ)) r := (continuous_ofReal.comp cχ'').continuousAt
    have a4 : ContinuousAt (fun r => (χ' r : ℂ)) r := (continuous_ofReal.comp cχ').continuousAt
    have a5 : ContinuousAt (fun r : ℝ => (((2 * l + 2) / r : ℝ) : ℂ)) r :=
      continuous_ofReal.continuousAt.comp (continuousAt_const.div continuousAt_id hr.ne')
    exact ((a3.mul a1).add ((continuousAt_const.mul a4).mul a2)).add ((a5.mul a4).mul a1)
  have hint : Integrable fun y : E3 => Phi k (y - z) * (S ‖y‖ * (p y : ℂ)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · rw [continuous_iff_continuousAt]
      intro y
      rcases lt_or_ge ‖y‖ r₁ with hy | hy
      · have : (fun y : E3 => Phi k (y - z) * (S ‖y‖ * (p y : ℂ))) =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with w hw
          rw [hS0 _ (Or.inl hw)]; ring
        exact this.continuousAt
      · have h0 : (0 : ℝ) < ‖y‖ := hr0.trans_le hy
        have hyz : y - z ≠ 0 := fun h => by rw [sub_eq_zero.1 h] at hy; linarith
        have b1 : ContinuousAt (fun y => Phi k (y - z)) y :=
          ((Phi_contDiffAt k hyz).continuousAt).comp (f := fun y => y - z) (by fun_prop)
        have b2 : ContinuousAt (fun y : E3 => S ‖y‖) y := (cS _ h0).comp continuous_norm.continuousAt
        exact b1.mul (b2.mul (continuous_ofReal.comp hp.1.1.continuous).continuousAt)
    · refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) (r₁ + 1)) fun y hy => ?_
      rw [mem_closedBall_zero_iff, not_le] at hy
      rw [hS0 _ (Or.inr hy)]; ring
  have h1 : ∫ y, Phi k (y - z) * (Δ g y + (k : ℂ) ^ 2 * g y) = ∫ y, Phi k (y - z) * (S ‖y‖ * (p y : ℂ)) := by
    refine integral_congr_ae ?_
    have : ∀ᵐ y : E3, y ≠ 0 := by simp [ae_iff]
    filter_upwards [this] with y hy
    rw [hsrc y hy]
  have h2 : ∀ r : ℝ, 0 < r → ∫ η : S2, Phi k (r • (η : E3) - z) * (S ‖r • (η : E3)‖ * (p (r • (η : E3)) : ℂ)) ∂sigma2 =
      (I ^ (l + 1) * k * c) * (((r ^ (2 * l) : ℝ) : ℂ) * (S r * H r)) := by
    intro r hr
    have hn : ∀ η : S2, ‖r • (η : E3)‖ = r := fun η => by rw [norm_smul, norm_S2, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    simp only [hn]
    rcases lt_or_ge r r₁ with h | h
    · rw [hS0 r (Or.inl h)]; simp
    · have h3 := layer_formula hk l hp (z := z) (R := r) (hzr.trans_le h)
      have h4 : ∫ η : S2, Phi k (r • (η : E3) - z) * (S r * (p (r • (η : E3)) : ℂ)) ∂sigma2 =
          (S r * ((r ^ l : ℝ) : ℂ)) * aI k z (fun η => (res p η : ℂ)) r := by
        rw [aI, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun η => ?_)
        simp only [res]
        rw [hp.1.2]; push_cast; ring
      have hrl : ((r ^ l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hr l).ne'
      rw [h4, h3, ← hc]
      simp only [hH, rG]
      have : ((r ^ (2 * l) : ℝ) : ℂ) = ((r ^ l : ℝ) : ℂ) * ((r ^ l : ℝ) : ℂ) := by push_cast; ring
      rw [this]; field_simp
  -- radial integral
  have h3 : ∫ y, Phi k (y - z) * (S ‖y‖ * (p y : ℂ)) =
      (I ^ (l + 1) * k * c) * ∫ r in r₁..(r₁ + 1), ((r ^ (2 * l + 2) : ℝ) : ℂ) * (S r * H r) := by
    rw [(polar_c hint).2]
    have e1 : ∫ r : Ioi (0 : ℝ), ∫ η : S2, Phi k ((r : ℝ) • (η : E3) - z) * (S ‖(r : ℝ) • (η : E3)‖ * (p ((r : ℝ) • (η : E3)) : ℂ)) ∂sigma2 ∂νr =
        ∫ r : Ioi (0 : ℝ), (fun r : ℝ => (I ^ (l + 1) * k * c) * (((r ^ (2 * l) : ℝ) : ℂ) * (S r * H r))) r ∂νr :=
      integral_congr_ae (Eventually.of_forall fun r => h2 r r.2)
    rw [e1.trans (nu_int fun r : ℝ => (I ^ (l + 1) * k * c) * (((r ^ (2 * l) : ℝ) : ℂ) * (S r * H r))), ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
    have e2 : Ioo r₁ (r₁ + 1) ⊆ Ioi (0 : ℝ) := fun r hr => hr0.trans hr.1
    have e3 : ∀ᵐ r : ℝ, r ≠ r₁ ∧ r ≠ r₁ + 1 := by
      have a1 : ∀ᵐ r : ℝ, r ≠ r₁ := by simp [ae_iff]
      have a2 : ∀ᵐ r : ℝ, r ≠ r₁ + 1 := by simp [ae_iff]
      filter_upwards [a1, a2] with r b1 b2 using ⟨b1, b2⟩
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [e3] with r hr
    by_cases hr2 : r ∈ Ioo r₁ (r₁ + 1)
    · rw [indicator_of_mem (e2 hr2), indicator_of_mem hr2]
      have : ((r ^ (2 * l + 2) : ℝ) : ℂ) = ((r ^ 2 : ℝ) : ℂ) * ((r ^ (2 * l) : ℝ) : ℂ) := by push_cast; ring
      rw [this]; ring
    · rw [indicator_of_notMem hr2]
      by_cases hr3 : r ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hr3]
        have : r < r₁ ∨ r₁ + 1 < r := by
          rcases lt_or_ge r r₁ with h | h
          · exact Or.inl h
          · right
            by_contra h'
            exact hr2 ⟨lt_of_le_of_ne h (Ne.symm hr.1), lt_of_le_of_ne (not_lt.mp h') hr.2⟩
        rw [hS0 r this]; simp
      · rw [indicator_of_notMem hr3]
  -- antiderivative
  set Ψ : ℝ → ℂ := fun r => ((r ^ (2 * l + 2) : ℝ) : ℂ) * (f' r * H r - f r * H' r) with hΨ
  have dΨ : ∀ r, 0 < r → HasDerivAt Ψ (((r ^ (2 * l + 2) : ℝ) : ℂ) * (S r * H r)) r := by
    intro r hr
    have a1 : HasDerivAt (fun r : ℝ => ((r ^ (2 * l + 2) : ℝ) : ℂ)) ((((2 * l + 2 : ℕ) * r ^ (2 * l + 1) : ℝ)) : ℂ) r :=
      (hasDerivAt_pow (2 * l + 2) r).ofReal_comp
    have a2 := a1.mul (((df' r hr).mul (dH r hr)).sub ((df r hr).mul (dH' r hr)))
    refine a2.congr_deriv ?_
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [← hSf r hr]
    simp only [Pi.sub_apply, Pi.mul_apply]
    push_cast
    field_simp
    ring
  have h4 : ∫ r in r₁..(r₁ + 1), ((r ^ (2 * l + 2) : ℝ) : ℂ) * (S r * H r) = Ψ (r₁ + 1) - Ψ r₁ := by
    have hpos : ∀ r ∈ uIcc r₁ (r₁ + 1), 0 < r := by
      intro r hr
      rw [uIcc_of_le (by linarith)] at hr; exact hr0.trans_le hr.1
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => dΨ r (hpos r hr)) ?_
    refine ContinuousOn.intervalIntegrable fun r hr => ?_
    have h0 := hpos r hr
    have b1 : ContinuousAt (fun r : ℝ => ((r ^ (2 * l + 2) : ℝ) : ℂ)) r := by fun_prop
    exact (b1.mul ((cS r h0).mul (dH r h0).continuousAt)).continuousWithinAt
  have h5 : Ψ (r₁ + 1) = 0 := by
    simp only [hΨ, hf, hf']
    rw [hχe2, show χ (r₁ + 1) = 0 from cut_zero le_rfl]; simp
  have h6 : Ψ r₁ = -(I / k) := by
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have hr' : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hw := wronski_rec l (mul_pos hk hr0).ne'
    have hw' : (sbj (l + 1) (k * r₁) : ℂ) * sby l (k * r₁) - sbj l (k * r₁) * sby (l + 1) (k * r₁) = (((k * r₁) ^ 2 : ℝ) : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, ← hw]; push_cast; ring
    simp only [hΨ, hf, hf']
    rw [hχe1, show χ r₁ = 1 from cut_one le_rfl]
    simp only [hG, hG', hH, hH', rG, hJ, hl, ofReal_zero, ofReal_one, zero_mul, zero_add, one_mul]
    have hrl : ((r₁ ^ l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hr0 l).ne'
    have e4 : ((r₁ ^ (2 * l + 2) : ℝ) : ℂ) = ((r₁ ^ l : ℝ) : ℂ) * ((r₁ ^ l : ℝ) : ℂ) * (r₁ : ℂ) ^ 2 := by push_cast; ring
    rw [e4]
    have e5 : ∀ a b c d R : ℂ, R ≠ 0 → R * R * (r₁ : ℂ) ^ 2 * (-(k : ℂ) * (R⁻¹ * b) * (R⁻¹ * (a + I * c)) - R⁻¹ * a * (-(k : ℂ) * (R⁻¹ * (b + I * d)))) =
        -(I * k * (r₁ : ℂ) ^ 2) * (b * c - a * d) := by
      intro a b c d R hR; field_simp; ring
    rw [e5 _ _ _ _ _ hrl, hw']
    push_cast; field_simp
  rw [h1, h3, h4, h5, h6, hgz] at hrep
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have h7 : I ^ (l + 1) * (k : ℂ) * c * (0 - -(I / k)) = -(I ^ l * c) := by
    have e : (k : ℂ) * (0 - -(I / k)) = I := by rw [zero_sub, neg_neg]; field_simp
    rw [pow_succ]; linear_combination (I ^ l * I * c) * e + I ^ l * c * I_sq
  rw [h7] at hrep
  exact (neg_injective hrep).symm

/-- **Addition formula**. -/
theorem add_formula {k : ℝ} (hk : 0 < k) (l : ℕ) {p : E3 → ℝ} (hp : SH l p) {z : E3} {r : ℝ} (hr : ‖z‖ < r) :
    ∫ η : S2, Phi k (r • (η : E3) - z) * (res p η : ℂ) ∂sigma2 = I * k * hl l (k * r) * (wav k l p z : ℂ) := by
  have h1 := layer_formula hk l hp hr
  have h2 := funk_hecke hk l hp z
  rw [aI] at h1
  rw [h1, ← uc_eq_wav l hp, h2]
  ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.funk_hecke
#print axioms PaperVerify.IM8.add_formula
