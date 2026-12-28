import PaperVerify.IM8PatchMulti
import PaperVerify.IM8PatchPoint
import PaperVerify.IM8PatchGlobal

/-!
# The two steps of lem:patch in full on one coordinate box

`ψ : ℝⁿ → X` (a coordinate box, real points); `f θ : ℂⁿ → ℂ` is holomorphic with `‖f θ‖ ≤ M` on the complex box
`ball 0 r` (sup norm), and `‖f θ(u)‖ = |H θ(ψ u)|` (`u` real).
* **`box_localProp`**: if some nonempty open subset of `W = ψ(ball 0 (r/2))` is good, then `W` is good (step 2,
  `patch_multi`);
* **`box_start`**: if `m(ψ A) ≤ C₁|A|` and for each `θ ∈ T` there is a measurable `P ⊆ ψ(ball 0 (r/16))` with
  `m(P) ≥ c > 0` and `|H θ| ≤ C₂δ(θ)` on `P`, then the open set `ψ(ball 0 (r/16))` is good for `T` (step 1,
  `patch_point`). Only the upper bound for the surface density is used.
-/

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

namespace PaperVerify.IM8

variable {X Θ : Type*} [TopologicalSpace X] {H : Θ → X → ℝ} {δ : Θ → ℝ} {n : ℕ}

theorem cpx_norm (u : Fin n → ℝ) : ‖cpx u‖ = ‖u‖ := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    show ‖((u i : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real]; exact norm_le_pi_norm u i
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    have := norm_le_pi_norm (cpx u) i
    rwa [show cpx u i = ((u i : ℝ) : ℂ) from rfl, Complex.norm_real] at this

theorem polyNbhd_sub {r : ℝ} (hr : 0 < r) :
    polyNbhd (fun _ : Fin n => -(r / 2)) (fun _ => r / 2) (r / 4) ⊆ ball 0 r := by
  intro z hz
  rw [mem_ball_zero_iff]
  refine (pi_norm_lt_iff hr).mpr fun i => ?_
  obtain ⟨x, hx, hd⟩ := hz i
  rw [dist_eq_norm] at hd
  have h1 : ‖z i‖ ≤ ‖z i - (x : ℂ)‖ + ‖(x : ℂ)‖ := by
    simpa using norm_add_le (z i - (x : ℂ)) (x : ℂ)
  have h2 : ‖(x : ℂ)‖ ≤ r / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hx
  linarith

/-- Step 2. -/
theorem box_localProp (hδ : ∀ θ, 0 ≤ δ θ ∧ δ θ ≤ 1) {T : Set Θ} {ψ : (Fin n → ℝ) → X} {r M : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hψc : ContinuousOn ψ (ball 0 r))
    {f : Θ → (Fin n → ℂ) → ℂ} (hf : ∀ θ, DifferentiableOn ℂ (f θ) (ball 0 r))
    (hfM : ∀ θ, ∀ z ∈ ball (0 : Fin n → ℂ) r, ‖f θ z‖ ≤ M)
    (hfH : ∀ θ, ∀ u ∈ ball (0 : Fin n → ℝ) r, ‖f θ (cpx u)‖ = |H θ (ψ u)|)
    {V : Set X} (hVo : IsOpen V) (hVW : V ⊆ ψ '' ball 0 (r / 2)) (hVne : V.Nonempty)
    (hV : Good H δ T V) : Good H δ T (ψ '' ball 0 (r / 2)) := by
  obtain ⟨C, β, hβ, hb⟩ := hV
  obtain ⟨x, hxV⟩ := hVne
  obtain ⟨u0, hu0, rfl⟩ := hVW hxV
  have hu0r : u0 ∈ ball (0 : Fin n → ℝ) r := ball_subset_ball (by linarith) hu0
  -- the preimage of `V` contains a small box
  have h1 : ∀ᶠ u in 𝓝 u0, ψ u ∈ V :=
    (hψc.continuousAt (isOpen_ball.mem_nhds hu0r)).eventually (hVo.mem_nhds hxV)
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (h1.and (isOpen_ball.mem_nhds hu0))
  set A : Fin n → ℝ := fun _ => -(r / 2)
  set B : Fin n → ℝ := fun _ => r / 2
  set a : Fin n → ℝ := fun i => u0 i - e / 2
  set b : Fin n → ℝ := fun i => u0 i + e / 2
  have hin : ∀ u : Fin n → ℝ, (∀ i, u i ∈ Icc (a i) (b i)) → u ∈ ball u0 e := by
    intro u hu
    rw [mem_ball, dist_eq_norm]
    refine (pi_norm_lt_iff he).mpr fun i => ?_
    have q1 : u0 i - e / 2 ≤ u i := (hu i).1
    have q2 : u i ≤ u0 i + e / 2 := (hu i).2
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hbd : ∀ u : Fin n → ℝ, (∀ i, u i ∈ Icc (a i) (b i)) → ∀ i, |u i| < r / 2 := by
    intro u hu i
    have h2 : u ∈ ball (0 : Fin n → ℝ) (r / 2) := (hball u (hin u hu)).2
    rw [mem_ball_zero_iff] at h2
    exact ((pi_norm_lt_iff (by linarith)).mp h2 i)
  have ha' := hbd a fun i => ⟨le_rfl, by simp only [a, b]; linarith⟩
  have hb' := hbd b fun i => ⟨by simp only [a, b]; linarith, le_rfl⟩
  obtain ⟨C', hC', β', hβ', hp⟩ := patch_multi (A := A) (B := B) (a := a) (b := b) (ρ := r / 4)
    (fun i => (abs_lt.mp (ha' i)).1.le) (fun i => by simp only [a, b]; linarith)
    (fun i => (abs_lt.mp (hb' i)).2.le) (by linarith)
  set C1 := max C 0
  refine ⟨M * (C' * (C1 / M) ^ β'), β * β', mul_pos hβ hβ', fun θ hθ x hx => ?_⟩
  obtain ⟨u, hu, rfl⟩ := hx
  have hsub := polyNbhd_sub (n := n) hr
  have hδ0 := (hδ θ).1
  have hεn : 0 ≤ C1 / M * δ θ ^ β :=
    mul_nonneg (div_nonneg (le_max_right _ _) hM.le) (Real.rpow_nonneg hδ0 _)
  have hur : u ∈ ball (0 : Fin n → ℝ) r := ball_subset_ball (by linarith) hu
  have h3 := hp (fun z => (M : ℂ)⁻¹ * f θ z) (C1 / M * δ θ ^ β) hεn
    (((hf θ).mono hsub).const_mul _)
    (fun z hz => by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM, inv_mul_le_iff₀ hM,
        mul_one]
      exact hfM θ z (hsub hz))
    (fun v hv => by
      have h4 := hball v (hin v hv)
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM, inv_mul_le_iff₀ hM,
        hfH θ v (ball_subset_ball (half_le_self hr.le) h4.2)]
      calc |H θ (ψ v)| ≤ C * δ θ ^ β := hb θ hθ _ h4.1
        _ ≤ C1 * δ θ ^ β := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ0 _)
        _ = M * (C1 / M * δ θ ^ β) := by field_simp)
    u (fun i => abs_le.mp ((norm_le_pi_norm u i).trans (mem_ball_zero_iff.mp hu).le))
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM, inv_mul_le_iff₀ hM,
    hfH θ u hur, Real.mul_rpow (div_nonneg (le_max_right _ _) hM.le) (Real.rpow_nonneg hδ0 _),
    ← Real.rpow_mul hδ0] at h3
  calc _ ≤ _ := h3
    _ = _ := by ring

/-- Step 1. -/
theorem box_start [Nonempty (Fin n)] {T : Set Θ} {ψ : (Fin n → ℝ) → X} {r M : ℝ}
    (hδ : ∀ θ, 0 ≤ δ θ ∧ δ θ ≤ 1) (hr : 0 < r) (hM : 0 ≤ M)
    {f : Θ → (Fin n → ℂ) → ℂ} (hf : ∀ θ, DifferentiableOn ℂ (f θ) (ball 0 r))
    (hfM : ∀ θ, ∀ z ∈ ball (0 : Fin n → ℂ) r, ‖f θ z‖ ≤ M)
    (hfH : ∀ θ, ∀ u ∈ ball (0 : Fin n → ℝ) r, ‖f θ (cpx u)‖ = |H θ (ψ u)|)
    {c C2 : ℝ} (hc : 0 < c) (hC2 : 0 < C2)
    (hF : ∀ θ ∈ T, ∃ F : Set (Fin n → ℝ), MeasurableSet F ∧ F ⊆ ball 0 (r / 16) ∧
      ENNReal.ofReal c ≤ volume F ∧ ∀ u ∈ F, |H θ (ψ u)| ≤ C2 * δ θ) :
    Good H δ T (ψ '' ball 0 (r / 16)) := by
  set D := r / 8
  have hD : 0 < D := by simp only [D]; linarith
  set d := Module.finrank ℝ (Fin n → ℝ)
  set s := ((volume : Measure (Fin n → ℝ)).toSphere univ).toReal
  have hsT : (volume : Measure (Fin n → ℝ)).toSphere univ ≠ ⊤ := by
    rw [Measure.toSphere_apply_univ]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne
  have hs : 0 < s := ENNReal.toReal_pos
    (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)) hsT
  set a := c / (D ^ (d - 1) * s)
  have ha : 0 < a := by positivity
  set M' := M / C2
  have hM' : 0 ≤ M' := by positivity
  set A := 8 * Real.exp 1 * D / a
  set α := Real.log 3 / Real.log (3 * A)
  set K := 3 * (A + M' + 1)
  have hK : 0 ≤ K := by positivity
  -- for each `ε ≥ δ`, `0 < ε ≤ 1`
  have key : ∀ θ ∈ T, ∀ ε, 0 < ε → ε ≤ 1 → δ θ ≤ ε → ∀ u ∈ ball (0 : Fin n → ℝ) (r / 16),
      a ≤ D ∧ |H θ (ψ u)| ≤ C2 * (K * ε ^ α) := by
    intro θ hθ ε hε hε1 hδε z hz
    obtain ⟨F, hFm, hFb, hFv, hFH⟩ := hF θ hθ
    have hzn := mem_ball_zero_iff.mp hz
    have hzr : z ∈ ball (0 : Fin n → ℝ) r := ball_subset_ball (by linarith) hz
    have hFD : F ⊆ closedBall z D := fun x hx => by
      have h1 := mem_ball_zero_iff.mp (hFb hx)
      rw [mem_closedBall, dist_eq_norm]
      have := norm_sub_le x z
      simp only [D]; linarith
    have hrw : ENNReal.ofReal (D ^ (d - 1)) *
        ((volume : Measure (Fin n → ℝ)).toSphere univ * ENNReal.ofReal a) = ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_toReal hsT, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      show D ^ (d - 1) * (s * (c / (D ^ (d - 1) * s))) = c
      field_simp
    have hcC : (C2 : ℂ) ≠ 0 := by exact_mod_cast hC2.ne'
    have hdiv : ∀ w : ℂ, ‖(C2 : ℂ)⁻¹ * w‖ = ‖w‖ / C2 := fun w => by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC2, inv_mul_eq_div]
    have hsegment : ∀ v : sphere (0 : Fin n → ℝ) 1, ∀ w : ℂ, ‖w‖ ≤ 4 * D →
        cpx z + w • cpx (v : Fin n → ℝ) ∈ ball (0 : Fin n → ℂ) r := by
      intro v w hw
      rw [mem_ball_zero_iff]
      have h1 := norm_add_le (cpx z) (w • cpx (v : Fin n → ℝ))
      rw [norm_smul, cpx_norm, cpx_norm, mem_sphere_zero_iff_norm.mp v.2, mul_one] at h1
      simp only [D] at hw; linarith
    have h2 := patch_point volume (fun u => (C2 : ℂ)⁻¹ * f θ (cpx u)) z hFm hD ha hM' hε hε1 hFD
      (fun x hx => by
        show ‖(C2 : ℂ)⁻¹ * f θ (cpx x)‖ ≤ ε
        rw [hdiv, hfH θ x (ball_subset_ball (by linarith) (hFb hx)), div_le_iff₀ hC2]
        refine (hFH x hx).trans ?_
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hδε hC2.le)
      (hrw.le.trans hFv)
      (fun v => by
        have hl : Differentiable ℂ fun w : ℂ => cpx z + w • cpx (v : Fin n → ℝ) :=
          (differentiable_const _).add (differentiable_id.smul_const _)
        have hd : DifferentiableOn ℂ (fun w : ℂ => (C2 : ℂ)⁻¹ * f θ (cpx z + w • cpx (v : Fin n → ℝ)))
            (closedBall 0 (4 * D)) := by
          refine DifferentiableOn.const_mul ?_ _
          exact (hf θ).comp hl.differentiableOn fun w hw =>
            hsegment v w (mem_closedBall_zero_iff.mp hw)
        refine ⟨_, hd.diffContOnCl_ball le_rfl, fun w hw => ?_, fun t _ _ => ?_⟩
        · show ‖(C2 : ℂ)⁻¹ * f θ (cpx z + w • cpx (v : Fin n → ℝ))‖ ≤ M / C2
          rw [hdiv]
          exact div_le_div_of_nonneg_right
            (hfM θ _ (hsegment v w (mem_sphere_zero_iff_norm.mp hw).le)) hC2.le
        · show (C2 : ℂ)⁻¹ * f θ (cpx z + (t : ℂ) • cpx (v : Fin n → ℝ)) =
            (C2 : ℂ)⁻¹ * f θ (cpx (z + t • (v : Fin n → ℝ)))
          congr 2
          funext i; simp [cpx])
    have h3 : ‖(C2 : ℂ)⁻¹ * f θ (cpx z)‖ ≤ K * ε ^ α := h2
    rw [hdiv, hfH θ z hzr, div_le_iff₀ hC2] at h3
    refine ⟨?_, by linarith⟩
    -- `a ≤ D`: `c ≤ |F| ≤ |B̄(z, D)| = Dᵈ|B₁|`
    have h4 : ENNReal.ofReal c ≤ volume (closedBall z D) := hFv.trans (measure_mono hFD)
    have hd1 : 1 ≤ d := by
      show 1 ≤ Module.finrank ℝ (Fin n → ℝ)
      rw [Module.finrank_fin_fun]; exact Fin.pos_iff_nonempty.mpr inferInstance
    have h5 : volume (closedBall z D) = ENNReal.ofReal (D ^ d) * volume (ball (0 : Fin n → ℝ) 1) :=
      Measure.addHaar_closedBall _ z hD.le
    have h6 : s = d * (volume (ball (0 : Fin n → ℝ) 1)).toReal := by
      simp only [s]; rw [Measure.toSphere_apply_univ, ENNReal.toReal_mul]; simp [d]
    have hvT : volume (ball (0 : Fin n → ℝ) 1) ≠ ⊤ := measure_ball_lt_top.ne
    have h7 : c ≤ D ^ d * (volume (ball (0 : Fin n → ℝ) 1)).toReal := by
      rw [h5, ← ENNReal.ofReal_toReal hvT, ← ENNReal.ofReal_mul (by positivity)] at h4
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h4
    have h8 : c ≤ D * (D ^ (d - 1) * s) := by
      have e1 : D * D ^ (d - 1) = D ^ d := by rw [← pow_succ', Nat.sub_add_cancel hd1]
      rw [← mul_assoc, e1, h6]
      refine h7.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      exact le_mul_of_one_le_left ENNReal.toReal_nonneg this
    rwa [div_le_iff₀ (by positivity)]
  rcases T.eq_empty_or_nonempty with hT | ⟨θ0, hθ0⟩
  · subst hT; exact good_empty_param _
  have haD : a ≤ D := (key θ0 hθ0 1 one_pos le_rfl (hδ θ0).2 0 (mem_ball_self (by linarith))).1
  have hA1 : 1 ≤ A := by
    simp only [A]; rw [le_div_iff₀ ha]
    have : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    nlinarith
  have hα : 0 < α := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by linarith))
  refine ⟨C2 * K, α, hα, fun θ hθ x hx => ?_⟩
  obtain ⟨u, hu, rfl⟩ := hx
  rcases (hδ θ).1.eq_or_lt with h0 | h0
  · rw [← h0, Real.zero_rpow hα.ne', mul_zero]
    have hlim : Tendsto (fun ε : ℝ => C2 * (K * ε ^ α)) (𝓝[>] 0) (𝓝 (C2 * (K * 0 ^ α))) := by
      have hc : ContinuousAt (fun ε : ℝ => C2 * (K * ε ^ α)) 0 :=
        ((Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).const_mul K).const_mul C2
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    rw [Real.zero_rpow hα.ne', mul_zero, mul_zero] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
    exact (key θ hθ ε hε.1 hε.2 (h0 ▸ hε.1.le) u hu).2
  · have := (key θ hθ (δ θ) h0 (hδ θ).2 le_rfl u hu).2
    rwa [mul_assoc]

end PaperVerify.IM8

#print axioms PaperVerify.IM8.box_localProp
#print axioms PaperVerify.IM8.box_start
