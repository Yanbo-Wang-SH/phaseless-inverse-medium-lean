import PaperVerify.IM8DfCore
import PaperVerify.IM8DfRiesz
import PaperVerify.IM8LbNear

/-!
# lem:diff: one segment in the finite model

`𝔄` is a complex Banach algebra (in the paper, the bounded operators on `L²(B_R)`), `T(K) = K(1-GK)⁻¹`,
`dT_K[f] = (1-KG)⁻¹f(1-GK)⁻¹`.
The measurements are `F_j(K) = Re Λ_j(T(K))` with `Λ_j` complex linear (in the paper `Λ_j(T) = tr(M_jHᵗTH)`).
`𝔈` is a real Hilbert space, `κ : 𝔈 → 𝔄` and `μ_j : 𝔈 → ℝ` are real linear; the `j`-th column `acol j ∈ 𝔈` is
given by `⟪acol j, e⟫ = Re Λ_j(dT_K[κ e]) + μ_j e` (`acol_inner`).
* `cv`: holomorphic extension `½(R(ψ(ζ)) + conj R(ψ(ζ̄)))` of the columns along `K₀ + ζK₁`;
* **`df_wedge`**: bounds for the first and second derivatives along the segment of the exterior product of the `k`
  columns; **`df_det`**: the same bounds for frame determinants.
-/

open Metric Set

namespace PaperVerify.IM8

variable {𝔄 : Type*} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] [CompleteSpace 𝔄] [NormOneClass 𝔄]
variable {ι 𝔈 : Type*} [NormedAddCommGroup 𝔈] [InnerProductSpace ℝ 𝔈]

noncomputable def dTn (G K f : 𝔄) : 𝔄 := Ring.inverse (1 - K * G) * f * Ring.inverse (1 - G * K)

theorem unit_sub {X : 𝔄} (h : ‖X‖ ≤ 1 / 2) : IsUnit (1 - X) :=
  ⟨Units.oneSub X (by linarith), rfl⟩

theorem inv_sub_le {X : 𝔄} (h : ‖X‖ ≤ 1 / 2) : ‖Ring.inverse (1 - X)‖ ≤ 2 := by
  have h1 := inv_norm_le (Ring.inverse_mul_cancel _ (unit_sub h)) (by linarith)
  refine h1.trans ?_
  rw [div_le_iff₀ (by linarith)]; linarith

theorem KG_le {G K : 𝔄} (h : ‖K‖ * ‖G‖ ≤ 1 / 2) : ‖K * G‖ ≤ 1 / 2 ∧ ‖G * K‖ ≤ 1 / 2 :=
  ⟨(norm_mul_le _ _).trans h, (norm_mul_le _ _).trans (by rwa [mul_comm])⟩

theorem dTn_norm {G K : 𝔄} (h : ‖K‖ * ‖G‖ ≤ 1 / 2) (f : 𝔄) : ‖dTn G K f‖ ≤ 4 * ‖f‖ := by
  have h1 := inv_sub_le (KG_le h).1
  have h2 := inv_sub_le (KG_le h).2
  calc ‖dTn G K f‖ ≤ ‖Ring.inverse (1 - K * G)‖ * ‖f‖ * ‖Ring.inverse (1 - G * K)‖ :=
        (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ 2 * ‖f‖ * 2 := by gcongr
    _ = _ := by ring

/-- `S ↦ Λ ∘ S ∘ κ`, complex linear. -/
noncomputable def Th (Λ : 𝔄 →L[ℂ] ℂ) (κ : 𝔈 →L[ℝ] 𝔄) : (𝔄 →L[ℂ] 𝔄) →L[ℂ] (𝔈 →L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun S => ((Λ.comp S).restrictScalars ℝ).comp κ
      map_add' := fun S S' => by ext e; simp
      map_smul' := fun c S => by ext e; simp } (‖Λ‖ * ‖κ‖) (fun S => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
        calc ‖Λ (S (κ e))‖ ≤ ‖Λ‖ * (‖S‖ * (‖κ‖ * ‖e‖)) := by
              refine (Λ.le_opNorm _).trans ?_
              gcongr
              refine (S.le_opNorm _).trans ?_
              gcongr
              exact κ.le_opNorm _
          _ = _ := by ring)

theorem Th_apply (Λ : 𝔄 →L[ℂ] ℂ) (κ : 𝔈 →L[ℝ] 𝔄) (S : 𝔄 →L[ℂ] 𝔄) (e : 𝔈) : Th Λ κ S e = Λ (S (κ e)) := rfl

noncomputable def cps (G : 𝔄) (Λ : 𝔄 →L[ℂ] ℂ) (κ : 𝔈 →L[ℝ] 𝔄) (μ : 𝔈 →L[ℝ] ℝ) (K : 𝔄) : 𝔈 →L[ℝ] ℂ :=
  Th Λ κ (ContinuousLinearMap.mulLeftRight ℂ 𝔄 (Ring.inverse (1 - K * G)) (Ring.inverse (1 - G * K))) +
    Complex.ofRealCLM.comp μ

theorem cps_apply (G : 𝔄) (Λ : 𝔄 →L[ℂ] ℂ) (κ : 𝔈 →L[ℝ] 𝔄) (μ : 𝔈 →L[ℝ] ℝ) (K : 𝔄) (e : 𝔈) :
    cps G Λ κ μ K e = Λ (dTn G K (κ e)) + (μ e : ℂ) := rfl

theorem cps_norm {G K : 𝔄} (h : ‖K‖ * ‖G‖ ≤ 1 / 2) (Λ : 𝔄 →L[ℂ] ℂ) (κ : 𝔈 →L[ℝ] 𝔄) (μ : 𝔈 →L[ℝ] ℝ) :
    ‖cps G Λ κ μ K‖ ≤ 4 * ‖Λ‖ * ‖κ‖ + ‖μ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  rw [cps_apply]
  calc ‖Λ (dTn G K (κ e)) + (μ e : ℂ)‖ ≤ ‖Λ (dTn G K (κ e))‖ + ‖(μ e : ℂ)‖ := norm_add_le _ _
    _ ≤ ‖Λ‖ * (4 * (‖κ‖ * ‖e‖)) + ‖μ‖ * ‖e‖ := by
        gcongr
        · refine (Λ.le_opNorm _).trans ?_
          gcongr
          refine (dTn_norm h _).trans ?_
          gcongr
          exact κ.le_opNorm _
        · rw [Complex.norm_real]; exact μ.le_opNorm _
    _ = _ := by ring

theorem inv_line_diff {G K₀ K₁ : 𝔄} {ζ : ℂ} (h : ‖K₀ + ζ • K₁‖ * ‖G‖ ≤ 1 / 2) :
    DifferentiableAt ℂ (fun z : ℂ => Ring.inverse (1 - (K₀ + z • K₁) * G)) ζ ∧
      DifferentiableAt ℂ (fun z : ℂ => Ring.inverse (1 - G * (K₀ + z • K₁))) ζ := by
  have hL : DifferentiableAt ℂ (fun z : ℂ => K₀ + z • K₁) ζ :=
    (differentiableAt_const _).add (differentiableAt_id.smul_const K₁)
  have h1 : DifferentiableAt ℂ (fun z : ℂ => 1 - (K₀ + z • K₁) * G) ζ :=
    (differentiableAt_const _).sub (hL.mul_const G)
  have h2 : DifferentiableAt ℂ (fun z : ℂ => 1 - G * (K₀ + z • K₁)) ζ :=
    (differentiableAt_const _).sub (hL.const_mul G)
  have h3 : DifferentiableAt ℂ (Ring.inverse : 𝔄 → 𝔄) (1 - (K₀ + ζ • K₁) * G) :=
    differentiableAt_inverse (unit_sub (KG_le h).1)
  have h4 : DifferentiableAt ℂ (Ring.inverse : 𝔄 → 𝔄) (1 - G * (K₀ + ζ • K₁)) :=
    differentiableAt_inverse (unit_sub (KG_le h).2)
  constructor
  · exact DifferentiableAt.comp (g := (Ring.inverse : 𝔄 → 𝔄)) (f := fun z : ℂ => 1 - (K₀ + z • K₁) * G) ζ h3 h1
  · exact DifferentiableAt.comp (g := (Ring.inverse : 𝔄 → 𝔄)) (f := fun z : ℂ => 1 - G * (K₀ + z • K₁)) ζ h4 h2

theorem cps_diff {G K₀ K₁ : 𝔄} {ζ : ℂ} (h : ‖K₀ + ζ • K₁‖ * ‖G‖ ≤ 1 / 2) (Λ : 𝔄 →L[ℂ] ℂ) (κ : 𝔈 →L[ℝ] 𝔄)
    (μ : 𝔈 →L[ℝ] ℝ) : DifferentiableAt ℂ (fun z : ℂ => cps G Λ κ μ (K₀ + z • K₁)) ζ := by
  obtain ⟨h1, h2⟩ := inv_line_diff h
  have h3 : DifferentiableAt ℂ (fun z : ℂ => ContinuousLinearMap.mulLeftRight ℂ 𝔄
      (Ring.inverse (1 - (K₀ + z • K₁) * G))) ζ :=
    (ContinuousLinearMap.mulLeftRight ℂ 𝔄).differentiableAt.comp ζ h1
  have h4 := h3.clm_apply h2
  exact ((Th Λ κ).differentiableAt.comp ζ h4).add_const _

theorem dTn_diff {G K₀ K₁ : 𝔄} {ζ : ℂ} (h : ‖K₀ + ζ • K₁‖ * ‖G‖ ≤ 1 / 2) (Λ : 𝔄 →L[ℂ] ℂ) (f : 𝔄) :
    DifferentiableAt ℂ (fun z : ℂ => Λ (dTn G (K₀ + z • K₁) f)) ζ := by
  obtain ⟨h1, h2⟩ := inv_line_diff h
  exact Λ.differentiableAt.comp ζ ((h1.mul_const f).mul h2)

theorem conj_ext_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [StarAddMonoid E] [NormedStarGroup E]
    [StarModule ℂ E] {f : ℂ → E} {ζ : ℂ} (h : DifferentiableAt ℂ f ((starRingEnd ℂ) ζ)) :
    DifferentiableAt ℂ (fun z => star (f ((starRingEnd ℂ) z))) ζ := by
  have := h.star_star
  have e : star ((starRingEnd ℂ) ζ) = ζ := Complex.conj_conj ζ
  rw [e] at this
  exact this

/-- The operators remain small in a complex neighbourhood of the segment. -/
theorem near_le {G K₀ K₁ : 𝔄} {ρ : ℝ} (hK : ∀ τ ∈ Icc (0 : ℝ) 1, ‖K₀ + (τ : ℂ) • K₁‖ * ‖G‖ ≤ 1 / 4)
    (h1 : ‖K₁‖ * ‖G‖ * ρ ≤ 1 / 4) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ closedBall (τ : ℂ) ρ) :
    ‖K₀ + z • K₁‖ * ‖G‖ ≤ 1 / 2 := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have e : K₀ + z • K₁ = (K₀ + (τ : ℂ) • K₁) + (z - τ) • K₁ := by rw [sub_smul]; abel
  have h2 : ‖K₀ + z • K₁‖ ≤ ‖K₀ + (τ : ℂ) • K₁‖ + ρ * ‖K₁‖ := by
    rw [e]
    refine (norm_add_le _ _).trans ?_
    gcongr
    rw [norm_smul]; gcongr
  have h3 := hK τ hτ
  calc _ ≤ (‖K₀ + (τ : ℂ) • K₁‖ + ρ * ‖K₁‖) * ‖G‖ := by gcongr
    _ = ‖K₀ + (τ : ℂ) • K₁‖ * ‖G‖ + ‖K₁‖ * ‖G‖ * ρ := by ring
    _ ≤ _ := by linarith

theorem conj_ball {τ ρ : ℝ} {z : ℂ} (hz : z ∈ closedBall (τ : ℂ) ρ) :
    (starRingEnd ℂ) z ∈ closedBall (τ : ℂ) ρ := by
  rw [mem_closedBall, dist_eq_norm] at hz ⊢
  have : (starRingEnd ℂ) z - τ = (starRingEnd ℂ) (z - τ) := by simp
  rw [this, RCLike.norm_conj]; exact hz

section wedge
variable [CompleteSpace 𝔈]

/-- The `j`-th column of `𝒜`. -/
noncomputable def acol (G : 𝔄) (Λ : 𝔄 →L[ℂ] ℂ) (κ : 𝔈 →L[ℝ] 𝔄) (μ : 𝔈 →L[ℝ] ℝ) (K : 𝔄) : 𝔈 :=
  rz (Complex.reCLM.comp (cps G Λ κ μ K))

theorem acol_inner (G : 𝔄) (Λ : 𝔄 →L[ℂ] ℂ) (κ : 𝔈 →L[ℝ] 𝔄) (μ : 𝔈 →L[ℝ] ℝ) (K : 𝔄) (e : 𝔈) :
    inner ℝ (acol G Λ κ μ K) e = (Λ (dTn G K (κ e))).re + μ e := by
  rw [acol, rz_inner, ContinuousLinearMap.comp_apply, cps_apply]; simp

noncomputable def cv (b : HilbertBasis ι ℝ 𝔈) (G : 𝔄) (Λ : 𝔄 →L[ℂ] ℂ) (κ : 𝔈 →L[ℝ] 𝔄) (μ : 𝔈 →L[ℝ] ℝ)
    (K₀ K₁ : 𝔄) (ζ : ℂ) : L2C ι :=
  (1 / 2 : ℂ) • (Rz b (cps G Λ κ μ (K₀ + ζ • K₁)) +
    star (Rz b (cps G Λ κ μ (K₀ + ((starRingEnd ℂ) ζ) • K₁))))

theorem cv_real (b : HilbertBasis ι ℝ 𝔈) (G : 𝔄) (Λ : 𝔄 →L[ℂ] ℂ) (κ : 𝔈 →L[ℝ] 𝔄) (μ : 𝔈 →L[ℝ] ℝ)
    (K₀ K₁ : 𝔄) (τ : ℝ) : cv b G Λ κ μ K₀ K₁ τ = cJ b (acol G Λ κ μ (K₀ + (τ : ℂ) • K₁)) := by
  rw [cv, Complex.conj_ofReal, Rz_real]; rfl

/-- **lem:diff, first part (one segment, explicit constants)** -/
theorem df_wedge (b : HilbertBasis ι ℝ 𝔈) {k n : ℕ} {G K₀ Ke : 𝔄} {Λ : Fin k → 𝔄 →L[ℂ] ℂ} {κ : 𝔈 →L[ℝ] 𝔄}
    {μ : Fin k → 𝔈 →L[ℝ] ℝ} {ρ D h M : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hn : 3 ≤ n) (hh : 0 < h) (hh1 : h ≤ 1)
    (hD0 : 0 < D) (hD : ∀ j, 2 * (4 * ‖Λ j‖ * ‖κ‖ + ‖μ j‖) ≤ D)
    (hK : ∀ s ∈ Icc (0 : ℝ) h, ‖K₀ + (s : ℂ) • Ke‖ * ‖G‖ ≤ 1 / 4) (hKe : ‖Ke‖ * ‖G‖ * ρ ≤ 1 / 4)
    (hBn : (k.factorial : ℝ) * D ^ k ≤ Real.exp ((n : ℝ) ^ 9)) (hMn : Real.exp (-(n : ℝ) ^ 8) ≤ M)
    {w : ℝ → L2C (Fin k → ι)} (hw : ∀ s : ℝ, w s = ew b fun j => acol G (Λ j) κ (μ j) (K₀ + (s : ℂ) • Ke))
    (hM : ∀ s ∈ Icc (0 : ℝ) h, ‖w s‖ ≤ M) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) h) :
    DifferentiableAt ℝ w s ∧ DifferentiableAt ℝ (deriv w) s ∧
    ‖deriv w s‖ ≤ 64 * (n : ℝ) ^ 20 / ρ * h⁻¹ * M ∧
    ‖deriv (deriv w) s‖ ≤ 1200 * (n : ℝ) ^ 40 / ρ ^ 2 * (h⁻¹) ^ 2 * M := by
  set K₁ : 𝔄 := (h : ℂ) • Ke with hK1
  have hch : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hline : ∀ τ : ℝ, K₀ + (τ : ℂ) • K₁ = K₀ + ((τ * h : ℝ) : ℂ) • Ke := by
    intro τ; rw [hK1, smul_smul]; push_cast; rfl
  have hK' : ∀ τ ∈ Icc (0 : ℝ) 1, ‖K₀ + (τ : ℂ) • K₁‖ * ‖G‖ ≤ 1 / 4 := by
    intro τ hτ
    rw [hline]
    exact hK _ ⟨mul_nonneg hτ.1 hh.le, mul_le_of_le_one_left hh.le hτ.2⟩
  have hK1' : ‖K₁‖ * ‖G‖ * ρ ≤ 1 / 4 := by
    refine le_trans ?_ hKe
    gcongr
    rw [hK1, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
    exact mul_le_of_le_one_left (norm_nonneg _) hh1
  set F : ℂ → L2C (Fin k → ι) := fun ζ => wdg fun j => cv b G (Λ j) κ (μ j) K₀ K₁ ζ with hFdef
  have hwF : ∀ s : ℝ, w s = F ((s / h : ℝ) : ℂ) := by
    intro s
    rw [hw, hFdef]
    simp only [cv_real, hline]
    rw [div_mul_cancel₀ _ hh.ne']; rfl
  have hFr : ∀ τ ∈ Icc (0 : ℝ) 1, ‖F τ‖ ≤ M := by
    intro τ hτ
    have h1 := hwF (τ * h)
    rw [mul_div_cancel_right₀ _ hh.ne'] at h1
    rw [← h1]
    exact hM _ ⟨mul_nonneg hτ.1 hh.le, mul_le_of_le_one_left hh.le hτ.2⟩
  have hFd : ∀ τ ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ F (closedBall (τ : ℂ) ρ) := by
    intro τ hτ
    refine wdg_differentiableOn fun j z hz => DifferentiableAt.differentiableWithinAt ?_
    have h1 := cps_diff (near_le hK' hK1' hτ hz) (Λ j) κ (μ j)
    have h2 := cps_diff (near_le hK' hK1' hτ (conj_ball hz)) (Λ j) κ (μ j)
    have h3 := (Rz b).differentiableAt.comp z h1
    have h4 := (Rz b).differentiableAt.comp _ h2
    exact (h3.add (conj_ext_diff h4)).const_smul (1 / 2 : ℂ)
  have hcvb : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall (τ : ℂ) ρ, ∀ j, ‖cv b G (Λ j) κ (μ j) K₀ K₁ z‖ ≤ D := by
    intro τ hτ z hz j
    have h1 := (Rz_norm b _).trans (mul_le_mul_of_nonneg_left
      (cps_norm (near_le hK' hK1' hτ hz) (Λ j) κ (μ j)) (by norm_num : (0 : ℝ) ≤ 2))
    have h2 := (Rz_norm b _).trans (mul_le_mul_of_nonneg_left
      (cps_norm (near_le hK' hK1' hτ (conj_ball hz)) (Λ j) κ (μ j)) (by norm_num : (0 : ℝ) ≤ 2))
    have h3 := hD j
    rw [cv, norm_smul]
    have h4 := norm_add_le (Rz b (cps G (Λ j) κ (μ j) (K₀ + z • K₁)))
      (star (Rz b (cps G (Λ j) κ (μ j) (K₀ + ((starRingEnd ℂ) z) • K₁))))
    rw [norm_star] at h4
    have h5 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h5]; linarith
  have hFb : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall (τ : ℂ) ρ, ‖F z‖ ≤ (k.factorial : ℝ) * D ^ k := by
    intro τ hτ z hz
    refine (wdg_norm_le _).trans ?_
    gcongr
    calc ∏ j, ‖cv b G (Λ j) κ (μ j) K₀ K₁ z‖ ≤ ∏ _j : Fin k, D :=
          by gcongr with j _; exact hcvb τ hτ z hz j
      _ = D ^ k := by simp
  have hB0 : 0 < (k.factorial : ℝ) * D ^ k := by positivity
  exact df_arc hρ hρ1 hn hB0 hh hFd hFb hBn hMn hFr hs hwF

end wedge

/-- Derivatives of a real-valued function and of its complex-valued copy. -/
theorem deriv_ofReal (g : ℝ → ℝ) (s : ℝ) : deriv (fun s => (g s : ℂ)) s = ((deriv g s : ℝ) : ℂ) := by
  by_cases hg : DifferentiableAt ℝ g s
  · exact hg.hasDerivAt.ofReal_comp.deriv
  · have : ¬ DifferentiableAt ℝ (fun s => (g s : ℂ)) s := by
      intro h
      apply hg
      have := Complex.reCLM.differentiableAt.comp s h
      exact this
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt this]; simp

theorem real_of_complex {g : ℝ → ℝ} {s A B : ℝ}
    (h : DifferentiableAt ℝ (fun s => (g s : ℂ)) s ∧ DifferentiableAt ℝ (deriv fun s => (g s : ℂ)) s ∧
      ‖deriv (fun s => (g s : ℂ)) s‖ ≤ A ∧ ‖deriv (deriv fun s => (g s : ℂ)) s‖ ≤ B) :
    DifferentiableAt ℝ g s ∧ DifferentiableAt ℝ (deriv g) s ∧ |deriv g s| ≤ A ∧ |deriv (deriv g) s| ≤ B := by
  have e : (deriv fun s => (g s : ℂ)) = fun s => ((deriv g s : ℝ) : ℂ) := funext (deriv_ofReal g)
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [e] at h2 h4
  rw [deriv_ofReal, Complex.norm_real] at h3 h4
  exact ⟨Complex.reCLM.differentiableAt.comp s h1, Complex.reCLM.differentiableAt.comp s h2, h3, h4⟩

/-- **lem:diff, second part (frame determinants, one segment, explicit constants)**: row `i` is
`Re Λ_j(dT[f_i]) + ν_{ij}`. -/
theorem df_det {k n : ℕ} {G K₀ Ke : 𝔄} {Λ : Fin k → 𝔄 →L[ℂ] ℂ} {f : Fin k → 𝔄} {ν : Fin k → Fin k → ℝ}
    {ρ D h M : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hn : 3 ≤ n) (hh : 0 < h) (hh1 : h ≤ 1)
    (hD0 : 0 < D) (hD : ∀ i j, 4 * ‖Λ j‖ * ‖f i‖ + |ν i j| ≤ D)
    (hK : ∀ s ∈ Icc (0 : ℝ) h, ‖K₀ + (s : ℂ) • Ke‖ * ‖G‖ ≤ 1 / 4) (hKe : ‖Ke‖ * ‖G‖ * ρ ≤ 1 / 4)
    (hBn : (k.factorial : ℝ) * D ^ k ≤ Real.exp ((n : ℝ) ^ 9)) (hMn : Real.exp (-(n : ℝ) ^ 8) ≤ M)
    {g : ℝ → ℝ} (hg : ∀ s : ℝ, g s = Matrix.det (Matrix.of fun i j =>
      (Λ j (dTn G (K₀ + (s : ℂ) • Ke) (f i))).re + ν i j))
    (hM : ∀ s ∈ Icc (0 : ℝ) h, |g s| ≤ M) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) h) :
    DifferentiableAt ℝ g s ∧ DifferentiableAt ℝ (deriv g) s ∧
    |deriv g s| ≤ 64 * (n : ℝ) ^ 20 / ρ * h⁻¹ * M ∧
    |deriv (deriv g) s| ≤ 1200 * (n : ℝ) ^ 40 / ρ ^ 2 * (h⁻¹) ^ 2 * M := by
  apply real_of_complex
  set K₁ : 𝔄 := (h : ℂ) • Ke with hK1
  have hline : ∀ τ : ℝ, K₀ + (τ : ℂ) • K₁ = K₀ + ((τ * h : ℝ) : ℂ) • Ke := by
    intro τ; rw [hK1, smul_smul]; push_cast; rfl
  have hK' : ∀ τ ∈ Icc (0 : ℝ) 1, ‖K₀ + (τ : ℂ) • K₁‖ * ‖G‖ ≤ 1 / 4 := by
    intro τ hτ
    rw [hline]
    exact hK _ ⟨mul_nonneg hτ.1 hh.le, mul_le_of_le_one_left hh.le hτ.2⟩
  have hK1' : ‖K₁‖ * ‖G‖ * ρ ≤ 1 / 4 := by
    refine le_trans ?_ hKe
    gcongr
    rw [hK1, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
    exact mul_le_of_le_one_left (norm_nonneg _) hh1
  obtain ⟨en, hen⟩ : ∃ en : Fin k → Fin k → ℂ → ℂ, ∀ i j ζ, en i j ζ =
      (1 / 2 : ℂ) * (Λ j (dTn G (K₀ + ζ • K₁) (f i)) +
        star (Λ j (dTn G (K₀ + ((starRingEnd ℂ) ζ) • K₁) (f i)))) + ν i j := ⟨_, fun _ _ _ => rfl⟩
  have henr : ∀ i j (τ : ℝ), en i j τ = (((Λ j (dTn G (K₀ + (τ : ℂ) • K₁) (f i))).re + ν i j : ℝ) : ℂ) := by
    intro i j τ
    rw [hen, Complex.conj_ofReal]
    apply Complex.ext <;> simp <;> ring
  set F : ℂ → ℂ := fun ζ => Matrix.det (Matrix.of fun i j => en i j ζ) with hFdef
  have hwF : ∀ s : ℝ, ((g s : ℝ) : ℂ) = F ((s / h : ℝ) : ℂ) := by
    intro s
    have e : (Matrix.of fun i j => en i j ((s / h : ℝ) : ℂ)) = (Matrix.of fun i j =>
        (Λ j (dTn G (K₀ + (s : ℂ) • Ke) (f i))).re + ν i j).map Complex.ofRealHom := by
      ext i j
      rw [Matrix.of_apply, henr, hline, div_mul_cancel₀ _ hh.ne']; rfl
    rw [hFdef, hg]
    simp only []
    rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  have hFr : ∀ τ ∈ Icc (0 : ℝ) 1, ‖F τ‖ ≤ M := by
    intro τ hτ
    have h1 := hwF (τ * h)
    rw [mul_div_cancel_right₀ _ hh.ne'] at h1
    rw [← h1, Complex.norm_real]
    exact hM _ ⟨mul_nonneg hτ.1 hh.le, mul_le_of_le_one_left hh.le hτ.2⟩
  have hend : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall (τ : ℂ) ρ, ∀ i j, DifferentiableAt ℂ (en i j) z := by
    intro τ hτ z hz i j
    have h1 := dTn_diff (near_le hK' hK1' hτ hz) (Λ j) (f i)
    have h2 := dTn_diff (near_le hK' hK1' hτ (conj_ball hz)) (Λ j) (f i)
    rw [show en i j = _ from funext (hen i j)]
    exact ((h1.add (conj_ext_diff h2)).const_mul (1 / 2 : ℂ)).add_const _
  have hFd : ∀ τ ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ F (closedBall (τ : ℂ) ρ) := by
    intro τ hτ z hz
    apply DifferentiableAt.differentiableWithinAt
    have : F = fun ζ => ∑ σ : Equiv.Perm (Fin k), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
        ∏ i, en (σ i) i ζ := by
      funext ζ; rw [hFdef]; simp only [Matrix.det_apply', Matrix.of_apply]
    rw [this]
    refine DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.const_mul ?_ _
    exact DifferentiableAt.fun_finsetProd fun i _ => hend τ hτ z hz (σ i) i
  have hent : ∀ {z : ℂ}, ‖K₀ + z • K₁‖ * ‖G‖ ≤ 1 / 2 → ∀ i j,
      ‖Λ j (dTn G (K₀ + z • K₁) (f i))‖ ≤ 4 * ‖Λ j‖ * ‖f i‖ := by
    intro z hz i j
    refine ((Λ j).le_opNorm _).trans ?_
    calc ‖Λ j‖ * _ ≤ ‖Λ j‖ * (4 * ‖f i‖) := by gcongr; exact dTn_norm hz _
      _ = _ := by ring
  have hFb : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall (τ : ℂ) ρ, ‖F z‖ ≤ (k.factorial : ℝ) * D ^ k := by
    intro τ hτ z hz
    have hb : ∀ i j, ‖en i j z‖ ≤ D := by
      intro i j
      have h1 := hent (near_le hK' hK1' hτ hz) i j
      have h2 := hent (near_le hK' hK1' hτ (conj_ball hz)) i j
      have h5 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      have h3 := hD i j
      rw [hen]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, h5, Complex.norm_real, Real.norm_eq_abs]
      have h4 := norm_add_le (Λ j (dTn G (K₀ + z • K₁) (f i)))
        (star (Λ j (dTn G (K₀ + ((starRingEnd ℂ) z) • K₁) (f i))))
      rw [norm_star] at h4
      linarith
    rw [hFdef]
    simp only [Matrix.det_apply', Matrix.of_apply]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
        ‖(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * ∏ i, en (σ i) i z‖ ≤ D ^ k := by
      intro σ _
      rw [norm_mul, sign_norm, one_mul, norm_prod]
      calc ∏ i, ‖en (σ i) i z‖ ≤ ∏ _i : Fin k, D :=
            by gcongr with i _; exact hb _ _
        _ = D ^ k := by simp
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hB0 : 0 < (k.factorial : ℝ) * D ^ k := by positivity
  exact df_arc hρ hρ1 hn hB0 hh hFd hFb hBn hMn hFr hs hwF

end PaperVerify.IM8

#print axioms PaperVerify.IM8.df_wedge
#print axioms PaperVerify.IM8.df_det
