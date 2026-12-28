import PaperVerify.IM8FmOps
import PaperVerify.IM8FmShell
import PaperVerify.IM8DfLemma

/-!
# Finite model 5: lem:diff for the concrete operators

* `Xsp = ℋ_b ⊕ Sym_d`, `Psp = ℋ_R ⊕ ℋ_b ⊕ Sym_d` (`WithLp 2`); `kap β (x′,Y′) = x′ + βH_bY′H_bᵗ`,
  `em (v,x,Y) = v + x + H_bYH_bᵗ`;
* `Bset`: `𝔹_v × 𝔹_x × 𝔹_Y`;
* **`lem_diff_fm`**, **`lem_diff_frame_fm`**: the two conclusions of `IM8DfLemma` with `G = V + iHΩHᵗ` and
  `Λ_j(T) = tr(M_jHᵗTH)`.
  `Kt` is `K_c(t) + u_i + u_o` for fixed `t`; only the smallness of `‖Kt‖` is used here.
-/

open MeasureTheory Metric Set

namespace PaperVerify.IM8
namespace FM

variable (F : FM) (n : ℕ) {s : ℝ} (hs : 3 / 2 < s)

theorem XR_nontrivial : Nontrivial (XR F.R) := by
  set μ := (volume : Measure E3).restrict (ball 0 F.R) with hμ
  have hμ1 : μ univ ≠ ⊤ := by rw [hμ, Measure.restrict_apply_univ]; exact measure_ball_lt_top.ne
  haveI : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hμ1⟩
  refine ⟨⟨(memLp_const (1 : ℂ)).toLp _, 0, fun h => ?_⟩⟩
  have h1 : (fun _ : E3 => (1 : ℂ)) =ᵐ[μ] fun _ => 0 := by
    have h2 := MemLp.coeFn_toLp (memLp_const (μ := μ) (p := 2) (1 : ℂ))
    rw [h] at h2
    exact h2.symm.trans (Lp.coeFn_zero _ _ _)
  have h3 : μ univ = 0 := by
    have := Filter.eventually_iff.mp h1
    rw [mem_ae_iff] at this
    have e : {x : E3 | (fun _ : E3 => (1 : ℂ)) x = (fun _ => 0) x}ᶜ = univ := by ext x; simp
    rwa [e] at this
  rw [hμ, Measure.restrict_apply_univ] at h3
  exact (measure_ball_pos volume (0 : E3) F.hR).ne' h3

abbrev Xsp (s : ℝ) (Ab : Set E3) (n : ℕ) := WithLp 2 (shell s Ab × SymF n)
abbrev Psp (s : ℝ) (AR Ab : Set E3) (n : ℕ) := WithLp 2 (shell s AR × Xsp s Ab n)

noncomputable def kap (β : ℝ) (Ab : Set E3) : Xsp s Ab n →L[ℝ] (XR F.R →L[ℂ] XR F.R) :=
  (mulS hs F.R Ab).comp (WithLp.fstL 2 ℝ _ _) + β • (F.hYh n).comp (WithLp.sndL 2 ℝ _ _)

noncomputable def emP (AR Ab : Set E3) : Psp s AR Ab n →L[ℝ] (XR F.R →L[ℂ] XR F.R) :=
  (mulS hs F.R AR).comp (WithLp.fstL 2 ℝ _ _) + (F.kap n hs 1 Ab).comp (WithLp.sndL 2 ℝ _ _)

theorem kap_apply (β : ℝ) (Ab : Set E3) (e : Xsp s Ab n) :
    F.kap n hs β Ab e = mulS hs F.R Ab e.fst + β • F.hYh n e.snd := rfl

theorem emP_apply (AR Ab : Set E3) (e : Psp s AR Ab n) :
    F.emP n hs AR Ab e = mulS hs F.R AR e.fst + (mulS hs F.R Ab e.snd.fst + (1 : ℝ) • F.hYh n e.snd.snd) := rfl

theorem two_le {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B] [InnerProductSpace ℝ A] [InnerProductSpace ℝ B]
    (e : WithLp 2 (A × B)) : ‖e.fst‖ ≤ ‖e‖ ∧ ‖e.snd‖ ≤ ‖e‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 e
  constructor
  · exact le_of_sq_le_sq (by rw [h]; nlinarith [sq_nonneg ‖e.snd‖]) (norm_nonneg _)
  · exact le_of_sq_le_sq (by rw [h]; nlinarith [sq_nonneg ‖e.fst‖]) (norm_nonneg _)

theorem Cs_nonneg (s : ℝ) : 0 ≤ Cs s := Real.sqrt_nonneg _

theorem kap_norm {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (Ab : Set E3) : ‖F.kap n hs β Ab‖ ≤ Cs s + 1 := by
  have hC := Cs_nonneg s
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  obtain ⟨h2, h3⟩ := two_le e
  rw [kap_apply]
  refine (norm_add_le _ _).trans ?_
  have h4 := (mulS hs F.R Ab).le_of_opNorm_le (mulS_norm hs F.R Ab) e.fst
  have h5 := (F.hYh n).le_of_opNorm_le (F.hYh_norm n) e.snd
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0, add_mul, one_mul]
  rw [one_mul] at h5
  refine add_le_add (h4.trans (by gcongr)) ?_
  calc β * ‖F.hYh n e.snd‖ ≤ 1 * ‖e‖ := by gcongr; exact h5.trans h3
    _ = _ := one_mul _

theorem emP_norm (AR Ab : Set E3) : ‖F.emP n hs AR Ab‖ ≤ 2 * Cs s + 1 := by
  have hC := Cs_nonneg s
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  obtain ⟨h2, h3⟩ := two_le e
  have h4 := (mulS hs F.R AR).le_of_opNorm_le (mulS_norm hs F.R AR) e.fst
  have h5 := (F.kap n hs 1 Ab).le_of_opNorm_le (F.kap_norm n hs zero_le_one le_rfl Ab) e.snd
  calc ‖F.emP n hs AR Ab e‖ ≤ ‖mulS hs F.R AR e.fst‖ + ‖F.kap n hs 1 Ab e.snd‖ := norm_add_le _ _
    _ ≤ Cs s * ‖e‖ + (Cs s + 1) * ‖e‖ := add_le_add (h4.trans (by gcongr)) (h5.trans (by gcongr))
    _ = _ := by ring

/-- `𝔹_v × 𝔹_x × 𝔹_Y`. -/
def Bset (AR Ab : Set E3) (Rv Rx RY : ℝ) : Set (Psp s AR Ab n) :=
  {p | ‖p.fst‖ ≤ Rv ∧ ‖p.snd.fst‖ ≤ Rx ∧ ‖p.snd.snd‖ ≤ RY}

theorem small_on {AR Ab : Set E3} {Rv Rx RY : ℝ} {Kt : XR F.R →L[ℂ] XR F.R}
    (hsm : (‖Kt‖ + Cs s * Rv + Cs s * Rx + RY) * F.CG ≤ 1 / 4) (p : Psp s AR Ab n) (hp : p ∈ Bset n AR Ab Rv Rx RY) :
    ‖Kt + F.emP n hs AR Ab p‖ * ‖F.Gn n‖ ≤ 1 / 4 := by
  have hC := Cs_nonneg s
  obtain ⟨h1, h2, h3⟩ := hp
  have h4 := (mulS hs F.R AR).le_of_opNorm_le (mulS_norm hs F.R AR) p.fst
  have h5 := (mulS hs F.R Ab).le_of_opNorm_le (mulS_norm hs F.R Ab) p.snd.fst
  have h6 := (F.hYh n).le_of_opNorm_le (F.hYh_norm n) p.snd.snd
  rw [one_mul] at h6
  have h7 : ‖Kt + F.emP n hs AR Ab p‖ ≤ ‖Kt‖ + Cs s * Rv + Cs s * Rx + RY := by
    rw [emP_apply, one_smul]
    have a1 := norm_add_le Kt (mulS hs F.R AR p.fst + (mulS hs F.R Ab p.snd.fst + F.hYh n p.snd.snd))
    have a2 := norm_add_le (mulS hs F.R AR p.fst) (mulS hs F.R Ab p.snd.fst + F.hYh n p.snd.snd)
    have a3 := norm_add_le (mulS hs F.R Ab p.snd.fst) (F.hYh n p.snd.snd)
    have b1 : Cs s * ‖p.fst‖ ≤ Cs s * Rv := by gcongr
    have b2 : Cs s * ‖p.snd.fst‖ ≤ Cs s * Rx := by gcongr
    linarith
  exact (mul_le_mul h7 (F.Gn_norm n) (norm_nonneg _) ((norm_nonneg _).trans h7)).trans hsm

theorem Lam_poly {CM : ℝ} (hC : 0 ≤ CM) (hn : 1 ≤ n) {M : Matrix (WI n) (WI n) ℂ} (hM : ∀ a b, ‖M a b‖ ≤ CM) :
    ‖F.LamM n M‖ ≤ 256 * CM * (n : ℝ) ^ 8 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc ‖F.LamM n M‖ ≤ CM * ((n : ℝ) + 1) ^ 8 := F.LamM_norm n hC hM
    _ ≤ CM * (2 * (n : ℝ)) ^ 8 := by gcongr; linarith
    _ = _ := by ring

/-- Constants. -/
noncomputable def Cd (s CM : ℝ) : ℝ := F.CG + 2 * Cs s + 256 * CM + 1

/-- **lem:diff (concrete finite model)**: `k ≤ 2n⁴` measurement matrices `M_j`, `|M_j| ≤ C_M`, `λ = e^{-c₀n/4}`,
`0 ≤ β ≤ 1`. -/
theorem lem_diff_fm {CM c₀ : ℝ} (hCM : 0 ≤ CM) (hc : 0 ≤ c₀) : ∃ (C' : ℝ) (n₀ : ℕ), ∀ n ≥ n₀, ∀ k ≤ 2 * n ^ 4,
    ∀ (M : Fin k → Matrix (WI n) (WI n) ℂ), (∀ j a b, ‖M j a b‖ ≤ CM) → ∀ (AR Ab : Set E3) (β lam : ℝ), 0 ≤ β → β ≤ 1 →
      lam = Real.exp (-(c₀ * n / 4)) → ∀ (Kt : XR F.R →L[ℂ] XR F.R) (Rv Rx RY : ℝ),
      (‖Kt‖ + Cs s * Rv + Cs s * Rx + RY) * F.CG ≤ 1 / 4 →
      ∀ {ι : Type} (b : HilbertBasis ι ℝ (EE (Xsp s Ab n) k)) (p₀ e : Psp s AR Ab n) (h : ℝ), ‖e‖ = 1 → 0 < h → h ≤ 1 →
      (∀ u ∈ Icc (0 : ℝ) h, p₀ + u • e ∈ Bset n AR Ab Rv Rx RY) →
      ∀ u ∈ Icc (0 : ℝ) h, ∀ (w : ℝ → L2C (Fin k → ι)) (V : ℝ → ℝ) (Vs : ℝ),
        (w = fun u => ew b (Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam (Kt + F.emP n hs AR Ab (p₀ + u • e)))) →
        (V = fun u => Vol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam (Kt + F.emP n hs AR Ab (p₀ + u • e))) →
        Vs = sSup ((fun p => Vol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam (Kt + F.emP n hs AR Ab p)) ''
          Bset n AR Ab Rv Rx RY) →
        DifferentiableAt ℝ w u ∧ DifferentiableAt ℝ (deriv w) u ∧
        ‖deriv w u‖ ≤ C' * (n : ℝ) ^ 40 * h⁻¹ * Vs ∧ ‖deriv (deriv w) u‖ ≤ C' * (n : ℝ) ^ 40 * (h⁻¹) ^ 2 * Vs ∧
        DifferentiableAt ℝ V u ∧ |deriv V u| ≤ C' * (n : ℝ) ^ 40 * h⁻¹ * Vs := by
  haveI := F.XR_nontrivial
  have hCs := Cs_nonneg s
  have hCG : 0 ≤ F.CG := add_nonneg (norm_nonneg _) F.CW_nonneg
  have hC1 : 1 ≤ F.Cd s CM := by unfold Cd; linarith
  obtain ⟨C', n₀, H⟩ := lem_diff (F.Cd s CM) hC1 8 c₀ hc
  refine ⟨C', max n₀ 1, fun n hn k hk M hM AR Ab β lam hβ0 hβ1 hlam Kt Rv Rx RY hsm ι b p₀ e h he hh hh1 hseg u hu w V Vs hw hV hVs => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn8 : (1 : ℝ) ≤ (n : ℝ) ^ 8 := one_le_pow₀ (by exact_mod_cast hn1)
  refine H n ((le_max_left _ _).trans hn) k hk b (F.Gn n) Kt (fun j => F.LamM n (M j)) (F.kap n hs β Ab) (F.emP n hs AR Ab)
    (Bset n AR Ab Rv Rx RY) lam hlam ?_ ?_ ?_ ?_ (F.small_on n hs hsm) p₀ e h he hh hh1 hseg u hu w V Vs hw hV hVs
  · exact (F.Gn_norm n).trans (by unfold Cd; linarith)
  · exact (F.emP_norm n hs AR Ab).trans (by unfold Cd; linarith)
  · intro j
    refine (F.Lam_poly n hCM hn1 (hM j)).trans ?_
    gcongr
    unfold Cd; linarith
  · refine (F.kap_norm n hs hβ0 hβ1 Ab).trans ?_
    calc Cs s + 1 ≤ F.Cd s CM * 1 := by unfold Cd; linarith
      _ ≤ _ := by gcongr

/-- **lem:diff, frame determinants (concrete finite model)**: `f_i` is `κe_i`, `∂_tK` or `H_bY′H_bᵗ`. -/
theorem lem_diff_frame_fm {CM Cf : ℝ} (hCM : 0 ≤ CM) (hCf : 0 ≤ Cf) : ∃ (C' : ℝ) (n₀ : ℕ), ∀ n ≥ n₀, ∀ k ≤ 2 * n ^ 4,
    ∀ (M : Fin k → Matrix (WI n) (WI n) ℂ), (∀ j a b, ‖M j a b‖ ≤ CM) → ∀ (AR Ab : Set E3)
      (Kt : XR F.R →L[ℂ] XR F.R) (Rv Rx RY : ℝ), (‖Kt‖ + Cs s * Rv + Cs s * Rx + RY) * F.CG ≤ 1 / 4 →
      ∀ (f : Fin k → XR F.R →L[ℂ] XR F.R) (ν : Fin k → Fin k → ℝ), (∀ i, ‖f i‖ ≤ Cf) → (∀ i j, |ν i j| ≤ 1) →
      ∀ (p₀ e : Psp s AR Ab n) (h : ℝ), ‖e‖ = 1 → 0 < h → h ≤ 1 →
      (∀ u ∈ Icc (0 : ℝ) h, p₀ + u • e ∈ Bset n AR Ab Rv Rx RY) →
      ∀ (g : ℝ → ℝ) (m : ℝ), (g = fun u => Matrix.det (Matrix.of fun i j =>
        (F.LamM n (M j) (dTn (F.Gn n) (Kt + F.emP n hs AR Ab (p₀ + u • e)) (f i))).re + ν i j)) →
        Real.exp (-(n : ℝ) ^ 8) ≤ m → (∀ u ∈ Icc (0 : ℝ) h, |g u| ≤ m) → ∀ u ∈ Icc (0 : ℝ) h,
        DifferentiableAt ℝ g u ∧ DifferentiableAt ℝ (deriv g) u ∧
        |deriv g u| ≤ C' * (n : ℝ) ^ 40 * h⁻¹ * m ∧ |deriv (deriv g) u| ≤ C' * (n : ℝ) ^ 40 * (h⁻¹) ^ 2 * m := by
  haveI := F.XR_nontrivial
  have hCs := Cs_nonneg s
  have hCG : 0 ≤ F.CG := add_nonneg (norm_nonneg _) F.CW_nonneg
  have hC1 : 1 ≤ F.Cd s CM + Cf := by unfold Cd; linarith
  obtain ⟨C', n₀, H⟩ := lem_diff_frame (F.Cd s CM + Cf) hC1 8
  refine ⟨C', max n₀ 1, fun n hn k hk M hM AR Ab Kt Rv Rx RY hsm f ν hf hν p₀ e h he hh hh1 hseg g m hg hm hgm u hu => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn8 : (1 : ℝ) ≤ (n : ℝ) ^ 8 := one_le_pow₀ (by exact_mod_cast hn1)
  refine H n ((le_max_left _ _).trans hn) k hk (F.Gn n) Kt (fun j => F.LamM n (M j)) (F.emP n hs AR Ab) f ν ?_ ?_ ?_ ?_ hν
    p₀ e h he hh hh1 (fun u hu => F.small_on n hs hsm _ (hseg u hu)) g m hg hm hgm u hu
  · exact (F.Gn_norm n).trans (by unfold Cd; linarith)
  · exact (F.emP_norm n hs AR Ab).trans (by unfold Cd; linarith)
  · intro j
    refine (F.Lam_poly n hCM hn1 (hM j)).trans ?_
    gcongr
    unfold Cd; linarith
  · intro i
    calc ‖f i‖ ≤ (F.Cd s CM + Cf) * 1 := by have := hf i; unfold Cd; linarith
      _ ≤ _ := by gcongr

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.lem_diff_fm
#print axioms PaperVerify.IM8.FM.lem_diff_frame_fm
