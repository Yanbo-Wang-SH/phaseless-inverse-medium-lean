import PaperVerify.IM8FmHl
import PaperVerify.IM8FmOps
import PaperVerify.IM8VSymm
import PaperVerify.IM8AnalyticConcrete

/-!
# steerlem, preparation 1: pointwise representatives of the fields and the first-order expansion

* `Vz k R z ∈ L²(B_R)`: `w ↦ Re Φ(z-w)`, `‖Vz z‖ ≤ CV` for all `z ∈ ℝ³`; `(Vg)(z) = ∫ Vz z · g`;
* `Gw ω = V + Σ_a ω_a h_a ⊗ h_a` (`ω = 0` gives `V`, `ω = iΩ` gives `G`), kernel
  `gz ω z = Vz z + Σ ω_a h_a(z) h_a`; `Gn_eq`;
* `fld`: the pointwise representative of `φ = Σ s_a h_a + G_ω g`;
* **`fld_expand`**: `φ = φ_in + G_ω((K_b + q)φ + D)`, `φ₀ = φ_in + G_ω(K_bφ₀ + D)` ⇒
  `φ(z) - φ₀(z) = ∫ (Re Φ(z-w) + ρ_ω(z,w)) q(w)φ(w) dw`, `ρ_ω(z,w) = Σ ω_a h_a(z)h_a(w) + ⟨T g_z, g_w⟩`,
  `T = K_b(I - G_ωK_b)^{-1}`.
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace PaperVerify.IM8

noncomputable abbrev muR (R : ℝ) : Measure E3 := (volume : Measure E3).restrict (ball 0 R)

instance (R : ℝ) : IsFiniteMeasure (muR R) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

theorem Kre_row_meas (k : ℝ) (z : E3) : StronglyMeasurable fun w => Kre k (z, w) :=
  (Kre_meas k).comp_measurable measurable_prodMk_left

theorem Kre_row_lint (k R : ℝ) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ z : E3, ∫⁻ w, ‖Kre k (z, w)‖ₑ ^ (2 : ℝ) ∂(muR R) ≤ C := by
  set g : E3 → ℝ≥0∞ := fun w => ENNReal.ofReal (‖w‖ ^ (-2 : ℝ)) with hg
  have hgm : Measurable g := (measurable_norm.pow_const _).ennreal_ofReal
  have h1 : ∫⁻ w in ball (0 : E3) 1, g w ≠ ∞ := ball_rpow_fin volume (by simp) (by norm_num) (by simp; norm_num) 1
  refine ⟨(∫⁻ w in ball (0 : E3) 1, g w) + volume (ball (0 : E3) R), ENNReal.add_ne_top.mpr ⟨h1, measure_ball_lt_top.ne⟩, fun z => ?_⟩
  have h2 : ∀ w : E3, ‖Kre k (z, w)‖ₑ ^ (2 : ℝ) ≤ (ball (0 : E3) 1).indicator g (w - z) + 1 := by
    intro w
    have h3 : ‖Kre k (z, w)‖ ≤ ‖w - z‖ ^ (-1 : ℝ) := by
      rw [Kre, Complex.norm_real]
      refine (Complex.abs_re_le_norm _).trans ((norm_PhiK_le k (z, w)).trans ?_)
      rw [norm_sub_rev]
    have h4 : ‖Kre k (z, w)‖ₑ ^ (2 : ℝ) ≤ g (w - z) := by
      rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), hg]
      apply ENNReal.ofReal_le_ofReal
      calc ‖Kre k (z, w)‖ ^ (2 : ℝ) ≤ (‖w - z‖ ^ (-1 : ℝ)) ^ (2 : ℝ) := Real.rpow_le_rpow (norm_nonneg _) h3 (by norm_num)
        _ = _ := by rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
    by_cases hw : w - z ∈ ball (0 : E3) 1
    · rw [indicator_of_mem hw]; exact h4.trans le_self_add
    · rw [indicator_of_notMem hw, zero_add]
      refine h4.trans ?_
      rw [mem_ball_zero_iff, not_lt] at hw
      rw [hg, ENNReal.ofReal_le_one]
      exact Real.rpow_le_one_of_one_le_of_nonpos hw (by norm_num)
  have hm : Measurable fun w : E3 => (ball (0 : E3) 1).indicator g (w - z) :=
    (hgm.indicator measurableSet_ball).comp (measurable_id.sub_const z)
  calc ∫⁻ w, ‖Kre k (z, w)‖ₑ ^ (2 : ℝ) ∂(muR R) ≤ ∫⁻ w, ((ball (0 : E3) 1).indicator g (w - z) + 1) ∂(muR R) := lintegral_mono h2
    _ = (∫⁻ w, (ball (0 : E3) 1).indicator g (w - z) ∂(muR R)) + volume (ball (0 : E3) R) := by
        rw [lintegral_add_left hm]; simp
    _ ≤ (∫⁻ w, (ball (0 : E3) 1).indicator g (w - z)) + volume (ball (0 : E3) R) := by
        gcongr; exact Measure.restrict_le_self
    _ = _ := by rw [lintegral_sub_right_eq_self (fun w => (ball (0 : E3) 1).indicator g w) z, lintegral_indicator measurableSet_ball]

theorem Kre_row_memLp (k R : ℝ) (z : E3) : MemLp (fun w => Kre k (z, w)) 2 (muR R) := by
  obtain ⟨C, hC, h⟩ := Kre_row_lint k R
  have hm := (Kre_row_meas k z).aestronglyMeasurable (μ := muR R)
  rw [memLp_iff_eLpNorm_of_pos (by norm_num), eLpNorm_two _ _ hm]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top hC (h z))

/-- Rows of the kernel. -/
noncomputable def Vz (k R : ℝ) (z : E3) : XR R := (Kre_row_memLp k R z).toLp _

theorem Vz_ae (k R : ℝ) (z : E3) : (Vz k R z : E3 → ℂ) =ᵐ[muR R] fun w => Kre k (z, w) := MemLp.coeFn_toLp _

theorem Vz_norm (k R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖Vz k R z‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := Kre_row_lint k R
  refine ⟨(C ^ (1 / (2 : ℝ))).toReal, ENNReal.toReal_nonneg, fun z => ?_⟩
  rw [Vz, Lp.norm_toLp, eLpNorm_two _ _ (Kre_row_meas k z).aestronglyMeasurable]
  exact ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC) (ENNReal.rpow_le_rpow (h z) (by norm_num))

theorem Vre_ae (k R : ℝ) (g : XR R) : (Vre k R g : E3 → ℂ) =ᵐ[muR R] fun z => pair (muR R) (Vz k R z) g := by
  filter_upwards [Vop_apply_ae _ (Kre_meas k) (Kre_fin k R) g] with z hz
  refine hz.trans ?_
  rw [Vfun, pair_apply]
  refine integral_congr_ae ?_
  filter_upwards [Vz_ae k R z] with w hw
  rw [hw]

theorem Vre_symm (k R : ℝ) (f g : XR R) : pair (muR R) (Vre k R f) g = pair (muR R) f (Vre k R g) :=
  Vop_pair_symm _ (Kre_meas k) (Kre_fin k R) (fun x z => by rw [Kre, Kre, PhiK_symm]) f g

theorem pair_le (R : ℝ) (f g : XR R) : ‖pair (muR R) f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [pair_apply]; exact norm_pair_le _ f g

namespace FM
variable (F : FM) (n : ℕ)

theorem h_ae (a : WI n) : (F.h n a : E3 → ℂ) =ᵐ[muR F.R] fun x => (hx F.k F.R a x : ℂ) := by
  filter_upwards [hv_ae F.k F.R F.R a, ae_restrict_mem measurableSet_ball] with x h1 h2
  refine h1.trans ?_
  rw [hfun, indicator_of_mem h2, hx]

/-- `⟨h_a, g⟩ = ∫ h_a g`. -/
noncomputable def hp (a : WI n) : XR F.R →L[ℂ] ℂ := pair (muR F.R) (F.h n a)

theorem hp_inner (a : WI n) (g : XR F.R) : F.hp n a g = inner ℂ (F.h n a) g := by
  rw [hp, pair_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [F.h_ae n a] with x h1
  rw [h1, RCLike.inner_apply, Complex.conj_ofReal]; ring

theorem hp_le (a : WI n) (g : XR F.R) : ‖F.hp n a g‖ ≤ ‖g‖ := by
  rw [hp_inner]
  have := norm_inner_le_norm (𝕜 := ℂ) (F.h n a) g
  rwa [(F.h_on n).1 a, one_mul] at this

/-- `V + Σ_a ω_a h_a ⊗ h_a`. -/
noncomputable def Gw (ω : WI n → ℂ) : XR F.R →L[ℂ] XR F.R := Vre F.k F.R + ∑ a, ω a • (F.hp n a).smulRight (F.h n a)

theorem Gw_apply (ω : WI n → ℂ) (g : XR F.R) : F.Gw n ω g = Vre F.k F.R g + ∑ a, (ω a * F.hp n a g) • F.h n a := by
  simp [Gw, ContinuousLinearMap.sum_apply, smul_smul]

theorem Gn_eq : F.Gn n = F.Gw n fun a => Complex.I * F.Om a.1 := by
  ext1 g
  rw [Gw_apply]
  have h1 : F.Wn n g = ∑ a : WI n, ((F.Om a.1 : ℂ) * F.hp n a g) • F.h n a := by
    rw [Wn, cong_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [mCLM_apply, Finset.sum_eq_single a (fun j _ hj => by simp [hj.symm]) (by simp), hp_inner]
    simp
  have h2 : F.Gn n g = Vre F.k F.R g + Complex.I • F.Wn n g := rfl
  rw [h2, h1, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by erw [smul_smul, mul_assoc]

theorem V_eq : Vre F.k F.R = F.Gw n fun _ => 0 := by
  ext1 g; rw [Gw_apply]; simp

theorem Gw_symm (ω : WI n → ℂ) (f g : XR F.R) :
    pair (muR F.R) (F.Gw n ω f) g = pair (muR F.R) f (F.Gw n ω g) := by
  rw [Gw_apply, Gw_apply, map_add, map_add, ContinuousLinearMap.add_apply, Vre_symm, map_sum, map_sum, ContinuousLinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hp, pair_symm _ f]
  ring

/-- Rows of the kernel of `G_ω`. -/
noncomputable def gz (ω : WI n → ℂ) (z : E3) : XR F.R := Vz F.k F.R z + ∑ a, (ω a * (hx F.k F.R a z : ℂ)) • F.h n a

theorem gz_pair (ω : WI n → ℂ) (z : E3) (g : XR F.R) :
    pair (muR F.R) (F.gz n ω z) g = pair (muR F.R) (Vz F.k F.R z) g + ∑ a, ω a * F.hp n a g * (hx F.k F.R a z : ℂ) := by
  rw [gz, map_add, ContinuousLinearMap.add_apply, map_sum, ContinuousLinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, hp]; ring

theorem Gw_ae (ω : WI n → ℂ) (g : XR F.R) :
    (F.Gw n ω g : E3 → ℂ) =ᵐ[muR F.R] fun z => pair (muR F.R) (F.gz n ω z) g := by
  have h1 : ∀ᵐ z ∂(muR F.R), ∀ a, (F.h n a : E3 → ℂ) z = (hx F.k F.R a z : ℂ) := ae_all_iff.mpr fun a => F.h_ae n a
  have h2 : ∀ᵐ z ∂(muR F.R), ∀ a, (((ω a * F.hp n a g) • F.h n a : XR F.R) : E3 → ℂ) z = (ω a * F.hp n a g) * (F.h n a : E3 → ℂ) z :=
    ae_all_iff.mpr fun a => by
      filter_upwards [Lp.coeFn_smul (ω a * F.hp n a g) (F.h n a)] with z hz
      rw [hz, Pi.smul_apply, smul_eq_mul]
  rw [Gw_apply]
  filter_upwards [Lp.coeFn_add (Vre F.k F.R g) (∑ a, (ω a * F.hp n a g) • F.h n a), Vre_ae F.k F.R g,
    Lp.coeFn_finsetSum Finset.univ (fun a => (ω a * F.hp n a g) • F.h n a), h1, h2] with z e1 e2 e3 e4 e5
  rw [e1, Pi.add_apply, e2, e3, gz_pair]
  congr 1
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun a _ => by rw [e5, e4]

/-- The pointwise field `Σ s_a h_a(z) + (G_ω g)(z)`. -/
noncomputable def fld (ω s : WI n → ℂ) (g : XR F.R) (z : E3) : ℂ :=
  ∑ a, s a * (hx F.k F.R a z : ℂ) + pair (muR F.R) (F.gz n ω z) g

theorem fld_ae (ω s : WI n → ℂ) (g : XR F.R) :
    ((∑ a, s a • F.h n a + F.Gw n ω g : XR F.R) : E3 → ℂ) =ᵐ[muR F.R] F.fld n ω s g := by
  have h1 : ∀ᵐ z ∂(muR F.R), ∀ a, (F.h n a : E3 → ℂ) z = (hx F.k F.R a z : ℂ) := ae_all_iff.mpr fun a => F.h_ae n a
  have h2 : ∀ᵐ z ∂(muR F.R), ∀ a, ((s a • F.h n a : XR F.R) : E3 → ℂ) z = s a * (F.h n a : E3 → ℂ) z :=
    ae_all_iff.mpr fun a => by
      filter_upwards [Lp.coeFn_smul (s a) (F.h n a)] with z hz
      rw [hz, Pi.smul_apply, smul_eq_mul]
  filter_upwards [Lp.coeFn_add (∑ a, s a • F.h n a) (F.Gw n ω g), F.Gw_ae n ω g,
    Lp.coeFn_finsetSum Finset.univ (fun a => s a • F.h n a), h1, h2] with z e1 e2 e3 e4 e5
  rw [e1, Pi.add_apply, e2, e3, fld, Finset.sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [e5, e4]

/-- `ρ_ω(z,w)`. -/
noncomputable def rho (ω : WI n → ℂ) (T : XR F.R →L[ℂ] XR F.R) (z w : E3) : ℂ :=
  ∑ a, ω a * (hx F.k F.R a z : ℂ) * (hx F.k F.R a w : ℂ) + pair (muR F.R) (T (F.gz n ω z)) (F.gz n ω w)

variable {F n}

/-- `T = K_b(I - G_ωK_b)^{-1}` is symmetric. -/
theorem T_symm {ω : WI n → ℂ} {Kb S : XR F.R →L[ℂ] XR F.R} (hKs : ∀ f g, pair (muR F.R) (Kb f) g = pair (muR F.R) f (Kb g))
    (hS : ∀ f, S f - F.Gw n ω (Kb (S f)) = f) (f g : XR F.R) :
    pair (muR F.R) (Kb (S f)) g = pair (muR F.R) f (Kb (S g)) := by
  conv_lhs => rw [← hS g]
  conv_rhs => rw [← hS f]
  rw [map_sub, map_sub, ContinuousLinearMap.sub_apply, ← F.Gw_symm n ω (Kb (S f)), hKs (S f) (S g)]

theorem fld_expand {ω s : WI n → ℂ} {Kb Mq S : XR F.R →L[ℂ] XR F.R} {q : E3 → ℝ} {D φ φ0 : XR F.R}
    (hKs : ∀ f g, pair (muR F.R) (Kb f) g = pair (muR F.R) f (Kb g))
    (hMq : ∀ f, (Mq f : E3 → ℂ) =ᵐ[muR F.R] fun x => (q x : ℂ) * (f : E3 → ℂ) x)
    (hS : ∀ f, S f - F.Gw n ω (Kb (S f)) = f) (hS' : ∀ f, S (f - F.Gw n ω (Kb f)) = f)
    (h1 : φ = ∑ a, s a • F.h n a + F.Gw n ω (Kb φ + Mq φ + D)) (h0 : φ0 = ∑ a, s a • F.h n a + F.Gw n ω (Kb φ0 + D)) (z : E3) :
    F.fld n ω s (Kb φ + Mq φ + D) z - F.fld n ω s (Kb φ0 + D) z =
      ∫ w, (Kre F.k (z, w) + F.rho n ω (Kb.comp S) z w) * ((q w : ℂ) * F.fld n ω s (Kb φ + Mq φ + D) w) ∂(muR F.R) := by
  set G := F.Gw n ω
  have e1 : (φ - φ0) - G (Kb (φ - φ0)) = G (Mq φ) := by
    have hd : φ - φ0 = G (Kb φ + Mq φ + D) - G (Kb φ0 + D) := by
      calc φ - φ0 = (∑ a, s a • F.h n a + G (Kb φ + Mq φ + D)) - (∑ a, s a • F.h n a + G (Kb φ0 + D)) := by rw [← h1, ← h0]
        _ = _ := by abel
    rw [map_sub Kb φ φ0, map_sub G (Kb φ) (Kb φ0), hd]
    simp only [map_add]; abel
  have e2 : φ - φ0 = S (G (Mq φ)) := by rw [← e1, hS']
  have e3 : F.fld n ω s (Kb φ + Mq φ + D) z - F.fld n ω s (Kb φ0 + D) z =
      pair (muR F.R) (F.gz n ω z) (Kb (S (G (Mq φ)))) + pair (muR F.R) (F.gz n ω z) (Mq φ) := by
    rw [fld, fld, ← e2, ← map_add]
    rw [add_sub_add_left_eq_sub, ← map_sub]
    congr 1; rw [map_sub]; abel
  have e4 : pair (muR F.R) (F.gz n ω z) (Kb (S (G (Mq φ)))) = pair (muR F.R) (G (Kb (S (F.gz n ω z)))) (Mq φ) := by
    rw [← T_symm hKs hS, ← F.Gw_symm n ω]
  rw [e3, e4, ← ContinuousLinearMap.add_apply, ← map_add, pair_apply]
  refine integral_congr_ae ?_
  have h2 : ∀ᵐ w ∂(muR F.R), ∀ a, (F.h n a : E3 → ℂ) w = (hx F.k F.R a w : ℂ) := ae_all_iff.mpr fun a => F.h_ae n a
  have h3 : ∀ᵐ w ∂(muR F.R), ∀ a, (((ω a * (hx F.k F.R a z : ℂ)) • F.h n a : XR F.R) : E3 → ℂ) w =
      (ω a * (hx F.k F.R a z : ℂ)) * (F.h n a : E3 → ℂ) w :=
    ae_all_iff.mpr fun a => by
      filter_upwards [Lp.coeFn_smul (ω a * (hx F.k F.R a z : ℂ)) (F.h n a)] with w hw
      rw [hw, Pi.smul_apply, smul_eq_mul]
  have h4 := F.fld_ae n ω s (Kb φ + Mq φ + D)
  rw [← h1] at h4
  filter_upwards [Lp.coeFn_add (G (Kb (S (F.gz n ω z)))) (F.gz n ω z), hMq φ, F.Gw_ae n ω (Kb (S (F.gz n ω z))),
    Lp.coeFn_add (Vz F.k F.R z) (∑ a, (ω a * (hx F.k F.R a z : ℂ)) • F.h n a),
    Lp.coeFn_finsetSum Finset.univ (fun a => (ω a * (hx F.k F.R a z : ℂ)) • F.h n a), Vz_ae F.k F.R z, h2, h3, h4] with w a1 a2 a3 a4 a5 a6 a7 a8 a9
  rw [a1, Pi.add_apply, a2, a3, a9]
  have a10 : (F.gz n ω z : E3 → ℂ) w = Kre F.k (z, w) + ∑ a, ω a * (hx F.k F.R a z : ℂ) * (hx F.k F.R a w : ℂ) := by
    refine a4.trans ?_
    rw [Pi.add_apply, a5, a6, Finset.sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by rw [a8, a7]
  rw [a10, rho, pair_symm _ (F.gz n ω w), ContinuousLinearMap.comp_apply]
  ring

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.Vz_norm
#print axioms PaperVerify.IM8.FM.Gn_eq
#print axioms PaperVerify.IM8.FM.fld_expand
