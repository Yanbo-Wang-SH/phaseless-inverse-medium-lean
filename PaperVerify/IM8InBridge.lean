import PaperVerify.IM8DcMove2
import PaperVerify.IM8InCore

/-!
# Passing between the outer model and the inner model

`F = (k,R,b)`, with inner model `F.inn r_c = (k,b,r_c)`.
* `rs : L²(B_R) → L²(B_b)`, `exz : L²(B_b) → L²(B_R)` (restriction, extension by zero); `Kin K_b = rs K_b exz`;
* `rs_V`: `rs V_R exz = V_b`; `rs_hb`, `ex_h`: `H_b` corresponds to the `H` of the inner model;
* **`U_inner`**: `U|_{B_b} = U_b𝖲 + remainder`, with remainder `≤ C4^{-n}`.
-/

open MeasureTheory Metric Set Matrix Filter Topology

namespace PaperVerify.IM8

section op
variable {b R : ℝ}

theorem muR_mono (h : b ≤ R) : muR b ≤ muR R := Measure.restrict_mono (ball_subset_ball h) le_rfl

theorem ae_down (h : b ≤ R) {p : E3 → Prop} (hp : ∀ᵐ x ∂(muR R), p x) : ∀ᵐ x ∂(muR b), p x := (Measure.absolutelyContinuous_of_le (muR_mono h)).ae_le hp

theorem muR_restr (h : b ≤ R) : (muR R).restrict (ball (0 : E3) b) = muR b := by
  rw [Measure.restrict_restrict measurableSet_ball, inter_eq_self_of_subset_left (ball_subset_ball h)]

/-- Restriction. -/
noncomputable def rs (h : b ≤ R) : XR R →L[ℂ] XR b :=
  LinearMap.mkContinuous
    { toFun := fun f => ((Lp.memLp f).mono_measure (muR_mono h)).toLp f
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).mono_measure (muR_mono h)), MemLp.coeFn_toLp ((Lp.memLp f).mono_measure (muR_mono h)),
          MemLp.coeFn_toLp ((Lp.memLp g).mono_measure (muR_mono h)), ae_down h (Lp.coeFn_add f g),
          Lp.coeFn_add (((Lp.memLp f).mono_measure (muR_mono h)).toLp f) (((Lp.memLp g).mono_measure (muR_mono h)).toLp g)] with x a1 a2 a3 a4 a5
        rw [a1, a5, a4, Pi.add_apply, Pi.add_apply, a2, a3]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).mono_measure (muR_mono h)), MemLp.coeFn_toLp ((Lp.memLp f).mono_measure (muR_mono h)),
          ae_down h (Lp.coeFn_smul c f), Lp.coeFn_smul c (((Lp.memLp f).mono_measure (muR_mono h)).toLp f)] with x a1 a2 a4 a5
        rw [RingHom.id_apply, a1, a5, a4, Pi.smul_apply, Pi.smul_apply, a2] } 1 fun f => by
    rw [one_mul]
    change ‖((Lp.memLp f).mono_measure (muR_mono h)).toLp f‖ ≤ ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top (eLpNorm_mono_measure _ (muR_mono h))

theorem rs_ae (h : b ≤ R) (f : XR R) : (rs h f : E3 → ℂ) =ᵐ[muR b] f := MemLp.coeFn_toLp ((Lp.memLp f).mono_measure (muR_mono h))

theorem ex_mem (h : b ≤ R) (f : XR b) : MemLp ((ball (0 : E3) b).indicator (f : E3 → ℂ)) 2 (muR R) := by
  rw [memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet, muR_restr h]; exact Lp.memLp f

/-- Extension by zero. -/
noncomputable def exz (h : b ≤ R) : XR b →L[ℂ] XR R :=
  LinearMap.mkContinuous
    { toFun := fun f => (ex_mem h f).toLp _
      map_add' := fun f g => by
        have up : ∀ {p : E3 → Prop}, (∀ᵐ x ∂(muR b), p x) → ∀ᵐ x ∂(muR R), x ∈ ball (0 : E3) b → p x := fun {p} hp => by
          rw [← ae_restrict_iff' measurableSet_ball, muR_restr h]; exact hp
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (ex_mem h (f + g)), MemLp.coeFn_toLp (ex_mem h f), MemLp.coeFn_toLp (ex_mem h g), up (Lp.coeFn_add f g),
          Lp.coeFn_add ((ex_mem h f).toLp _) ((ex_mem h g).toLp _)] with x a1 a2 a3 a4 a5
        rw [a1, a5, Pi.add_apply, a2, a3]
        by_cases hx : x ∈ ball (0 : E3) b
        · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx, a4 hx, Pi.add_apply]
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hx, add_zero]
      map_smul' := fun c f => by
        have up : ∀ {p : E3 → Prop}, (∀ᵐ x ∂(muR b), p x) → ∀ᵐ x ∂(muR R), x ∈ ball (0 : E3) b → p x := fun {p} hp => by
          rw [← ae_restrict_iff' measurableSet_ball, muR_restr h]; exact hp
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (ex_mem h (c • f)), MemLp.coeFn_toLp (ex_mem h f), up (Lp.coeFn_smul c f),
          Lp.coeFn_smul c ((ex_mem h f).toLp _)] with x a1 a2 a4 a5
        rw [RingHom.id_apply, a1, a5, Pi.smul_apply, a2]
        by_cases hx : x ∈ ball (0 : E3) b
        · rw [indicator_of_mem hx, indicator_of_mem hx, a4 hx, Pi.smul_apply]
        · erw [indicator_of_notMem hx, indicator_of_notMem hx, smul_zero] } 1 fun f => by
    rw [one_mul]
    change ‖(ex_mem h f).toLp _‖ ≤ ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet, muR_restr h]

theorem up_ae (h : b ≤ R) {p : E3 → Prop} (hp : ∀ᵐ x ∂(muR b), p x) : ∀ᵐ x ∂(muR R), x ∈ ball (0 : E3) b → p x := by
  rw [← ae_restrict_iff' measurableSet_ball, muR_restr h]; exact hp

theorem ex_ae (h : b ≤ R) (f : XR b) : (exz h f : E3 → ℂ) =ᵐ[muR R] (ball (0 : E3) b).indicator (f : E3 → ℂ) := MemLp.coeFn_toLp (ex_mem h f)

theorem rs_norm (h : b ≤ R) (f : XR R) : ‖rs h f‖ ≤ ‖f‖ := by
  have := (rs h).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) f; rwa [one_mul] at this
theorem exz_norm (h : b ≤ R) (f : XR b) : ‖exz h f‖ ≤ ‖f‖ := by
  have := (exz h).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) f; rwa [one_mul] at this

theorem rs_ex (h : b ≤ R) (f : XR b) : rs h (exz h f) = f := by
  apply Lp.ext
  filter_upwards [rs_ae h (exz h f), ae_down h (ex_ae h f), ae_restrict_mem measurableSet_ball] with x a1 a2 a3
  rw [a1, a2, indicator_of_mem a3]

theorem ex_supB (h : b ≤ R) (f : XR b) : SupB b R (exz h f) := by
  filter_upwards [ex_ae h f] with x a1 hx
  rw [a1, indicator_of_notMem hx]

theorem ex_rs (h : b ≤ R) {f : XR R} (hf : SupB b R f) : exz h (rs h f) = f := by
  apply Lp.ext
  filter_upwards [ex_ae h (rs h f), up_ae h (rs_ae h f), hf] with x a1 a2 a3
  rw [a1]
  by_cases hx : x ∈ ball (0 : E3) b
  · rw [indicator_of_mem hx, a2 hx]
  · rw [indicator_of_notMem hx, a3 hx]

theorem pair_ex (h : b ≤ R) (f : XR b) (g : XR R) : pair (muR R) (exz h f) g = pair (muR b) f (rs h g) := by
  rw [pair_apply, pair_apply]
  have e : ∫ x, (f : E3 → ℂ) x * (rs h g : E3 → ℂ) x ∂(muR b) = ∫ x, (ball (0 : E3) b).indicator (fun x => (f : E3 → ℂ) x * (rs h g : E3 → ℂ) x) x ∂(muR R) := by
    rw [integral_indicator measurableSet_ball, muR_restr h]
  rw [e]
  refine integral_congr_ae ?_
  filter_upwards [ex_ae h f, up_ae h (rs_ae h g)] with x a1 a2
  rw [a1]
  by_cases hx : x ∈ ball (0 : E3) b
  · rw [indicator_of_mem hx, indicator_of_mem hx, a2 hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]

theorem ex_star (h : b ≤ R) (f : XR b) : exz h (star f) = star (exz h f) := by
  apply Lp.ext
  filter_upwards [ex_ae h (star f), star_ae (exz h f), ex_ae h f, up_ae h (star_ae f)] with x a1 a2 a3 a4
  rw [a1, a2, a3]
  by_cases hx : x ∈ ball (0 : E3) b
  · rw [indicator_of_mem hx, indicator_of_mem hx, a4 hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, map_zero]

theorem rs_star (h : b ≤ R) (f : XR R) : rs h (star f) = star (rs h f) := by
  apply Lp.ext
  filter_upwards [rs_ae h (star f), star_ae (rs h f), rs_ae h f, ae_down h (star_ae f)] with x a1 a2 a3 a4
  rw [a1, a2, a3, a4]

theorem pair_zero {R : ℝ} {f : XR R} (h : ∀ g, pair (muR R) f g = 0) : f = 0 := by
  have h1 : inner ℂ f f = 0 := by
    have h2 := h (star f)
    rw [pair_symm, pair_apply] at h2
    rw [L2.inner_def, ← h2]
    refine integral_congr_ae ?_
    filter_upwards [star_ae f] with x hx
    rw [hx, RCLike.inner_apply, mul_comm]
  exact inner_self_eq_zero.mp h1

/-- `rs V_R exz = V_b`. -/
theorem rs_V (h : b ≤ R) (k : ℝ) (f : XR b) : rs h (Vre k R (exz h f)) = Vre k b f := by
  apply Lp.ext
  filter_upwards [rs_ae h (Vre k R (exz h f)), ae_down h (Vre_ae k R (exz h f)), Vre_ae k b f] with z a1 a2 a3
  rw [a1, a2, a3, pair_symm, pair_ex, pair_symm]
  congr 1
  have e : rs h (Vz k R z) = Vz k b z := by
    apply Lp.ext
    filter_upwards [rs_ae h (Vz k R z), ae_down h (Vz_ae k R z), Vz_ae k b z] with w b1 b2 b3
    rw [b1, b2, b3]
  rw [e]

end op

namespace FM

/-- The inner model `(k, b, r_c)`. -/
@[reducible] noncomputable def inn (F : FM) (rc : ℝ) (h0 : 0 < rc) (h1 : rc ≤ F.b) : FM where
  k := F.k
  R := F.b
  b := rc
  hk := F.hk
  hb := h0
  hbR := h1
  hkR := F.hkb

variable {F : FM} {n : ℕ} {K Kb : XR F.R →L[ℂ] XR F.R}

/-- `K_b` only sees the values on `B_b`. -/
theorem Kb_res (hKb : KB F Kb) (f : XR F.R) : Kb f = Kb (exz F.hbR (rs F.hbR f)) := by
  rw [← sub_eq_zero, ← map_sub]
  refine pair_zero fun g => ?_
  rw [hKb.symm, ← ex_rs F.hbR (hKb.sup g), pair_symm, pair_ex, map_sub, rs_ex, sub_self, map_zero]

/-- The inner operator. -/
noncomputable def Kin (F : FM) (Kb : XR F.R →L[ℂ] XR F.R) : XR F.b →L[ℂ] XR F.b := (rs F.hbR).comp (Kb.comp (exz F.hbR))

theorem Kin_norm (Kb : XR F.R →L[ℂ] XR F.R) : ‖F.Kin Kb‖ ≤ ‖Kb‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => (rs_norm F.hbR _).trans ((Kb.le_opNorm _).trans (by gcongr; exact exz_norm _ f))

theorem Kin_sym (hKb : KB F Kb) (f g : XR F.b) : pair (muR F.b) (F.Kin Kb f) g = pair (muR F.b) f (F.Kin Kb g) := by
  have h1 : ∀ f g, pair (muR F.b) (F.Kin Kb f) g = pair (muR F.R) (Kb (exz F.hbR f)) (exz F.hbR g) := fun f g => by
    rw [pair_symm, pair_symm (u := Kb _), pair_ex]; rfl
  rw [h1, hKb.symm, pair_ex]; rfl

theorem Kin_real (hKb : KB F Kb) (f : XR F.b) : F.Kin Kb (star f) = star (F.Kin Kb f) := by
  change rs F.hbR (Kb (exz F.hbR (star f))) = star (rs F.hbR (Kb (exz F.hbR f)))
  rw [ex_star, hKb.real, rs_star]

theorem ex_h (rc : ℝ) (h0 : 0 < rc) (h1 : rc ≤ F.b) (a : WI n) : exz F.hbR ((F.inn rc h0 h1).h n a) = F.hb' n a := by
  apply Lp.ext
  filter_upwards [ex_ae F.hbR ((F.inn rc h0 h1).h n a), up_ae F.hbR (hv_ae F.k F.b F.b a), hv_ae F.k F.b F.R a] with x a1 a2 a3
  have a3' : (F.hb' n a : E3 → ℂ) x = (hfun F.k F.b a x : ℂ) := a3
  rw [a1, a3']
  by_cases hx : x ∈ ball (0 : E3) F.b
  · rw [indicator_of_mem hx]; exact a2 hx
  · rw [indicator_of_notMem hx, hfun, indicator_of_notMem hx, Complex.ofReal_zero]

/-- **`U|_{B_b} = U_b𝖲 + remainder`**. -/
theorem U_inner (hbR : F.b ≤ F.R / 100) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (rc : ℝ) (h0 : 0 < rc) (h1 : rc ≤ F.b) (n : ℕ) (K Kb : XR F.R →L[ℂ] XR F.R), KB F Kb → F.CG * ‖K‖ ≤ 1 / 2 →
    (∀ f, K (star f) = star (K f)) → OutK (K - Kb) → (F.inn rc h0 h1).CG * ‖F.Kin Kb‖ ≤ 1 / 2 → ∀ c : WI n,
      ‖rs F.hbR (F.Uc n K c) - ∑ a, (SM F n K Kb a c : ℂ) • (F.inn rc h0 h1).Uc n (F.Kin Kb) a‖ ≤ C * (1 / 4) ^ n := by
  obtain ⟨C, hC, H⟩ := F.tail_ann hbR
  have hCG := F.CG_pos
  refine ⟨2 * (C * (F.CG⁻¹ * 2)), by positivity, fun rc h0 h1 n K Kb hKb hK hKr hO hK' c => ?_⟩
  obtain ⟨F', hF'⟩ : ∃ F', F' = F.inn rc h0 h1 := ⟨_, rfl⟩
  have hhalf := VK_half (F := F.inn rc h0 h1) hK'
  obtain ⟨U, hU⟩ : ∃ U, U = F.Uc n K c := ⟨_, rfl⟩
  have hKn : ‖K - Kb‖ ≤ F.CG⁻¹ := by
    have h1 : ‖K‖ ≤ F.CG⁻¹ * (1 / 2) := by rw [le_inv_mul_iff₀ hCG]; exact hK
    have h2 : ‖Kb‖ ≤ F.CG⁻¹ * (1 / 2) := by rw [le_inv_mul_iff₀ hCG]; exact hKb.half
    have := norm_sub_le K Kb; linarith
  have hgn : ‖(K - Kb) U + 0‖ ≤ F.CG⁻¹ * 2 := by
    rw [add_zero, hU]; exact ((K - Kb).le_opNorm _).trans (by have := Uc_norm hK (n := n) c; gcongr)
  obtain ⟨Ui, hUi⟩ : ∃ Ui, Ui = U - Vre F.k F.R (Kb U) := ⟨_, rfl⟩
  -- the restricted equation
  have eq1 : rs F.hbR U = rs F.hbR Ui + ((Vre F.k F.b).comp (F.Kin Kb)) (rs F.hbR U) := by
    have e1 : ((Vre F.k F.b).comp (F.Kin Kb)) (rs F.hbR U) = rs F.hbR (Vre F.k F.R (Kb U)) := by
      change Vre F.k F.b (rs F.hbR (Kb (exz F.hbR (rs F.hbR U)))) = _
      rw [← Kb_res hKb, ← rs_V F.hbR, ex_rs F.hbR (hKb.sup _)]
    rw [e1, ← map_add, hUi, sub_add_cancel]
  have eq2 : rs F.hbR U = ivO ((Vre F.k F.b).comp (F.Kin Kb)) (rs F.hbR Ui) := ivO_uniq hhalf eq1
  obtain ⟨t, ht⟩ : ∃ t, t = rs F.hbR Ui - ∑ a, (SM F n K Kb a c : ℂ) • (F.inn rc h0 h1).h n a := ⟨_, rfl⟩
  have eq3 : rs F.hbR U - ∑ a, (SM F n K Kb a c : ℂ) • (F.inn rc h0 h1).Uc n (F.Kin Kb) a = ivO ((Vre F.k F.b).comp (F.Kin Kb)) t := by
    rw [ht, map_sub, ← eq2, map_sum]; simp only [map_smul]; rfl
  rw [← hU, eq3]
  -- `t ⟂ h`
  have hS : ∀ a, (SM F n K Kb a c : ℂ) = pair (muR F.b) ((F.inn rc h0 h1).h n a) (rs F.hbR Ui) := by
    intro a
    rw [SM_real hKb hK hKr, ← pair_ex, ex_h, Dd, map_sub, ContinuousLinearMap.sub_apply, hKb.symm, Vre_symm, ← map_sub, hUi, hU]
  have hhp : ∀ a d : WI n, pair (muR F.b) ((F.inn rc h0 h1).h n a) ((F.inn rc h0 h1).h n d) = if a = d then 1 else 0 := by
    intro a d
    have h2 := hb_pair (F := F) (n := n) a d
    rw [← ex_h rc h0 h1 a, pair_ex, ← ex_h rc h0 h1 d, rs_ex] at h2; exact h2
  have hperp : ∀ a, pair (muR F.b) ((F.inn rc h0 h1).h n a) t = 0 := by
    intro a
    rw [ht, map_sub, map_sum, ← hS]
    simp_rw [map_smul, hhp, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp
  have hhs : ∀ a, star ((F.inn rc h0 h1).h n a) = (F.inn rc h0 h1).h n a := fun a => hv_star _ _ _ _
  have hperp' : ∀ a : WI n, pair (muR F.R) (F.hb' n a) (exz F.hbR (star t)) = 0 := by
    intro a
    rw [pair_symm, pair_ex, ← ex_h rc h0 h1 a, rs_ex, pair_symm, ← hhs a, pair_star, hperp, map_zero]
  have hnt : ‖t‖ ^ 2 ≤ C * (1 / 4) ^ n * ‖t‖ * (F.CG⁻¹ * 2) := by
    have e1 : ((‖t‖ ^ 2 : ℝ) : ℂ) = pair (muR F.b) (star t) t := by
      have h2 : inner ℂ t t = pair (muR F.b) (star t) t := by
        rw [L2.inner_def, pair_apply]
        refine integral_congr_ae ?_
        filter_upwards [star_ae t] with x hx
        rw [hx, RCLike.inner_apply, mul_comm]
      rw [← h2, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have e2 : pair (muR F.b) (star t) t = pair (muR F.R) (exz F.hbR (star t)) Ui := by
      rw [pair_ex]
      obtain ⟨st, hst⟩ : ∃ st, st = star t := ⟨_, rfl⟩
      rw [← hst]
      conv_lhs => rw [ht]
      rw [map_sub, map_sum]
      have : ∑ a, pair (muR F.b) st ((SM F n K Kb a c : ℂ) • (F.inn rc h0 h1).h n a) = 0 := Finset.sum_eq_zero fun a _ => by
        rw [hst]
        erw [map_smul, pair_symm, ← hhs a, pair_star, hperp, map_zero, smul_zero]
      rw [this, sub_zero]
    have hφ : U = ∑ d, (Pi.single c 1 : WI n → ℂ) d • F.h n d + Vre F.k F.R (K U + 0) := by
      classical
      erw [Finset.sum_eq_single c (fun d _ hd => by erw [Pi.single_eq_of_ne hd, zero_smul]) (by simp), Pi.single_eq_same, one_smul, add_zero, hU]
      exact Uc_eq hK c
    have h3 := tail_bd H hO OutS.zero (ex_supB F.hbR (star t)) hperp' _ hφ
    rw [← hUi, ← e2, ← e1, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h3
    refine h3.trans ?_
    have h4 : ‖exz F.hbR (star t)‖ ≤ ‖t‖ := (exz_norm _ _).trans (show ‖star t‖ = ‖t‖ by rw [Lp.norm_def, Lp.norm_def]; congr 1; exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) (by filter_upwards [star_ae t] with x hx; rw [hx, Complex.norm_conj])).le
    gcongr
  have hnt' : ‖t‖ ≤ C * (1 / 4) ^ n * (F.CG⁻¹ * 2) := by
    rcases (norm_nonneg t).eq_or_lt with h2 | h2
    · rw [← h2]; positivity
    · refine le_of_mul_le_mul_left ?_ h2
      calc ‖t‖ * ‖t‖ = ‖t‖ ^ 2 := (pow_two _).symm
        _ ≤ _ := hnt
        _ = _ := by ring
  refine ((ivO_spec hhalf).2.2 t).trans ?_
  calc _ ≤ 2 * (C * (1 / 4) ^ n * (F.CG⁻¹ * 2)) := by gcongr
    _ = _ := by ring

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.rs_V
#print axioms PaperVerify.IM8.FM.U_inner
