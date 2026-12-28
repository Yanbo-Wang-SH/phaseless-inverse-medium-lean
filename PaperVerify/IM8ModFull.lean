import PaperVerify.IM8Main
import PaperVerify.IM8MinimaxFull
import PaperVerify.IM8LowerReal

/-!
# cor:mod and the last sentence of cor:minimax (no additional hypotheses)

* `S.KP`: the paper's class `𝒦` (real-valued, supported in `K_*`, `‖q‖_{H^s} ≤ M`, norm normalized as in the
  paper), a compact subset of `S.KK`;
* `HsSp t`: the Fourier-side model `L²((1+|2πξ|²)^t dξ)` of `H^t`, `emb t q = 𝓕q`;
  `‖emb q₁ − emb q₂‖ = ‖q₁−q₂‖_{H^t}`;
* `Wq_indep`: `W_q` does not depend on the choice of the integration domain `D`; `ring_fun`: an axisymmetric `ψ`;
* **`Setup.cor_mod_full`**: `c L^{−(s−t)} ≤ ω_t(ε) ≤ C L^{−(s−t)}`, for both data maps;
* **`Setup.cor_minimax_order`**: the optimal error is of order `[log(1/ε)]^{−(s−t)}`.
The origin of coordinates is taken in `int K_*` (as in the proof in the paper).
-/

open MeasureTheory Metric Set Filter FourierTransform
open scoped Real ENNReal Topology BoundedContinuousFunction ContDiff SchwartzMap

namespace PaperVerify.IM8

/-! ### The model of `H^t` -/

noncomputable def nuT (t : ℝ) : Measure E3 := (volume : Measure E3).withDensity fun ξ => ENNReal.ofReal (wt ξ ^ t)

theorem wtT_meas (t : ℝ) : Measurable fun ξ : E3 => ENNReal.ofReal (wt ξ ^ t) :=
  (wt_cont.measurable.pow_const _).ennreal_ofReal

noncomputable abbrev HsSp (t : ℝ) := Lp ℂ 2 (nuT t)

theorem lint_nuT {K : Set E3} (hK : IsCompact K) {p : E3 → ℂ} (h : Adm K p) (t : ℝ) :
    ∫⁻ ξ, ‖𝓕 p ξ‖ₑ ^ (2 : ℝ) ∂(nuT t) = nW t p := by
  unfold nuT nW
  rw [lintegral_withDensity_eq_lintegral_mul _ (wtT_meas t) (four_meas hK h)]; rfl

theorem memT {K : Set E3} (hK : IsCompact K) {p : E3 → ℂ} (h : Adm K p) {t : ℝ} (hf : nW t p ≠ ⊤) :
    MemLp (𝓕 p) 2 (nuT t) := by
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    (fourier_cont_of_int (h.int hK)).measurable.aestronglyMeasurable]
  have := lint_nuT hK h t
  simp only [ENNReal.toReal_ofNat]
  rw [this]; exact hf.lt_top

theorem normT {K : Set E3} (hK : IsCompact K) {p : E3 → ℂ} (h : Adm K p) {t : ℝ} (hf : nW t p ≠ ⊤) :
    ‖(memT hK h hf).toLp (𝓕 p)‖ = hsN t p := by
  rw [Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (memT hK h hf).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  rw [lint_nuT hK h t]
  unfold hsN
  rw [Real.sqrt_eq_rpow, ENNReal.toReal_rpow]

namespace Setup
variable (S : Setup)

/-- The paper's class `𝒦`. -/
def KP : Set S.KK := {q | nW S.s (q.1 : E3 → ℂ) ≤ ENNReal.ofReal (S.M ^ 2)}

theorem mem_KP_iff (q : E3 →ᵇ ℂ) : (∃ h : q ∈ KsetR S.K S.s S.M, (⟨q, h⟩ : S.KK) ∈ S.KP) ↔
    (∀ x, x ∉ S.K → q x = 0) ∧ (∀ x, (q x).im = 0) ∧ nW S.s (q : E3 → ℂ) ≤ ENNReal.ofReal (S.M ^ 2) := by
  constructor
  · rintro ⟨h, h2⟩; exact ⟨h.1.1, h.2, h2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨⟨h1, ?_⟩, h2⟩, h3⟩
    simp_rw [wFun_eq]
    exact (nE_le_nW (by linarith [S.hs]) _).trans h3

theorem KP_closed : IsClosed S.KP := by
  refine IsSeqClosed.isClosed fun {qn} {q} hqn hlim => ?_
  have hlim' : Tendsto (fun n => (qn n).1) atTop (𝓝 q.1) := (continuous_subtype_val.tendsto q).comp hlim
  have hd : Tendsto (fun n => dist (qn n).1 q.1) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.mp hlim'
  have hF : ∀ ξ, Tendsto (fun n => 𝓕 ((qn n).1 : E3 → ℂ) ξ) atTop (𝓝 (𝓕 (q.1 : E3 → ℂ) ξ)) := by
    intro ξ
    rw [tendsto_iff_dist_tendsto_zero]
    have hb : Tendsto (fun n => (volume S.K).toReal * dist (qn n).1 q.1) atTop (𝓝 0) := by
      simpa using hd.const_mul ((volume S.K).toReal)
    exact squeeze_zero (fun n => dist_nonneg)
      (fun n => by rw [dist_eq_norm]; exact fourier_diff_le S.hK (qn n).2.1.1 q.2.1.1 ξ) hb
  have hw : ∀ ξ, Tendsto (fun n => ENNReal.ofReal (wt ξ ^ S.s) * ‖𝓕 ((qn n).1 : E3 → ℂ) ξ‖ₑ ^ (2 : ℝ)) atTop
      (𝓝 (ENNReal.ofReal (wt ξ ^ S.s) * ‖𝓕 (q.1 : E3 → ℂ) ξ‖ₑ ^ (2 : ℝ))) := fun ξ =>
    ENNReal.Tendsto.const_mul ((hF ξ).enorm.ennrpow_const 2) (Or.inr ENNReal.ofReal_ne_top)
  show nW S.s (q.1 : E3 → ℂ) ≤ _
  calc nW S.s (q.1 : E3 → ℂ) = ∫⁻ ξ, liminf (fun n => ENNReal.ofReal (wt ξ ^ S.s) *
          ‖𝓕 ((qn n).1 : E3 → ℂ) ξ‖ₑ ^ (2 : ℝ)) atTop := by
        unfold nW; congr 1; funext ξ; exact ((hw ξ).liminf_eq).symm
    _ ≤ liminf (fun n => nW S.s ((qn n).1 : E3 → ℂ)) atTop :=
        lintegral_liminf_le fun n => (wtT_meas _).mul (four_meas S.hK (KsetR_pot S.hK S.hs (qn n).2).adm)
    _ ≤ ENNReal.ofReal (S.M ^ 2) := liminf_le_of_frequently_le' (Frequently.of_forall fun n => hqn n)

variable {S}

theorem nW_fin {t : ℝ} (hts : t ≤ S.s) (q : S.KK) : nW t (q.1 : E3 → ℂ) ≠ ⊤ := by
  have h1 : nW S.s (q.1 : E3 → ℂ) ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    ((nW_le (by linarith [S.hs]) _).trans (by gcongr; exact KsetR_nE q.2))
  refine ne_top_of_le_ne_top h1 (lintegral_mono fun ξ => ?_)
  gcongr
  exact wt_ge ξ

/-- `𝒦 → H^t`. -/
noncomputable def emb {t : ℝ} (hts : t ≤ S.s) (q : S.KK) : HsSp t :=
  (memT S.hK (KsetR_pot S.hK S.hs q.2).adm (nW_fin hts q)).toLp _

theorem emb_sub {t : ℝ} (hts : t ≤ S.s) (q1 q2 : S.KK) :
    ‖emb hts q1 - emb hts q2‖ = hsN t (fun x => q1.1 x - q2.1 x) := by
  have a1 := (KsetR_pot S.hK S.hs q1.2).adm
  have a2 := (KsetR_pot S.hK S.hs q2.2).adm
  have hf : nW t (fun x => q1.1 x - q2.1 x) ≠ ⊤ := by
    obtain ⟨_, _, hb⟩ := hs_bd S
    refine ne_top_of_le_ne_top (hb q1 q2).1 (lintegral_mono fun ξ => ?_)
    gcongr
    exact wt_ge ξ
  rw [← normT S.hK (a1.sub S.hK a2) hf]
  congr 1
  unfold emb
  rw [← MemLp.toLp_sub]
  exact MemLp.toLp_congr _ _ (Eventually.of_forall fun ξ => (four_sub S.hK a1 a2 ξ).symm)

theorem emb_inj {t : ℝ} (hts : t ≤ S.s) (ht : 0 ≤ t) : Function.Injective (emb (S := S) hts) := by
  intro q1 q2 h
  have h1 := emb_sub hts q1 q2
  rw [h, sub_self, norm_zero] at h1
  have hadm := (KsetR_pot S.hK S.hs q1.2).adm.sub S.hK (KsetR_pot S.hK S.hs q2.2).adm
  have hf : nW t (fun x => q1.1 x - q2.1 x) ≠ ⊤ := by
    obtain ⟨_, _, hb⟩ := hs_bd S
    refine ne_top_of_le_ne_top (hb q1 q2).1 (lintegral_mono fun ξ => ?_)
    gcongr
    exact wt_ge ξ
  have h2 : nW t (fun x => q1.1 x - q2.1 x) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm (Real.sqrt_eq_zero'.mp h1.symm) ENNReal.toReal_nonneg)).resolve_right hf
  have h3 : nW 0 (fun x => q1.1 x - q2.1 x) = 0 := by
    refine le_antisymm (le_trans (lintegral_mono fun ξ => ?_) h2.le) bot_le
    gcongr
    exact wt_ge ξ
  rw [nW_zero S.hK hadm, lintegral_eq_zero_iff (hadm.cont.measurable.enorm.pow_const _)] at h3
  have h4 : (fun x => q1.1 x - q2.1 x) =ᵐ[volume] fun _ => (0 : ℂ) := by
    filter_upwards [h3] with x hx
    have hx' : ‖q1.1 x - q2.1 x‖ₑ ^ (2 : ℝ) = 0 := hx
    rwa [ENNReal.rpow_eq_zero_iff_of_pos two_pos, enorm_eq_zero] at hx'
  have h5 := (hadm.cont.ae_eq_iff_eq volume continuous_const).mp h4
  exact Subtype.ext (BoundedContinuousFunction.ext fun x => sub_eq_zero.mp (congrFun h5 x))

end Setup

/-! ### Examples for the lower bound -/

/-- `W_q` does not depend on the integration domain. -/
theorem Wq_indep {k : ℝ} (hk : 0 < k) {D D' : Set E3} (hDm : MeasurableSet D) (hDm' : MeasurableSet D') {R R' : ℝ}
    (hD : D ⊆ ball 0 R) (hD' : D' ⊆ ball 0 R') {q : E3 →ᵇ ℂ} (hq : ∀ x, (q x).im = 0) (h1 : ∀ x, x ∉ D → q x = 0)
    (h2 : ∀ x, x ∉ D' → q x = 0) {d : ℝ} (hd : 0 < d) {x y : E3} (hx : ∀ z ∈ D, d ≤ ‖x - z‖)
    (hx' : ∀ z ∈ D', d ≤ ‖x - z‖) (hy : ∀ z ∈ D, d ≤ ‖y - z‖) (hy' : ∀ z ∈ D', d ≤ ‖y - z‖) :
    Wq k hDm hD q (embC x) (embC y) = Wq k hDm' hD' q (embC x) (embC y) := by
  obtain ⟨w, hw, hW⟩ := scattered_exists hk hDm hD hq h1 hd hy
  obtain ⟨w', hw', hW'⟩ := scattered_exists hk hDm' hD' hq h2 hd hy'
  rw [← hW x hx, ← hW' x hx', scattered_unique hk hq (Q := ‖q‖) (fun z => q.norm_coe_le_norm z) hw hw']

/-- An axisymmetric function supported in a ring inside the ball. -/
theorem ring_fun {r : ℝ} (hr : 0 < r) : ∃ (ψ : E3 → ℝ) (c : ℝ), ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ 0 < c ∧
    (∀ α x, ψ (rotFun α x) = ψ x) ∧ (∀ x, ψ x ≠ 0 → c ≤ rho2 x) ∧ (∃ x, ψ x ≠ 0) ∧ ∀ x, ψ x ≠ 0 → ‖x‖ < r := by
  set f1 : ContDiffBump (r ^ 2 / 4 : ℝ) := ⟨r ^ 2 / 16, r ^ 2 / 8, by positivity, by nlinarith [sq_pos_of_pos hr]⟩
  set f2 : ContDiffBump (0 : ℝ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  set ψ : E3 → ℝ := fun x => f1 (rho2 x) * f2 (x 2)
  have h1 : ∀ x, ψ x ≠ 0 → r ^ 2 / 8 < rho2 x ∧ rho2 x < 3 * r ^ 2 / 8 := by
    intro x hx
    have h := left_ne_zero_of_mul hx
    have h2 : rho2 x ∈ Function.support f1 := h
    rw [f1.support_eq, mem_ball, Real.dist_eq, abs_lt] at h2
    have h3 : f1.rOut = r ^ 2 / 8 := rfl
    rw [h3] at h2
    constructor <;> linarith [h2.1, h2.2]
  have h2 : ∀ x, ψ x ≠ 0 → |x 2| < r / 2 := by
    intro x hx
    have h : x 2 ∈ Function.support f2 := right_ne_zero_of_mul hx
    rw [f2.support_eq, mem_ball, Real.dist_eq, sub_zero] at h
    exact h
  have h3 : ∀ x, ψ x ≠ 0 → ‖x‖ < r := by
    intro x hx
    have a1 := (h1 x hx).2
    have a2 := h2 x hx
    have a3 : ‖x‖ ^ 2 = rho2 x + x 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; unfold rho2
      simp only [Real.norm_eq_abs, sq_abs]
    have a4 : x 2 ^ 2 < (r / 2) ^ 2 := by rw [← sq_abs]; gcongr
    have a5 : ‖x‖ ^ 2 < r ^ 2 := by rw [a3]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hr.le a5
  refine ⟨ψ, r ^ 2 / 8, (f1.contDiff.comp rho2_smooth).mul (f2.contDiff.comp (coord_smooth 2)), ?_, by positivity,
    fun α x => ?_, fun x hx => (h1 x hx).1.le, ?_, h3⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) r) fun x hx => ?_
    by_contra hc
    exact hx (mem_closedBall_zero_iff.mpr (h3 x hc).le)
  · simp only [ψ, rot_rho2, rotFun_2]
  · refine ⟨EuclideanSpace.single 0 (r / 2), ?_⟩
    have e1 : rho2 (EuclideanSpace.single 0 (r / 2) : E3) = r ^ 2 / 4 := by
      unfold rho2; simp; ring
    have e2 : (EuclideanSpace.single 0 (r / 2) : E3) 2 = 0 := by simp
    show f1 (rho2 _) * f2 _ ≠ 0
    rw [e1, e2, f1.one_of_mem_closedBall (mem_closedBall_self (by positivity)),
      f2.one_of_mem_closedBall (mem_closedBall_self (by positivity))]
    norm_num

theorem hsN_schwartz (t : ℝ) (f : 𝓢(E3, ℂ)) : hsN t (f : E3 → ℂ) = Real.sqrt (hsr t f) := by
  have h : nW t (f : E3 → ℂ) = ENNReal.ofReal (hsr t f) := by
    rw [← hsr_lint]; unfold nW
    refine lintegral_congr fun ξ => ?_
    rw [ENNReal.ofReal_rpow_of_pos (wt_pos ξ), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm,
      ← ENNReal.rpow_natCast]
    rfl
  unfold hsN
  rw [h, ENNReal.toReal_ofReal]
  exact integral_nonneg fun ξ => mul_nonneg (Real.rpow_nonneg (wt_pos ξ).le _) (sq_nonneg _)

theorem nW_schwartz (t : ℝ) (f : 𝓢(E3, ℂ)) : nW t (f : E3 → ℂ) = ENNReal.ofReal (hsr t f) := by
  rw [← hsr_lint]; unfold nW
  refine lintegral_congr fun ξ => ?_
  rw [ENNReal.ofReal_rpow_of_pos (wt_pos ξ), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm,
    ← ENNReal.rpow_natCast]
  rfl

namespace Setup
variable {S : Setup} {σ : Measure S.Γ}

/-- **Both families of examples lie in the paper's `𝒦`, and the data difference is exponentially small**. -/
theorem examples_KP (h0 : (0 : E3) ∈ interior S.K) {n : ℕ} (hn : S.s = n) (hM : 0 < S.M) :
    ∃ qp qm : ℕ → S.KK, (∀ N, qp N ∈ S.KP ∧ qm N ∈ S.KP) ∧
      (∀ t : ℝ, 0 ≤ t → ∃ ct : ℝ, 0 < ct ∧ ∀ N : ℕ, 1 ≤ N →
        ct * (N : ℝ) ^ (-(S.s - t)) ≤ hsN t (fun x => (qp N).1 x - (qm N).1 x)) ∧
      ∃ b C : ℝ, 0 < b ∧ 0 ≤ C ∧ ∀ N : ℕ, ∀ x : S.Γ × S.Γ,
        ‖S.WΓ (qp N) x - S.WΓ (qm N) x‖ ≤ C * Real.exp (-(b * N)) := by
  obtain ⟨r1, hr1, hr1K⟩ := Metric.isOpen_iff.mp isOpen_interior _ h0
  have hrK : ball (0 : E3) r1 ⊆ S.K := hr1K.trans interior_subset
  set r := r1 / 2
  have hr : 0 < r := by positivity
  obtain ⟨ψ, c, hψ, hψs, hc, hax, hsupp, hne, hψr⟩ := ring_fun hr
  obtain ⟨B, hB⟩ := S.hΓ.compact.isBounded.exists_norm_le
  obtain ⟨d0, hd0, hsep⟩ := S.sep
  have hΓr : ∀ x ∈ S.Γ, r + r ≤ ‖x‖ ∧ ‖x‖ ≤ B := by
    intro x hx
    refine ⟨?_, hB x hx⟩
    by_contra hc
    have h1 : x ∈ ball (0 : E3) r1 := by rw [mem_ball_zero_iff]; simp only [r] at hc; linarith [not_le.mp hc]
    exact Set.disjoint_left.mp S.hΓD hx (subset_closure (S.hKD (hrK h1)))
  obtain ⟨qp, qm, a1, a2, a2r, a3, a4, b, C, hb, a5⟩ := th_lower_vol_r hψ hψs hc hax hsupp hne
    (isCompact_closedBall (0 : E3) r) (fun x hx => mem_closedBall_zero_iff.mpr (hψr x hx).le)
    (s := n) (by exact_mod_cast hn ▸ S.hs) S.hk hM hr.le hr hΓr
  have hKr : closedBall (0 : E3) r ⊆ S.K := (closedBall_subset_ball (by simp only [r]; linarith)).trans hrK
  have hs0 : 0 ≤ S.s := by linarith [S.hs]
  have hmem : ∀ f : 𝓢(E3, ℂ), hsr n f ≤ S.M ^ 2 → (∀ x, x ∉ closedBall (0 : E3) r → f x = 0) →
      (∀ x, (f x).im = 0) → ∃ h : f.toBoundedContinuousFunction ∈ KsetR S.K S.s S.M,
        (⟨f.toBoundedContinuousFunction, h⟩ : S.KK) ∈ S.KP := by
    intro f h1 h2 h3
    refine (S.mem_KP_iff _).mpr ⟨fun x hx => h2 x fun h => hx (hKr h), h3, ?_⟩
    have h4 : nW S.s (f : E3 → ℂ) ≤ ENNReal.ofReal (S.M ^ 2) := by
      rw [nW_schwartz, hn]; exact ENNReal.ofReal_le_ofReal h1
    exact h4
  -- for `N = 0` use `N = 1` instead
  set m : ℕ → ℕ := fun N => max N 1
  have hm : ∀ N, 1 ≤ m N := fun N => le_max_right _ _
  choose hp1 hp2 using fun N => hmem (qp (m N)) (a1 _ (hm N)).1 (fun x hx => (a2 _ x hx).1) fun x => (a2r _ x).1
  choose hm1 hm2 using fun N => hmem (qm (m N)) (a1 _ (hm N)).2 (fun x hx => (a2 _ x hx).2) fun x => (a2r _ x).2
  refine ⟨fun N => ⟨_, hp1 N⟩, fun N => ⟨_, hm1 N⟩, fun N => ⟨hp2 N, hm2 N⟩, fun t ht => ?_, ?_⟩
  · obtain ⟨ct, hct, h⟩ := a4 t ht
    refine ⟨ct, hct, fun N hN => ?_⟩
    have e1 : m N = N := max_eq_left hN
    have h1 := h N hN
    rw [← hsN_schwartz] at h1
    have e2 : -(S.s - t) = t - (n : ℝ) := by rw [hn]; ring
    rw [e2]
    refine h1.trans (le_of_eq ?_)
    show hsN t ((qp N - qm N : 𝓢(E3, ℂ)) : E3 → ℂ) = hsN t fun x => qp (m N) x - qm (m N) x
    rw [e1]; rfl
  · refine ⟨b, |C|, hb, abs_nonneg _, fun N x => ?_⟩
    have h1 := a5 (m N) (hm N) x.1 x.1.2 x.2 x.2.2
    have hd1 : 0 < min d0 r := lt_min hd0 hr
    have hb1 : ∀ x ∈ S.Γ, ∀ z ∈ ball (0 : E3) r, min d0 r ≤ ‖x - z‖ := fun x hx z hz => by
      have b1 := (hΓr x hx).1
      have b2 := mem_ball_zero_iff.mp hz
      have b3 := norm_sub_norm_le x z
      exact (min_le_right _ _).trans (by linarith)
    have hb2 : ∀ x ∈ S.Γ, ∀ z ∈ S.D, min d0 r ≤ ‖x - z‖ := fun x hx z hz => (min_le_left _ _).trans (hsep x hx z hz)
    -- zero on the sphere by continuity
    have hball : ∀ f : 𝓢(E3, ℂ), (∀ x, x ∉ closedBall (0 : E3) r → f x = 0) → ∀ x, x ∉ ball (0 : E3) r → f x = 0 := by
      intro f hf x hx
      rw [mem_ball_zero_iff, not_lt] at hx
      have hcl : IsClosed {y : E3 | f y = 0} := isClosed_eq f.continuous continuous_const
      have h2 : Tendsto (fun j : ℕ => (1 + 1 / ((j : ℝ) + 1)) • x) atTop (𝓝 ((1 + 0 : ℝ) • x)) :=
        (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).smul_const x
      rw [add_zero, one_smul] at h2
      refine hcl.mem_of_tendsto h2 (Eventually.of_forall fun j => hf _ ?_)
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), not_le]
      have h3 : 0 < 1 / ((j : ℝ) + 1) := by positivity
      nlinarith
    have hind : ∀ f : 𝓢(E3, ℂ), (∀ x, x ∉ closedBall (0 : E3) r → f x = 0) → (∀ x, (f x).im = 0) →
        Wq S.k S.hDm S.hD f.toBoundedContinuousFunction (embC x.1) (embC x.2) =
          Wq S.k (measurableSet_ball (x := (0 : E3)) (ε := r)) subset_rfl f.toBoundedContinuousFunction
            (embC x.1) (embC x.2) := fun f hf hfr =>
      Wq_indep S.hk S.hDm measurableSet_ball S.hD subset_rfl hfr (fun z hz => hf z fun h => hz (S.hKD (hKr h)))
        (hball f hf) hd1 (hb2 _ x.1.2) (hb1 _ x.1.2) (hb2 _ x.2.2) (hb1 _ x.2.2)
    show ‖Wq S.k S.hDm S.hD (qp (m N)).toBoundedContinuousFunction (embC x.1) (embC x.2) -
      Wq S.k S.hDm S.hD (qm (m N)).toBoundedContinuousFunction (embC x.1) (embC x.2)‖ ≤ _
    rw [hind _ (fun x hx => (a2 _ x hx).1) fun x => (a2r _ x).1, hind _ (fun x hx => (a2 _ x hx).2) fun x => (a2r _ x).2]
    refine h1.trans (mul_le_mul (le_abs_self C) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (abs_nonneg _))
    have h2 : (N : ℝ) ≤ (m N : ℝ) := by exact_mod_cast le_max_left N 1
    nlinarith

/-- The difference of the `L²` data and `del`. -/
theorem dataM_sub (μ : Measure (S.Γ × S.Γ)) [IsFiniteMeasure μ] (q1 q2 : S.KK) :
    ‖S.dataM μ q1 - S.dataM μ q2‖ =
      Real.sqrt (∫⁻ x, ENNReal.ofReal ((‖S.GΓ q1 x‖ - ‖S.GΓ q2 x‖) ^ 2) ∂μ).toReal := by
  unfold dataM
  rw [← MemLp.toLp_sub, Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    ((S.dataM_mem μ q1).sub (S.dataM_mem μ q2)).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  rw [Real.sqrt_eq_rpow, ENNReal.toReal_rpow]
  congr 2
  refine lintegral_congr fun x => ?_
  have e : (S.MΓ q1 - S.MΓ q2) x = ‖S.GΓ q1 x‖ - ‖S.GΓ q2 x‖ := by
    show S.MΓ q1 x - S.MΓ q2 x = _; unfold MΓ; ring
  rw [e, ← ofReal_norm_eq_enorm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
    Real.rpow_two, sq_abs]

/-- (eq:compare): `‖𝒜q₁ − 𝒜q₂‖ ≤ C sup|W₁−W₂|`, and the difference of the modulus data is `≤` that of the
complex data. -/
theorem data_le (μ : Measure (S.Γ × S.Γ)) [IsFiniteMeasure μ] : ∃ C : ℝ, 0 ≤ C ∧ ∀ q1 q2 : S.KK,
    ‖S.dataM μ q1 - S.dataM μ q2‖ ≤ ‖S.dataC μ q1 - S.dataC μ q2‖ ∧
    ∀ F : ℝ, 0 ≤ F → (∀ x, ‖S.WΓ q1 x - S.WΓ q2 x‖ ≤ F) → ‖S.dataC μ q1 - S.dataC μ q2‖ ≤ C * F := by
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  refine ⟨(measureUnivNNReal μ : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹, by positivity, fun q1 q2 => ⟨?_, fun F hF h => ?_⟩⟩
  · unfold dataM dataC
    rw [← MemLp.toLp_sub, ← MemLp.toLp_sub]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [((S.dataM_mem μ q1).sub (S.dataM_mem μ q2)).coeFn_toLp,
      ((S.dataC_mem μ q1).sub (S.dataC_mem μ q2)).coeFn_toLp] with x h1 h2
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply]
    have e1 : S.MΓ q1 x - S.MΓ q2 x = ‖S.GΓ q1 x‖ - ‖S.GΓ q2 x‖ := by unfold MΓ; ring
    have e2 : S.WΓ q1 x - S.WΓ q2 x = S.GΓ q1 x - S.GΓ q2 x := by unfold GΓ; ring
    rw [e1, e2, Real.norm_eq_abs]
    exact abs_norm_sub_norm_le _ _
  · unfold dataC
    rw [← MemLp.toLp_sub]
    refine Lp.norm_le_of_ae_bound hF ?_
    filter_upwards [((S.dataC_mem μ q1).sub (S.dataC_mem μ q2)).coeFn_toLp] with x h1
    rw [h1]; exact h x

/-- cor:mod for one data map. -/
theorem mod_one (h0 : (0 : E3) ∈ interior S.K) {n : ℕ} (hn : S.s = n) (hM : 0 < S.M) {t : ℝ} (ht : 0 ≤ t)
    (hts : t < S.s) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : S.KK → Y) {CA Cu : ℝ} (hCA : 0 ≤ CA)
    (hCu : 0 ≤ Cu)
    (hAW : ∀ q1 q2 : S.KK, ∀ F : ℝ, 0 ≤ F → (∀ x, ‖S.WΓ q1 x - S.WΓ q2 x‖ ≤ F) → ‖A q1 - A q2‖ ≤ CA * F)
    (hU : ∀ q1 q2 : S.KK, (‖A q1 - A q2‖ = 0 → q1 = q2) ∧ (0 < ‖A q1 - A q2‖ →
      hsN t (fun x => q1.1 x - q2.1 x) ≤ Cu * Real.log (3 + ‖A q1 - A q2‖⁻¹) ^ (-(S.s - t)))) :
    ∃ c' C' ε0 : ℝ, 0 < c' ∧ 0 < ε0 ∧ ε0 < 1 ∧ ∀ ε, 0 < ε → ε < ε0 →
      ENNReal.ofReal (c' * Real.log (1 / ε) ^ (-(S.s - t))) ≤
        invMod (emb hts.le '' S.KP) (Function.extend (emb hts.le) A 0) ε ∧
      invMod (emb hts.le '' S.KP) (Function.extend (emb hts.le) A 0) ε ≤
        ENNReal.ofReal (C' * Real.log (1 / ε) ^ (-(S.s - t))) := by
  obtain ⟨qp, qm, e1, e2, b, C, hb, hC, e3⟩ := examples_KP h0 hn hM
  obtain ⟨ct, hct, e4⟩ := e2 t ht
  have hinj := emb_inj hts.le ht
  refine cor_mod_cond _ _ (p := S.s - t) (Cu := Cu) (cl := ct) (Cl := CA * C) (b := b) (by linarith) hCu hct hb ?_
    (fun N => emb hts.le (qp N)) (fun N => emb hts.le (qm N))
    (fun N => ⟨mem_image_of_mem _ (e1 N).1, mem_image_of_mem _ (e1 N).2⟩) (fun N hN => ?_) (fun N => ?_)
  · rintro _ ⟨q1, -, rfl⟩ _ ⟨q2, -, rfl⟩
    rw [hinj.extend_apply, hinj.extend_apply, emb_sub]
    exact ⟨fun h => by rw [(hU q1 q2).1 h], (hU q1 q2).2⟩
  · rw [emb_sub]; exact e4 N hN
  · rw [hinj.extend_apply, hinj.extend_apply, mul_assoc]
    exact hAW _ _ _ (by positivity) (e3 N)

/-- **cor:mod**: holds for both data maps. -/
theorem cor_mod_full (X : S.ExtR) (hσ : SurfDens σ) {U : Set (S.Γ × S.Γ)} (hU : MeasurableSet U)
    (hUX : U ⊆ OffDiag S.Γ) (hUpos : 0 < (σ.prod σ) U) [IsFiniteMeasure ((σ.prod σ).restrict U)]
    (h0 : (0 : E3) ∈ interior S.K) {n : ℕ} (hn : S.s = n) (hM : 0 < S.M) {t : ℝ} (ht : 0 ≤ t) (hts : t < S.s) :
    (∃ c' C' ε0 : ℝ, 0 < c' ∧ 0 < ε0 ∧ ε0 < 1 ∧ ∀ ε, 0 < ε → ε < ε0 →
      ENNReal.ofReal (c' * Real.log (1 / ε) ^ (-(S.s - t))) ≤
        invMod (emb hts.le '' S.KP) (Function.extend (emb hts.le) (S.dataM ((σ.prod σ).restrict U)) 0) ε ∧
      invMod (emb hts.le '' S.KP) (Function.extend (emb hts.le) (S.dataM ((σ.prod σ).restrict U)) 0) ε ≤
        ENNReal.ofReal (C' * Real.log (1 / ε) ^ (-(S.s - t)))) ∧
    ∃ c' C' ε0 : ℝ, 0 < c' ∧ 0 < ε0 ∧ ε0 < 1 ∧ ∀ ε, 0 < ε → ε < ε0 →
      ENNReal.ofReal (c' * Real.log (1 / ε) ^ (-(S.s - t))) ≤
        invMod (emb hts.le '' S.KP) (Function.extend (emb hts.le) (S.dataC ((σ.prod σ).restrict U)) 0) ε ∧
      invMod (emb hts.le '' S.KP) (Function.extend (emb hts.le) (S.dataC ((σ.prod σ).restrict U)) 0) ε ≤
        ENNReal.ofReal (C' * Real.log (1 / ε) ^ (-(S.s - t))) := by
  obtain ⟨Ct, hCt, hup⟩ := th_upper_full X hσ hU hUX hUpos ht hts
  set μ := (σ.prod σ).restrict U
  obtain ⟨CA, hCA, hA⟩ := data_le (S := S) μ
  have hdel : ∀ q1 q2, S.del σ U q1 q2 = ‖S.dataM μ q1 - S.dataM μ q2‖ := fun q1 q2 => (dataM_sub μ q1 q2).symm
  simp_rw [hdel] at hup
  refine ⟨mod_one h0 hn hM ht hts _ hCA hCt.le (fun q1 q2 F hF h => (hA q1 q2).1.trans ((hA q1 q2).2 F hF h)) hup,
    mod_one h0 hn hM ht hts _ hCA hCt.le (fun q1 q2 F hF h => (hA q1 q2).2 F hF h) fun q1 q2 => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (hup q1 q2).1 (le_antisymm ((hA q1 q2).1.trans h.le) (norm_nonneg _))
  · rcases (norm_nonneg (S.dataM μ q1 - S.dataM μ q2)).eq_or_lt with h1 | h1
    · have h2 := (hup q1 q2).1 h1.symm
      rw [h2, sub_self, norm_zero] at h; exact absurd h (lt_irrefl _)
    · refine ((hup q1 q2).2 h1).trans (mul_le_mul_of_nonneg_left ?_ hCt.le)
      have h3 : ‖S.dataC μ q1 - S.dataC μ q2‖⁻¹ ≤ ‖S.dataM μ q1 - S.dataM μ q2‖⁻¹ := inv_anti₀ h1 (hA q1 q2).1
      have h4 := inv_pos.mpr h
      exact Real.rpow_le_rpow_of_nonpos (Real.log_pos (by linarith))
        (Real.log_le_log (by linarith) (by linarith)) (by linarith)

/-- The order of the optimal error from `½ω(2ε) ≤ ℜ(ε) ≤ ω(2ε)` and cor:mod. -/
theorem order_of_mod {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {K : Set H} {A : H → Y} {p : ℝ} (hp : 0 < p)
    (hmm : ∀ ε, invMod K A (2 * ε) / 2 ≤ minimaxRisk K A ε ∧ minimaxRisk K A ε ≤ invMod K A (2 * ε))
    (h : ∃ c' C' ε0 : ℝ, 0 < c' ∧ 0 < ε0 ∧ ε0 < 1 ∧ ∀ ε, 0 < ε → ε < ε0 →
      ENNReal.ofReal (c' * Real.log (1 / ε) ^ (-p)) ≤ invMod K A ε ∧
      invMod K A ε ≤ ENNReal.ofReal (C' * Real.log (1 / ε) ^ (-p))) :
    ∃ c' C' ε0 : ℝ, 0 < c' ∧ 0 < ε0 ∧ ε0 < 1 ∧ ∀ ε, 0 < ε → ε < ε0 →
      ENNReal.ofReal (c' * Real.log (1 / ε) ^ (-p)) ≤ minimaxRisk K A ε ∧
      minimaxRisk K A ε ≤ ENNReal.ofReal (C' * Real.log (1 / ε) ^ (-p)) := by
  obtain ⟨c, C, ε0, hc, hε0, hε1, h⟩ := h
  refine ⟨c / 2, max C 0 * 2 ^ p, min (ε0 / 2) (1 / 4), by positivity, lt_min (by positivity) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), fun ε hε hεlt => ?_⟩
  have h1 : 2 * ε < ε0 := by linarith [hεlt.trans_le (min_le_left _ _)]
  have h2 : ε < 1 / 4 := hεlt.trans_le (min_le_right _ _)
  obtain ⟨a1, a2⟩ := h (2 * ε) (by linarith) h1
  obtain ⟨b1, b2⟩ := hmm ε
  set L := Real.log (1 / ε)
  set L2 := Real.log (1 / (2 * ε))
  have e1 : L2 = L - Real.log 2 := by
    simp only [L, L2]
    rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_mul (by norm_num) hε.ne']; ring
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL4 : 2 * Real.log 2 ≤ L := by
    have : 2 * Real.log 2 = Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    rw [this]
    refine Real.log_le_log (by norm_num) ?_
    rw [le_div_iff₀ hε]; linarith
  have hL2 : 0 < L2 := by rw [e1]; linarith
  have hLp : 0 < L := by linarith
  constructor
  · refine le_trans ?_ b1
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    refine le_trans ?_ a1
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : L ^ (-p) ≤ L2 ^ (-p) := Real.rpow_le_rpow_of_nonpos hL2 (by rw [e1]; linarith) (by linarith)
    nlinarith
  · refine b2.trans (a2.trans (ENNReal.ofReal_le_ofReal ?_))
    have h3 : L2 ^ (-p) ≤ (L / 2) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [e1]; linarith) (by linarith)
    have h4 : (L / 2) ^ (-p) = 2 ^ p * L ^ (-p) := by
      rw [Real.div_rpow hLp.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    have h5 : 0 ≤ L2 ^ (-p) := (Real.rpow_pos_of_pos hL2 _).le
    calc C * L2 ^ (-p) ≤ max C 0 * L2 ^ (-p) := mul_le_mul_of_nonneg_right (le_max_left _ _) h5
      _ ≤ max C 0 * (2 ^ p * L ^ (-p)) := mul_le_mul_of_nonneg_left (h3.trans h4.le) (le_max_right _ _)
      _ = _ := by ring

/-- **cor:minimax** (the paper's class `𝒦`, parameter space `H^t`): the inequality and the order in the last
sentence. -/
theorem cor_minimax_order (X : S.ExtR) (hσ : SurfDens σ) {U : Set (S.Γ × S.Γ)} (hU : MeasurableSet U)
    (hUX : U ⊆ OffDiag S.Γ) (hUpos : 0 < (σ.prod σ) U) [IsFiniteMeasure ((σ.prod σ).restrict U)]
    (h0 : (0 : E3) ∈ interior S.K) {n : ℕ} (hn : S.s = n) (hM : 0 < S.M) {t : ℝ} (ht : 0 ≤ t) (hts : t < S.s) :
    (∃ c' C' ε0 : ℝ, 0 < c' ∧ 0 < ε0 ∧ ε0 < 1 ∧ ∀ ε, 0 < ε → ε < ε0 →
      ENNReal.ofReal (c' * Real.log (1 / ε) ^ (-(S.s - t))) ≤
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (S.dataM ((σ.prod σ).restrict U)) 0) ε ∧
      minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (S.dataM ((σ.prod σ).restrict U)) 0) ε ≤
        ENNReal.ofReal (C' * Real.log (1 / ε) ^ (-(S.s - t)))) ∧
    ∃ c' C' ε0 : ℝ, 0 < c' ∧ 0 < ε0 ∧ ε0 < 1 ∧ ∀ ε, 0 < ε → ε < ε0 →
      ENNReal.ofReal (c' * Real.log (1 / ε) ^ (-(S.s - t))) ≤
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (S.dataC ((σ.prod σ).restrict U)) 0) ε ∧
      minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (S.dataC ((σ.prod σ).restrict U)) 0) ε ≤
        ENNReal.ofReal (C' * Real.log (1 / ε) ^ (-(S.s - t))) := by
  obtain ⟨m1, m2⟩ := cor_mod_full X hσ hU hUX hUpos h0 hn hM ht hts
  haveI : CompactSpace S.KK := isCompact_iff_compactSpace.mp (KsetR_compact S.hK S.hs)
  obtain ⟨qp, _, e1, _⟩ := examples_KP h0 hn hM
  have hinj := emb_inj (S := S) hts.le ht
  have key : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : S.KK → Y), Continuous A → ∀ ε,
      invMod (emb hts.le '' S.KP) (Function.extend (emb hts.le) A 0) (2 * ε) / 2 ≤
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) A 0) ε ∧
      minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) A 0) ε ≤
        invMod (emb hts.le '' S.KP) (Function.extend (emb hts.le) A 0) (2 * ε) := by
    intro Y _ _ A hA ε
    refine cor_minimax_cond _ _ ε fun y => ?_
    obtain ⟨p, hpK, hp⟩ := S.KP_closed.isCompact.exists_isMinOn ⟨qp 0, (e1 0).1⟩
      ((hA.sub continuous_const).norm.continuousOn (s := S.KP) : ContinuousOn (fun p => ‖A p - y‖) S.KP)
    refine ⟨emb hts.le p, mem_image_of_mem _ hpK, ?_⟩
    rintro _ ⟨p', hp', rfl⟩
    rw [hinj.extend_apply, hinj.extend_apply]
    exact hp hp'
  exact ⟨order_of_mod (by linarith) (key _ (S.dataM_cont _)) m1, order_of_mod (by linarith) (key _ (S.dataC_cont _)) m2⟩

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.KP_closed
#print axioms PaperVerify.IM8.Setup.examples_KP
#print axioms PaperVerify.IM8.Setup.cor_mod_full
#print axioms PaperVerify.IM8.Setup.cor_minimax_order
