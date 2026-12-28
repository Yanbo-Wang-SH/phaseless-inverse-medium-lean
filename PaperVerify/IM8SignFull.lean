import PaperVerify.IM8Flux
import PaperVerify.IM8Chain

/-!
# lem:sign, with `W_q` defined by (eq:vol)

* `ext_zero`: `G = Φ(·,y) + W_q(·,y)` zero outside a large ball ⇒ zero on every unbounded connected open set `Ω`
  that does not meet `D̄` and does not contain `y` (one-variable analytic continuation along segments);
* `b_pos`: `y ∈ ∂Ω ∖ D̄` ⇒ `k/(4π) + Im W_q(y,y) > 0` (contradiction with the pole);
* **`lem_sign_full`**: lem:sign on a real-valued `𝒦`, **with no unproved hypotheses**.
`Ω` is the `Ω_ext` of the paper, and `Γ ⊆ Ω̄_ext`.
-/

open MeasureTheory Metric Set Filter
open PaperVerify.PDE
open scoped Real RealInnerProductSpace ComplexConjugate BoundedContinuousFunction Topology

namespace PaperVerify.IM8

theorem embC_line (a v : E3) (t : ℝ) : embC (a + t • v) = embC a + (t : ℂ) • embC v := by
  funext i; simp [embC]

theorem embC_dist (a p : E3) : dist (embC a) (embC p) ≤ ‖a - p‖ := by
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  show ‖((EuclideanSpace.proj i a : ℝ) : ℂ) - ((EuclideanSpace.proj i p : ℝ) : ℂ)‖ ≤ _
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact coord_le a p i

/-- A holomorphic function on a complex ball that vanishes at the real points near one point vanishes at all
real points of the ball. -/
theorem line_ext {H : (Fin 3 → ℂ) → ℂ} {p : E3} {ρ : ℝ} (hH : DifferentiableOn ℂ H (ball (embC p) ρ))
    {a x : E3} (ha : ‖a - p‖ < ρ) (hx : ‖x - p‖ < ρ) (h0 : ∀ᶠ z in 𝓝 a, H (embC z) = 0) :
    H (embC x) = 0 := by
  set L : ℂ → (Fin 3 → ℂ) := fun t => embC a + t • embC (x - a)
  have hLd : Differentiable ℂ L := (differentiable_const _).add (differentiable_id.smul_const _)
  set S : Set ℂ := L ⁻¹' ball (embC p) ρ
  have hSo : IsOpen S := isOpen_ball.preimage hLd.continuous
  have hSc : Convex ℝ S := by
    intro s hs t ht α β hα hβ hαβ
    have e : L (α • s + β • t) = α • L s + β • L t := by
      funext i
      simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
      have h1 : (α : ℂ) + (β : ℂ) = 1 := by exact_mod_cast hαβ
      linear_combination (-(embC a i)) * h1
    show L (α • s + β • t) ∈ ball (embC p) ρ
    rw [e]
    exact convex_ball (embC p) ρ hs ht hα hβ hαβ
  have hL : ∀ t : ℝ, L t = embC (a + t • (x - a)) := fun t => (embC_line a (x - a) t).symm
  have m0 : (0 : ℂ) ∈ S := by
    show L 0 ∈ ball (embC p) ρ
    have : L 0 = embC a := by simp [L]
    rw [this]; exact mem_ball.mpr ((embC_dist a p).trans_lt ha)
  have m1 : (1 : ℂ) ∈ S := by
    show L 1 ∈ ball (embC p) ρ
    have : L 1 = embC x := by have := hL 1; simpa using this
    rw [this]; exact mem_ball.mpr ((embC_dist x p).trans_lt hx)
  have han : AnalyticOnNhd ℂ (fun t => H (L t)) S :=
    (hH.comp hLd.differentiableOn fun t ht => ht).analyticOnNhd hSo
  have hc : Tendsto (fun t : ℝ => a + t • (x - a)) (𝓝 0) (𝓝 a) := by
    have : Continuous fun t : ℝ => a + t • (x - a) := by fun_prop
    have h := this.tendsto 0
    simpa using h
  have hev : ∀ᶠ t : ℝ in 𝓝 0, H (L t) = 0 := (hc.eventually h0).mono fun t ht => by rw [hL]; exact ht
  have hfr : ∃ᶠ t in 𝓝[≠] (0 : ℂ), H (L t) = 0 := by
    have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h := Complex.continuous_ofReal.tendsto (0 : ℝ)
        rw [Complex.ofReal_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        show (t : ℂ) ≠ 0
        exact_mod_cast ht
    exact ht.frequently (hev.filter_mono nhdsWithin_le_nhds).frequently
  have h := han.eqOn_zero_of_preconnected_of_frequently_eq_zero hSc.isPreconnected m0 hfr m1
  have h1 : L 1 = embC x := by have := hL 1; simpa using this
  have h2 : H (L 1) = 0 := h
  rwa [h1] at h2

theorem csq_embC2 (x z : E3) : csq (embC x) (embC z) = ((‖x - z‖ ^ 2 : ℝ) : ℂ) := by
  rw [norm_R3, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  unfold csq embC; push_cast; rfl

theorem slice_diff {F : (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ} {E S : Set (Fin 3 → ℂ)}
    (h : DifferentiableOn ℂ (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => F p.1 p.2) (E ×ˢ E))
    {b : Fin 3 → ℂ} (hb : b ∈ E) (hS : S ⊆ E) : DifferentiableOn ℂ (fun ξ => F ξ b) S := by
  have h1 : DifferentiableOn ℂ (fun ξ : Fin 3 → ℂ => (ξ, b)) S :=
    (differentiable_id.prodMk (differentiable_const _)).differentiableOn
  exact h.comp h1 fun ξ hξ => ⟨hS hξ, hb⟩

theorem embC_cont : Continuous embC := by unfold embC; fun_prop

/-- Uniform convergence in `q` and continuity in the endpoints ⇒ joint continuity of the diagonal values. -/
theorem diag_cont {P : Type*} [TopologicalSpace P] {𝒦 : Set P} {Γ : Set E3} {E : Set (Fin 3 → ℂ)}
    (hE : ∀ y ∈ Γ, embC y ∈ E) {F : P → (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ}
    (h1 : ∀ q ∈ 𝒦, DifferentiableOn ℂ (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => F q p.1 p.2) (E ×ˢ E))
    (h2 : ∀ q0 : 𝒦, ∀ ε > 0, ∀ᶠ q in 𝓝 q0, ∀ x ∈ E, ∀ y ∈ E, ‖F q.1 x y - F q0.1 x y‖ ≤ ε) :
    ContinuousOn (fun p : P × E3 => F p.1 (embC p.2) (embC p.2)) (𝒦 ×ˢ Γ) := by
  rintro ⟨q0, y0⟩ ⟨hq0, hy0⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have c1 : ContinuousWithinAt (fun y => F q0 (embC y) (embC y)) Γ y0 := by
    have c2 : ContinuousWithinAt (fun y => (embC y, embC y)) Γ y0 :=
      (embC_cont.prodMk embC_cont).continuousWithinAt
    exact ((h1 q0 hq0).continuousOn _ ⟨hE y0 hy0, hE y0 hy0⟩).comp c2 fun y hy => ⟨hE y hy, hE y hy⟩
  have e1 := (Metric.tendsto_nhds.mp c1) (ε / 2) (half_pos hε)
  have e2 : ∀ᶠ q in 𝓝[𝒦] q0, ∀ y ∈ Γ,
      ‖F q (embC y) (embC y) - F q0 (embC y) (embC y)‖ ≤ ε / 4 := by
    have h := h2 ⟨q0, hq0⟩ (ε / 4) (by positivity)
    rw [nhds_subtype_eq_comap, eventually_comap] at h
    rw [eventually_nhdsWithin_iff]
    filter_upwards [h] with q hq hqK y hy
    exact hq ⟨q, hqK⟩ rfl _ (hE y hy) _ (hE y hy)
  rw [nhdsWithin_prod_eq]
  filter_upwards [e2.prod_mk e1, prod_mem_prod (self_mem_nhdsWithin (a := q0) (s := 𝒦))
    (self_mem_nhdsWithin (a := y0) (s := Γ))] with p h hp
  have h3 := h.1 p.2 hp.2
  have h4 := h.2
  show dist (F p.1 (embC p.2) (embC p.2)) (F q0 (embC y0) (embC y0)) < ε
  refine (dist_triangle _ (F q0 (embC p.2) (embC p.2)) _).trans_lt ?_
  rw [dist_eq_norm]
  linarith

/-- Local holomorphy and boundedness for a single `q`. -/
theorem Wq_local {k : ℝ} (hk : 0 < k) {D : Set E3} (hDm : MeasurableSet D) {R : ℝ}
    (hD : D ⊆ ball 0 R) {K : Set E3} (hK : IsCompact K) {s M : ℝ} (hs : 2 ≤ s) {p y : E3}
    (hp : p ∉ closure D) (hy : y ∉ closure D) :
    ∃ η > 0, ∃ Λ : ℝ, ∀ q ∈ KsetR K s M,
      DifferentiableOn ℂ (fun ξ => Wq k hDm hD q ξ (embC y)) (ball (embC p) η) ∧
      ∀ ξ ∈ ball (embC p) η, ‖Wq k hDm hD q ξ (embC y)‖ ≤ Λ := by
  have hsep : ∀ e : E3, e ∉ closure D → ∃ d > 0, ∀ x ∈ D, d ≤ ‖e - x‖ := by
    intro e he
    obtain ⟨d, hd, h⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds he)
    refine ⟨d, hd, fun x hx => ?_⟩
    by_contra hc
    refine h (?_ : x ∈ ball e d) (subset_closure hx)
    rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact not_le.mp hc
  obtain ⟨d1, hd1, h1⟩ := hsep p hp
  obtain ⟨d2, hd2, h2⟩ := hsep y hy
  set CD := ‖p‖ + ‖y‖ + |R|
  obtain ⟨η, hη, hsm⟩ := exists_eta (d0 := min d1 d2) (CD := CD) (lt_min hd1 hd2) (by positivity)
  have hdist : ∀ e ∈ ({p, y} : Set E3), ∀ x ∈ D, min d1 d2 ≤ ‖e - x‖ ∧ ‖e - x‖ ≤ CD := by
    intro e he x hx
    have hxR := (mem_ball_zero_iff.mp (hD hx)).le.trans (le_abs_self R)
    have h3 := norm_sub_le e x
    rcases he with rfl | he
    · exact ⟨(min_le_left _ _).trans (h1 x hx), by linarith [norm_nonneg y]⟩
    · rw [mem_singleton_iff] at he; subst he
      exact ⟨(min_le_right _ _).trans (h2 x hx), by linarith [norm_nonneg p]⟩
  obtain ⟨Λ, a1, a2, -, -⟩ := lem_analytic_full (M := M) hk hDm hD (lt_min hd1 hd2) hη hdist hsm hK hs
  have mp : ∀ ξ ∈ ball (embC p) η, ξ ∈ Eeta {p, y} η := fun ξ hξ =>
    mem_iUnion₂.mpr ⟨p, by simp, hξ⟩
  have my : embC y ∈ Eeta {p, y} η := mem_iUnion₂.mpr ⟨y, by simp, mem_ball_self hη⟩
  refine ⟨η, hη, Λ, fun q hq => ⟨?_, fun ξ hξ => a2 q hq ξ (mp ξ hξ) _ my⟩⟩
  exact slice_diff (F := Wq k hDm hD q) (a1 q hq) my mp

/-- **Analytic continuation**. -/
theorem ext_zero {k : ℝ} (hk : 0 < k) {D : Set E3} (hDm : MeasurableSet D) {R : ℝ}
    (hD : D ⊆ ball 0 R) {K : Set E3} (hK : IsCompact K) {s M : ℝ} (hs : 2 ≤ s) {q : E3 →ᵇ ℂ}
    (hq : q ∈ KsetR K s M) {y : E3} (hy : y ∉ closure D) {Ω : Set E3}
    (hΩc : IsPreconnected Ω) (hΩD : Disjoint Ω (closure D)) (hyΩ : y ∉ Ω)
    (hΩu : ∀ r : ℝ, ∃ x ∈ Ω, r < ‖x‖) {R1 : ℝ}
    (hout : ∀ x : E3, R1 < ‖x‖ → PhiK k (x, y) + Wq k hDm hD q (embC x) (embC y) = 0) :
    ∀ x ∈ Ω, PhiK k (x, y) + Wq k hDm hD q (embC x) (embC y) = 0 := by
  set H : (Fin 3 → ℂ) → ℂ := fun ξ => Phic k ξ (embC y) + Wq k hDm hD q ξ (embC y)
  have hHr : ∀ x : E3, H (embC x) = PhiK k (x, y) + Wq k hDm hD q (embC x) (embC y) := fun x => by
    simp only [H, Phic_embC]
  set Z : Set E3 := {x | ∀ᶠ z in 𝓝 x, H (embC z) = 0}
  have hZo : IsOpen Z := isOpen_setOf_eventually_nhds
  have hloc : ∀ p ∈ Ω, ∃ ρ > 0, DifferentiableOn ℂ H (ball (embC p) ρ) := by
    intro p hp
    obtain ⟨η, hη, Λ, h1⟩ := Wq_local (M := M) hk hDm hD hK hs (hΩD.notMem_of_mem_left hp) hy
    have hpy : p ≠ y := fun h => hyΩ (h ▸ hp)
    have hpos : 0 < (csq (embC p) (embC y)).re := by
      rw [csq_embC2, Complex.ofReal_re]
      have := norm_pos_iff.mpr (sub_ne_zero.mpr hpy); positivity
    have hcont : Continuous fun ξ => (csq ξ (embC y)).re := by
      unfold csq; fun_prop
    have hO : IsOpen {ξ : Fin 3 → ℂ | 0 < (csq ξ (embC y)).re} := isOpen_lt continuous_const hcont
    obtain ⟨ρ, hρ, h2⟩ := Metric.isOpen_iff.mp hO (embC p) hpos
    refine ⟨min η ρ, lt_min hη hρ, DifferentiableOn.add ?_ ?_⟩
    · intro ξ hξ
      exact (differentiableAt_Phic k (h2 (ball_subset_ball (min_le_right _ _) hξ))).differentiableWithinAt
    · exact (h1 q hq).1.mono (ball_subset_ball (min_le_left _ _))
  have hstep : ∀ p ∈ Ω, p ∈ closure Z → p ∈ Z := by
    intro p hp hpc
    obtain ⟨ρ, hρ, hd⟩ := hloc p hp
    obtain ⟨a, haZ, ha⟩ := Metric.mem_closure_iff.mp hpc ρ hρ
    rw [dist_comm, dist_eq_norm] at ha
    show ∀ᶠ z in 𝓝 p, H (embC z) = 0
    filter_upwards [ball_mem_nhds p hρ] with x hx
    rw [mem_ball, dist_eq_norm] at hx
    exact line_ext hd ha hx haZ
  have hsub : Ω ⊆ Z := by
    obtain ⟨x0, hx0, hr0⟩ := hΩu R1
    have hx0Z : x0 ∈ Z := by
      show ∀ᶠ z in 𝓝 x0, H (embC z) = 0
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hr0] with z hz
      rw [hHr]; exact hout z hz
    exact hΩc.subset_of_closure_inter_subset hZo ⟨x0, hx0, hx0Z⟩ fun p hp => hstep p hp.2 hp.1
  intro x hx
  rw [← hHr]
  exact (hsub hx : ∀ᶠ z in 𝓝 x, H (embC z) = 0).self_of_nhds

theorem norm_PhiK_eq (k : ℝ) (x y : E3) : ‖PhiK k (x, y)‖ = (4 * π * ‖x - y‖)⁻¹ := by
  rw [PhiK_eq_Phi, norm_Phi]

/-- **The right-hand side of (eq:flux) is positive**. -/
theorem b_pos {k : ℝ} (hk : 0 < k) {D : Set E3} (hDm : MeasurableSet D) {R : ℝ}
    (hD : D ⊆ ball 0 R) {K : Set E3} (hK : IsCompact K) (hKD : K ⊆ D) {s M : ℝ} (hs : 2 ≤ s)
    {q : E3 →ᵇ ℂ} (hq : q ∈ KsetR K s M) {y : E3} (hy : y ∉ closure D) {Ω : Set E3}
    (hΩc : IsPreconnected Ω) (hΩD : Disjoint Ω (closure D)) (hyΩ : y ∉ Ω) (hyc : y ∈ closure Ω)
    (hΩu : ∀ r : ℝ, ∃ x ∈ Ω, r < ‖x‖) :
    0 < k / (4 * π) + (Wq k hDm hD q (embC y) (embC y)).im := by
  have hqD : ∀ x, x ∉ D → q x = 0 := fun x hx => hq.1.1 x fun h => hx (hKD h)
  obtain ⟨d, hd, hdy⟩ : ∃ d > 0, ∀ x ∈ D, d ≤ ‖y - x‖ := by
    obtain ⟨d, hd, h⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hy)
    refine ⟨d, hd, fun x hx => ?_⟩
    by_contra hc
    refine h (?_ : x ∈ ball y d) (subset_closure hx)
    rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact not_le.mp hc
  -- field and source
  have key : ∀ d' : ℝ, 0 < d' → d' ≤ d → ∃ g w : E3 → ℂ, MemLp g 2 ∧
      (∀ z, z ∉ D → g z = 0) ∧ (∀ᵐ x, g x = q x * (PhiK k (x, y) + w x)) ∧
      (∀ x, w x = ∫ z, PhiK k (x, z) * g z) ∧
      ∀ x : E3, (∀ z ∈ D, d' ≤ ‖x - z‖) → w x = Wq k hDm hD q (embC x) (embC y) := by
    intro d' hd' hle
    obtain ⟨w, ⟨g, hg, -, hgq, hw⟩, hW⟩ :=
      scattered_exists hk hDm hD hq.2 hqD hd' (y := y) fun x hx => hle.trans (hdy x hx)
    have hae : D.indicator g =ᵐ[volume] g := by
      filter_upwards [hgq] with x hx
      by_cases hxD : x ∈ D
      · rw [indicator_of_mem hxD]
      · rw [indicator_of_notMem hxD, hx, hqD x hxD, zero_mul]
    refine ⟨D.indicator g, w, hg.ae_eq hae.symm, fun z hz => indicator_of_notMem hz _, ?_, ?_, hW⟩
    · filter_upwards [hgq, hae] with x h1 h2
      rw [h2, h1]
    · intro x; rw [hw]
      refine integral_congr_ae ?_
      filter_upwards [hae] with z hz
      rw [hz]
  obtain ⟨g, w, hg, hgs, hgq, hw, hW⟩ := key (min d 1) (lt_min hd one_pos) (min_le_left _ _)
  have hgR : ∀ S, R ≤ S → ∀ z, z ∉ ball (0 : E3) S → g z = 0 := fun S hS z hz =>
    hgs z fun h => hz (ball_subset_ball hS (hD h))
  have hdg : ∀ x, g x ≠ 0 → min d 1 ≤ ‖y - x‖ := fun x hx =>
    (min_le_left _ _).trans (hdy x (by by_contra h; exact hx (hgs x h)))
  have hflux := flux_id hk hq.2 hg (hgR R le_rfl) hgq hw (lt_min hd one_pos) hdg
  rw [← hW y fun z hz => (min_le_left _ _).trans (hdy z hz), hflux]
  have hgi := g_int hg (hgR R le_rfl)
  have hcont : Continuous fun η : S2 => ‖pwb k η y + farG k g η‖ ^ 2 :=
    ((pwb_cont k continuous_subtype_val continuous_const).add (farG_cont hgi)).norm.pow 2
  have hnn : 0 ≤ ∫ η : S2, ‖pwb k η y + farG k g η‖ ^ 2 ∂sigma2 := integral_nonneg fun _ => sq_nonneg _
  refine mul_pos (by positivity) (hnn.lt_of_ne fun h0 => ?_)
  -- the far field is zero
  haveI : Measure.IsOpenPosMeasure sigma2 := by unfold sigma2; infer_instance
  have h5 := (integral_eq_zero_iff_of_nonneg (fun η => sq_nonneg _) (integrable_S2c hcont)).mp h0.symm
  have h6 := (Continuous.ae_eq_iff_eq sigma2 hcont continuous_const).mp h5
  have hfar : ∀ η : S2, pwb k η y + farG k g η = 0 := fun η => by
    have h7 : ‖pwb k η y + farG k g η‖ ^ 2 = 0 := congrFun h6 η
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h7)
  set S := max R ‖y‖
  have hout : ∀ x : E3, S + 1 < ‖x‖ → PhiK k (x, y) + Wq k hDm hD q (embC x) (embC y) = 0 := by
    intro x hx
    rw [← hW x fun z hz => ?_]
    · exact rellich_src hk hg (hgR S (le_max_left _ _)) hw (le_max_right _ _) hfar (by linarith)
    · have h1 := mem_ball_zero_iff.mp (hD hz)
      have h2 := norm_sub_norm_le x z
      have h3 : R ≤ S := le_max_left _ _
      exact (min_le_right _ _).trans (by linarith)
  have hz := ext_zero hk hDm hD hK hs hq hy hΩc hΩD hyΩ hΩu hout
  -- the pole
  obtain ⟨η, hη, Λ, hL⟩ := Wq_local (M := M) hk hDm hD hK hs hy hy
  have hL2 := (hL q hq).2
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hL2 _ (mem_ball_self hη))
  set τ := min η (4 * π * (Λ + 1))⁻¹
  have hτ : 0 < τ := lt_min hη (by positivity)
  obtain ⟨x, hxΩ, hxd⟩ := Metric.mem_closure_iff.mp hyc τ hτ
  rw [dist_comm, dist_eq_norm] at hxd
  have hxy : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hyΩ (h ▸ hxΩ))
  have h1 := hL2 (embC x) (mem_ball.mpr ((embC_dist x y).trans_lt (hxd.trans_le (min_le_left _ _))))
  have h2 : ‖PhiK k (x, y)‖ ≤ Λ := by
    rw [eq_neg_of_add_eq_zero_left (hz x hxΩ), norm_neg]; exact h1
  rw [norm_PhiK_eq] at h2
  have h3 : ‖x - y‖ < (4 * π * (Λ + 1))⁻¹ := hxd.trans_le (min_le_right _ _)
  have hpi := Real.pi_pos
  have h4 : 4 * π * ‖x - y‖ < (Λ + 1)⁻¹ := by
    calc 4 * π * ‖x - y‖ < 4 * π * (4 * π * (Λ + 1))⁻¹ := by gcongr
      _ = (Λ + 1)⁻¹ := by field_simp
  have h5 : Λ + 1 < (4 * π * ‖x - y‖)⁻¹ := by
    rw [lt_inv_comm₀ (by positivity) (by positivity)]; exact h4
  linarith

/-- **lem:sign (`W_q` defined by (eq:vol), no unproved hypotheses)**. -/
theorem lem_sign_full {k : ℝ} (hk : 0 < k) {D : Set E3} (hDm : MeasurableSet D) {R : ℝ}
    (hD : D ⊆ ball 0 R) {K : Set E3} (hK : IsCompact K) (hKD : K ⊆ D) {s M : ℝ} (hs : 2 ≤ s)
    {Γ Ω : Set E3} (hΓ : IsCompact Γ) (hΓD : Disjoint Γ (closure D))
    (hΩc : IsPreconnected Ω) (hΩD : Disjoint Ω (closure D)) (hΓΩ : Disjoint Γ Ω)
    (hΓc : Γ ⊆ closure Ω) (hΩu : ∀ r : ℝ, ∃ x ∈ Ω, r < ‖x‖) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ q ∈ KsetR K s M, ∀ y ∈ Γ,
      c₀ ≤ k / (4 * π) + (Wq k hDm hD q (embC y) (embC y)).im := by
  rcases Γ.eq_empty_or_nonempty with he | hne
  · subst he; exact ⟨1, one_pos, fun _ _ y hy => absurd hy (notMem_empty y)⟩
  rcases (KsetR K s M).eq_empty_or_nonempty with he | hne'
  · exact ⟨1, one_pos, fun q hq => absurd (he ▸ hq) (notMem_empty q)⟩
  -- uniform distance
  obtain ⟨d, hd, hdd⟩ : ∃ d > 0, ∀ e ∈ Γ, ∀ x ∈ D, d ≤ ‖e - x‖ := by
    obtain ⟨d, hd, h⟩ := hΓD.exists_thickenings hΓ isClosed_closure
    refine ⟨d, hd, fun e he x hx => ?_⟩
    by_contra hc
    refine Set.disjoint_left.mp h (?_ : x ∈ thickening d Γ)
      (self_subset_thickening hd _ (subset_closure hx))
    exact mem_thickening_iff.mpr ⟨e, he, by rw [dist_comm, dist_eq_norm]; exact not_le.mp hc⟩
  obtain ⟨B, hB⟩ := hΓ.isBounded.exists_norm_le
  obtain ⟨η, hη, hsm⟩ := exists_eta (d0 := d) (CD := |B| + |R|) hd (by positivity)
  have hdist : ∀ e ∈ Γ, ∀ x ∈ D, d ≤ ‖e - x‖ ∧ ‖e - x‖ ≤ |B| + |R| := fun e he x hx => by
    refine ⟨hdd e he x hx, (norm_sub_le e x).trans (add_le_add ((hB e he).trans (le_abs_self B)) ?_)⟩
    exact (mem_ball_zero_iff.mp (hD hx)).le.trans (le_abs_self R)
  obtain ⟨Λ, a1, -, -, a4⟩ := lem_analytic_full (M := M) hk hDm hD hd hη hdist hsm hK hs
  have hmem : ∀ y ∈ Γ, embC y ∈ Eeta Γ η := fun y hy => mem_iUnion₂.mpr ⟨y, hy, mem_ball_self hη⟩
  have hf : ContinuousOn (fun p : (E3 →ᵇ ℂ) × E3 => Wq k hDm hD p.1 (embC p.2) (embC p.2))
      (KsetR K s M ×ˢ Γ) := diag_cont (F := fun q => Wq k hDm hD q) hmem a1 a4
  obtain ⟨c0, hc0, h⟩ := uniform_pos ((KsetR_compact hK hs).prod hΓ) (hne'.prod hne)
    (b := fun p => k / (4 * π) + (Wq k hDm hD p.1 (embC p.2) (embC p.2)).im)
    (continuousOn_const.add (Complex.continuous_im.comp_continuousOn hf))
    (fun p hp => b_pos hk hDm hD hK hKD hs hp.1 (hΓD.notMem_of_mem_left hp.2) hΩc hΩD
      (hΓΩ.notMem_of_mem_left hp.2) (hΓc hp.2) hΩu)
  exact ⟨c0, hc0, fun q hq y hy => h (q, y) ⟨hq, hy⟩⟩

end PaperVerify.IM8

#print axioms PaperVerify.IM8.b_pos
#print axioms PaperVerify.IM8.lem_sign_full
