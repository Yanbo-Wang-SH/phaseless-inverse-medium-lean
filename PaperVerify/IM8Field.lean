import PaperVerify.IM8SurfDens
import PaperVerify.IM8SignFull
import PaperVerify.IM8ConjExt

/-!
# Holomorphic fields on coordinate squares

* `good_on_open`: the version of `IM8PatchGlobal.good_compact` for open sets (`O` open and connected, `E ⊆ O`
  compact);
* `psi c₁ c₂ : ℝ⁴ → Γ×Γ`; `psi_image`, `psi_cont`;
* `W_pull`: `z ↦ W_q(χ₁(z₀,z₁), χ₂(z₂,z₃))` is holomorphic and uniformly bounded on a common complex square;
* `Phi_pull`: the same for the free kernel when the two centres are different;
* `sharp4`: conjugate reflection `f^#(z) = conj f(z̄)`;
* `Hfun`: `|G₁|² − |G₂|²`; **`H_pull`**: its holomorphic extension to the complex square, with a uniform bound.
-/

open MeasureTheory Metric Set Filter
open PaperVerify.PDE
open scoped Topology ENNReal ComplexConjugate BoundedContinuousFunction

namespace PaperVerify.IM8

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem good_on_open {Y Θ : Type*} [TopologicalSpace Y] {H : Θ → Y → ℝ} {δ : Θ → ℝ}
    (hδ : ∀ θ, 0 ≤ δ θ ∧ δ θ ≤ 1) {T : Set Θ} {O : Set Y} (hO : IsPreconnected O)
    (hloc : ∀ x ∈ O, ∃ W : Set Y, IsOpen W ∧ x ∈ W ∧
      ∀ V : Set Y, IsOpen V → V ⊆ W → V.Nonempty → Good H δ T V → Good H δ T W)
    (hstart : ∃ V : Set Y, IsOpen V ∧ (O ∩ V).Nonempty ∧ Good H δ T V)
    {E : Set Y} (hE : IsCompact E) (hEO : E ⊆ O) : Good H δ T E := by
  set G : Set Y := {x | ∃ W : Set Y, IsOpen W ∧ x ∈ W ∧ Good H δ T W}
  have hopen : IsOpen G := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨W, hWo, hxW, hWg⟩
    exact ⟨W, fun y hy => ⟨W, hWo, hy, hWg⟩, hWo, hxW⟩
  have hsub : O ⊆ G := by
    obtain ⟨V, hVo, ⟨v, hvO, hvV⟩, hVg⟩ := hstart
    refine hO.subset_of_closure_inter_subset hopen ⟨v, hvO, V, hVo, hvV, hVg⟩ ?_
    rintro x ⟨hx, hxO⟩
    obtain ⟨W, hWo, hxW, hprop⟩ := hloc x hxO
    obtain ⟨y, hyW, ⟨V, hVo, hyV, hVg⟩⟩ := mem_closure_iff.mp hx W hWo hxW
    exact ⟨W, hWo, hxW, hprop (V ∩ W) (hVo.inter hWo) inter_subset_right ⟨y, hyV, hyW⟩
      (good_mono le_rfl inter_subset_left hVg)⟩
  have hall : ∀ x : E, ∃ W : Set Y, IsOpen W ∧ (x : Y) ∈ W ∧ Good H δ T W := fun x => hsub (hEO x.2)
  choose W hWo hxW hWg using hall
  obtain ⟨t, ht⟩ := hE.elim_finite_subcover W hWo fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩
  exact good_mono le_rfl ht (good_biUnion hδ t W (fun i _ => hWg i))

/-! ## Coordinate squares -/

variable {Γ : Set R3} {p1 p2 : R3}

noncomputable def psi (c1 : SurfChart Γ p1) (c2 : SurfChart Γ p2) (h1 : p1 ∈ Γ) (h2 : p2 ∈ Γ)
    (u : Fin 4 → ℝ) : Γ × Γ := (c1.phiS h1 (sp1 u), c2.phiS h2 (sp2 u))

theorem sp1_cont {𝕜 : Type*} [TopologicalSpace 𝕜] : Continuous (sp1 : (Fin 4 → 𝕜) → _) := by
  unfold sp1; fun_prop
theorem sp2_cont {𝕜 : Type*} [TopologicalSpace 𝕜] : Continuous (sp2 : (Fin 4 → 𝕜) → _) := by
  unfold sp2; fun_prop

theorem psi_image (c1 : SurfChart Γ p1) (c2 : SurfChart Γ p2) (h1 : p1 ∈ Γ) (h2 : p2 ∈ Γ) {r : ℝ}
    (hr : 0 < r) : psi c1 c2 h1 h2 '' ball 0 r = (c1.phiS h1 '' ball 0 r) ×ˢ (c2.phiS h2 '' ball 0 r) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨u, hu, h⟩
    obtain ⟨a, b⟩ := (sp_ball hr u).mp hu
    simp only [psi, Prod.mk.injEq] at h
    exact ⟨⟨_, a, h.1⟩, ⟨_, b, h.2⟩⟩
  · rintro ⟨⟨u, hu, h⟩, ⟨v, hv, h'⟩⟩
    have e1 : sp1 (Fin.append u v : Fin 4 → ℝ) = u := by funext i; exact Fin.append_left u v i
    have e2 : sp2 (Fin.append u v : Fin 4 → ℝ) = v := by funext i; exact Fin.append_right u v i
    refine ⟨(Fin.append u v : Fin 4 → ℝ), (sp_ball hr _).mpr ⟨by rwa [e1], by rwa [e2]⟩, ?_⟩
    simp only [psi]; rw [e1, e2]; exact Prod.ext h h'

theorem psi_open (c1 : SurfChart Γ p1) (c2 : SurfChart Γ p2) (h1 : p1 ∈ Γ) (h2 : p2 ∈ Γ) {r : ℝ}
    (hr : 0 < r) (r1 : r ≤ c1.r) (r2 : r ≤ c2.r) : IsOpen (psi c1 c2 h1 h2 '' ball 0 r) := by
  rw [psi_image c1 c2 h1 h2 hr]
  exact (c1.phiS_open h1 (ball_subset_ball r1) isOpen_ball).prod
    (c2.phiS_open h2 (ball_subset_ball r2) isOpen_ball)

theorem psi_cont (c1 : SurfChart Γ p1) (c2 : SurfChart Γ p2) (h1 : p1 ∈ Γ) (h2 : p2 ∈ Γ) {r : ℝ}
    (hr : 0 < r) (r1 : r ≤ c1.r) (r2 : r ≤ c2.r) : ContinuousOn (psi c1 c2 h1 h2) (ball 0 r) :=
  ((c1.phiS_cont h1).comp sp1_cont.continuousOn fun u hu =>
      ball_subset_ball r1 ((sp_ball hr u).mp hu).1).prodMk
    ((c2.phiS_cont h2).comp sp2_cont.continuousOn fun u hu =>
      ball_subset_ball r2 ((sp_ball hr u).mp hu).2)

theorem psi_zero (c1 : SurfChart Γ p1) (c2 : SurfChart Γ p2) (h1 : p1 ∈ Γ) (h2 : p2 ∈ Γ) :
    psi c1 c2 h1 h2 0 = (⟨p1, h1⟩, ⟨p2, h2⟩) :=
  Prod.ext (c1.phiS_zero h1) (c2.phiS_zero h2)

/-! ## Complex coordinates -/

/-- `z ↦ (χ₁(z₀,z₁), χ₂(z₂,z₃))`. -/
def chi2 (c1 : SurfChart Γ p1) (c2 : SurfChart Γ p2) (z : Fin 4 → ℂ) : (Fin 3 → ℂ) × (Fin 3 → ℂ) :=
  (c1.χ (sp1 z), c2.χ (sp2 z))

theorem chi2_diff (c1 : SurfChart Γ p1) (c2 : SurfChart Γ p2) {r : ℝ} (hr : 0 < r) (r1 : r ≤ c1.r)
    (r2 : r ≤ c2.r) : DifferentiableOn ℂ (chi2 c1 c2) (ball 0 r) := by
  have d1 : Differentiable ℂ (sp1 : (Fin 4 → ℂ) → _) := by unfold sp1; fun_prop
  have d2 : Differentiable ℂ (sp2 : (Fin 4 → ℂ) → _) := by unfold sp2; fun_prop
  exact (c1.holo.comp d1.differentiableOn fun u hu =>
      ball_subset_ball r1 ((sp_ball hr u).mp hu).1).prodMk
    (c2.holo.comp d2.differentiableOn fun u hu => ball_subset_ball r2 ((sp_ball hr u).mp hu).2)

theorem chi_zero (c : SurfChart Γ p1) : c.χ 0 = embC p1 := by
  have h := c.real 0 (mem_ball_self c.hr)
  rw [c.zero] at h
  have e : cpx (0 : Fin 2 → ℝ) = 0 := by funext i; simp [cpx]
  rwa [e] at h

theorem chi2_real (c1 : SurfChart Γ p1) (c2 : SurfChart Γ p2) (h1 : p1 ∈ Γ) (h2 : p2 ∈ Γ) {r : ℝ}
    (hr : 0 < r) (r1 : r ≤ c1.r) (r2 : r ≤ c2.r) {u : Fin 4 → ℝ} (hu : u ∈ ball (0 : Fin 4 → ℝ) r) :
    chi2 c1 c2 (cpx u) = (embC (psi c1 c2 h1 h2 u).1, embC (psi c1 c2 h1 h2 u).2) := by
  obtain ⟨a, b⟩ := (sp_ball hr u).mp hu
  have a' := ball_subset_ball r1 a
  have b' := ball_subset_ball r2 b
  refine Prod.ext ?_ ?_
  · show c1.χ (cpx (sp1 u)) = embC (c1.phiS h1 (sp1 u))
    rw [c1.real _ a', c1.phiS_val h1 a']
  · show c2.χ (cpx (sp2 u)) = embC (c2.phiS h2 (sp2 u))
    rw [c2.real _ b', c2.phiS_val h2 b']

/-- Pullback: a family of bounded holomorphic functions on an open set. -/
theorem pull {ι : Type*} (c1 : SurfChart Γ p1) (c2 : SurfChart Γ p2)
    {F : ι → (Fin 3 → ℂ) × (Fin 3 → ℂ) → ℂ} {N : Set ((Fin 3 → ℂ) × (Fin 3 → ℂ))}
    (hN : N ∈ 𝓝 (embC p1, embC p2)) (hF : ∀ i, DifferentiableOn ℂ (F i) N) :
    ∃ r > 0, r ≤ c1.r ∧ r ≤ c2.r ∧ (∀ z ∈ ball (0 : Fin 4 → ℂ) r, chi2 c1 c2 z ∈ N) ∧
      ∀ i, DifferentiableOn ℂ (fun z => F i (chi2 c1 c2 z)) (ball 0 r) := by
  set r0 := min c1.r c2.r
  have hr0 : 0 < r0 := lt_min c1.hr c2.hr
  have hd := chi2_diff c1 c2 hr0 (min_le_left _ _) (min_le_right _ _)
  have hc : ContinuousAt (chi2 c1 c2) 0 :=
    hd.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr0))
  have h0 : chi2 c1 c2 0 = (embC p1, embC p2) := Prod.ext (chi_zero c1) (chi_zero c2)
  have hev : ∀ᶠ z in 𝓝 0, chi2 c1 c2 z ∈ N := hc (by rw [h0]; exact hN)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨min r0 ρ, lt_min hr0 hρ, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), fun z hz => hball z (ball_subset_ball (min_le_right _ _) hz),
    fun i => ?_⟩
  exact (hF i).comp (hd.mono (ball_subset_ball (min_le_left _ _)))
    fun z hz => hball z (ball_subset_ball (min_le_right _ _) hz)

/-! ## Physical data -/

/-- The data of the problem: `k`, `D`, `𝒦`, `Γ`. -/
structure Setup where
  k : ℝ
  hk : 0 < k
  D : Set R3
  hDm : MeasurableSet D
  R : ℝ
  hD : D ⊆ ball 0 R
  K : Set R3
  hK : IsCompact K
  hKD : K ⊆ D
  s : ℝ
  hs : 2 ≤ s
  M : ℝ
  Γ : Set R3
  hΓ : AnalyticSurface Γ
  hΓD : Disjoint Γ (closure D)

namespace Setup
variable (S : Setup)

noncomputable abbrev KK : Set (R3 →ᵇ ℂ) := KsetR S.K S.s S.M

/-- `W_q` (complex endpoints). -/
noncomputable def W (q : S.KK) (e : (Fin 3 → ℂ) × (Fin 3 → ℂ)) : ℂ :=
  Wq S.k S.hDm S.hD q.1 e.1 e.2

/-- `W_q` on `Γ²`. -/
noncomputable def WΓ (q : S.KK) (x : S.Γ × S.Γ) : ℂ := S.W q (embC x.1, embC x.2)

/-- `G_q` on `Γ²`. -/
noncomputable def GΓ (q : S.KK) (x : S.Γ × S.Γ) : ℂ := PhiK S.k (x.1, x.2) + S.WΓ q x

/-- `|G₁|² − |G₂|²`. -/
noncomputable def Hfun (q1 q2 : S.KK) (x : S.Γ × S.Γ) : ℝ := ‖S.GΓ q1 x‖ ^ 2 - ‖S.GΓ q2 x‖ ^ 2

theorem sep : ∃ d > 0, ∀ e ∈ S.Γ, ∀ x ∈ S.D, d ≤ ‖e - x‖ := by
  obtain ⟨d, hd, h⟩ := S.hΓD.exists_thickenings S.hΓ.compact isClosed_closure
  refine ⟨d, hd, fun e he x hx => ?_⟩
  by_contra hc
  refine Set.disjoint_left.mp h (?_ : x ∈ thickening d S.Γ)
    (self_subset_thickening hd _ (subset_closure hx))
  exact mem_thickening_iff.mpr ⟨e, he, by rw [dist_comm, dist_eq_norm]; exact not_le.mp hc⟩

/-- lem:analytic applied to `Γ`. -/
theorem ana : ∃ η > 0, ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ q : S.KK,
    DifferentiableOn ℂ (S.W q) (Eeta S.Γ η ×ˢ Eeta S.Γ η) ∧
    ∀ e ∈ Eeta S.Γ η ×ˢ Eeta S.Γ η, ‖S.W q e‖ ≤ Λ := by
  obtain ⟨d, hd, hdd⟩ := S.sep
  obtain ⟨B, hB⟩ := S.hΓ.compact.isBounded.exists_norm_le
  obtain ⟨η, hη, hsm⟩ := exists_eta (d0 := d) (CD := |B| + |S.R|) hd (by positivity)
  have hdist : ∀ e ∈ S.Γ, ∀ x ∈ S.D, d ≤ ‖e - x‖ ∧ ‖e - x‖ ≤ |B| + |S.R| := fun e he x hx => by
    refine ⟨hdd e he x hx, (norm_sub_le e x).trans (add_le_add ((hB e he).trans (le_abs_self B)) ?_)⟩
    exact (mem_ball_zero_iff.mp (S.hD hx)).le.trans (le_abs_self S.R)
  obtain ⟨Λ, a1, a2, -, -⟩ :=
    lem_analytic_full (M := S.M) S.hk S.hDm S.hD hd hη hdist hsm S.hK S.hs
  exact ⟨η, hη, max Λ 0, le_max_right _ _, fun q => ⟨a1 q q.2, fun e he =>
    (a2 q q.2 e.1 he.1 e.2 he.2).trans (le_max_left _ _)⟩⟩

theorem mem_E {η : ℝ} (hη : 0 < η) {x : R3} (hx : x ∈ S.Γ) : embC x ∈ Eeta S.Γ η :=
  mem_iUnion₂.mpr ⟨x, hx, mem_ball_self hη⟩

theorem WΓ_cont (q : S.KK) : Continuous (S.WΓ q) := by
  obtain ⟨η, hη, Λ, -, h⟩ := S.ana
  have h1 : Continuous fun x : S.Γ × S.Γ => (embC x.1, embC x.2) :=
    (embC_cont.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (embC_cont.comp (continuous_subtype_val.comp continuous_snd))
  exact (h q).1.continuousOn.comp_continuous h1 fun x => ⟨S.mem_E hη x.1.2, S.mem_E hη x.2.2⟩

theorem WΓ_bound : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ q x, ‖S.WΓ q x‖ ≤ Λ := by
  obtain ⟨η, hη, Λ, hΛ, h⟩ := S.ana
  exact ⟨Λ, hΛ, fun q x => (h q).2 _ ⟨S.mem_E hη x.1.2, S.mem_E hη x.2.2⟩⟩

theorem GΓ_meas (q : S.KK) : Measurable (S.GΓ q) := by
  have h1 : Measurable fun x : S.Γ × S.Γ => ((x.1 : R3), (x.2 : R3)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd)
  exact ((PhiK_measurable S.k).measurable.comp h1).add (S.WΓ_cont q).measurable

theorem W_pull (c1 : SurfChart S.Γ p1) (c2 : SurfChart S.Γ p2) (h1 : p1 ∈ S.Γ) (h2 : p2 ∈ S.Γ) :
    ∃ r > 0, r ≤ c1.r ∧ r ≤ c2.r ∧ ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ q : S.KK,
      DifferentiableOn ℂ (fun z => S.W q (chi2 c1 c2 z)) (ball 0 r) ∧
      ∀ z ∈ ball (0 : Fin 4 → ℂ) r, ‖S.W q (chi2 c1 c2 z)‖ ≤ Λ := by
  obtain ⟨η, hη, Λ, hΛ, h⟩ := S.ana
  have hN : Eeta S.Γ η ×ˢ Eeta S.Γ η ∈ 𝓝 (embC p1, embC p2) :=
    ((Eeta_open S.Γ η).prod (Eeta_open S.Γ η)).mem_nhds ⟨S.mem_E hη h1, S.mem_E hη h2⟩
  obtain ⟨r, hr, r1, r2, hm, hd⟩ := pull c1 c2 hN fun q => (h q).1
  exact ⟨r, hr, r1, r2, Λ, hΛ, fun q => ⟨hd q, fun z hz => (h q).2 _ (hm z hz)⟩⟩

end Setup

theorem Phic_diff (k : ℝ) {x z : Fin 3 → ℂ} (hre : 0 < (csq x z).re) :
    DifferentiableAt ℂ (fun e : (Fin 3 → ℂ) × (Fin 3 → ℂ) => Phic k e.1 e.2) (x, z) := by
  have e : (fun e : (Fin 3 → ℂ) × (Fin 3 → ℂ) => Phic k e.1 e.2) = fun e => Phic k (e.1 - e.2) 0 := by
    funext e
    have : csq e.1 e.2 = csq (e.1 - e.2) 0 := by unfold csq; simp
    unfold Phic; rw [this]
  rw [e]
  have h1 : DifferentiableAt ℂ (fun y => Phic k y 0) (x - z) := by
    refine differentiableAt_Phic k ?_
    have : csq (x - z) 0 = csq x z := by unfold csq; simp
    rwa [this]
  have h2 : DifferentiableAt ℂ (fun e : (Fin 3 → ℂ) × (Fin 3 → ℂ) => e.1 - e.2) (x, z) :=
    (differentiable_fst.sub differentiable_snd).differentiableAt
  exact h1.comp (x, z) h2

theorem Phi_pull (k : ℝ) (c1 : SurfChart Γ p1) (c2 : SurfChart Γ p2) (hne : p1 ≠ p2) :
    ∃ r > 0, r ≤ c1.r ∧ r ≤ c2.r ∧ ∃ Λ : ℝ, 0 ≤ Λ ∧
      DifferentiableOn ℂ (fun z => Phic k (chi2 c1 c2 z).1 (chi2 c1 c2 z).2) (ball 0 r) ∧
      ∀ z ∈ ball (0 : Fin 4 → ℂ) r, ‖Phic k (chi2 c1 c2 z).1 (chi2 c1 c2 z).2‖ ≤ Λ := by
  have hpos : 0 < (csq (embC p1) (embC p2)).re := by
    rw [csq_embC2, Complex.ofReal_re]
    have := norm_pos_iff.mpr (sub_ne_zero.mpr hne); positivity
  have hcont : Continuous fun e : (Fin 3 → ℂ) × (Fin 3 → ℂ) => (csq e.1 e.2).re := by
    unfold csq; fun_prop
  have hN1 : ∀ᶠ e : (Fin 3 → ℂ) × (Fin 3 → ℂ) in 𝓝 (embC p1, embC p2), 0 < (csq e.1 e.2).re :=
    hcont.continuousAt.eventually (lt_mem_nhds hpos)
  have hN2 : ∀ᶠ e : (Fin 3 → ℂ) × (Fin 3 → ℂ) in 𝓝 (embC p1, embC p2),
      ‖Phic k e.1 e.2‖ < ‖Phic k (embC p1) (embC p2)‖ + 1 :=
    (Phic_diff k hpos).continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨r, hr, r1, r2, hm, hd⟩ := pull (ι := Unit) c1 c2 (hN1.and hN2)
    (F := fun _ e => Phic k e.1 e.2) fun _ e he => (Phic_diff k he.1).differentiableWithinAt
  exact ⟨r, hr, r1, r2, _, by positivity, hd (), fun z hz => (hm z hz).2.le⟩

/-- Conjugate reflection. -/
noncomputable def sharp4 (f : (Fin 4 → ℂ) → ℂ) (z : Fin 4 → ℂ) : ℂ := conj (f (cj z))

theorem cj_cpx (u : Fin 4 → ℝ) : cj (cpx u) = cpx u := by funext i; simp [cj, cpx]

theorem cj_ball {r : ℝ} (hr : 0 < r) {z : Fin 4 → ℂ} (hz : z ∈ ball (0 : Fin 4 → ℂ) r) :
    cj z ∈ ball (0 : Fin 4 → ℂ) r := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff hr] at hz ⊢
  intro i; simpa [cj] using hz i

theorem sharp4_diff {f : (Fin 4 → ℂ) → ℂ} {r : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball 0 r)) :
    DifferentiableOn ℂ (sharp4 f) (ball 0 r) := by
  intro z hz
  have h1 := (hf.differentiableAt (isOpen_ball.mem_nhds (cj_ball hr hz))).hasFDerivAt
  obtain ⟨L', hL⟩ := hasFDerivAt_sharp h1
  have e : cj (cj z) = z := by funext i; simp [cj]
  rw [e] at hL
  exact hL.differentiableAt.differentiableWithinAt

/-- **Holomorphic extension of `H`**. -/
theorem Setup.H_pull (S : Setup) (c1 : SurfChart S.Γ p1) (c2 : SurfChart S.Γ p2) (h1 : p1 ∈ S.Γ)
    (h2 : p2 ∈ S.Γ) (hne : p1 ≠ p2) :
    ∃ r > 0, r ≤ c1.r ∧ r ≤ c2.r ∧ ∃ Λ : ℝ, 0 < Λ ∧ ∃ f : S.KK → S.KK → (Fin 4 → ℂ) → ℂ,
      (∀ a b, DifferentiableOn ℂ (f a b) (ball 0 r)) ∧
      (∀ a b, ∀ z ∈ ball (0 : Fin 4 → ℂ) r, ‖f a b z‖ ≤ Λ) ∧
      (∀ a b, ∀ u ∈ ball (0 : Fin 4 → ℝ) r,
        ‖f a b (cpx u)‖ = |S.Hfun a b (psi c1 c2 h1 h2 u)|) ∧
      ∀ a, ∀ u ∈ ball (0 : Fin 4 → ℝ) r, ‖S.GΓ a (psi c1 c2 h1 h2 u)‖ ≤ Λ := by
  obtain ⟨r, hr, r1, r2, Λ, hΛ, hW⟩ := S.W_pull c1 c2 h1 h2
  obtain ⟨r', hr', r1', r2', Λ', hΛ', hP, hPb⟩ := Phi_pull S.k c1 c2 hne
  set ρ := min r r'
  have hρ : 0 < ρ := lt_min hr hr'
  have s1 : ball (0 : Fin 4 → ℂ) ρ ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have s2 : ball (0 : Fin 4 → ℂ) ρ ⊆ ball 0 r' := ball_subset_ball (min_le_right _ _)
  set g : S.KK → (Fin 4 → ℂ) → ℂ := fun a z =>
    Phic S.k (chi2 c1 c2 z).1 (chi2 c1 c2 z).2 + S.W a (chi2 c1 c2 z)
  have gd : ∀ a, DifferentiableOn ℂ (g a) (ball 0 ρ) := fun a => (hP.mono s2).add ((hW a).1.mono s1)
  set B := Λ' + Λ + 1
  have hB : 1 ≤ B := by simp only [B]; linarith
  have gb : ∀ a, ∀ z ∈ ball (0 : Fin 4 → ℂ) ρ, ‖g a z‖ ≤ B := fun a z hz => by
    have := norm_add_le (Phic S.k (chi2 c1 c2 z).1 (chi2 c1 c2 z).2) (S.W a (chi2 c1 c2 z))
    have := hPb z (s2 hz)
    have := (hW a).2 z (s1 hz)
    simp only [g, B]; linarith
  have gs : ∀ a, ∀ z ∈ ball (0 : Fin 4 → ℂ) ρ, ‖sharp4 (g a) z‖ ≤ B := fun a z hz => by
    unfold sharp4; rw [RCLike.norm_conj]; exact gb a _ (cj_ball hρ hz)
  have gr : ∀ a, ∀ u ∈ ball (0 : Fin 4 → ℝ) ρ, g a (cpx u) = S.GΓ a (psi c1 c2 h1 h2 u) := by
    intro a u hu
    simp only [g]
    rw [chi2_real c1 c2 h1 h2 hρ ((min_le_left _ _).trans r1) ((min_le_left _ _).trans r2) hu]
    simp only [Phic_embC]; rfl
  refine ⟨ρ, hρ, (min_le_left _ _).trans r1, (min_le_left _ _).trans r2, 2 * B ^ 2 , by positivity,
    fun a b z => g a z * sharp4 (g a) z - g b z * sharp4 (g b) z, fun a b => ?_, fun a b z hz => ?_,
    fun a b u hu => ?_, fun a u hu => ?_⟩
  · exact ((gd a).mul (sharp4_diff hρ (gd a))).sub ((gd b).mul (sharp4_diff hρ (gd b)))
  · have h3 : ∀ a, ‖g a z * sharp4 (g a) z‖ ≤ B * B := fun a => by
      rw [norm_mul]; exact mul_le_mul (gb a z hz) (gs a z hz) (norm_nonneg _) (by linarith)
    have := norm_sub_le (g a z * sharp4 (g a) z) (g b z * sharp4 (g b) z)
    have := h3 a; have := h3 b
    nlinarith
  · have h3 : ∀ a, g a (cpx u) * sharp4 (g a) (cpx u) =
        ((‖S.GΓ a (psi c1 c2 h1 h2 u)‖ ^ 2 : ℝ) : ℂ) := fun a => by
      unfold sharp4
      rw [cj_cpx, gr a u hu, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    show ‖g a (cpx u) * sharp4 (g a) (cpx u) - g b (cpx u) * sharp4 (g b) (cpx u)‖ = _
    rw [h3 a, h3 b, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; rfl
  · rw [← gr a u hu]
    refine (gb a _ (cpx_mem hu)).trans ?_
    nlinarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.good_on_open
#print axioms PaperVerify.IM8.Setup.H_pull
