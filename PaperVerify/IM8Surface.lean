import PaperVerify.IM8Box
import PaperVerify.IM8Scattered

/-!
# The surface `Γ` and its charts

* `SurfChart Γ p`: a real-analytic chart at `p`, written as a holomorphic map `χ : ℂ² ⊇ ball 0 r → ℂ³` with values
  in `Γ` at real points (a real-analytic map is locally the restriction of a holomorphic map), injective, with
  relatively open image in `Γ`, and an immersion at `0`;
* `AnalyticSurface Γ`: compact, connected, with a chart at each point;
* `phiS`: the chart as a map into `Γ` (subtype), `phiS_open`, `phiS_cont`, `phiS_inj`;
* **`compl_conn`**: `Γ ∖ {p}` is connected (the paper uses that it is path connected);
* **`offDiag_conn`**: `X = Γ² ∖ Δ` is connected.
-/

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

namespace PaperVerify.IM8

local notation "R3" => EuclideanSpace ℝ (Fin 3)

structure SurfChart (Γ : Set R3) (p : R3) where
  r : ℝ
  hr : 0 < r
  χ : (Fin 2 → ℂ) → (Fin 3 → ℂ)
  φ : (Fin 2 → ℝ) → R3
  holo : DifferentiableOn ℂ χ (ball 0 r)
  real : ∀ u ∈ ball (0 : Fin 2 → ℝ) r, χ (cpx u) = embC (φ u)
  zero : φ 0 = p
  mem : ∀ u ∈ ball (0 : Fin 2 → ℝ) r, φ u ∈ Γ
  inj : InjOn φ (ball 0 r)
  isOpen_image : ∀ V ⊆ ball (0 : Fin 2 → ℝ) r, IsOpen V → ∃ O : Set R3, IsOpen O ∧ φ '' V = Γ ∩ O
  imm : ∀ v : Fin 2 → ℝ, v ≠ 0 → fderiv ℂ χ 0 (cpx v) ≠ 0

structure AnalyticSurface (Γ : Set R3) : Prop where
  compact : IsCompact Γ
  conn : IsConnected Γ
  chart : ∀ p ∈ Γ, Nonempty (SurfChart Γ p)

variable {Γ : Set R3} {p : R3}

theorem cpx_cont {n : ℕ} : Continuous (cpx : (Fin n → ℝ) → (Fin n → ℂ)) := by unfold cpx; fun_prop

theorem cpx_mem {n : ℕ} {u : Fin n → ℝ} {r : ℝ} (hu : u ∈ ball (0 : Fin n → ℝ) r) :
    cpx u ∈ ball (0 : Fin n → ℂ) r := by
  rw [mem_ball_zero_iff, cpx_norm]; exact mem_ball_zero_iff.mp hu

theorem SurfChart.phi_eq (c : SurfChart Γ p) {u : Fin 2 → ℝ} (hu : u ∈ ball (0 : Fin 2 → ℝ) c.r) :
    c.φ u = (WithLp.toLp 2 fun i => (c.χ (cpx u) i).re) := by
  ext i
  show c.φ u i = (c.χ (cpx u) i).re
  rw [c.real u hu]; rfl

theorem SurfChart.phi_cont (c : SurfChart Γ p) : ContinuousOn c.φ (ball 0 c.r) := by
  have h1 : ContinuousOn (fun u => c.χ (cpx u)) (ball (0 : Fin 2 → ℝ) c.r) :=
    c.holo.continuousOn.comp cpx_cont.continuousOn fun u hu => cpx_mem hu
  have h2 : Continuous fun z : Fin 3 → ℂ => (WithLp.toLp 2 fun i => (z i).re : R3) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i))
  exact (h2.comp_continuousOn h1).congr fun u hu => c.phi_eq hu

open Classical in
/-- The chart, with values in the subtype `Γ`. -/
noncomputable def SurfChart.phiS (c : SurfChart Γ p) (hp : p ∈ Γ) (u : Fin 2 → ℝ) : Γ :=
  if h : c.φ u ∈ Γ then ⟨c.φ u, h⟩ else ⟨p, hp⟩

theorem SurfChart.phiS_val (c : SurfChart Γ p) (hp : p ∈ Γ) {u : Fin 2 → ℝ}
    (hu : u ∈ ball (0 : Fin 2 → ℝ) c.r) : (c.phiS hp u : R3) = c.φ u := by
  unfold SurfChart.phiS; rw [dif_pos (c.mem u hu)]

theorem SurfChart.phiS_zero (c : SurfChart Γ p) (hp : p ∈ Γ) : c.phiS hp 0 = ⟨p, hp⟩ :=
  Subtype.ext (by rw [c.phiS_val hp (mem_ball_self c.hr), c.zero])

theorem SurfChart.phiS_cont (c : SurfChart Γ p) (hp : p ∈ Γ) :
    ContinuousOn (c.phiS hp) (ball 0 c.r) := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  exact c.phi_cont.congr fun u hu => c.phiS_val hp hu

theorem SurfChart.phiS_inj (c : SurfChart Γ p) (hp : p ∈ Γ) : InjOn (c.phiS hp) (ball 0 c.r) := by
  intro u hu v hv h
  refine c.inj hu hv ?_
  rw [← c.phiS_val hp hu, ← c.phiS_val hp hv, h]

theorem SurfChart.phiS_open (c : SurfChart Γ p) (hp : p ∈ Γ) {V : Set (Fin 2 → ℝ)}
    (hV : V ⊆ ball 0 c.r) (hVo : IsOpen V) : IsOpen (c.phiS hp '' V) := by
  obtain ⟨O, hO, h⟩ := c.isOpen_image V hV hVo
  have : c.phiS hp '' V = Subtype.val ⁻¹' O := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      show (c.phiS hp u : R3) ∈ O
      rw [c.phiS_val hp (hV hu)]
      exact (h ▸ mem_image_of_mem c.φ hu : c.φ u ∈ Γ ∩ O).2
    · intro hx
      have : (x : R3) ∈ c.φ '' V := by rw [h]; exact ⟨x.2, hx⟩
      obtain ⟨u, hu, hux⟩ := this
      exact ⟨u, hu, Subtype.ext (by rw [c.phiS_val hp (hV hu), hux])⟩
  rw [this]; exact hO.preimage continuous_subtype_val

/-! ## Connectedness -/

theorem punct_conn {r : ℝ} (hr : 0 < r) : IsPreconnected (ball (0 : Fin 2 → ℝ) r \ {0}) := by
  have h1 : IsPreconnected ({0}ᶜ : Set (Fin 2 → ℝ)) :=
    (isPathConnected_compl_singleton_of_one_lt_rank (by simp) 0).isConnected.isPreconnected
  set F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x => (r / (1 + ‖x‖)) • x
  have hF : Continuous F := by
    have h3 : Continuous fun x : Fin 2 → ℝ => 1 + ‖x‖ := continuous_const.add continuous_norm
    refine Continuous.smul (continuous_const.div h3 fun x => ?_) continuous_id
    have := norm_nonneg x
    positivity
  have h2 := h1.image F hF.continuousOn
  have e : F '' {0}ᶜ = ball 0 r \ {0} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hpos : 0 < r / (1 + ‖x‖) := by positivity
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff]
        show ‖(r / (1 + ‖x‖)) • x‖ < r
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      · intro h
        rw [mem_singleton_iff] at h
        exact hx (smul_eq_zero.mp h |>.resolve_left hpos.ne')
    · rintro ⟨hy, hy0⟩
      have hyr : ‖y‖ < r := mem_ball_zero_iff.mp hy
      have hd : 0 < r - ‖y‖ := by linarith
      refine ⟨(r - ‖y‖)⁻¹ • y, fun h => hy0 (smul_eq_zero.mp h |>.resolve_left (inv_pos.mpr hd).ne'), ?_⟩
      show (r / (1 + ‖(r - ‖y‖)⁻¹ • y‖)) • ((r - ‖y‖)⁻¹ • y) = y
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hd, smul_smul]
      have : r / (1 + (r - ‖y‖)⁻¹ * ‖y‖) * (r - ‖y‖)⁻¹ = 1 := by
        have h3 : 1 + (r - ‖y‖)⁻¹ * ‖y‖ = r * (r - ‖y‖)⁻¹ := by field_simp; ring
        rw [h3]; field_simp
      rw [this, one_smul]
  rwa [e] at h2

theorem compl_conn (hΓ : AnalyticSurface Γ) (a : Γ) : IsPreconnected ({a}ᶜ : Set Γ) := by
  obtain ⟨c⟩ := hΓ.chart a a.2
  haveI : PreconnectedSpace Γ := isPreconnected_iff_preconnectedSpace.mp hΓ.conn.isPreconnected
  set f := c.phiS a.2
  set U := f '' ball 0 c.r
  have hUo : IsOpen U := c.phiS_open a.2 le_rfl isOpen_ball
  have h0 : f 0 = a := c.phiS_zero a.2
  have haU : a ∈ U := ⟨0, mem_ball_self c.hr, h0⟩
  have hUp : IsPreconnected (U \ {a}) := by
    have h1 := (punct_conn c.hr).image f ((c.phiS_cont a.2).mono diff_subset)
    have e : f '' (ball 0 c.r \ {0}) = U \ {a} := by
      have h4 := (c.phiS_inj a.2).image_diff_subset (singleton_subset_iff.mpr (mem_ball_self c.hr))
      rw [image_singleton, c.phiS_zero a.2] at h4
      exact h4
    rwa [e] at h1
  -- key point: if `U ∖ {a} ⊆ A` then `{a}ᶜ ⊆ A`
  have key : ∀ A B : Set Γ, IsOpen A → IsOpen B → ({a}ᶜ : Set Γ) ⊆ A ∪ B →
      ({a}ᶜ : Set Γ) ∩ (A ∩ B) = ∅ → U \ {a} ⊆ A → ({a}ᶜ : Set Γ) ⊆ A := by
    intro A B hA hB hcov hdis hUA
    have hA' : IsOpen (A \ {a} ∪ U) := (hA.sdiff isClosed_singleton).union hUo
    have hB' : IsOpen (B \ {a}) := hB.sdiff isClosed_singleton
    have hU1 : (univ : Set Γ) ⊆ (A \ {a} ∪ U) ∪ (B \ {a}) := by
      intro x _
      by_cases hx : x = a
      · subst hx; exact Or.inl (Or.inr haU)
      · rcases hcov hx with h | h
        · exact Or.inl (Or.inl ⟨h, hx⟩)
        · exact Or.inr ⟨h, hx⟩
    have hD : (univ : Set Γ) ∩ ((A \ {a} ∪ U) ∩ (B \ {a})) = ∅ := by
      rw [univ_inter, eq_empty_iff_forall_notMem]
      rintro x ⟨hx | hx, hxB, hxa⟩
      · exact eq_empty_iff_forall_notMem.mp hdis x ⟨hxa, hx.1, hxB⟩
      · exact eq_empty_iff_forall_notMem.mp hdis x ⟨hxa, hUA ⟨hx, hxa⟩, hxB⟩
    have h2 := isPreconnected_iff_subset_of_disjoint.mp (isPreconnected_univ (α := Γ)) _ _ hA' hB' hU1 hD
    rcases h2 with h2 | h2
    · intro x hx
      rcases h2 (mem_univ x) with h3 | h3
      · exact h3.1
      · exact hUA ⟨h3, hx⟩
    · exact absurd rfl (h2 (mem_univ a)).2
  rw [isPreconnected_iff_subset_of_disjoint]
  intro A B hA hB hcov hdis
  have h3 := isPreconnected_iff_subset_of_disjoint.mp hUp A B hA hB
    (fun x hx => hcov hx.2)
    (eq_empty_iff_forall_notMem.mpr fun x hx =>
      eq_empty_iff_forall_notMem.mp hdis x ⟨hx.1.2, hx.2⟩)
  rcases h3 with h3 | h3
  · exact Or.inl (key A B hA hB hcov hdis h3)
  · exact Or.inr (key B A hB hA (by rwa [union_comm]) (by rwa [inter_comm B A]) h3)

theorem third_point (hΓ : AnalyticSurface Γ) (a b : Γ) : ∃ z : Γ, z ≠ a ∧ z ≠ b := by
  classical
  obtain ⟨c⟩ := hΓ.chart a a.2
  have hinf : (c.phiS a.2 '' ball 0 c.r).Infinite := by
    refine Set.Infinite.image (c.phiS_inj a.2) ?_
    exact infinite_of_mem_nhds (0 : Fin 2 → ℝ) (ball_mem_nhds _ c.hr)
  obtain ⟨z, -, hz⟩ := hinf.exists_notMem_finset {a, b}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  exact ⟨z, hz⟩

/-- `X = Γ² ∖ Δ`. -/
def OffDiag (Γ : Set R3) : Set (Γ × Γ) := {q | q.1 ≠ q.2}

theorem offDiag_conn (hΓ : AnalyticSurface Γ) : IsPreconnected (OffDiag Γ) := by
  refine isPreconnected_of_forall_pair ?_
  rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy'
  obtain ⟨z, hz, hz'⟩ := third_point hΓ y y'
  have c1 : ∀ y : Γ, IsPreconnected (({y}ᶜ : Set Γ) ×ˢ ({y} : Set Γ)) := fun y =>
    (compl_conn hΓ y).prod isPreconnected_singleton
  have c2 : IsPreconnected (({z} : Set Γ) ×ˢ ({z}ᶜ : Set Γ)) :=
    isPreconnected_singleton.prod (compl_conn hΓ z)
  have u1 : IsPreconnected ((({y}ᶜ : Set Γ) ×ˢ ({y} : Set Γ)) ∪ (({z} : Set Γ) ×ˢ ({z}ᶜ : Set Γ))) :=
    IsPreconnected.union (z, y) (mk_mem_prod hz rfl)
      (mk_mem_prod rfl fun h => hz (mem_singleton_iff.mp h).symm) (c1 y) c2
  have u2 : IsPreconnected ((({y}ᶜ : Set Γ) ×ˢ ({y} : Set Γ)) ∪ (({z} : Set Γ) ×ˢ ({z}ᶜ : Set Γ)) ∪
      (({y'}ᶜ : Set Γ) ×ˢ ({y'} : Set Γ))) :=
    IsPreconnected.union (z, y')
      (Or.inr (mk_mem_prod rfl fun h => hz' (mem_singleton_iff.mp h).symm)) (mk_mem_prod hz' rfl) u1 (c1 y')
  refine ⟨_, ?_, Or.inl (Or.inl ⟨hxy, rfl⟩), Or.inr ⟨hxy', rfl⟩, u2⟩
  rintro ⟨s, t⟩ ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
  · intro h; exact h1 (h.trans (mem_singleton_iff.mp h2))
  · intro h; exact h2 (h.symm.trans (mem_singleton_iff.mp h1))
  · intro h; exact h1 (h.trans (mem_singleton_iff.mp h2))

end PaperVerify.IM8

#print axioms PaperVerify.IM8.compl_conn
#print axioms PaperVerify.IM8.offDiag_conn
