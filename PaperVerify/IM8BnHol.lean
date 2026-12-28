import PaperVerify.IM8BnWd

/-!
# Holomorphic extension of `Ẇ` and pullback to coordinates

lem:born-stab, step 1, in the paper: `Ẇ[v]` extends holomorphically to `𝓔_η × 𝓔_η` with modulus at most
`C‖v‖_{L¹}`. Here the bound is written as `Λ‖p‖_∞` (`p` bounded and continuous).

* `Setup.ana_d`: `(x,y) ↦ Wd p x y` is holomorphic on `𝓔_η × 𝓔_η` and `|Wd p| ≤ Λ‖p‖`;
* `Setup.Hd`: `|Ẇ[q₁−q₂]|²` on `Γ²`;
* `Setup.Hd_pull`: the pullback to a product of two charts is a bounded holomorphic function (including the
  diagonal, since `Ẇ` has no diagonal singularity).
-/

open MeasureTheory Metric Set Filter
open scoped Real ENNReal Topology BoundedContinuousFunction ComplexConjugate

namespace PaperVerify.IM8

namespace Setup
variable (S : Setup)

theorem KK_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ q : S.KK, ‖q.1‖ ≤ M := by
  obtain ⟨M, hM⟩ := (KsetR_compact S.hK S.hs).isBounded.exists_norm_le
  exact ⟨max M 0, le_max_right _ _, fun q => (hM q.1 q.2).trans (le_max_left _ _)⟩

theorem Qmul_norm (p : E3 →ᵇ ℂ) : ‖Qmul S.D p‖ ≤ ‖p‖ := by
  unfold Qmul mulOp
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- `Ẇ` is holomorphic and bounded. -/
theorem ana_d : ∃ η > 0, ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ p : E3 →ᵇ ℂ,
    DifferentiableOn ℂ (fun e : (Fin 3 → ℂ) × (Fin 3 → ℂ) => S.Wd p e.1 e.2) (Eeta S.Γ η ×ˢ Eeta S.Γ η) ∧
    ∀ e ∈ Eeta S.Γ η ×ˢ Eeta S.Γ η, ‖S.Wd p e.1 e.2‖ ≤ Λ * ‖p‖ := by
  obtain ⟨d, hd, hdd⟩ := S.sep
  obtain ⟨B, hB⟩ := S.hΓ.compact.isBounded.exists_norm_le
  obtain ⟨η, hη, hsm⟩ := exists_eta (d0 := d) (CD := |B| + |S.R|) hd (by positivity)
  have hdist : ∀ e ∈ S.Γ, ∀ x ∈ S.D, d ≤ ‖e - x‖ ∧ ‖e - x‖ ≤ |B| + |S.R| := fun e he x hx => by
    refine ⟨hdd e he x hx, (norm_sub_le e x).trans (add_le_add ((hB e he).trans (le_abs_self B)) ?_)⟩
    exact (mem_ball_zero_iff.mp (S.hD hx)).le.trans (le_abs_self S.R)
  obtain ⟨hφ, Cφ, hCφ⟩ := lem_analytic_c_eta S.k S.hDm S.D_fin hd hη hdist hsm
  haveI : IsFiniteMeasure (volume.restrict S.D) := isFiniteMeasure_restrict.mpr S.D_fin
  refine ⟨η, hη, |Cφ| * |Cφ|, by positivity, fun p => ⟨?_, fun e he => ?_⟩⟩
  · exact pairing_differentiableOn (pair (volume.restrict S.D)) (Qmul S.D p) hφ hφ
  · set φ := L2lift (volume.restrict S.D) (PhiD S.k S.D)
    have h1 : ‖φ e.1‖ ≤ |Cφ| := (hCφ e.1 he.1).trans (le_abs_self _)
    have h2 : ‖φ e.2‖ ≤ |Cφ| := (hCφ e.2 he.2).trans (le_abs_self _)
    have h3 : ‖S.Wd p e.1 e.2‖ ≤ ‖φ e.1‖ * ‖Qmul S.D p (φ e.2)‖ := norm_pair_le _ _ _
    have h4 : ‖Qmul S.D p (φ e.2)‖ ≤ ‖p‖ * ‖φ e.2‖ :=
      ((Qmul S.D p).le_opNorm _).trans (mul_le_mul_of_nonneg_right (S.Qmul_norm p) (norm_nonneg _))
    calc ‖S.Wd p e.1 e.2‖ ≤ ‖φ e.1‖ * (‖p‖ * ‖φ e.2‖) :=
          h3.trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))
      _ ≤ |Cφ| * (‖p‖ * |Cφ|) := by gcongr
      _ = _ := by ring

/-- `|Ẇ[q₁−q₂]|²` on `Γ²`. -/
noncomputable def Hd (a b : S.KK) (x : S.Γ × S.Γ) : ℝ := ‖S.Wd (a.1 - b.1) (embC x.1) (embC x.2)‖ ^ 2

theorem WdΓ_cont (p : E3 →ᵇ ℂ) : Continuous fun x : S.Γ × S.Γ => S.Wd p (embC x.1) (embC x.2) := by
  obtain ⟨η, hη, Λ, -, h⟩ := S.ana_d
  have h1 : Continuous fun x : S.Γ × S.Γ => (embC (x.1 : E3), embC (x.2 : E3)) :=
    (embC_cont.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (embC_cont.comp (continuous_subtype_val.comp continuous_snd))
  have h2 := (h p).1.continuousOn.comp_continuous h1 fun x => ⟨S.mem_E hη x.1.2, S.mem_E hη x.2.2⟩
  simpa only [Function.comp_def] using h2

theorem WdΓ_bound : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (a b : S.KK) (x : S.Γ × S.Γ),
    ‖S.Wd (a.1 - b.1) (embC x.1) (embC x.2)‖ ≤ Λ := by
  obtain ⟨η, hη, Λ, hΛ, h⟩ := S.ana_d
  obtain ⟨M, hM, hMb⟩ := S.KK_bdd
  refine ⟨Λ * (2 * M), by positivity, fun a b x => ?_⟩
  refine ((h (a.1 - b.1)).2 (embC x.1, embC x.2) ⟨S.mem_E hη x.1.2, S.mem_E hη x.2.2⟩).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hΛ
  calc ‖a.1 - b.1‖ ≤ ‖a.1‖ + ‖b.1‖ := norm_sub_le _ _
    _ ≤ 2 * M := by linarith [hMb a, hMb b]

/-- **Holomorphic pullback of `|Ẇ|²`** (any two points, including the diagonal). -/
theorem Hd_pull {p1 p2 : E3} (c1 : SurfChart S.Γ p1) (c2 : SurfChart S.Γ p2) (h1 : p1 ∈ S.Γ) (h2 : p2 ∈ S.Γ) :
    ∃ r > 0, r ≤ c1.r ∧ r ≤ c2.r ∧ ∃ Λ : ℝ, 0 < Λ ∧ ∃ f : S.KK → S.KK → (Fin 4 → ℂ) → ℂ,
      (∀ a b, DifferentiableOn ℂ (f a b) (ball 0 r)) ∧
      (∀ a b, ∀ z ∈ ball (0 : Fin 4 → ℂ) r, ‖f a b z‖ ≤ Λ) ∧
      (∀ a b, ∀ u ∈ ball (0 : Fin 4 → ℝ) r, ‖f a b (cpx u)‖ = |S.Hd a b (psi c1 c2 h1 h2 u)|) := by
  obtain ⟨η, hη, Λ0, hΛ0, h⟩ := S.ana_d
  obtain ⟨M, hM, hMb⟩ := S.KK_bdd
  have hN : Eeta S.Γ η ×ˢ Eeta S.Γ η ∈ 𝓝 (embC p1, embC p2) :=
    ((Eeta_open S.Γ η).prod (Eeta_open S.Γ η)).mem_nhds ⟨S.mem_E hη h1, S.mem_E hη h2⟩
  obtain ⟨r, hr, r1, r2, hm, hd⟩ := pull c1 c2 hN
    (F := fun ab : S.KK × S.KK => fun e => S.Wd (ab.1.1 - ab.2.1) e.1 e.2) fun ab => (h _).1
  set B0 := Λ0 * (2 * M)
  have hB0 : 0 ≤ B0 := by positivity
  set g : S.KK → S.KK → (Fin 4 → ℂ) → ℂ := fun a b z =>
    S.Wd (a.1 - b.1) (chi2 c1 c2 z).1 (chi2 c1 c2 z).2
  have gd : ∀ a b, DifferentiableOn ℂ (g a b) (ball 0 r) := fun a b => hd (a, b)
  have gb : ∀ a b, ∀ z ∈ ball (0 : Fin 4 → ℂ) r, ‖g a b z‖ ≤ B0 := fun a b z hz => by
    refine ((h (a.1 - b.1)).2 (chi2 c1 c2 z) (hm z hz)).trans (mul_le_mul_of_nonneg_left ?_ hΛ0)
    calc ‖a.1 - b.1‖ ≤ ‖a.1‖ + ‖b.1‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hMb a, hMb b]
  have gs : ∀ a b, ∀ z ∈ ball (0 : Fin 4 → ℂ) r, ‖sharp4 (g a b) z‖ ≤ B0 := fun a b z hz => by
    unfold sharp4; rw [RCLike.norm_conj]; exact gb a b _ (cj_ball hr hz)
  have gr : ∀ a b, ∀ u ∈ ball (0 : Fin 4 → ℝ) r,
      g a b (cpx u) = S.Wd (a.1 - b.1) (embC (psi c1 c2 h1 h2 u).1) (embC (psi c1 c2 h1 h2 u).2) := by
    intro a b u hu
    simp only [g]
    rw [chi2_real c1 c2 h1 h2 hr r1 r2 hu]
  refine ⟨r, hr, r1, r2, B0 ^ 2 + 1, by positivity, fun a b z => g a b z * sharp4 (g a b) z,
    fun a b => (gd a b).mul (sharp4_diff hr (gd a b)), fun a b z hz => ?_, fun a b u hu => ?_⟩
  · rw [norm_mul]
    have := mul_le_mul (gb a b z hz) (gs a b z hz) (norm_nonneg _) hB0
    nlinarith
  · have h3 : g a b (cpx u) * sharp4 (g a b) (cpx u) =
        ((‖S.Wd (a.1 - b.1) (embC (psi c1 c2 h1 h2 u).1) (embC (psi c1 c2 h1 h2 u).2)‖ ^ 2 : ℝ) : ℂ) := by
      unfold sharp4
      rw [cj_cpx, gr a b u hu, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    show ‖g a b (cpx u) * sharp4 (g a b) (cpx u)‖ = _
    rw [h3, Complex.norm_real, Real.norm_eq_abs]; rfl

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.Hd_pull
