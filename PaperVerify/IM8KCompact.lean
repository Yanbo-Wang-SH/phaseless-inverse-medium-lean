import PaperVerify.IM8KClosed

/-!
# (d): the parameter set `𝒦` is compact in `C⁰`

* `restrK`: restriction to the compact set `K`; `restr_isometry`: it is an isometry on `𝒦` (functions in `𝒦`
  vanish outside `K`);
* **`Kset_compact`**: `K` compact, `0 < θ ≤ 1`, `d < 2(s−θ)` ⇒ `𝒦` is compact in `C_b(V;ℂ)` (supremum norm).
  Proof: `IM8KFourier` gives a uniform bound and a uniform Hölder estimate ⇒ the restrictions to `K` are
  equicontinuous with values in a compact set ⇒ Arzelà–Ascoli (Mathlib) ⇒ totally bounded;
  `IM8KClosed.Kset_closed` ⇒ closed; a totally bounded closed set in a complete space is compact.
  For `d = 3`, `s ≥ 2` take `θ = 1/4`. This is the compactness of 𝒦 in C⁰(ℝ³), which the paper obtains from the
  compact Sobolev embedding and the support restriction.
-/

open MeasureTheory Complex FourierTransform Filter Topology Metric
open scoped Real RealInnerProductSpace BoundedContinuousFunction

namespace PaperVerify.IM8

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V]

/-- Restriction to `K`. -/
noncomputable def restrK (K : Set V) (f : V →ᵇ ℂ) : K →ᵇ ℂ :=
  f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩

@[simp] theorem restrK_apply (K : Set V) (f : V →ᵇ ℂ) (x : K) : restrK K f x = f x := rfl

theorem restr_isometry (K : Set V) (s M : ℝ) :
    Isometry (fun q : Kset K s M => restrK K q.1) := by
  refine Isometry.of_dist_eq fun a b => le_antisymm ?_ ?_
  · exact (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun x =>
      BoundedContinuousFunction.dist_coe_le_dist (x : V)
  · refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun x => ?_
    by_cases hx : x ∈ K
    · have := BoundedContinuousFunction.dist_coe_le_dist (f := restrK K a.1) (g := restrK K b.1) ⟨x, hx⟩
      simpa using this
    · rw [a.2.1 x hx, b.2.1 x hx, dist_self]; exact dist_nonneg

/-- **`𝒦` is compact**. -/
theorem Kset_compact {K : Set V} (hK : IsCompact K) {s M θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hd : (Module.finrank ℝ V : ℝ) < 2 * (s - θ)) : IsCompact (Kset K s M) := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  set A := Kset K s M
  have hd0 : (Module.finrank ℝ V : ℝ) < 2 * s := by linarith
  set B := (M ^ 2 + ∫ ξ : V, (1 + ‖ξ‖ ^ 2) ^ (-(s - 0))) / 2
  set H := (M ^ 2 + ∫ ξ : V, (1 + ‖ξ‖ ^ 2) ^ (-(s - θ))) / 2
  -- uniform bound and Hölder estimate
  have hsup : ∀ q ∈ A, ∀ x, ‖q x‖ ≤ B := by
    intro q hq x
    obtain ⟨hi, hm⟩ := Kq_Hs hK hq
    exact sup_bound_fourier q.continuous (supp_integrable hK hq.1)
      (fourier_cont_of_int (supp_integrable hK hq.1)) hd0 hi hm x
  have hhol : ∀ q ∈ A, ∀ x y, ‖q x - q y‖ ≤ 2 ^ (1 - θ) * (2 * π * ‖x - y‖) ^ θ * H := by
    intro q hq x y
    obtain ⟨hi, hm⟩ := Kq_Hs hK hq
    exact holder_fourier q.continuous (supp_integrable hK hq.1)
      (fourier_cont_of_int (supp_integrable hK hq.1)) hθ0.le hθ1 hd hi hm x y
  set S : Set (K →ᵇ ℂ) := restrK K '' A
  -- equicontinuity
  set b : ℝ → ℝ := fun t => 2 ^ (1 - θ) * (2 * π * t) ^ θ * H
  have hb : Tendsto b (𝓝 0) (𝓝 0) := by
    have hc : Continuous b := by
      refine (continuous_const.mul ?_).mul continuous_const
      exact (continuous_const.mul continuous_id).rpow_const fun _ => Or.inr hθ0.le
    have := hc.tendsto 0
    simpa [b, Real.zero_rpow hθ0.ne'] using this
  have heq : UniformEquicontinuous ((↑) : S → K → ℂ) := by
    refine uniformEquicontinuous_of_continuity_modulus b hb _ fun x y i => ?_
    obtain ⟨q, hq, hqi⟩ := i.2
    have e : ((i : K →ᵇ ℂ) : K → ℂ) = fun z : K => q (z : V) := by rw [← hqi]; rfl
    show dist ((i : K →ᵇ ℂ) x) ((i : K →ᵇ ℂ) y) ≤ b (dist x y)
    rw [e, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    exact hhol q hq x y
  have hin : ∀ (f : K →ᵇ ℂ) (x : K), f ∈ S → f x ∈ closedBall (0 : ℂ) B := by
    rintro f x ⟨q, hq, rfl⟩
    rw [mem_closedBall, dist_zero_right]; exact hsup q hq x
  have hcl : IsCompact (closure S) :=
    BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) B) (isCompact_closedBall _ _) S hin
      heq.equicontinuous
  have htbS : TotallyBounded S := hcl.totallyBounded.subset subset_closure
  have htbU : TotallyBounded (Set.univ : Set A) := by
    have := totallyBounded_preimage (restr_isometry K s M).isUniformInducing htbS
    have hpre : (fun q : A => restrK K q.1) ⁻¹' S = Set.univ :=
      Set.eq_univ_of_forall fun q => ⟨q.1, q.2, rfl⟩
    rwa [hpre] at this
  have htb : TotallyBounded A := by
    have := htbU.image uniformContinuous_subtype_val
    rwa [Set.image_univ, Subtype.range_coe] at this
  exact htb.isCompact_of_isClosed (Kset_closed hK s M)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.restr_isometry
#print axioms PaperVerify.IM8.Kset_compact
