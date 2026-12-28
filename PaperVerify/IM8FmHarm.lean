import PaperVerify.IM3Split
import PaperVerify.IM8SphDim

/-!
# Finite model 1: an orthonormal family of real spherical harmonics

`SHm l`: restrictions to `S²` of smooth harmonic functions homogeneous of degree `l`.
* `hom_poly`: a smooth function homogeneous of degree `m` is on `S²` a polynomial of degree `≤ m`; hence
  `dim SHm l ≤ (l+1)³`;
* **`exists_ON`**: a finite-dimensional subspace of `C(S²)` has an `L²(σ)` orthonormal basis;
* **`exists_harm`**: `Y_{l,i} = p_{l,i}|_{S²}` (`i < d_l`, `d_l ≤ (l+1)³`, `p_{l,i} ∈ SH l`), orthonormal over all
  `(l,i)`, and spanning `SHm l` for each `l`.
-/

open MeasureTheory Metric Set
open PaperVerify.IM3

namespace PaperVerify.IM8

noncomputable def SHm (l : ℕ) : Submodule ℝ (S2 → ℝ) where
  carrier := {f | ∃ p : E3 → ℝ, SH l p ∧ f = res p}
  zero_mem' := by
    refine ⟨(0 : ℝ) • fun _ => 0, ?_, by funext x; simp [res]⟩
    have h0 : Hom l ((0 : ℝ) • fun _ : E3 => (0 : ℝ)) := by
      have : ((0 : ℝ) • fun _ : E3 => (0 : ℝ)) = fun _ => 0 := by funext x; simp
      rw [this]; exact ⟨contDiff_const, fun t x => by simp⟩
    refine ⟨h0, fun x => ?_⟩
    have : ((0 : ℝ) • fun _ : E3 => (0 : ℝ)) = fun _ => 0 := by funext x; simp
    rw [this]; simp [InnerProductSpace.laplacian_const]
  add_mem' := by
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p + q, SH_add hp hq, rfl⟩
  smul_mem' := by
    rintro c _ ⟨p, hp, rfl⟩
    exact ⟨c • p, SH_smul hp c, rfl⟩

theorem hom_poly {m : ℕ} {p : E3 → ℝ} (hp : Hom m p) : res p ∈ Pspan m := by
  set q : ContinuousMultilinearMap ℝ (fun _ : Fin m => E3) ℝ := iteratedFDeriv ℝ m p 0 with hq
  have key : ∀ x : E3, (m.factorial : ℝ) * p x = q fun _ => x := by
    intro x
    set L : ℝ →L[ℝ] E3 := ContinuousLinearMap.toSpanSingleton ℝ x with hL
    have h1 := L.iteratedFDeriv_comp_right (n := (m : WithTop ℕ∞)) (contDiff_infty.1 hp.1 m) 0 le_rfl
    have h2 : p ∘ L = fun t : ℝ => t ^ m * p x := by funext t; simp [hL, hp.2]
    have h3 : iteratedDeriv m (p ∘ L) 0 = q fun _ => x := by
      rw [iteratedDeriv_eq_iteratedFDeriv, h1]
      simp [hL, hq]
    rw [← h3, h2]
    have h4 : iteratedDeriv m (fun t : ℝ => t ^ m * p x) 0 = iteratedDeriv m (fun t : ℝ => t ^ m) 0 * p x := by
      have : (fun t : ℝ => t ^ m * p x) = fun t => p x * t ^ m := by funext t; ring
      rw [this, iteratedDeriv_const_mul_field]; ring
    rw [h4, iteratedDeriv_fun_pow_zero]; simp
  have hf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have e : res p = ((m.factorial : ℝ)⁻¹) • ∑ r : Fin m → Fin 3,
      q (fun i => EuclideanSpace.single (r i) (1 : ℝ)) • polyFun (∏ i, MvPolynomial.X (r i)) := by
    funext η
    have hx : ((η : E3)) = ∑ j, (η : E3) j • EuclideanSpace.single j (1 : ℝ) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (η : E3)]
      simp
    have h5 : q (fun _ => (η : E3)) = ∑ r : Fin m → Fin 3,
        (∏ i, (η : E3) (r i)) * q (fun i => EuclideanSpace.single (r i) (1 : ℝ)) := by
      conv_lhs => rw [hx]
      have h6 := q.toMultilinearMap.map_sum (fun (_ : Fin m) (j : Fin 3) => (η : E3) j • EuclideanSpace.single j (1 : ℝ))
      refine h6.trans (Finset.sum_congr rfl fun r _ => ?_)
      exact q.toMultilinearMap.map_smul_univ (fun i => (η : E3) (r i)) fun i => EuclideanSpace.single (r i) (1 : ℝ)
    have h7 := key (η : E3)
    rw [h5] at h7
    simp only [res, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, polyFun, map_prod, MvPolynomial.eval_X]
    rw [eq_inv_mul_iff_mul_eq₀ hf, h7]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  rw [e]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩))
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => by rw [MvPolynomial.totalDegree_X]).trans ?_
  simp

theorem SHm_le (l : ℕ) : SHm l ≤ Submodule.span ℝ (Set.range (monoFun l)) := by
  rintro _ ⟨p, hp, rfl⟩
  exact Pspan_le_mono l (hom_poly hp.1)

instance (l : ℕ) : FiniteDimensional ℝ (SHm l) := by
  haveI : FiniteDimensional ℝ (Submodule.span ℝ (Set.range (monoFun l))) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  exact Submodule.finiteDimensional_of_le (SHm_le l)

noncomputable def dl (l : ℕ) : ℕ := Module.finrank ℝ (SHm l)

theorem dl_le (l : ℕ) : dl l ≤ (l + 1) ^ 3 := by
  haveI : FiniteDimensional ℝ (Submodule.span ℝ (Set.range (monoFun l))) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  refine (Submodule.finrank_mono (SHm_le l)).trans ((finrank_range_le_card _).trans ?_)
  simp

theorem SHm_cont (l : ℕ) : ∀ f ∈ SHm l, Continuous f := by
  rintro _ ⟨p, hp, rfl⟩; exact res_cont hp

theorem exists_ON (V : Submodule ℝ (S2 → ℝ)) [FiniteDimensional ℝ V] (hc : ∀ f ∈ V, Continuous f) :
    ∃ Y : Fin (Module.finrank ℝ V) → S2 → ℝ, (∀ i, Y i ∈ V) ∧ ON sigma2 Y ∧ Submodule.span ℝ (Set.range Y) = V := by
  haveI : Measure.IsOpenPosMeasure sigma2 := by unfold sigma2; infer_instance
  have hi : ∀ f g : V, Integrable (fun x => f.1 x * g.1 x) sigma2 := fun f g =>
    integrable_S2 ((hc _ f.2).mul (hc _ g.2))
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun f g => ∫ x, f.1 x * g.1 x ∂sigma2
      conj_inner_symm := fun f g => by
        simp only [conj_trivial]; congr 1; funext x; ring
      re_inner_nonneg := fun f => integral_nonneg fun x => mul_self_nonneg _
      add_left := fun f g h => by
        rw [← integral_add (hi f h) (hi g h)]
        congr 1; funext x; simp [add_mul]
      smul_left := fun f g c => by
        simp only [conj_trivial]
        rw [← integral_const_mul]
        congr 1; funext x; simp [mul_assoc]
      definite := fun f h => by
        have h1 : Continuous fun x => f.1 x * f.1 x := (hc _ f.2).mul (hc _ f.2)
        have h2 := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (f.1 x)) (hi f f)).mp h
        have h3 : (fun x => f.1 x * f.1 x) = fun _ => 0 := (Continuous.ae_eq_iff_eq sigma2 h1 continuous_const).mp h2
        apply Subtype.ext; funext x
        have := congrFun h3 x
        simpa using this }
  letI : NormedAddCommGroup V := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  let b := stdOrthonormalBasis ℝ V
  refine ⟨fun i => (b i).1, fun i => (b i).2, fun i j => ?_, ?_⟩
  · have := b.inner_eq_ite i j
    rw [Matrix.one_apply]; exact this
  · have h1 : Submodule.span ℝ (Set.range b) = ⊤ := by
      rw [← b.coe_toBasis]; exact b.toBasis.span_eq
    have h2 := congrArg (Submodule.map V.subtype) h1
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h2
    exact h2

theorem exists_harm (l : ℕ) : ∃ p : Fin (dl l) → E3 → ℝ, (∀ i, SH l (p i)) ∧ ON sigma2 (fun i => res (p i)) ∧
    Submodule.span ℝ (Set.range fun i => res (p i)) = SHm l := by
  obtain ⟨Y, h1, h2, h3⟩ := exists_ON (SHm l) (SHm_cont l)
  choose p hp he using h1
  have e : (fun i => res (p i)) = Y := funext fun i => (he i).symm
  have h2' : ON sigma2 (fun i => res (p i)) := by rw [e]; exact h2
  have h3' : Submodule.span ℝ (Set.range fun i => res (p i)) = SHm l := by rw [e]; exact h3
  exact ⟨p, hp, h2', h3'⟩

/-- The fixed family `p_{l,i}`. -/
noncomputable def ph (l : ℕ) : Fin (dl l) → E3 → ℝ := (exists_harm l).choose
theorem ph_SH (l : ℕ) (i : Fin (dl l)) : SH l (ph l i) := (exists_harm l).choose_spec.1 i
theorem ph_ON (l : ℕ) (i j : Fin (dl l)) : ∫ x, res (ph l i) x * res (ph l j) x ∂sigma2 = if i = j then 1 else 0 := by
  have := (exists_harm l).choose_spec.2.1 i j
  rw [Matrix.one_apply] at this; exact this
theorem ph_span (l : ℕ) : Submodule.span ℝ (Set.range fun i => res (ph l i)) = SHm l :=
  (exists_harm l).choose_spec.2.2

/-- The index set `{(l,i) : l ≤ n, i < d_l}`, corresponding to `(l,m)` in the paper, with `d = (n+1)²` elements. -/
abbrev WI (n : ℕ) := Σ l : Fin (n + 1), Fin (dl l)

theorem ph_ON' {n : ℕ} (a b : WI n) :
    ∫ x, res (ph a.1 a.2) x * res (ph b.1 b.2) x ∂sigma2 = if a = b then 1 else 0 := by
  obtain ⟨l, i⟩ := a; obtain ⟨m, j⟩ := b
  by_cases h : l = m
  · subst h
    rw [ph_ON]; simp
  · have h' : (l : ℕ) ≠ m := fun e => h (Fin.ext e)
    rw [SH_orth h' (ph_SH l i) (ph_SH m j), if_neg]
    intro e; exact h (congrArg Sigma.fst e)

theorem WI_card (n : ℕ) : Fintype.card (WI n) ≤ (n + 1) ^ 4 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc ∑ l : Fin (n + 1), dl l ≤ ∑ _l : Fin (n + 1), (n + 1) ^ 3 := by
        gcongr with l _
        exact (dl_le l).trans (Nat.pow_le_pow_left (by omega) 3)
    _ = (n + 1) ^ 4 := by simp; ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.exists_harm
#print axioms PaperVerify.IM8.ph_ON'
#print axioms PaperVerify.IM8.WI_card
