import Mathlib

/-!
# Fekete points (the linear algebra part of lem:born-sample)

Let `V` be the span of bounded functions `w_1,…,w_N` on `T` (dimension `d ≤ N`). Choose `d` points of `T` at which
`|det(ψ_i(z_j))|` exceeds half of its supremum (`ψ` a basis of `V`); then the Lagrange functions `ℓ_j` are
`≤ 2` on `T`, so `sup_T |g| ≤ 2 Σ_j |g(z_j)|` for `g ∈ V` (the first inequality of (eq:fekete)).

* `exists_pts_det_ne`: for a basis of a finite-dimensional subspace of `T → 𝕜`, the evaluation matrix at
  suitable points is nonsingular;
* **`fekete`**.
-/

open Module Submodule Matrix

namespace PaperVerify.IM8

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*}

/-- The evaluation matrix of a basis of a finite-dimensional function space is nonsingular at some points. -/
theorem exists_pts_det_ne {T : Type*} (V : Submodule 𝕜 (T → 𝕜)) [FiniteDimensional 𝕜 V]
    {d : ℕ} (ψ : Basis (Fin d) 𝕜 V) :
    ∃ t : Fin d → T, (Matrix.of fun i j => (ψ i : T → 𝕜) (t j)).det ≠ 0 := by
  classical
  let ev : T → Dual 𝕜 V := fun x => (LinearMap.proj x).comp V.subtype
  have hev : ∀ x (v : V), ev x v = (v : T → 𝕜) x := fun x v => rfl
  -- `ev` spans the dual space
  have hspan : span 𝕜 (Set.range ev) = ⊤ := by
    by_contra hne
    have hlt : span 𝕜 (Set.range ev) < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨f, hf0, hf⟩ := exists_dual_map_eq_bot_of_lt_top hlt inferInstance
    obtain ⟨v, rfl⟩ := (evalEquiv 𝕜 V).surjective f
    have hv : v = 0 := by
      apply Subtype.ext; funext x
      have : (evalEquiv 𝕜 V v) (ev x) = 0 := by
        have hm : ev x ∈ span 𝕜 (Set.range ev) := subset_span ⟨x, rfl⟩
        have := Submodule.mem_map_of_mem (f := (evalEquiv 𝕜 V v : Dual 𝕜 (Dual 𝕜 V))) hm
        rw [hf] at this; exact (Submodule.mem_bot 𝕜).mp this
      simpa [evalEquiv_apply, Dual.eval_apply, hev] using this
    exact hf0 (by rw [hv, map_zero])
  -- extract a basis from the spanning family
  obtain ⟨b, hbs, hbsp, hbli⟩ := exists_linearIndependent 𝕜 (Set.range ev)
  rw [hspan] at hbsp
  haveI : Fintype b := hbli.setFinite.fintype
  let B : Basis b 𝕜 (Dual 𝕜 V) := Basis.mk hbli (by rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hbsp])
  have hcard : Fintype.card b = d := by
    have h1 := Module.finrank_eq_card_basis B
    rw [Subspace.dual_finrank_eq, Module.finrank_eq_card_basis ψ, Fintype.card_fin] at h1
    exact h1.symm
  let e : Fin d ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hpt : ∀ j : Fin d, ∃ x, ev x = (e j : Dual 𝕜 V) := fun j => hbs (e j).2
  choose t ht using hpt
  refine ⟨t, ?_⟩
  have hli : LinearIndependent 𝕜 (fun j => ev (t j)) := by
    have : (fun j => ev (t j)) = (fun x : b => (x : Dual 𝕜 V)) ∘ e := funext fun j => ht j
    rw [this]; exact hbli.comp e e.injective
  have hli2 := hli.map' ψ.dualBasis.equivFun.toLinearMap ψ.dualBasis.equivFun.ker
  have hU : IsUnit (Matrix.of fun i j => (ψ i : T → 𝕜) (t j)) := by
    rw [← Matrix.linearIndependent_col_iff_isUnit]
    convert hli2 using 1
    funext j i
    simp [Matrix.col, Basis.equivFun_apply, Basis.dualBasis_repr, hev]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hU).ne_zero

theorem det_norm_le {d : ℕ} (A : Matrix (Fin d) (Fin d) 𝕜) {c : ℝ} (hc : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A.det‖ ≤ d.factorial * c ^ d := by
  have h := Matrix.det_le (abv := NormedField.toAbsoluteValue 𝕜) (A := A) (x := c) (fun i j => hc i j)
  simpa [Fintype.card_fin, nsmul_eq_mul] using h

set_option maxHeartbeats 1000000 in
/-- **Fekete points**. -/
theorem fekete {ι : Type*} [Fintype ι] (T : Set X) (w : ι → X → 𝕜) (hb : ∀ i, ∃ M, ∀ x ∈ T, ‖w i x‖ ≤ M) :
    ∃ (d : ℕ) (z : Fin d → X), d ≤ Fintype.card ι ∧ Function.Injective z ∧ (∀ j, z j ∈ T) ∧
      ∀ a : ι → 𝕜, ∀ x ∈ T, ‖∑ i, a i * w i x‖ ≤ 2 * ∑ j, ‖∑ i, a i * w i (z j)‖ := by
  classical
  let wT : ι → (T → 𝕜) := fun i x => w i x
  let V : Submodule 𝕜 (T → 𝕜) := span 𝕜 (Set.range wT)
  haveI : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
  obtain ⟨d, ψ, hd⟩ : ∃ d, ∃ _ψ : Basis (Fin d) 𝕜 V, d ≤ Fintype.card ι :=
    ⟨_, Module.finBasis 𝕜 V, finrank_range_le_card wT⟩
  -- the basis is bounded
  choose M hM using hb
  have hψb : ∃ c, 0 ≤ c ∧ ∀ i (x : T), ‖(ψ i : T → 𝕜) x‖ ≤ c := by
    have hc : ∀ i, ∃ c : ι → 𝕜, ∑ n, c n • wT n = (ψ i : T → 𝕜) := fun i =>
      (Submodule.mem_span_range_iff_exists_fun 𝕜).mp (ψ i).2
    choose cf hcf using hc
    refine ⟨∑ i, ∑ n, ‖cf i n‖ * |M n|, by positivity, fun i x => ?_⟩
    rw [← hcf i]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n, ‖cf i n * wT n x‖ ≤ ∑ n, ‖cf i n‖ * |M n| := Finset.sum_le_sum fun n _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((hM n x x.2).trans (le_abs_self _)) (norm_nonneg _)
      _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ n, ‖cf i n‖ * |M n|) (fun i _ => by positivity)
          (Finset.mem_univ i)
  obtain ⟨c, hc0, hc⟩ := hψb
  let D : (Fin d → T) → 𝕜 := fun t => (Matrix.of fun i j => (ψ i : T → 𝕜) (t j)).det
  have hDb : ∀ t, ‖D t‖ ≤ d.factorial * c ^ d := fun t => det_norm_le _ fun i j => hc i (t j)
  have hbdd : BddAbove (Set.range fun t => ‖D t‖) := ⟨_, by rintro _ ⟨t, rfl⟩; exact hDb t⟩
  set S := sSup (Set.range fun t => ‖D t‖) with hS
  obtain ⟨t0, ht0⟩ := exists_pts_det_ne V ψ
  haveI : Nonempty (Fin d → T) := ⟨t0⟩
  have hS0 : 0 < S := lt_of_lt_of_le (norm_pos_iff.mpr ht0) (le_csSup hbdd ⟨t0, rfl⟩)
  obtain ⟨_, ⟨ts, rfl⟩, hts⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) (half_lt_self hS0)
  have hts0 : 0 < ‖D ts‖ := lt_trans (by positivity) hts
  set A : Matrix (Fin d) (Fin d) 𝕜 := Matrix.of fun i j => (ψ i : T → 𝕜) (ts j) with hA
  have hAD : A.det = D ts := rfl
  have hAne : A.det ≠ 0 := by rw [hAD]; exact norm_pos_iff.mp hts0
  -- Lagrange functions
  let ℓ : T → Fin d → 𝕜 := fun x j => cramer A (fun i => (ψ i : T → 𝕜) x) j / A.det
  have hℓb : ∀ x j, ‖ℓ x j‖ ≤ 2 := fun x j => by
    have h1 : cramer A (fun i => (ψ i : T → 𝕜) x) j = D (Function.update ts j x) := by
      rw [cramer_apply]; congr 1
      ext i k
      by_cases hk : k = j
      · subst hk; simp [Matrix.updateCol_self, Function.update_self]
      · simp [Matrix.updateCol_ne hk, Function.update_of_ne hk, hA]
    have h2 : ‖D (Function.update ts j x)‖ ≤ S := le_csSup hbdd ⟨_, rfl⟩
    simp only [ℓ, norm_div, h1, hAD]
    rw [div_le_iff₀ hts0]; linarith
  have hℓi : ∀ x i, ∑ j, (ψ i : T → 𝕜) (ts j) * ℓ x j = (ψ i : T → 𝕜) x := fun x i => by
    have h := congrFun (mulVec_cramer A (fun i => (ψ i : T → 𝕜) x)) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    have h2 : ∑ j, (ψ i : T → 𝕜) (ts j) * cramer A (fun i => (ψ i : T → 𝕜) x) j =
        A.det * (ψ i : T → 𝕜) x := h
    simp only [ℓ, mul_div_assoc', ← Finset.sum_div, div_eq_iff hAne]
    rw [h2, mul_comm]
  have hV : ∀ v : V, ∀ x : T, (v : T → 𝕜) x = ∑ j, (v : T → 𝕜) (ts j) * ℓ x j := fun v x => by
    have hv := ψ.sum_repr v
    have hv' : (v : T → 𝕜) = ∑ i, ψ.repr v i • (ψ i : T → 𝕜) := by
      conv_lhs => rw [← hv]
      simp only [Submodule.coe_sum, Submodule.coe_smul]
    rw [hv']
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hℓi x i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨d, fun j => (ts j : X), hd, ?_, fun j => (ts j).2, fun a x hx => ?_⟩
  · intro j k hjk
    by_contra hne
    apply hAne
    refine Matrix.det_zero_of_column_eq hne fun i => ?_
    simp only [hA, Matrix.of_apply]
    rw [Subtype.ext hjk]
  · let g : V := ⟨∑ n, a n • wT n, Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (subset_span ⟨n, rfl⟩)⟩
    have hg : ∀ y : T, (g : T → 𝕜) y = ∑ i, a i * w i y := fun y => by
      simp [g, wT, Finset.sum_apply]
    have e := hV g ⟨x, hx⟩
    rw [hg] at e
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hg, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hℓb _ j) (norm_nonneg _)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.fekete
