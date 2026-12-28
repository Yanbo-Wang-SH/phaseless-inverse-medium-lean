import PaperVerify.IM8DfLemma

/-!
# lem:decay, moving combination of measurements

Column family `a : Fin k → E` (`E` a real Hilbert space). Fix a base point `A₀` (Gram determinant `> 0`) and `c₀`
with `|Σc₀ⱼA₀ⱼ| = 1`.
**`mov_coef`**: there are an orthonormal family `e`, an index `i₀` and a coefficient function
`cc : (Fin k → E) → Fin k → ℝ` (cofactors divided by `±𝒱(A₀)`) such that
* `⟨Σⱼ cc(a)ⱼaⱼ, x⟩ = σ det[⟨aⱼ, fᵢ⟩]`, where `f` is `e` with its `i₀`-th member replaced by `x`, and
  `|σ| = 𝒱(A₀)^{-1}`;
* `cc(A₀) = c₀`.
Hence along any curve `a(τ)` the derivatives of `v(τ) = Σ cc(a(τ))ⱼaⱼ(τ)` are controlled by derivatives of frame
determinants (lem:diff), and no `λ^{-1}` appears; this replaces the projection onto the moving span in the paper.
`mov_bound`: `|⟨v, x⟩| ≤ K|x|` need only be checked for unit `x` orthogonal to the other `eᵢ`.
-/

open Matrix

namespace PaperVerify.IM8

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def frM {k : ℕ} (a : Fin k → E) (f : Fin k → E) : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => inner ℝ (a j) (f i)

noncomputable def cc {k : ℕ} (σ : ℝ) (e : Fin k → E) (i0 : Fin k) (a : Fin k → E) (j : Fin k) : ℝ :=
  σ * ((frM a e).updateRow i0 (Pi.single j 1)).det

theorem cc_inner {k : ℕ} (σ : ℝ) (e : Fin k → E) (i0 : Fin k) (a : Fin k → E) (x : E) :
    inner ℝ (∑ j, cc σ e i0 a j • a j) x = σ * (frM a (Function.update e i0 x)).det := by
  have h1 : frM a (Function.update e i0 x) = (frM a e).updateRow i0 fun j => inner ℝ (a j) x := by
    ext i j
    by_cases h : i = i0
    · subst h; rw [Matrix.updateRow_self, frM, Matrix.of_apply, Function.update_self]
    · rw [Matrix.updateRow_ne h, frM, frM, Matrix.of_apply, Matrix.of_apply, Function.update_of_ne h]
  rw [h1, Matrix.det_eq_sum_mul_adjugate_row _ i0, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, cc, Matrix.updateRow_self, Matrix.adjugate_apply, Matrix.updateRow_idem]; ring

theorem frM_dup {k : ℕ} (e : Fin k → E) {i0 i : Fin k} (h : i ≠ i0) (a : Fin k → E) : (frM a (Function.update e i0 (e i))).det = 0 := by
  refine Matrix.det_zero_of_row_eq h.symm ?_
  funext j
  simp only [frM, Matrix.of_apply, Function.update_self, Function.update_of_ne h]

theorem mov_coef {k : ℕ} (A0 : Fin k → E) (hd : 0 < (Matrix.gram ℝ A0).det) (c0 : Fin k → ℝ) (hu : ‖∑ j, c0 j • A0 j‖ = 1) :
    ∃ (e : Fin k → E) (i0 : Fin k) (σ : ℝ), Orthonormal ℝ e ∧ |σ| = (Real.sqrt (Matrix.gram ℝ A0).det)⁻¹ ∧ cc σ e i0 A0 = c0 := by
  classical
  have hli : LinearIndependent ℝ A0 := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push_neg at hne
    have h0 : (Matrix.gram ℝ A0).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨g, fun h => ?_, ?_⟩
      · obtain ⟨i, hi⟩ := hne; exact hi (congrFun h i)
      · funext i
        rw [Matrix.mulVec, dotProduct]
        have : ∑ j, inner ℝ (A0 i) (A0 j) * g j = inner ℝ (A0 i) (∑ j, g j • A0 j) := by
          rw [inner_sum]; exact Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_right, mul_comm]
        simp only [Matrix.gram_apply]
        rw [this, hg, inner_zero_right]; rfl
    exact hd.ne' h0
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℝ E, U = Submodule.span ℝ (Set.range A0) := ⟨_, rfl⟩
  haveI : FiniteDimensional ℝ U := by rw [hU]; exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hfr : Module.finrank ℝ U = Fintype.card (Fin k) := by rw [hU]; exact finrank_span_eq_card hli
  have hAU : ∀ j, A0 j ∈ U := fun j => by rw [hU]; exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨u0, hu0⟩ : ∃ u0, u0 = ∑ j, c0 j • A0 j := ⟨_, rfl⟩
  have hu0U : u0 ∈ U := by rw [hu0]; exact U.sum_mem fun j _ => U.smul_mem _ (hAU j)
  rw [← hu0] at hu
  obtain ⟨i0⟩ : Nonempty (Fin k) := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [hu0, Fintype.sum_empty, norm_zero] at hu; exact zero_ne_one hu
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := U) (ι := Fin k) hfr (v := fun _ => ⟨u0, hu0U⟩) (s := {i0}) (by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [Set.mem_singleton_iff] at hi hj
    subst hi; subst hj
    rw [ite_eq_left rfl]
    change inner ℝ u0 u0 = (1 : ℝ)
    rw [real_inner_self_eq_norm_sq, hu]; norm_num)
  obtain ⟨e, he⟩ : ∃ e : Fin k → E, ∀ i, e i = (b i : E) := ⟨_, fun _ => rfl⟩
  have heo : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]; intro i j
    have := orthonormal_iff_ite.mp b.orthonormal i j
    rw [Submodule.coe_inner] at this; rw [he, he]; exact this
  have hei0 : e i0 = u0 := by rw [he, hb i0 rfl]
  have hexp : ∀ x ∈ U, x = ∑ i, inner ℝ (e i) x • e i := by
    intro x hx
    have := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, b.repr_apply_apply, Submodule.coe_inner] at this
    simp_rw [he]; exact this.symm
  have hsq : (frM A0 e).det ^ 2 = (Matrix.gram ℝ A0).det := by
    have h1 : Matrix.gram ℝ A0 = (frM A0 e)ᵀ * frM A0 e := by
      ext i j
      rw [Matrix.gram_apply, Matrix.mul_apply]
      conv_lhs => rw [hexp _ (hAU j)]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [real_inner_smul_right, Matrix.transpose_apply, frM, Matrix.of_apply, Matrix.of_apply, real_inner_comm (A0 j) (e l)]; ring
    rw [h1, Matrix.det_mul, Matrix.det_transpose, pow_two]
  have hdne : (frM A0 e).det ≠ 0 := fun h => by rw [h] at hsq; norm_num at hsq; linarith
  refine ⟨e, i0, (frM A0 e).det⁻¹, heo, ?_, ?_⟩
  · rw [abs_inv, ← hsq, Real.sqrt_sq_eq_abs]
  · -- `v(A₀) = u₀`
    obtain ⟨c, hc⟩ : ∃ c, c = cc (frM A0 e).det⁻¹ e i0 A0 := ⟨_, rfl⟩
    have h1 : ∀ i, inner ℝ (∑ j, c j • A0 j) (e i) = if i = i0 then (1 : ℝ) else 0 := by
      intro i
      rw [hc, cc_inner]
      by_cases h : i = i0
      · subst h; rw [Function.update_eq_self, inv_mul_cancel₀ hdne, ite_eq_left rfl]
      · rw [frM_dup e h, mul_zero, ite_eq_right h]
    have h2 : ∑ j, c j • A0 j = u0 := by
      rw [hexp _ (U.sum_mem fun j _ => U.smul_mem _ (hAU j))]
      simp_rw [real_inner_comm _ (e _), h1]
      simp [hei0]
    have h3 : ∑ j, (c j - c0 j) • A0 j = 0 := by
      simp_rw [sub_smul]; rw [Finset.sum_sub_distrib, h2, hu0, sub_self]
    rw [← hc]; funext j
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h3 j)

/-- The norm need only be tested on unit vectors orthogonal to the other `eᵢ`. -/
theorem mov_bound {k : ℕ} {e : Fin k → E} (he : Orthonormal ℝ e) (i0 : Fin k) {v : E} (hv : ∀ i, i ≠ i0 → inner ℝ v (e i) = (0 : ℝ)) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x : E, ‖x‖ = 1 → Orthonormal ℝ (Function.update e i0 x) → |inner ℝ v x| ≤ K) : ‖v‖ ≤ K := by
  classical
  rcases eq_or_ne v 0 with rfl | hv0
  · simpa using hK
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  obtain ⟨x, hx⟩ : ∃ x, x = ‖v‖⁻¹ • v := ⟨_, rfl⟩
  have hx1 : ‖x‖ = 1 := by rw [hx, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hxe : ∀ i, i ≠ i0 → inner ℝ x (e i) = (0 : ℝ) := fun i hi => by rw [hx, real_inner_smul_left, hv i hi, mul_zero]
  have ho : Orthonormal ℝ (Function.update e i0 x) := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i = i0 <;> by_cases hj : j = i0
    · subst hi; subst hj; rw [Function.update_self, real_inner_self_eq_norm_sq, hx1, ite_eq_left rfl]; norm_num
    · subst hi; rw [Function.update_self, Function.update_of_ne hj, hxe j hj, ite_eq_right (Ne.symm hj)]
    · subst hj; rw [Function.update_self, Function.update_of_ne hi, real_inner_comm, hxe i hi, ite_eq_right hi]
    · rw [Function.update_of_ne hi, Function.update_of_ne hj]; exact orthonormal_iff_ite.mp he i j
  have h1 := h x hx1 ho
  rw [hx, real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul, abs_of_pos hn] at h1
  exact h1

/-- A frame determinant is at most `√det Gram`. -/
theorem frM_le {k : ℕ} (a : Fin k → E) {f : Fin k → E} (hf : Orthonormal ℝ f) : |(frM a f).det| ≤ Real.sqrt (Matrix.gram ℝ a).det := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℝ E, U = Submodule.span ℝ (Set.range a ∪ Set.range f) := ⟨_, rfl⟩
  haveI : FiniteDimensional ℝ U := by rw [hU]; exact FiniteDimensional.span_of_finite ℝ ((Set.finite_range _).union (Set.finite_range _))
  have haU : ∀ j, a j ∈ U := fun j => by rw [hU]; exact Submodule.subset_span (Or.inl ⟨j, rfl⟩)
  have hfU : ∀ j, f j ∈ U := fun j => by rw [hU]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  let b := stdOrthonormalBasis ℝ U
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin (Module.finrank ℝ U)) (Fin k) ℝ, A = Matrix.of fun i j => inner ℝ (b i) (⟨a j, haU j⟩ : U) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin (Module.finrank ℝ U)) (Fin k) ℝ, W = Matrix.of fun i j => inner ℝ (b i) (⟨f j, hfU j⟩ : U) := ⟨_, rfl⟩
  have key : ∀ x y : U, ∑ i, inner ℝ (b i) x * inner ℝ (b i) y = inner ℝ x y := fun x y => by
    rw [← b.sum_inner_mul_inner x y]; exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm x (b i)]
  have h1 : Wᵀ * W = 1 := by
    ext i j
    rw [Matrix.mul_apply, hW]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [key, Submodule.coe_inner, Matrix.one_apply]; exact orthonormal_iff_ite.mp hf i j
  have h2 : Aᵀ * A = Matrix.gram ℝ a := by
    ext i j
    rw [Matrix.mul_apply, hA]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [key, Submodule.coe_inner, Matrix.gram_apply]
  have h3 : (Aᵀ * W)ᵀ = frM a f := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.mul_apply, hA, hW]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [key, Submodule.coe_inner]; rfl
  have h4 := frame_le A W h1
  rw [h2, ← Matrix.det_transpose (Aᵀ * W), h3] at h4
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h4

end PaperVerify.IM8

#print axioms PaperVerify.IM8.mov_coef
#print axioms PaperVerify.IM8.mov_bound
#print axioms PaperVerify.IM8.frM_le
