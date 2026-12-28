import Mathlib

/-!
# A concrete model of Hilbert exterior powers (real, complex, infinite-dimensional)

`H = ℓ²(ι;ℂ)`. `tens x ∈ ℓ²(ι^k;ℂ)` is `x₁⊗⋯⊗x_k`, and `wdg x = (k!)^{-1/2} Σ_σ sgn σ · x_{σ1}⊗⋯⊗x_{σk}`.
* `tens_inner`, `tens_norm`;
* **`wdg_inner`**: `⟪∧x, ∧y⟫ = det(⟪x_i, y_j⟫)`;
* `wdg_norm_le`: `‖∧x‖ ≤ k!∏‖x_j‖`;
* `wdg_differentiableOn`: holomorphic columns ⇒ holomorphic exterior product.
-/

open scoped ComplexInnerProductSpace

namespace PaperVerify.IM8

variable {ι : Type*}

theorem prod_sum_fin (k : ℕ) (u : Fin k → ι → ℂ) (hu : ∀ j, Summable fun i => ‖u j i‖) :
    (Summable fun f : Fin k → ι => ‖∏ j, u j (f j)‖) ∧
      ∑' f : Fin k → ι, ∏ j, u j (f j) = ∏ j, ∑' i, u j i := by
  induction k with
  | zero =>
      haveI : Unique (Fin 0 → ι) := Pi.uniqueOfIsEmpty _
      refine ⟨(hasSum_unique _).summable, ?_⟩
      simp
  | succ k ih =>
      obtain ⟨h1, h2⟩ := ih (fun j => u j.succ) fun j => hu j.succ
      obtain ⟨E, hE⟩ : ∃ E : ι × (Fin k → ι) ≃ (Fin (k + 1) → ι),
          ∀ p, E p 0 = p.1 ∧ ∀ j : Fin k, E p j.succ = p.2 j :=
        ⟨Fin.consEquiv fun _ : Fin (k + 1) => ι, fun p => ⟨rfl, fun j => rfl⟩⟩
      have e : ∀ p : ι × (Fin k → ι), ∏ j, u j (E p j) = u 0 p.1 * ∏ j, u (Fin.succ j) (p.2 j) := by
        intro p
        rw [Fin.prod_univ_succ, (hE p).1]
        congr 1
        exact Finset.prod_congr rfl fun j _ => by rw [(hE p).2 j]
      have hs : Summable fun p : ι × (Fin k → ι) => ‖u 0 p.1 * ∏ j, u (Fin.succ j) (p.2 j)‖ :=
        Summable.mul_norm (f := u 0) (g := fun f : Fin k → ι => ∏ j, u (Fin.succ j) (f j)) (hu 0) h1
      constructor
      · rw [← E.summable_iff]
        refine hs.congr fun p => ?_
        simp only [Function.comp]
        rw [e p]
      · have h3 : ∑' f : Fin (k + 1) → ι, ∏ j, u j (f j) = ∑' p, ∏ j, u j (E p j) :=
          (E.tsum_eq fun f => ∏ j, u j (f j)).symm
        have h4 : (∑' i, u 0 i) * ∑' f : Fin k → ι, ∏ j, u (Fin.succ j) (f j) =
            ∑' p : ι × (Fin k → ι), u 0 p.1 * ∏ j, u (Fin.succ j) (p.2 j) :=
          tsum_mul_tsum_of_summable_norm (f := u 0) (g := fun f : Fin k → ι => ∏ j, u (Fin.succ j) (f j)) (hu 0) h1
        rw [h3, Fin.prod_univ_succ, ← h2, h4]
        exact tsum_congr e

noncomputable abbrev L2C (ι : Type*) := lp (fun _ : ι => ℂ) 2

theorem l2c_summable (x : L2C ι) : Summable fun i => ‖x i‖ ^ 2 := by
  have := (lp.memℓp x).summable (by norm_num)
  simpa using this

theorem mem_l2c {κ : Type*} {g : κ → ℂ} (hg : Summable fun i => ‖g i‖ ^ 2) : Memℓp g 2 := by
  apply memℓp_gen
  simpa using hg

theorem tens_mem {k : ℕ} (x : Fin k → L2C ι) :
    Memℓp (fun f : Fin k → ι => ∏ j, x j (f j)) 2 := by
  apply mem_l2c
  have h := (prod_sum_fin k (fun j i => ((‖x j i‖ ^ 2 : ℝ) : ℂ)) fun j => by
    simpa using l2c_summable (x j)).1
  refine h.congr fun f => ?_
  rw [norm_prod, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp

noncomputable def tens {k : ℕ} (x : Fin k → L2C ι) : L2C (Fin k → ι) := ⟨_, tens_mem x⟩

@[simp] theorem tens_apply {k : ℕ} (x : Fin k → L2C ι) (f : Fin k → ι) : tens x f = ∏ j, x j (f j) := rfl

theorem tens_inner {k : ℕ} (x y : Fin k → L2C ι) : ⟪tens x, tens y⟫ = ∏ j, ⟪x j, y j⟫ := by
  have hs : ∀ j, Summable fun i => ‖(⟪x j i, y j i⟫ : ℂ)‖ := fun j =>
    Summable.norm (lp.summable_inner (𝕜 := ℂ) (x j) (y j))
  have h := (prod_sum_fin k (fun j i => (⟪x j i, y j i⟫ : ℂ)) hs).2
  simp only [lp.inner_eq_tsum]
  rw [← h]
  refine tsum_congr fun f => ?_
  simp only [tens_apply, RCLike.inner_apply, map_prod, ← Finset.prod_mul_distrib]

theorem tens_norm {k : ℕ} (x : Fin k → L2C ι) : ‖tens x‖ = ∏ j, ‖x j‖ := by
  have h := tens_inner x x
  simp only [inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖tens x‖ ^ 2 = (∏ j, ‖x j‖) ^ 2 := by
    rw [← Finset.prod_pow]; exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).mp h2

theorem prod_upd {k : ℕ} (inst : DecidableEq (Fin k)) (x : Fin k → L2C ι) (i : Fin k) (c : L2C ι)
    (f : Fin k → ι) : tens (@Function.update _ _ inst x i c) f =
      c (f i) * ∏ j ∈ Finset.univ.erase i, x j (f j) := by
  rw [tens_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · rw [Function.update_self]
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

noncomputable def tensL (k : ℕ) : MultilinearMap (RingHom.id ℂ) (fun _ : Fin k => L2C ι) (L2C (Fin k → ι)) where
  toFun := tens
  map_update_add' := by
    intro inst x i a b
    apply lp.ext
    funext f
    have h1 := prod_upd inst x i (a + b) f
    have h2 := prod_upd inst x i a f
    have h3 := prod_upd inst x i b f
    have h4 : (a + b) (f i) = a (f i) + b (f i) := rfl
    have h5 : (tens (@Function.update _ _ inst x i a) + tens (@Function.update _ _ inst x i b)) f =
      tens (@Function.update _ _ inst x i a) f + tens (@Function.update _ _ inst x i b) f := rfl
    rw [h1, h5, h2, h3, h4, add_mul]
  map_update_smul' := by
    intro inst x i a b
    apply lp.ext
    funext f
    have h1 := prod_upd inst x i (a • b) f
    have h2 := prod_upd inst x i b f
    have h4 : (a • b) (f i) = a * b (f i) := rfl
    have h5 : (a • tens (@Function.update _ _ inst x i b)) f =
      a * tens (@Function.update _ _ inst x i b) f := rfl
    change _ = (a • tens (@Function.update _ _ inst x i b)) f
    rw [h1, h5, h2, h4, mul_assoc]

/-- `⊗` as a continuous multilinear map. -/
noncomputable def tensM (k : ℕ) : ContinuousMultilinearMap ℂ (fun _ : Fin k => L2C ι) (L2C (Fin k → ι)) :=
  (tensL k).mkContinuous 1 fun x => by
    rw [one_mul]; exact (tens_norm x).le

theorem tensM_apply {k : ℕ} (x : Fin k → L2C ι) : tensM k x = tens x := rfl

noncomputable def wdg {k : ℕ} (x : Fin k → L2C ι) : L2C (Fin k → ι) :=
  (((Real.sqrt k.factorial)⁻¹ : ℝ) : ℂ) •
    ∑ σ : Equiv.Perm (Fin k), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) • tens fun j => x (σ j)

theorem sign_norm {k : ℕ} (σ : Equiv.Perm (Fin k)) : ‖(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem wdg_norm_le {k : ℕ} (x : Fin k → L2C ι) : ‖wdg x‖ ≤ k.factorial * ∏ j, ‖x j‖ := by
  have hf : (1 : ℝ) ≤ Real.sqrt k.factorial := by
    rw [Real.one_le_sqrt]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr k.factorial_ne_zero
  have h1 : ‖∑ σ : Equiv.Perm (Fin k), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) • tens fun j => x (σ j)‖ ≤
      k.factorial * ∏ j, ‖x j‖ := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
        ‖(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) • tens fun j => x (σ j)‖ ≤ ∏ j, ‖x j‖ := by
      intro σ _
      rw [norm_smul, sign_norm, one_mul, tens_norm]
      exact (Equiv.prod_comp σ fun j => ‖x j‖).le
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [wdg, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc _ ≤ 1 * (k.factorial * ∏ j, ‖x j‖) := by
        gcongr
        exact inv_le_one_of_one_le₀ hf
    _ = _ := one_mul _

theorem wdg_inner {k : ℕ} (x y : Fin k → L2C ι) :
    ⟪wdg x, wdg y⟫ = Matrix.det (Matrix.of fun i j => ⟪x i, y j⟫) := by
  set A : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => ⟪x i, y j⟫ with hA
  have hin : ∀ σ : Equiv.Perm (Fin k),
      ∑ τ : Equiv.Perm (Fin k), (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ) * ∏ j, ⟪x (σ j), y (τ j)⟫ =
        (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * A.det := by
    intro σ
    rw [← Matrix.det_permute σ A, ← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp [hA]
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hsq : ((Real.sqrt k.factorial : ℝ) : ℂ) * ((Real.sqrt k.factorial : ℝ) : ℂ) = k.factorial := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp
  rw [wdg, wdg, inner_smul_left, inner_smul_right, sum_inner]
  have h1 : ∀ σ : Equiv.Perm (Fin k), ⟪(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) • tens (fun j => x (σ j)),
      ∑ τ : Equiv.Perm (Fin k), (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ) • tens fun j => y (τ j)⟫ = A.det := by
    intro σ
    rw [inner_smul_left, inner_sum]
    simp only [inner_smul_right, tens_inner]
    rw [hin σ]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, Complex.conj_ofReal]
  push_cast
  have hs0 : ((Real.sqrt k.factorial : ℝ) : ℂ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hsq; exact hk hsq.symm
  rw [← hsq]
  field_simp

theorem wdg_differentiableOn {k : ℕ} {x : Fin k → ℂ → L2C ι} {s : Set ℂ}
    (hx : ∀ j, DifferentiableOn ℂ (x j) s) : DifferentiableOn ℂ (fun z => wdg fun j => x j z) s := by
  have h2 : Differentiable ℂ (tensM (ι := ι) k) := fun z => ((tensM k).hasFDerivAt z).differentiableAt
  have h3 : ∀ σ : Equiv.Perm (Fin k), DifferentiableOn ℂ
      (fun z => (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) • tens fun j => x (σ j) z) s := by
    intro σ
    have h1 : DifferentiableOn ℂ (fun z => fun j => x (σ j) z) s := differentiableOn_pi.mpr fun j => hx (σ j)
    have h4 : DifferentiableOn ℂ (fun z => tens fun j => x (σ j) z) s := h2.comp_differentiableOn h1
    exact DifferentiableOn.const_smul h4 (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)
  have h5 : DifferentiableOn ℂ (fun z => ∑ σ : Equiv.Perm (Fin k),
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) • tens fun j => x (σ j) z) s :=
    DifferentiableOn.fun_sum fun σ _ => h3 σ
  exact DifferentiableOn.const_smul h5 (((Real.sqrt k.factorial)⁻¹ : ℝ) : ℂ)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.wdg_inner
#print axioms PaperVerify.IM8.wdg_norm_le
#print axioms PaperVerify.IM8.wdg_differentiableOn
