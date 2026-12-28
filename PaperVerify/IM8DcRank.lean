import Mathlib

/-!
# lem:rank: rank estimate for symmetric tests (c = 1/24)

`lem:rank`: let `B, D ∈ ℝ^{d×r}`, `BᵀB = I`, `τ > 0`, and let `N_τ` be the number of singular values of `D`
strictly greater than `τ` (with multiplicity). If `N_τ ≥ r/2`, there is a subspace of `Sym_r` of dimension at
least `r²/24` on which `‖sym(D Λ Bᵀ)‖ ≥ (τ/24) ‖Λ‖` (Frobenius norms).

* `cauchy_psd`: the Cauchy matrix `1/(λ_i+λ_j)` is positive semidefinite (in the paper, the step where `K'` is a
  Gram matrix);
* `spectral_count`: for a symmetric matrix `A ≤ I`, the number `p` of eigenvectors with eigenvalue `> -1/2`
  satisfies `2 tr A + n ≤ 3p` (the count `N/2 ≤ p + (N−p)/4` in the paper);
* `rank_core`: the conclusion for given orthonormal columns `V` (`VᵀV = I`, `Vᵀ DᵀD V = diag λ`, `λ_i > τ²`);
* `lem_rank`: the statement in the paper, with singular values taken as square roots of the eigenvalues of `DᵀD`.

The proof follows the paper, except that no orthonormal basis indexed by the upper triangle is used: on all
`I × I` coordinates one takes the quadratic form `tr((DΛBᵀ)²) − ½‖antisymmetric part‖²`. Its eigenvalue in the
antisymmetric directions is exactly `−1/2`, so eigenvectors with eigenvalue `> −1/2` are automatically symmetric,
and `cauchy_psd` gives the lower bound for the trace.
-/

open Matrix Finset

namespace PaperVerify.IM8.RkB

/-! ### Cauchy matrices are positive semidefinite -/

lemma cauchy_psd {ι : Type*} [Fintype ι] (l y : ι → ℝ) (hl : ∀ i, 0 < l i) :
    0 ≤ ∑ i, ∑ j, y i * y j / (l i + l j) := by
  have key : ∀ i j, ∫ t in Set.Ioi (0:ℝ), Real.exp (-(l i + l j) * t) = 1 / (l i + l j) := by
    intro i j
    rw [integral_exp_mul_Ioi (a := -(l i + l j)) (by linarith [hl i, hl j]) 0, mul_zero,
      Real.exp_zero, neg_div_neg_eq]
  have hint : ∀ i j, MeasureTheory.IntegrableOn
      (fun t : ℝ => y i * y j * Real.exp (-(l i + l j) * t)) (Set.Ioi 0) := fun i j =>
    (integrableOn_exp_mul_Ioi (a := -(l i + l j)) (by linarith [hl i, hl j]) 0).const_mul _
  have e : ∀ t : ℝ, (∑ i, y i * Real.exp (-(l i) * t)) ^ 2 =
      ∑ i, ∑ j, y i * y j * Real.exp (-(l i + l j) * t) := by
    intro t
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show -(l i + l j) * t = -(l i) * t + -(l j) * t by ring, Real.exp_add]; ring
  have h : ∑ i, ∑ j, y i * y j / (l i + l j) =
      ∫ t in Set.Ioi (0:ℝ), (∑ i, y i * Real.exp (-(l i) * t)) ^ 2 := by
    simp_rw [e]
    rw [MeasureTheory.integral_finsetSum _
      (fun i _ => MeasureTheory.integrable_finsetSum _ (fun j _ => hint i j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_finsetSum _ (fun j _ => hint i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_const_mul, key]; ring
  rw [h]
  exact MeasureTheory.integral_nonneg fun t => sq_nonneg _

/-! ### Square of the Frobenius norm -/

section Frob
variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

/-- Square of the Frobenius norm. -/
def frobSq (A : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

lemma frobSq_nonneg (A : Matrix m n ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobSq_eq_trace (A : Matrix m n ℝ) : frobSq A = (Aᵀ * A).trace := by
  simp only [frobSq, trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

lemma frobSq_eq_zero {A : Matrix m n ℝ} (h : frobSq A = 0) : A = 0 := by
  unfold frobSq at h
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j))).1 h i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (A i j))).1 h1 j
    (Finset.mem_univ _)
  rw [Matrix.zero_apply]
  exact (pow_eq_zero_iff two_ne_zero).1 h2

lemma frobSq_mul_right_orth [DecidableEq n] (N : Matrix m n ℝ) (Q : Matrix p n ℝ)
    (hQ : Qᵀ * Q = 1) : frobSq (N * Qᵀ) = frobSq N := by
  rw [frobSq_eq_trace, frobSq_eq_trace, transpose_mul, transpose_transpose,
    show Q * Nᵀ * (N * Qᵀ) = Q * (Nᵀ * N * Qᵀ) by simp only [Matrix.mul_assoc], trace_mul_comm,
    Matrix.mul_assoc, hQ, Matrix.mul_one]

lemma frobSq_symPart (M : Matrix n n ℝ) :
    frobSq ((1 / 2 : ℝ) • (M + Mᵀ)) = (frobSq M + (M * M).trace) / 2 := by
  have hs : ∑ i, ∑ j, M j i ^ 2 = ∑ i, ∑ j, M i j ^ 2 := Finset.sum_comm
  have e1 : frobSq ((1 / 2 : ℝ) • (M + Mᵀ)) =
      ∑ i, ∑ j, ((M i j ^ 2 + M j i ^ 2) / 4 + M i j * M j i / 2) := by
    unfold frobSq
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]; ring
  have e2 : (M * M).trace = ∑ i, ∑ j, M i j * M j i := by
    simp only [trace, Matrix.diag_apply, Matrix.mul_apply]
  have e3 : ∑ i, ∑ j, ((M i j ^ 2 + M j i ^ 2) / 4 + M i j * M j i / 2) =
      (∑ i, ∑ j, M i j ^ 2) / 4 + (∑ i, ∑ j, M j i ^ 2) / 4 +
        (∑ i, ∑ j, M i j * M j i) / 2 := by
    simp only [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2, e3, hs]; unfold frobSq; ring

lemma trace_sq_le (M : Matrix n n ℝ) : (M * M).trace ≤ frobSq M := by
  have hs : ∑ i, ∑ j, M j i ^ 2 = ∑ i, ∑ j, M i j ^ 2 := Finset.sum_comm
  have e2 : (M * M).trace = ∑ i, ∑ j, M i j * M j i := by
    simp only [trace, Matrix.diag_apply, Matrix.mul_apply]
  have h1 : ∑ i, ∑ j, M i j * M j i ≤ ∑ i, ∑ j, (M i j ^ 2 + M j i ^ 2) / 2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      nlinarith [sq_nonneg (M i j - M j i)]
  have h2 : ∑ i, ∑ j, (M i j ^ 2 + M j i ^ 2) / 2 =
      (∑ i, ∑ j, M i j ^ 2) / 2 + (∑ i, ∑ j, M j i ^ 2) / 2 := by
    simp only [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e2]; unfold frobSq; linarith

end Frob

/-! ### Spectral count -/

lemma spectral_count {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℝ)
    (hA : A.IsHermitian) (hup : ∀ x : κ → ℝ, x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ x) :
    ∃ (P : Finset κ) (v : P → κ → ℝ) (μ : P → ℝ),
      (∀ a b : P → ℝ, (∑ k, a k • v k) ⬝ᵥ (∑ l, b l • v l) = ∑ k, a k * b k) ∧
      (∀ k, A *ᵥ v k = μ k • v k) ∧ (∀ k, -(1 / 2) < μ k) ∧
      (2 * A.trace + (Fintype.card κ : ℝ) ≤ 3 * (P.card : ℝ)) ∧
      (∀ c : P → ℝ, -(1 / 2) * ((∑ k, c k • v k) ⬝ᵥ (∑ k, c k • v k)) ≤
        (∑ k, c k • v k) ⬝ᵥ A *ᵥ (∑ k, c k • v k)) := by
  classical
  let w : κ → κ → ℝ := fun k => ⇑(hA.eigenvectorBasis k)
  let ν : κ → ℝ := hA.eigenvalues
  have horth : ∀ k l, w k ⬝ᵥ w l = if k = l then 1 else 0 := by
    intro k l
    have h := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self hA.eigenvectorUnitary) k) l
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply, w] using h
  have hev : ∀ k, A *ᵥ w k = ν k • w k := fun k => hA.mulVec_eigenvectorBasis k
  have hν1 : ∀ k, ν k ≤ 1 := by
    intro k
    have h := hup (w k)
    rw [hev, dotProduct_smul, horth, if_pos rfl] at h
    simpa using h
  let P : Finset κ := Finset.univ.filter fun k => -(1 / 2) < ν k
  have hP : ∀ k : P, -(1 / 2) < ν k := fun k => (Finset.mem_filter.1 k.2).2
  have hxx : ∀ a b : P → ℝ,
      (∑ k, a k • w k) ⬝ᵥ (∑ l, b l • w l) = ∑ k, a k * b k := by
    intro a b
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, horth,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k
      (fun l _ hl => by
        rw [if_neg (fun h => hl (Subtype.ext (by first | exact h | exact h.symm)))]; ring)
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    ring
  refine ⟨P, fun k => w k, fun k => ν k, hxx, fun k => hev k, hP, ?_, ?_⟩
  · have htr : A.trace = ∑ k, ν k := by simpa using hA.trace_eq_sum_eigenvalues
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => -(1 / 2) < ν k) ν
    have hcard := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset κ)) (fun k => -(1 / 2) < ν k)
    have h1 : ∑ k ∈ Finset.univ.filter (fun k => -(1 / 2) < ν k), ν k ≤ (P.card : ℝ) := by
      have := Finset.sum_le_card_nsmul (Finset.univ.filter fun k => -(1 / 2) < ν k) ν 1
        (fun k _ => hν1 k)
      rw [nsmul_eq_mul, mul_one] at this
      exact this
    have h2 : ∑ k ∈ Finset.univ.filter (fun k => ¬ -(1 / 2) < ν k), ν k ≤
        ((Finset.univ.filter (fun k => ¬ -(1 / 2) < ν k)).card : ℝ) * (-(1 / 2)) := by
      have := Finset.sum_le_card_nsmul (Finset.univ.filter fun k => ¬ -(1 / 2) < ν k) ν
        (-(1 / 2)) (fun k hk => not_lt.1 (Finset.mem_filter.1 hk).2)
      simpa using this
    have hc : ((Finset.univ.filter (fun k => ¬ -(1 / 2) < ν k)).card : ℝ) =
        (Fintype.card κ : ℝ) - (P.card : ℝ) := by
      have : (P.card : ℝ) + ((Finset.univ.filter (fun k => ¬ -(1 / 2) < ν k)).card : ℝ) =
          (Fintype.card κ : ℝ) := by
        exact_mod_cast hcard
      linarith
    rw [htr, ← hsplit]; rw [hc] at h2; linarith
  · intro c
    have hAx : A *ᵥ (∑ k : P, c k • w k) = ∑ k : P, (c k * ν k) • w k := by
      rw [← Matrix.mulVecLin_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, Matrix.mulVecLin_apply, hev, smul_smul]
    rw [hAx, hxx, hxx, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    nlinarith [mul_self_nonneg (c k), hP k]

/-! ### Coordinates: `T : I × I → ℝ` -/

section Core
variable {d r : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

lemma dot_prod (T T' : I × I → ℝ) : T ⬝ᵥ T' = ∑ i, ∑ j, T (i, j) * T' (i, j) := by
  simp only [dotProduct, Fintype.sum_prod_type]

lemma dot_self_nonneg' {κ : Type*} [Fintype κ] (x : κ → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

lemma S1 (t : I → I → ℝ) :
    ∑ i, ∑ j, (t i j - t j i) / 2 * t i j =
      ∑ i, ∑ j, (t i j - t j i) / 2 * ((t i j - t j i) / 2) := by
  have hs : ∑ i, ∑ j, t j i * t j i = ∑ i, ∑ j, t i j * t i j := Finset.sum_comm
  have e : ∑ i, ∑ j, (t i j - t j i) / 2 * t i j =
      ∑ i, ∑ j, (t i j - t j i) / 2 * ((t i j - t j i) / 2) +
        ((∑ i, ∑ j, t i j * t i j) / 4 - (∑ i, ∑ j, t j i * t j i) / 4) := by
    simp only [Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, hs]; ring

lemma S2 (t : I → I → ℝ) :
    ∑ i, ∑ j, ((t i j + t j i) / 2) ^ 2 =
      ∑ i, ∑ j, t i j * t i j - ∑ i, ∑ j, (t i j - t j i) / 2 * ((t i j - t j i) / 2) := by
  have hs : ∑ i, ∑ j, t j i * t j i = ∑ i, ∑ j, t i j * t i j := Finset.sum_comm
  have e : ∑ i, ∑ j, ((t i j + t j i) / 2) ^ 2 =
      ∑ i, ∑ j, t i j * t i j - ∑ i, ∑ j, (t i j - t j i) / 2 * ((t i j - t j i) / 2) +
        ((∑ i, ∑ j, t j i * t j i) / 2 - (∑ i, ∑ j, t i j * t i j) / 2) := by
    simp only [Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, hs]; ring

lemma S3 (lam : I → ℝ) (hl : ∀ i, 0 < lam i) (s : I → I → ℝ) (hs : ∀ i j, s i j = s j i) :
    ∑ i, ∑ j, lam i * (2 / (lam i + lam j)) * s i j ^ 2 = ∑ i, ∑ j, s i j ^ 2 := by
  have hc : ∑ i, ∑ j, lam j * (2 / (lam j + lam i)) * s j i ^ 2 =
      ∑ i, ∑ j, lam i * (2 / (lam i + lam j)) * s i j ^ 2 := Finset.sum_comm
  have e : ∑ i, ∑ j, lam i * (2 / (lam i + lam j)) * s i j ^ 2 +
      ∑ i, ∑ j, lam j * (2 / (lam j + lam i)) * s j i ^ 2 =
      ∑ i, ∑ j, s i j ^ 2 + ∑ i, ∑ j, s i j ^ 2 := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h : lam i + lam j ≠ 0 := by have := hl i; have := hl j; positivity
    rw [hs j i, add_comm (lam j) (lam i)]
    field_simp
    ring
  rw [hc] at e; linarith

/-- The weight `√(2/(λ_i+λ_j))`. -/
noncomputable def wgt (lam : I → ℝ) (i j : I) : ℝ := Real.sqrt (2 / (lam i + lam j))

lemma wgt_sq (lam : I → ℝ) (hl : ∀ i, 0 < lam i) (i j : I) :
    wgt lam i j ^ 2 = 2 / (lam i + lam j) :=
  Real.sq_sqrt (by have := hl i; have := hl j; positivity)

lemma wgt_symm (lam : I → ℝ) (i j : I) : wgt lam i j = wgt lam j i := by
  unfold wgt; rw [add_comm]

/-- `T ↦ (w_ij · (T_ij + T_ji)/2)`. -/
noncomputable def mL (lam : I → ℝ) : (I × I → ℝ) →ₗ[ℝ] Matrix I I ℝ where
  toFun T := Matrix.of fun i j => wgt lam i j * ((T (i, j) + T (j, i)) / 2)
  map_add' T T' := by
    ext i j; simp only [Matrix.of_apply, Pi.add_apply, Matrix.add_apply]; ring
  map_smul' c T := by
    ext i j
    simp only [Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma mL_apply (lam : I → ℝ) (T : I × I → ℝ) (i j : I) :
    mL lam T i j = wgt lam i j * ((T (i, j) + T (j, i)) / 2) := rfl

/-- Antisymmetric part. -/
noncomputable def skewL : (I × I → ℝ) →ₗ[ℝ] (I × I → ℝ) where
  toFun T := fun p => (T p - T p.swap) / 2
  map_add' T T' := by ext p; simp only [Pi.add_apply]; ring
  map_smul' c T := by ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma skewL_apply (T : I × I → ℝ) (i j : I) :
    skewL T (i, j) = (T (i, j) - T (j, i)) / 2 := rfl

lemma mL_symm (lam : I → ℝ) (T : I × I → ℝ) : (mL lam T)ᵀ = mL lam T := by
  ext i j; rw [Matrix.transpose_apply, mL_apply, mL_apply, wgt_symm]; ring

lemma mL_skew (lam : I → ℝ) (T : I × I → ℝ) : mL lam (skewL T) = 0 := by
  ext i j; rw [mL_apply, skewL_apply, skewL_apply, Matrix.zero_apply]; ring

lemma skew_skew (T : I × I → ℝ) : skewL (skewL T) = skewL T := by
  funext ⟨i, j⟩; simp only [skewL_apply]; ring

lemma skew_dot_self (T : I × I → ℝ) : skewL T ⬝ᵥ T = skewL T ⬝ᵥ skewL T := by
  rw [dot_prod, dot_prod]; simp only [skewL_apply]
  exact S1 (fun i j => T (i, j))

/-- `Λ = V m(T) Vᵀ`. -/
noncomputable def JL (V : Matrix (Fin r) I ℝ) (lam : I → ℝ) :
    (I × I → ℝ) →ₗ[ℝ] Matrix (Fin r) (Fin r) ℝ where
  toFun T := V * mL lam T * Vᵀ
  map_add' T T' := by simp only [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c T := by
    simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

lemma JL_apply (V : Matrix (Fin r) I ℝ) (lam : I → ℝ) (T : I × I → ℝ) :
    JL V lam T = V * mL lam T * Vᵀ := rfl

lemma JL_symm (V : Matrix (Fin r) I ℝ) (lam : I → ℝ) (T : I × I → ℝ) :
    (JL V lam T)ᵀ = JL V lam T := by
  rw [JL_apply, transpose_mul, transpose_mul, transpose_transpose, mL_symm, Matrix.mul_assoc]

/-- `M = D Λ Bᵀ`. -/
noncomputable def Gm (D B : Matrix (Fin d) (Fin r) ℝ) (V : Matrix (Fin r) I ℝ) (lam : I → ℝ)
    (T : I × I → ℝ) : Matrix (Fin d) (Fin d) ℝ := D * JL V lam T * Bᵀ

lemma Gm_add (D B : Matrix (Fin d) (Fin r) ℝ) (V : Matrix (Fin r) I ℝ) (lam : I → ℝ)
    (T T' : I × I → ℝ) : Gm D B V lam (T + T') = Gm D B V lam T + Gm D B V lam T' := by
  simp only [Gm, map_add, Matrix.mul_add, Matrix.add_mul]

lemma Gm_smul (D B : Matrix (Fin d) (Fin r) ℝ) (V : Matrix (Fin r) I ℝ) (lam : I → ℝ)
    (c : ℝ) (T : I × I → ℝ) : Gm D B V lam (c • T) = c • Gm D B V lam T := by
  simp only [Gm, map_smul, Matrix.mul_smul, Matrix.smul_mul]

lemma Gm_skew (D B : Matrix (Fin d) (Fin r) ℝ) (V : Matrix (Fin r) I ℝ) (lam : I → ℝ)
    (T : I × I → ℝ) : Gm D B V lam (skewL T) = 0 := by
  rw [Gm, JL_apply, mL_skew]; simp

/-- The quadratic form `tr(M M') − ½ ⟨skew T, skew T'⟩`. -/
noncomputable def betaF (D B : Matrix (Fin d) (Fin r) ℝ) (V : Matrix (Fin r) I ℝ) (lam : I → ℝ)
    (T T' : I × I → ℝ) : ℝ :=
  (Gm D B V lam T * Gm D B V lam T').trace - 1 / 2 * (skewL T ⬝ᵥ skewL T')

lemma betaF_comm (D B : Matrix (Fin d) (Fin r) ℝ) (V : Matrix (Fin r) I ℝ) (lam : I → ℝ)
    (T T' : I × I → ℝ) : betaF D B V lam T T' = betaF D B V lam T' T := by
  unfold betaF; rw [trace_mul_comm, dotProduct_comm]

noncomputable def beta (D B : Matrix (Fin d) (Fin r) ℝ) (V : Matrix (Fin r) I ℝ)
    (lam : I → ℝ) : LinearMap.BilinForm ℝ (I × I → ℝ) :=
  LinearMap.mk₂ ℝ (betaF D B V lam)
    (fun a b c => by
      simp only [betaF, Gm_add, map_add, Matrix.add_mul, trace_add, add_dotProduct]; ring)
    (fun c a b => by
      simp only [betaF, Gm_smul, map_smul, Matrix.smul_mul, trace_smul, smul_dotProduct,
        smul_eq_mul]; ring)
    (fun a b c => by
      simp only [betaF, Gm_add, map_add, Matrix.mul_add, trace_add, dotProduct_add]; ring)
    (fun c a b => by
      simp only [betaF, Gm_smul, map_smul, Matrix.mul_smul, trace_smul, dotProduct_smul,
        smul_eq_mul]; ring)

lemma frobSq_J (V : Matrix (Fin r) I ℝ) (hV : Vᵀ * V = 1) (m : Matrix I I ℝ) :
    frobSq (V * m * Vᵀ) = frobSq m := by
  rw [frobSq_mul_right_orth _ _ hV, frobSq_eq_trace, transpose_mul,
    show mᵀ * Vᵀ * (V * m) = mᵀ * (Vᵀ * V) * m by simp only [Matrix.mul_assoc], hV,
    Matrix.mul_one, ← frobSq_eq_trace]

lemma frobSq_DVm (D : Matrix (Fin d) (Fin r) ℝ) (V : Matrix (Fin r) I ℝ) (lam : I → ℝ)
    (hV : Vᵀ * V = 1) (hD : Vᵀ * (Dᵀ * D) * V = diagonal lam) (m : Matrix I I ℝ) :
    frobSq (D * (V * m * Vᵀ)) = ∑ i, ∑ j, lam i * m i j ^ 2 := by
  rw [show D * (V * m * Vᵀ) = (D * V * m) * Vᵀ by simp only [Matrix.mul_assoc],
    frobSq_mul_right_orth _ _ hV, frobSq_eq_trace]
  simp only [transpose_mul]
  rw [show mᵀ * (Vᵀ * Dᵀ) * (D * V * m) = mᵀ * (Vᵀ * (Dᵀ * D) * V) * m by
    simp only [Matrix.mul_assoc], hD]
  have e : mᵀ * diagonal lam = Matrix.of fun j i => m i j * lam i := by
    ext j i; rw [mul_diagonal]; rfl
  rw [e]
  simp only [trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma frobSq_Gm (D B : Matrix (Fin d) (Fin r) ℝ) (hB : Bᵀ * B = 1) (V : Matrix (Fin r) I ℝ)
    (lam : I → ℝ) (hV : Vᵀ * V = 1) (hD : Vᵀ * (Dᵀ * D) * V = diagonal lam)
    (hl : ∀ i, 0 < lam i) (T : I × I → ℝ) :
    frobSq (Gm D B V lam T) = T ⬝ᵥ T - skewL T ⬝ᵥ skewL T := by
  rw [Gm, frobSq_mul_right_orth _ _ hB, JL_apply, frobSq_DVm D V lam hV hD, dot_prod, dot_prod]
  have h3 := S3 lam hl (fun i j => (T (i, j) + T (j, i)) / 2) (fun i j => by ring)
  have h2 := S2 (fun i j => T (i, j))
  beta_reduce at h3 h2
  have e : ∀ i j, lam i * mL lam T i j ^ 2 =
      lam i * (2 / (lam i + lam j)) * ((T (i, j) + T (j, i)) / 2) ^ 2 := by
    intro i j
    rw [mL_apply, mul_pow, wgt_sq lam hl]; ring
  simp only [e, skewL_apply]
  rw [h3, h2]

lemma tau_bound (D B : Matrix (Fin d) (Fin r) ℝ) (hB : Bᵀ * B = 1) (V : Matrix (Fin r) I ℝ)
    (lam : I → ℝ) (hV : Vᵀ * V = 1) (hD : Vᵀ * (Dᵀ * D) * V = diagonal lam) {τ : ℝ}
    (hlam : ∀ i, τ ^ 2 < lam i) (T : I × I → ℝ) :
    τ ^ 2 * frobSq (JL V lam T) ≤ frobSq (Gm D B V lam T) := by
  rw [Gm, frobSq_mul_right_orth _ _ hB, JL_apply, frobSq_DVm D V lam hV hD, frobSq_J V hV]
  unfold frobSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_right (hlam i).le (sq_nonneg _)

lemma trace_Gm (D B : Matrix (Fin d) (Fin r) ℝ) (V : Matrix (Fin r) I ℝ) (lam : I → ℝ)
    (T T' : I × I → ℝ) :
    (Gm D B V lam T * Gm D B V lam T').trace =
      (mL lam T * (Vᵀ * Bᵀ * D * V) * mL lam T' * (Vᵀ * Bᵀ * D * V)).trace := by
  simp only [Gm, JL_apply]
  calc (D * (V * mL lam T * Vᵀ) * Bᵀ * (D * (V * mL lam T' * Vᵀ) * Bᵀ)).trace
      = ((D * V * mL lam T) * (Vᵀ * Bᵀ * D * V * mL lam T' * Vᵀ * Bᵀ)).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((Vᵀ * Bᵀ * D * V * mL lam T' * Vᵀ * Bᵀ) * (D * V * mL lam T)).trace :=
        trace_mul_comm _ _
    _ = ((Vᵀ * Bᵀ * D * V * mL lam T' * (Vᵀ * Bᵀ * D * V)) * mL lam T).trace := by
        simp only [Matrix.mul_assoc]
    _ = (mL lam T * (Vᵀ * Bᵀ * D * V) * mL lam T' * (Vᵀ * Bᵀ * D * V)).trace := by
        rw [trace_mul_comm]; simp only [Matrix.mul_assoc]

/-- Matrix units (written as a product of two indicator functions). -/
def Eu (a b : I) : Matrix I I ℝ :=
  Matrix.of fun i j => (if i = a then 1 else 0) * (if j = b then 1 else 0)

lemma Eu_mul (a b : I) (M : Matrix I I ℝ) :
    Eu a b * M = Matrix.of fun i k => (if i = a then 1 else 0) * M b k := by
  ext i k
  simp [Eu, Matrix.mul_apply]

lemma trE (a b c e : I) (C : Matrix I I ℝ) :
    (Eu a b * C * Eu c e * C).trace = C b c * C e a := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Eu_mul, Eu_mul]
  simp [trace, Matrix.mul_apply]

lemma mL_single (lam : I → ℝ) (a b : I) :
    mL lam (Pi.single (a, b) (1:ℝ)) = (wgt lam a b / 2) • (Eu a b + Eu b a) := by
  ext i j
  rw [mL_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  simp only [Pi.single_apply, Eu, Matrix.of_apply]
  have e1 : (if (i, j) = (a, b) then (1:ℝ) else 0) =
      (if i = a then 1 else 0) * (if j = b then 1 else 0) := by
    by_cases h1 : i = a <;> by_cases h2 : j = b <;> simp [h1, h2]
  have e2 : (if (j, i) = (a, b) then (1:ℝ) else 0) =
      (if i = b then 1 else 0) * (if j = a then 1 else 0) := by
    by_cases h1 : i = b <;> by_cases h2 : j = a <;> simp [h1, h2]
  have k1 : wgt lam i j * ((if i = a then (1:ℝ) else 0) * (if j = b then 1 else 0)) =
      wgt lam a b * ((if i = a then (1:ℝ) else 0) * (if j = b then 1 else 0)) := by
    by_cases h1 : i = a <;> by_cases h2 : j = b <;> simp [h1, h2]
  have k2 : wgt lam i j * ((if i = b then (1:ℝ) else 0) * (if j = a then 1 else 0)) =
      wgt lam a b * ((if i = b then (1:ℝ) else 0) * (if j = a then 1 else 0)) := by
    by_cases h1 : i = b <;> by_cases h2 : j = a <;> simp [h1, h2, wgt_symm lam b a]
  rw [e1, e2]
  linear_combination (1 / 2 : ℝ) * k1 + (1 / 2 : ℝ) * k2

lemma trace_single (lam : I → ℝ) (C : Matrix I I ℝ) (a b : I) :
    (mL lam (Pi.single (a, b) (1:ℝ)) * C * mL lam (Pi.single (a, b) (1:ℝ)) * C).trace =
      (wgt lam a b / 2) ^ 2 *
        (C b a * C b a + C b b * C a a + C a a * C b b + C a b * C a b) := by
  rw [mL_single]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, trace_add,
    trace_smul, trE, smul_eq_mul]
  ring

lemma sum_trace_nonneg (D B : Matrix (Fin d) (Fin r) ℝ) (V : Matrix (Fin r) I ℝ)
    (lam : I → ℝ) (hl : ∀ i, 0 < lam i) :
    0 ≤ ∑ p : I × I, (Gm D B V lam (Pi.single p 1) * Gm D B V lam (Pi.single p 1)).trace := by
  rw [Fintype.sum_prod_type]
  have h0 : 0 ≤ ∑ a, ∑ b, (Vᵀ * Bᵀ * D * V) a a * (Vᵀ * Bᵀ * D * V) b b / (lam a + lam b) :=
    cauchy_psd lam (fun i => (Vᵀ * Bᵀ * D * V) i i) hl
  refine h0.trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_)
  rw [trace_Gm, trace_single, div_pow, wgt_sq lam hl]
  generalize (Vᵀ * Bᵀ * D * V) = C
  have hL : 0 < lam a + lam b := by have := hl a; have := hl b; positivity
  have e : 2 / (lam a + lam b) / 2 ^ 2 *
      (C b a * C b a + C b b * C a a + C a a * C b b + C a b * C a b) =
      C a a * C b b / (lam a + lam b) +
        (C b a * C b a + C a b * C a b) / (2 * (lam a + lam b)) := by
    field_simp; ring
  rw [e]
  have : 0 ≤ (C b a * C b a + C a b * C a b) / (2 * (lam a + lam b)) :=
    div_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (by positivity)
  linarith

lemma sum_skew_single :
    ∑ p : I × I, skewL (Pi.single p (1:ℝ)) ⬝ᵥ skewL (Pi.single p (1:ℝ)) =
      ((Fintype.card I : ℝ) ^ 2 - Fintype.card I) / 2 := by
  have e : ∀ p : I × I, skewL (Pi.single p (1:ℝ)) ⬝ᵥ skewL (Pi.single p (1:ℝ)) =
      (1 - if p.1 = p.2 then (1:ℝ) else 0) / 2 := by
    rintro ⟨a, b⟩
    rw [← skew_dot_self, dotProduct_single_one, skewL_apply, Pi.single_eq_same, Pi.single_apply]
    have : ((b, a) = (a, b)) ↔ a = b := by
      constructor
      · intro h; exact (Prod.ext_iff.1 h).2
      · rintro rfl; rfl
    simp only [this]
  have s1 : ∑ p : I × I, (if p.1 = p.2 then (1:ℝ) else 0) = Fintype.card I := by
    rw [Fintype.sum_prod_type]; simp
  have s0 : ∑ _p : I × I, (1:ℝ) = (Fintype.card I : ℝ) ^ 2 := by simp [sq]
  simp only [e]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, s0, s1]

/-- **Core form of lem:rank**: given orthonormal columns `V` of right singular vectors of `D`, with squared
singular values `λ_i > τ²`. -/
theorem rank_core (B D : Matrix (Fin d) (Fin r) ℝ) (hB : Bᵀ * B = 1)
    (V : Matrix (Fin r) I ℝ) (lam : I → ℝ) (hV : Vᵀ * V = 1)
    (hD : Vᵀ * (Dᵀ * D) * V = diagonal lam) {τ : ℝ} (hlam : ∀ i, τ ^ 2 < lam i) :
    ∃ S : Submodule ℝ (Matrix (Fin r) (Fin r) ℝ),
      (∀ Λ ∈ S, Λᵀ = Λ) ∧
      ((Fintype.card I : ℝ) ^ 2 + Fintype.card I ≤ 6 * (Module.finrank ℝ S : ℝ)) ∧
      ∀ Λ ∈ S, τ ^ 2 * frobSq Λ ≤
        4 * frobSq ((1 / 2 : ℝ) • (D * Λ * Bᵀ + (D * Λ * Bᵀ)ᵀ)) := by
  classical
  have hl : ∀ i, 0 < lam i := fun i => lt_of_le_of_lt (sq_nonneg τ) (hlam i)
  obtain ⟨A, hAdef⟩ : ∃ A : Matrix (I × I) (I × I) ℝ,
      A = LinearMap.BilinForm.toMatrix' (beta D B V lam) := ⟨_, rfl⟩
  have hAb : ∀ x y : I × I → ℝ, x ⬝ᵥ A *ᵥ y = betaF D B V lam x y := by
    intro x y
    rw [← Matrix.toBilin'_apply', hAdef, Matrix.toBilin'_toMatrix']; rfl
  have hAherm : A.IsHermitian := by
    refine Matrix.IsHermitian.ext fun p q => ?_
    rw [hAdef, LinearMap.BilinForm.toMatrix'_apply, LinearMap.BilinForm.toMatrix'_apply,
      star_trivial]
    exact betaF_comm D B V lam _ _
  have hup : ∀ x : I × I → ℝ, x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ x := by
    intro x
    rw [hAb]; unfold betaF
    have h1 := trace_sq_le (Gm D B V lam x)
    have h2 := frobSq_Gm D B hB V lam hV hD hl x
    have h3 := dot_self_nonneg' (skewL x)
    linarith
  obtain ⟨P, v, μ, hxx, heig, hμ, hcount, hquad⟩ := spectral_count A hAherm hup
  have hsk : ∀ k, skewL (v k) = 0 := by
    intro k
    have h1 : skewL (v k) ⬝ᵥ A *ᵥ v k = μ k * (skewL (v k) ⬝ᵥ skewL (v k)) := by
      rw [heig, dotProduct_smul, smul_eq_mul, skew_dot_self]
    have h2 : skewL (v k) ⬝ᵥ A *ᵥ v k = -(1 / 2) * (skewL (v k) ⬝ᵥ skewL (v k)) := by
      rw [hAb]; unfold betaF
      rw [Gm_skew, skew_skew, Matrix.zero_mul, Matrix.trace_zero]; ring
    have h3 : (μ k + 1 / 2) * (skewL (v k) ⬝ᵥ skewL (v k)) = 0 := by linarith
    have h4 : skewL (v k) ⬝ᵥ skewL (v k) = 0 := by
      rcases mul_eq_zero.1 h3 with h | h
      · linarith [hμ k]
      · exact h
    exact dotProduct_self_eq_zero.1 h4
  have hS'sk : ∀ T ∈ Submodule.span ℝ (Set.range v), skewL T = 0 := by
    intro T hT
    have hle : Submodule.span ℝ (Set.range v) ≤ LinearMap.ker (skewL (I := I)) :=
      Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact LinearMap.mem_ker.2 (hsk k))
    exact LinearMap.mem_ker.1 (hle hT)
  have hS'q : ∀ T ∈ Submodule.span ℝ (Set.range v),
      -(1 / 2) * (T ⬝ᵥ T) ≤ (Gm D B V lam T * Gm D B V lam T).trace := by
    intro T hT
    have hs := hS'sk T hT
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hT
    have h := hquad c
    rw [hAb] at h; unfold betaF at h
    rw [hs, zero_dotProduct, mul_zero, sub_zero] at h
    exact h
  have hS'f : ∀ T ∈ Submodule.span ℝ (Set.range v), frobSq (Gm D B V lam T) = T ⬝ᵥ T := by
    intro T hT
    rw [frobSq_Gm D B hB V lam hV hD hl, hS'sk T hT, zero_dotProduct, sub_zero]
  have hmain : ∀ T ∈ Submodule.span ℝ (Set.range v), τ ^ 2 * frobSq (JL V lam T) ≤
      4 * frobSq ((1 / 2 : ℝ) • (Gm D B V lam T + (Gm D B V lam T)ᵀ)) := by
    intro T hT
    rw [frobSq_symPart]
    have a := hS'q T hT
    have b := hS'f T hT
    have c := tau_bound D B hB V lam hV hD hlam T
    linarith
  obtain ⟨f, hf⟩ : ∃ f : Submodule.span ℝ (Set.range v) →ₗ[ℝ] Matrix (Fin r) (Fin r) ℝ,
      ∀ T, f T = JL V lam T.1 := ⟨(JL V lam).comp (Submodule.subtype _), fun _ => rfl⟩
  refine ⟨LinearMap.range f, ?_, ?_, ?_⟩
  · rintro _ ⟨T, rfl⟩
    rw [hf]; exact JL_symm V lam _
  · have hinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro T hT
      rw [hf] at hT
      have h1 : Gm D B V lam T.1 = 0 := by rw [Gm, hT]; simp
      have h2 : T.1 ⬝ᵥ T.1 = 0 := by
        rw [← hS'f T.1 T.2, h1]; simp [frobSq]
      exact Subtype.ext (dotProduct_self_eq_zero.1 h2)
    have hli : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      have h := hxx g g
      rw [hg, zero_dotProduct] at h
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (g k))).1 h.symm k
        (Finset.mem_univ _)
      exact mul_self_eq_zero.1 this
    have hfr : Module.finrank ℝ (LinearMap.range f) = P.card := by
      rw [LinearMap.finrank_range_of_inj hinj, finrank_span_eq_card hli, Fintype.card_coe]
    rw [hfr]
    have htr : A.trace = ∑ p : I × I,
        (Gm D B V lam (Pi.single p 1) * Gm D B V lam (Pi.single p 1)).trace -
        1 / 2 * ∑ p : I × I, skewL (Pi.single p (1:ℝ)) ⬝ᵥ skewL (Pi.single p (1:ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      simp only [Matrix.trace, Matrix.diag_apply, hAdef, LinearMap.BilinForm.toMatrix'_apply]
      rfl
    have h1 := sum_trace_nonneg D B V lam hl
    rw [sum_skew_single] at htr
    have hc : (Fintype.card (I × I) : ℝ) = (Fintype.card I : ℝ) ^ 2 := by
      rw [Fintype.card_prod]; push_cast; ring
    rw [hc, htr] at hcount
    linarith
  · rintro _ ⟨T, rfl⟩
    rw [hf]
    exact hmain T.1 T.2

end Core

/-! ### The statement in the paper -/

lemma gram_isHermitian {d r : ℕ} (D : Matrix (Fin d) (Fin r) ℝ) : (Dᵀ * D).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul,
    transpose_transpose]

open scoped Matrix.Norms.Frobenius in
lemma frob_norm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = frobSq A := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)]
  simp [frobSq]

open scoped Matrix.Norms.Frobenius in
/-- **Lemma lem:rank**. The singular values are taken as square roots of the eigenvalues of `DᵀD`; the norm is the
Frobenius norm. `1 ≤ r ≤ d` is not needed in the proof (`r ≤ d` follows from `BᵀB = I`). -/
theorem lem_rank {d r : ℕ} (_hr : 1 ≤ r) (_hrd : r ≤ d) (B D : Matrix (Fin d) (Fin r) ℝ)
    (hB : Bᵀ * B = 1) {τ : ℝ} (hτ : 0 < τ)
    (hN : (r : ℝ) / 2 ≤ Fintype.card
      {i : Fin r // τ < Real.sqrt ((gram_isHermitian D).eigenvalues i)}) :
    ∃ S : Submodule ℝ (Matrix (Fin r) (Fin r) ℝ),
      (∀ Λ ∈ S, Λ.IsSymm) ∧
      ((1 / 24 : ℝ) * (r : ℝ) ^ 2 ≤ (Module.finrank ℝ S : ℝ)) ∧
      ∀ Λ ∈ S, (1 / 24 : ℝ) * τ * ‖Λ‖ ≤ ‖(1 / 2 : ℝ) • (D * Λ * Bᵀ + (D * Λ * Bᵀ)ᵀ)‖ := by
  classical
  set hH := gram_isHermitian D with hHdef
  let U : Matrix (Fin r) (Fin r) ℝ := (hH.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  have hU1 : Uᵀ * U = 1 := by
    have h := Matrix.UnitaryGroup.star_mul_self hH.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  have hHU : (Dᵀ * D) * U = U * diagonal hH.eigenvalues := by
    ext i j
    have h := congrFun (hH.mulVec_eigenvectorBasis j) i
    rw [mul_diagonal]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm, U] using h
  have hU2 : Uᵀ * (Dᵀ * D) * U = diagonal hH.eigenvalues := by
    rw [Matrix.mul_assoc, hHU, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
  let I := {i : Fin r // τ < Real.sqrt (hH.eigenvalues i)}
  let V : Matrix (Fin r) I ℝ := U.submatrix id Subtype.val
  have hV : Vᵀ * V = 1 := by
    ext a b
    have h := congrFun (congrFun hU1 a.1) b.1
    rw [Matrix.one_apply] at h ⊢
    by_cases hab : a = b
    · subst hab; simpa [Matrix.mul_apply, V] using h
    · have hab' : a.1 ≠ b.1 := fun h' => hab (Subtype.ext h')
      simpa [Matrix.mul_apply, V, hab, hab'] using h
  have hD : Vᵀ * (Dᵀ * D) * V = diagonal (fun i : I => hH.eigenvalues i.1) := by
    ext a b
    have h := congrFun (congrFun hU2 a.1) b.1
    rw [Matrix.diagonal_apply] at h ⊢
    by_cases hab : a = b
    · subst hab; simpa [Matrix.mul_apply, V, Finset.sum_mul] using h
    · have hab' : a.1 ≠ b.1 := fun h' => hab (Subtype.ext h')
      simpa [Matrix.mul_apply, V, hab, hab', Finset.sum_mul] using h
  have hlam : ∀ i : I, τ ^ 2 < hH.eigenvalues i.1 := fun i => (Real.lt_sqrt hτ.le).1 i.2
  obtain ⟨S, hsym, hdim, hbd⟩ := rank_core B D hB V _ hV hD hlam
  refine ⟨S, hsym, ?_, ?_⟩
  · have hN' : (r : ℝ) / 2 ≤ (Fintype.card I : ℝ) := hN
    have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith
  · intro Λ hΛ
    have h := hbd Λ hΛ
    rw [← frob_norm_sq, ← frob_norm_sq] at h
    have ha : 0 ≤ τ * ‖Λ‖ := by positivity
    have hb : 0 ≤ 2 * ‖(1 / 2 : ℝ) • (D * Λ * Bᵀ + (D * Λ * Bᵀ)ᵀ)‖ := by positivity
    have hle : τ * ‖Λ‖ ≤ 2 * ‖(1 / 2 : ℝ) • (D * Λ * Bᵀ + (D * Λ * Bᵀ)ᵀ)‖ := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    nlinarith [norm_nonneg Λ]

end PaperVerify.IM8.RkB

#print axioms PaperVerify.IM8.RkB.rank_core
#print axioms PaperVerify.IM8.RkB.lem_rank
