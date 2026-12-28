import PaperVerify.IM8DcRank
import PaperVerify.IM8DcOrth
import PaperVerify.IM8SymLow
import PaperVerify.IM8Congr
import PaperVerify.IM8Decay

/-!
# lem:decay, control of the imaginary part

* `fsn`: `‖M‖_F² = fs M`; `tr_le`: `|tr(MN)| ≤ ‖M‖‖N‖`;
* **`pick_low`**: if the singular values of `B` lie in `[E^{-1},E]`, `‖sym(D₀ΛBᵗ)‖ ≤ M₁‖Λ‖` for all symmetric `Λ`
  with `Φ(Λ) = 0`, and `24k₀ < r²`, then there is a unit symmetric `Λ` with `Φ(Λ) = 0` and `‖D₀Λ‖ ≤ 25E³M₁`
  (lem:rank and a dimension count).
-/

open Matrix
open scoped Matrix.Norms.Frobenius

namespace PaperVerify.IM8

section
variable {p q l : Type*} [Fintype p] [Fintype q] [Fintype l]

theorem fsn (M : Matrix p q ℝ) : ‖M‖ ^ 2 = fs M := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity), fs]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

theorem fsnC (M : Matrix p q ℂ) : ‖M‖ ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Real.rpow_two]

theorem nT (M : Matrix p q ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [fsn, fsn, fs_transpose]

theorem nTC (M : Matrix p q ℂ) : ‖Mᵀ‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [fsnC, fsnC, Finset.sum_comm]; rfl

theorem n_re (M : Matrix p q ℂ) : ‖M.map Complex.re‖ ≤ ‖M‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [fsn, fsnC, fs]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.map_apply, ← sq_abs]; have := Complex.abs_re_le_norm (M i j); gcongr

theorem n_ent (M : Matrix p q ℝ) (i : p) (j : q) : |M i j| ≤ ‖M‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [fsn, fs]
  exact (Finset.single_le_sum (f := fun j => M i j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, M i j ^ 2) (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem n_of_ent {M : Matrix p q ℝ} {c m : ℝ} (hc : 0 ≤ c) (h : ∀ i j, |M i j| ≤ c) (h1 : (Fintype.card p : ℝ) ≤ m) (h2 : (Fintype.card q : ℝ) ≤ m) :
    ‖M‖ ≤ m * c := by
  have hm : 0 ≤ m := (Nat.cast_nonneg _).trans h1
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [fsn, fs]
  calc _ ≤ ∑ _i : p, ∑ _j : q, c ^ 2 := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        rw [← sq_abs]; have := h i j; gcongr
    _ = (Fintype.card p : ℝ) * (Fintype.card q : ℝ) * c ^ 2 := by simp; ring
    _ ≤ m * m * c ^ 2 := by gcongr
    _ = _ := by ring

theorem n_of_entC {M : Matrix p q ℂ} {c m : ℝ} (hc : 0 ≤ c) (h : ∀ i j, ‖M i j‖ ≤ c) (h1 : (Fintype.card p : ℝ) ≤ m) (h2 : (Fintype.card q : ℝ) ≤ m) :
    ‖M‖ ≤ m * c := by
  have hm : 0 ≤ m := (Nat.cast_nonneg _).trans h1
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [fsnC]
  calc _ ≤ ∑ _i : p, ∑ _j : q, c ^ 2 := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        have := h i j; gcongr
    _ = (Fintype.card p : ℝ) * (Fintype.card q : ℝ) * c ^ 2 := by simp; ring
    _ ≤ m * m * c ^ 2 := by gcongr
    _ = _ := by ring

theorem tr_le (M : Matrix p q ℝ) (N : Matrix q p ℝ) : |trace (M * N)| ≤ ‖M‖ * ‖N‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, fsn, ← nT N, fsn]
  have e : trace (M * N) = ∑ x : p × q, M x.1 x.2 * Nᵀ x.1 x.2 := by
    rw [Fintype.sum_prod_type]; rfl
  rw [e]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; rfl

theorem vmv_norm (v : p → ℝ) (y : q → ℝ) : ‖vecMulVec v y‖ ^ 2 = (v ⬝ᵥ v) * (y ⬝ᵥ y) := by
  rw [fsn, fs, dotProduct, dotProduct, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [vecMulVec_apply]; ring
end

theorem pick_low_fin {d r k0 : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d) (B D0 : Matrix (Fin d) (Fin r) ℝ) {E M1 : ℝ} (hE : 1 ≤ E) (hM1 : 0 < M1)
    (hlo : ∀ x, (E ^ 2)⁻¹ * (x ⬝ᵥ x) ≤ (B *ᵥ x) ⬝ᵥ (B *ᵥ x)) (hhi : ∀ x, (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ E ^ 2 * (x ⬝ᵥ x))
    (Φ : Matrix (Fin r) (Fin r) ℝ →ₗ[ℝ] (Fin k0 → ℝ)) (hk : 24 * k0 < r ^ 2)
    (h : ∀ Λ : Matrix (Fin r) (Fin r) ℝ, Λᵀ = Λ → Φ Λ = 0 → ‖(1 / 2 : ℝ) • (D0 * Λ * Bᵀ + (D0 * Λ * Bᵀ)ᵀ)‖ ≤ M1 * ‖Λ‖) :
    ∃ Λ : Matrix (Fin r) (Fin r) ℝ, Λᵀ = Λ ∧ Φ Λ = 0 ∧ ‖Λ‖ = 1 ∧ ‖D0 * Λ‖ ≤ 25 * E ^ 3 * M1 := by
  classical
  obtain ⟨R, hR1, hR2⟩ := OrthB.orthonormalize B hE hlo hhi
  have hE0 : 0 < E := by linarith
  have hRop : ∀ {q : Type} [Fintype q] (N : Matrix (Fin d) q ℝ), ‖R * N‖ ≤ E * ‖N‖ ∧ ‖N‖ ≤ E * ‖R * N‖ := by
    intro q _ N
    have a1 := fs_mul_le_cols R N (τ := E) fun j => (hR2 _).2
    have a2 := fs_mul_ge R (κ := (E ^ 2)⁻¹) (fun x => (hR2 x).1) N
    rw [← fsn, ← fsn] at a1 a2
    constructor
    · exact le_of_sq_le_sq (by rw [mul_pow]; exact a1) (by positivity)
    · refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow]; rwa [inv_mul_le_iff₀ (by positivity)] at a2
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 25 * E ^ 2 * M1 := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have unit : ∀ Λ : Matrix (Fin r) (Fin r) ℝ, Λ ≠ 0 → Λᵀ = Λ → Φ Λ = 0 → ‖(‖Λ‖⁻¹ • Λ)‖ = 1 ∧ (‖Λ‖⁻¹ • Λ)ᵀ = ‖Λ‖⁻¹ • Λ ∧ Φ (‖Λ‖⁻¹ • Λ) = 0 := by
    intro Λ h0 h1 h2
    have hn : 0 < ‖Λ‖ := norm_pos_iff.mpr h0
    exact ⟨by erw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'], by erw [transpose_smul, h1], by erw [map_smul, h2, smul_zero]⟩
  by_cases hN : (r : ℝ) / 2 ≤ Fintype.card {i : Fin r // τ < Real.sqrt ((RkB.gram_isHermitian (R * D0)).eigenvalues i)}
  · exfalso
    obtain ⟨S, hS1, hS2, hS3⟩ := RkB.lem_rank hr hrd (R * B) (R * D0) hR1 hτ0 hN
    have hdim : k0 < Module.finrank ℝ S := by
      have : (24 * k0 : ℝ) < (r : ℝ) ^ 2 := by exact_mod_cast hk
      have : (k0 : ℝ) < Module.finrank ℝ S := by linarith
      exact_mod_cast this
    have hker : LinearMap.ker (Φ.comp S.subtype) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hdim)
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hΦ : Φ x.1 = 0 := hx
    have hx1 : x.1 ≠ 0 := fun h => hx0 (Subtype.ext h)
    have hsy : x.1ᵀ = x.1 := hS1 x.1 x.2
    have hn : 0 < ‖x.1‖ := norm_pos_iff.mpr hx1
    have a1 := hS3 x.1 x.2
    have a2 := h x.1 hsy hΦ
    have e1 : R * D0 * x.1 * (R * B)ᵀ = R * (D0 * x.1 * Bᵀ) * Rᵀ := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
    rw [e1, sym_congr] at a1
    obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 / 2 : ℝ) • (D0 * x.1 * Bᵀ + (D0 * x.1 * Bᵀ)ᵀ) := ⟨_, rfl⟩
    rw [← hY] at a1 a2
    have a3 : ‖R * Y * Rᵀ‖ ≤ E * (E * ‖Y‖) := by
      rw [← nT, transpose_mul, transpose_transpose]
      refine (hRop _).1.trans ?_
      rw [nT]; have := (hRop Y).1; gcongr
    have a4 : 1 / 24 * τ * ‖x.1‖ ≤ E * (E * (M1 * ‖x.1‖)) := a1.trans (a3.trans (by gcongr))
    have a5 : 1 / 24 * τ * ‖x.1‖ = 25 / 24 * (E * (E * (M1 * ‖x.1‖))) := by rw [hτ]; ring
    have a6 : 0 < E * (E * (M1 * ‖x.1‖)) := by positivity
    linarith
  · push_neg at hN
    obtain ⟨hH, hHd⟩ : ∃ hH, hH = RkB.gram_isHermitian (R * D0) := ⟨_, rfl⟩
    rw [← hHd] at hN
    obtain ⟨dl, hdl⟩ : ∃ dl, dl = Fintype.card {i : Fin r // ¬ τ < Real.sqrt (hH.eigenvalues i)} := ⟨_, rfl⟩
    have hcard : r ≤ 2 * dl := by
      have h1 := Fintype.card_subtype_compl (fun i : Fin r => τ < Real.sqrt (hH.eigenvalues i))
      have h2 := Fintype.card_subtype_le (fun i : Fin r => τ < Real.sqrt (hH.eigenvalues i))
      rw [Fintype.card_fin] at h1 h2
      have h3 : 2 * Fintype.card {i : Fin r // τ < Real.sqrt (hH.eigenvalues i)} < r := by
        have : (2 * Fintype.card {i : Fin r // τ < Real.sqrt (hH.eigenvalues i)} : ℝ) < r := by linarith
        exact_mod_cast this
      omega
    let e : Fin dl ≃ {i : Fin r // ¬ τ < Real.sqrt (hH.eigenvalues i)} := (Fintype.equivFinOfCardEq hdl.symm).symm
    obtain ⟨V, hV⟩ : ∃ V : Matrix (Fin r) (Fin dl) ℝ, V = Matrix.of fun i j => hH.eigenvectorBasis (e j).1 i := ⟨_, rfl⟩
    have hdotb : ∀ a b, ∑ i, hH.eigenvectorBasis a i * hH.eigenvectorBasis b i = if a = b then 1 else 0 := by
      intro a b
      have := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal a b
      rw [PiLp.inner_apply] at this
      rw [← this]; exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
    have hVV : Vᵀ * V = 1 := by
      ext a b
      rw [Matrix.mul_apply, hV]
      simp only [transpose_apply, Matrix.of_apply]
      rw [hdotb, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · rw [ite_eq_right hab, ite_eq_right (fun h => hab (e.injective (Subtype.ext h)))]
    obtain ⟨M, hM1', hM2, hM3, hM4⟩ := exists_sym_low V hVV Φ (count_ok hcard (by omega))
    obtain ⟨u1, u2, u3⟩ := unit _ hM2 hM3 hM4
    refine ⟨_, u2, u3, u1, ?_⟩
    -- `|DΛ col| ≤ τ |Λ col|`
    have hlow : ∀ z : Fin dl → ℝ, ((R * D0) *ᵥ (V *ᵥ z)) ⬝ᵥ ((R * D0) *ᵥ (V *ᵥ z)) ≤ τ ^ 2 * ((V *ᵥ z) ⬝ᵥ (V *ᵥ z)) := by
      intro z
      have h1 : ((R * D0)ᵀ * (R * D0)) *ᵥ (V *ᵥ z) = V *ᵥ fun j => hH.eigenvalues (e j).1 * z j := by
        funext i
        have h2 : ∀ j, ((R * D0)ᵀ * (R * D0)) *ᵥ (fun i => hH.eigenvectorBasis (e j).1 i) = fun i => hH.eigenvalues (e j).1 * hH.eigenvectorBasis (e j).1 i := by
          intro j
          have := hH.mulVec_eigenvectorBasis (e j).1
          funext i; have h3 := congrFun this i
          simpa using h3
        have h4 : V *ᵥ z = ∑ j, z j • fun i => hH.eigenvectorBasis (e j).1 i := by
          funext i; rw [Finset.sum_apply, mulVec, dotProduct]
          exact Finset.sum_congr rfl fun j _ => by rw [hV, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
        rw [h4, mulVec_sum, Finset.sum_apply, mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mulVec_smul, h2 j, hV, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]; ring
      have h5 : ((R * D0) *ᵥ (V *ᵥ z)) ⬝ᵥ ((R * D0) *ᵥ (V *ᵥ z)) = (V *ᵥ z) ⬝ᵥ (V *ᵥ fun j => hH.eigenvalues (e j).1 * z j) := by
        rw [← h1, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, dotProduct_comm]
      have h6 : ∀ u v : Fin dl → ℝ, (V *ᵥ u) ⬝ᵥ (V *ᵥ v) = u ⬝ᵥ v := fun u v => by
        rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hVV, one_mulVec]
      rw [h5, h6, h6, dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h7 := (e j).2
      push_neg at h7
      have h8 : hH.eigenvalues (e j).1 ≤ τ ^ 2 := by
        by_cases h9 : 0 ≤ hH.eigenvalues (e j).1
        · rw [← Real.sq_sqrt h9]; have := Real.sqrt_nonneg (hH.eigenvalues (e j).1); gcongr
        · push_neg at h9; have := sq_nonneg τ; linarith
      calc z j * (hH.eigenvalues (e j).1 * z j) = hH.eigenvalues (e j).1 * (z j * z j) := by ring
        _ ≤ _ := by have := mul_self_nonneg (z j); gcongr
    obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = ‖V * M * Vᵀ‖⁻¹ • (V * M * Vᵀ) := ⟨_, rfl⟩
    rw [← hΛ] at u1 ⊢
    have h1 : ‖R * D0 * Λ‖ ≤ τ * ‖Λ‖ := by
      have := fs_mul_le_cols (R * D0) Λ (τ := τ) fun j => by
        have e2 : (fun l => Λ l j) = V *ᵥ (‖V * M * Vᵀ‖⁻¹ • fun i => (M * Vᵀ) i j) := by
          funext l
          rw [hΛ, Matrix.smul_apply, Matrix.mul_assoc, Matrix.mul_apply, mulVec, dotProduct, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
        rw [e2]; exact hlow _
      rw [← fsn, ← fsn, ← mul_pow] at this
      exact le_of_sq_le_sq this (by positivity)
    have h2 := (hRop (D0 * Λ)).2
    rw [← Matrix.mul_assoc] at h2
    rw [u1, mul_one] at h1
    calc _ ≤ E * ‖R * D0 * Λ‖ := h2
      _ ≤ E * τ := by gcongr
      _ = _ := by rw [hτ]; ring

theorem reidx_norm {p q p' q' : Type*} [Fintype p] [Fintype q] [Fintype p'] [Fintype q'] (e : p' ≃ p) (e' : q' ≃ q) (M : Matrix p q ℝ) :
    ‖M.submatrix e e'‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [fsn, fsn, fs, fs, ← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [← e'.sum_comp]; rfl

/-- General index sets. -/
theorem pick_low {d r : Type*} [Fintype d] [Fintype r] [Nonempty r] {k0 : ℕ} (hrd : Fintype.card r ≤ Fintype.card d) (B D0 : Matrix d r ℝ)
    {E M1 : ℝ} (hE : 1 ≤ E) (hM1 : 0 < M1)
    (hlo : ∀ x, (E ^ 2)⁻¹ * (x ⬝ᵥ x) ≤ (B *ᵥ x) ⬝ᵥ (B *ᵥ x)) (hhi : ∀ x, (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ E ^ 2 * (x ⬝ᵥ x))
    (Φ : Matrix r r ℝ →ₗ[ℝ] (Fin k0 → ℝ)) (hk : 24 * k0 < Fintype.card r ^ 2)
    (h : ∀ Λ : Matrix r r ℝ, Λᵀ = Λ → Φ Λ = 0 → ‖(1 / 2 : ℝ) • (D0 * Λ * Bᵀ + (D0 * Λ * Bᵀ)ᵀ)‖ ≤ M1 * ‖Λ‖) :
    ∃ Λ : Matrix r r ℝ, Λᵀ = Λ ∧ Φ Λ = 0 ∧ ‖Λ‖ = 1 ∧ ‖D0 * Λ‖ ≤ 25 * E ^ 3 * M1 := by
  classical
  let ed := (Fintype.equivFin d).symm
  let er := (Fintype.equivFin r).symm
  have hmv : ∀ x : Fin (Fintype.card r) → ℝ, (B.submatrix ed er) *ᵥ x = (B *ᵥ (x ∘ er.symm)) ∘ ed := fun x => by
    rw [Matrix.submatrix_mulVec_equiv]
  have hdot : ∀ u v : d → ℝ, (u ∘ ed) ⬝ᵥ (v ∘ ed) = u ⬝ᵥ v := fun u v => by simp only [dotProduct, Function.comp]; exact ed.sum_comp fun i => u i * v i
  have hdot' : ∀ x : Fin (Fintype.card r) → ℝ, (x ∘ er.symm) ⬝ᵥ (x ∘ er.symm) = x ⬝ᵥ x := fun x => by
    simp only [dotProduct, Function.comp]; exact er.symm.sum_comp fun i => x i * x i
  obtain ⟨Λ, h1, h2, h3, h4⟩ := pick_low_fin (d := Fintype.card d) (r := Fintype.card r) (k0 := k0) Fintype.card_pos hrd (B.submatrix ed er) (D0.submatrix ed er) hE hM1
    (fun x => by rw [hmv, hdot, ← hdot']; exact hlo _) (fun x => by rw [hmv, hdot, ← hdot']; exact hhi _)
    (Φ.comp (Matrix.reindexLinearEquiv ℝ ℝ er er).toLinearMap) hk (fun Λ a1 a2 => by
      have b1 := h (Λ.submatrix er.symm er.symm) (by rw [transpose_submatrix, a1]) a2
      rw [reidx_norm] at b1
      have e1 : D0.submatrix ed er * Λ * (B.submatrix ed er)ᵀ = (D0 * Λ.submatrix er.symm er.symm * Bᵀ).submatrix ed ed := by
        have : Λ = (Λ.submatrix er.symm er.symm).submatrix er er := by ext i j; simp
        conv_lhs => rw [this]
        rw [transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      rw [e1, transpose_submatrix]
      have e2 : ∀ X : Matrix _ _ ℝ, (1 / 2 : ℝ) • (X.submatrix ed ed + Xᵀ.submatrix ed ed) = ((1 / 2 : ℝ) • (X + Xᵀ)).submatrix ed ed := fun X => by
        ext i j; simp [mul_add]
      rw [e2, reidx_norm]; exact b1)
  refine ⟨Λ.submatrix er.symm er.symm, by rw [transpose_submatrix, h1], h2, by rw [reidx_norm]; exact h3, ?_⟩
  have e1 : D0.submatrix ed er * Λ = (D0 * Λ.submatrix er.symm er.symm).submatrix ed (Equiv.refl _ |>.trans er) := by
    have : Λ = (Λ.submatrix er.symm er.symm).submatrix er er := by ext i j; simp
    conv_lhs => rw [this]
    rw [Matrix.submatrix_mul_equiv]; rfl
  rw [e1, reidx_norm] at h4; exact h4

end PaperVerify.IM8

#print axioms PaperVerify.IM8.pick_low
