import Mathlib

/-!
# lem:cyl: the supremum of |g| over frames equals 𝒱, and |g| ≤ 𝒱 times the exterior norm

In the paper: `𝒜 : ℝ^{k₀} → 𝔈`, `𝒱 = √det(𝒜ᵗ𝒜)`, `𝒟 = 𝒜ᵗ`, `g = det(𝒟e_j)` (`e_j` an orthonormal `k₀`-frame in `𝔈`).
Matrix form: `A : N × k` (that is, `𝒜`), frame `W : N × k`, `g = det(AᵀW)`, `𝒱² = det(AᵀA)`. `𝔈` is taken
finite-dimensional.
* `det_le_one_of_psd`: `0 ≤ Z ≤ I ⇒ det Z ≤ 1`.
* `exists_normalizer`, `det_mono`: `0 ≤ X ≤ Y`, `det Y ≠ 0 ⇒ det X ≤ det Y`.
* **`det_gram_le`**: `det(AᵀW)² ≤ det(AᵀA)·det(WᵀW)` (for any frame, the determinant of the images is at most 𝒱
  times the exterior norm of the frame).
* **`frame_le`**, **`frame_attained`**: `g² ≤ 𝒱²` on orthonormal frames, with equality for some orthonormal frame
  (`W = A·R`, `RᵀAᵀAR = I`; the paper uses `𝒟ᵗ(𝒟𝒟ᵗ)^{−1/2}`). Hence the supremum equals `𝒱`.
* **`frame_replace`**: if one column of the frame is replaced by `y` and the other columns are orthonormal, then
  `g² ≤ 𝒱²‖y‖²` (the frame is indexed by `ι ⊕ Unit`).
-/

open Matrix

namespace PaperVerify.IM8

noncomputable section

variable {k : Type*} [Fintype k] [DecidableEq k]

theorem det_le_one_of_psd {Z : Matrix k k ℝ} (hZ : Z.PosSemidef) (hIZ : (1 - Z).PosSemidef) :
    Z.det ≤ 1 := by
  rw [hZ.isHermitian.det_eq_prod_eigenvalues]
  refine Finset.prod_le_one₀ (fun i _ => by simpa using hZ.eigenvalues_nonneg i) (fun i _ => ?_)
  have hv := hIZ.dotProduct_mulVec_nonneg (⇑(hZ.isHermitian.eigenvectorBasis i))
  have hn : (⇑(hZ.isHermitian.eigenvectorBasis i)) ⬝ᵥ star (⇑(hZ.isHermitian.eigenvectorBasis i))
      = (1 : ℝ) := by
    rw [← EuclideanSpace.inner_eq_star_dotProduct, real_inner_self_eq_norm_sq,
      hZ.isHermitian.eigenvectorBasis.orthonormal.1 i]
    norm_num
  rw [sub_mulVec, one_mulVec, hZ.isHermitian.mulVec_eigenvectorBasis, dotProduct_sub,
    dotProduct_smul, dotProduct_comm (star _), hn] at hv
  simp only [smul_eq_mul, mul_one] at hv
  have : hZ.isHermitian.eigenvalues i ≤ 1 := by linarith
  simpa using this

/-- `Y ≥ 0`, `det Y ≠ 0` ⇒ there is `R` with `RᵀYR = I`. -/
theorem exists_normalizer {Y : Matrix k k ℝ} (hY : Y.PosSemidef) (hd : Y.det ≠ 0) :
    ∃ R : Matrix k k ℝ, Rᵀ * Y * R = 1 := by
  have hH := hY.isHermitian
  have hprod := hd
  rw [hH.det_eq_prod_eigenvalues, Finset.prod_ne_zero_iff] at hprod
  have hpos : ∀ i, 0 < hH.eigenvalues i := fun i =>
    lt_of_le_of_ne (hY.eigenvalues_nonneg i) (fun h => hprod i (Finset.mem_univ _) (by simp [← h]))
  set U : Matrix k k ℝ := (hH.eigenvectorUnitary : Matrix k k ℝ) with hUdef
  have hUU : star U * U = 1 := (Unitary.mem_iff.mp hH.eigenvectorUnitary.2).1
  have hspec : Y = U * diagonal hH.eigenvalues * star U := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa using this
  set D : Matrix k k ℝ := diagonal (fun i => (Real.sqrt (hH.eigenvalues i))⁻¹) with hDdef
  refine ⟨U * D, ?_⟩
  have hD : Dᵀ = D := by rw [hDdef, diagonal_transpose]
  have hUt : Uᵀ = star U := by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  calc (U * D)ᵀ * Y * (U * D) = D * (star U * U) * diagonal hH.eigenvalues * (star U * U) * D := by
        rw [transpose_mul, hD, hUt]
        conv_lhs => rw [hspec]
        simp only [Matrix.mul_assoc]
    _ = D * diagonal hH.eigenvalues * D := by rw [hUU, Matrix.mul_one, Matrix.mul_one]
    _ = 1 := by
        rw [hDdef, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
        congr 1; funext i
        have h1 := hpos i
        have hs : Real.sqrt (hH.eigenvalues i) * Real.sqrt (hH.eigenvalues i) = hH.eigenvalues i :=
          Real.mul_self_sqrt h1.le
        have hs0 : 0 < Real.sqrt (hH.eigenvalues i) := Real.sqrt_pos.mpr h1
        rw [mul_comm, ← mul_assoc, ← mul_inv, hs, inv_mul_cancel₀ h1.ne']

/-- **The determinant is monotone in the positive semidefinite order**. -/
theorem det_mono {X Y : Matrix k k ℝ} (hX : X.PosSemidef) (hY : Y.PosSemidef) (hd : Y.det ≠ 0)
    (hXY : (Y - X).PosSemidef) : X.det ≤ Y.det := by
  obtain ⟨R, hR⟩ := exists_normalizer hY hd
  have hZ : (Rᵀ * X * R).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hX.conjTranspose_mul_mul_same R
  have hIZ : (1 - Rᵀ * X * R).PosSemidef := by
    have : 1 - Rᵀ * X * R = Rᵀ * (Y - X) * R := by
      rw [← hR, Matrix.mul_sub, Matrix.sub_mul]
    rw [this]
    simpa [conjTranspose_eq_transpose_of_trivial] using hXY.conjTranspose_mul_mul_same R
  have h1 := det_le_one_of_psd hZ hIZ
  have h2 : (Rᵀ * Y * R).det = 1 := by rw [hR, det_one]
  rw [det_mul, det_mul, det_transpose] at h1 h2
  have hc : 0 ≤ R.det * R.det := mul_self_nonneg _
  have hc' : 0 < R.det * R.det := by
    rcases hc.lt_or_eq with h | h
    · exact h
    · exfalso
      have e : R.det * Y.det * R.det = (R.det * R.det) * Y.det := by ring
      rw [e, ← h, zero_mul] at h2
      exact zero_ne_one h2
  have h3 : R.det * R.det * (X.det - Y.det) ≤ 0 := by nlinarith
  by_contra hh
  push_neg at hh
  have := mul_pos hc' (sub_pos.mpr hh)
  linarith

variable {N : Type*} [Fintype N] [DecidableEq N]

theorem psd_gram (A : Matrix N k ℝ) : (Aᵀ * A).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A

theorem det_gram_ne_zero {A W : Matrix N k ℝ} (h : (Aᵀ * W).det ≠ 0) : (Wᵀ * W).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc, hGc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hself : (W *ᵥ c) ⬝ᵥ (W *ᵥ c) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hGc, zero_dotProduct]
  have hWc : W *ᵥ c = 0 := dotProduct_self_eq_zero.mp hself
  apply h
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc, by rw [← mulVec_mulVec, hWc, mulVec_zero]⟩

/-- **`det(AᵀW)² ≤ det(AᵀA)·det(WᵀW)`**. -/
theorem det_gram_le (A W : Matrix N k ℝ) :
    (Aᵀ * W).det ^ 2 ≤ (Aᵀ * A).det * (Wᵀ * W).det := by
  have hM := psd_gram A
  have hG := psd_gram W
  by_cases h : (Aᵀ * W).det = 0
  · rw [h]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg hM.det_nonneg hG.det_nonneg
  have hGd := det_gram_ne_zero h
  have hMd : (Aᵀ * A).det ≠ 0 := by
    apply det_gram_ne_zero (W := A) (A := W)
    rwa [← det_transpose, transpose_mul, transpose_transpose]
  set G := Wᵀ * W with hGdef
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.mpr hGd
  set P := W * G⁻¹ * Wᵀ with hP
  have hGsym : (G⁻¹)ᵀ = G⁻¹ := by
    rw [transpose_nonsing_inv, hGdef, transpose_mul, transpose_transpose]
  have hPP : P * P = P := by
    rw [hP]
    calc W * G⁻¹ * Wᵀ * (W * G⁻¹ * Wᵀ) = W * (G⁻¹ * G) * G⁻¹ * Wᵀ := by
          rw [hGdef]; simp only [Matrix.mul_assoc]
      _ = W * G⁻¹ * Wᵀ := by rw [nonsing_inv_mul _ hGu, Matrix.mul_one]
  have hPt : Pᵀ = P := by
    rw [hP, transpose_mul, transpose_mul, transpose_transpose, hGsym, Matrix.mul_assoc]
  have hIP : (1 - P) = (1 - P)ᵀ * (1 - P) := by
    rw [transpose_sub, transpose_one, hPt, sub_mul, one_mul, mul_sub, mul_one, hPP]; abel
  have hdiff : (Aᵀ * A - Aᵀ * P * A).PosSemidef := by
    have e : Aᵀ * A - Aᵀ * P * A = Aᵀ * (1 - P) * A := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    rw [e, hIP]
    have h2 := (posSemidef_conjTranspose_mul_self (1 - P)).conjTranspose_mul_mul_same A
    simpa [conjTranspose_eq_transpose_of_trivial] using h2
  have hH : (Aᵀ * P * A).PosSemidef := by
    have h2 := hG.inv.conjTranspose_mul_mul_same (Wᵀ * A)
    have e : (Wᵀ * A)ᴴ * G⁻¹ * (Wᵀ * A) = Aᵀ * P * A := by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose, hP]
      simp only [Matrix.mul_assoc]
    rwa [e] at h2
  have hmono := det_mono hH hM hMd hdiff
  have hdetH : (Aᵀ * P * A).det = (Aᵀ * W).det ^ 2 * G⁻¹.det := by
    have e : Aᵀ * P * A = (Aᵀ * W) * G⁻¹ * (Aᵀ * W)ᵀ := by
      rw [hP, transpose_mul, transpose_transpose]; simp only [Matrix.mul_assoc]
    rw [e, det_mul, det_mul, det_transpose]; ring
  have hGinv : G⁻¹.det * G.det = 1 := by rw [← det_mul, nonsing_inv_mul _ hGu, det_one]
  have hGpos : 0 < G.det := lt_of_le_of_ne hG.det_nonneg (Ne.symm hGd)
  rw [hdetH] at hmono
  have h3 := mul_le_mul_of_nonneg_right hmono hGpos.le
  calc (Aᵀ * W).det ^ 2 = (Aᵀ * W).det ^ 2 * G⁻¹.det * G.det := by rw [mul_assoc, hGinv, mul_one]
    _ ≤ _ := h3

/-- Orthonormal frames: `g² ≤ 𝒱²`. -/
theorem frame_le (A W : Matrix N k ℝ) (hW : Wᵀ * W = 1) : (Aᵀ * W).det ^ 2 ≤ (Aᵀ * A).det := by
  simpa [hW] using det_gram_le A W

/-- Some orthonormal frame attains `g² = 𝒱²` (when `𝒱 > 0`). -/
theorem frame_attained (A : Matrix N k ℝ) (hd : (Aᵀ * A).det ≠ 0) :
    ∃ W : Matrix N k ℝ, Wᵀ * W = 1 ∧ (Aᵀ * W).det ^ 2 = (Aᵀ * A).det := by
  obtain ⟨R, hR⟩ := exists_normalizer (psd_gram A) hd
  refine ⟨A * R, ?_, ?_⟩
  · rw [transpose_mul, ← hR]; simp only [Matrix.mul_assoc]
  · have h2 : (Rᵀ * (Aᵀ * A) * R).det = 1 := by rw [hR, det_one]
    rw [det_mul, det_mul, det_transpose] at h2
    rw [← Matrix.mul_assoc, det_mul]
    linear_combination (Aᵀ * A).det * h2

/-- If one column of the frame is `y` and the others are orthonormal, the squared exterior norm satisfies
`det(WᵀW) ≤ ‖y‖²`. -/
theorem gram_replace_le {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix N (ι ⊕ Unit) ℝ)
    (hW : ∀ a b, (Wᵀ * W) (Sum.inl a) (Sum.inl b) = if a = b then 1 else 0) :
    (Wᵀ * W).det ≤ (Wᵀ * W) (Sum.inr ()) (Sum.inr ()) := by
  set G := Wᵀ * W with hG
  have hsym : ∀ i j, G i j = G j i := by
    intro i j; simp only [hG, mul_apply, transpose_apply]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have h11 : G.toBlocks₁₁ = 1 := by
    ext a b; simp only [toBlocks₁₁, Matrix.of_apply, hW]; rw [Matrix.one_apply]
  have hnn : 0 ≤ ∑ a, G (Sum.inr ()) (Sum.inl a) * G (Sum.inl a) (Sum.inr ()) :=
    Finset.sum_nonneg (fun a _ => by rw [hsym (Sum.inl a)]; exact mul_self_nonneg _)
  conv_lhs => rw [← fromBlocks_toBlocks G, h11, det_fromBlocks_one₁₁, det_unique]
  simp only [toBlocks₂₂, toBlocks₂₁, toBlocks₁₂, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.of_apply]
  linarith

/-- **`|g_j| ≤ 𝒱‖y‖`**: the `ι` columns of `W` are orthonormal and the `Unit` column is `y`. -/
theorem frame_replace {ι : Type*} [Fintype ι] [DecidableEq ι] (A W : Matrix N (ι ⊕ Unit) ℝ)
    (hW : ∀ a b, (Wᵀ * W) (Sum.inl a) (Sum.inl b) = if a = b then 1 else 0) :
    (Aᵀ * W).det ^ 2 ≤ (Aᵀ * A).det * ∑ n, W n (Sum.inr ()) ^ 2 := by
  have h1 := det_gram_le A W
  have h2 := gram_replace_le W hW
  have e : (Wᵀ * W) (Sum.inr ()) (Sum.inr ()) = ∑ n, W n (Sum.inr ()) ^ 2 := by
    rw [Matrix.mul_apply]; simp only [transpose_apply, sq]
  rw [e] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (psd_gram A).det_nonneg)

end

end PaperVerify.IM8

#print axioms PaperVerify.IM8.det_mono
#print axioms PaperVerify.IM8.det_gram_le
#print axioms PaperVerify.IM8.frame_attained
#print axioms PaperVerify.IM8.frame_replace
