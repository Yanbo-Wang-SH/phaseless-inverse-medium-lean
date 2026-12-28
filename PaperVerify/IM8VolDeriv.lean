import PaperVerify.IM8FrameDet

/-!
# lem:cyl: `∂𝒱 = ±∂g` after freezing the maximizing frame

As in the paper, the maximizing frame at a point is frozen; then `𝒱 − g` vanishes at this point and is nonnegative
nearby, so its derivative there is zero and the bound for `∂g` also holds for `∂_{s′}𝒱`.

`A : E → Matrix N k ℝ` (`𝒜` as a function of the parameter `z = (t,v,x,Y)`), `𝒱(z) = √det(A(z)ᵀA(z))`,
the frozen orthonormal frame `W₀` attains `𝒱` at `z₀` (`frame_attained`), `g(z) = det(A(z)ᵀW₀)`.
* `vol_ge_abs_g`: `|g| ≤ 𝒱` everywhere (`frame_le`).
* **`vol_deriv_eq`**: `𝒱`, `g` differentiable at `z₀` ⇒ `𝒱′(z₀) = g′(z₀)` or `𝒱′(z₀) = −g′(z₀)`.
  The paper chooses the sign of the frame positive; here no column is flipped and the sign `±` is kept. Only
  `|∂𝒱| = |∂g|` is used, in agreement with the paper.
* `vol_deriv_bound`: `|∂g| ≤ B ⇒ |∂𝒱| ≤ B`.
* `vol_noise`, `vol_noise_sqrt`: `𝒜ᵗ𝒜 = BᵀB + λ²I` ⇒ `𝒱 ≥ λ^{k₀}` (in the paper `V_*(t) ≥ λ^{k₀}`: the noise block
  keeps the volume positive).
-/

open Matrix

namespace PaperVerify.IM8

variable {k : Type*} [Fintype k] [DecidableEq k] {N : Type*} [Fintype N] [DecidableEq N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem vol_ge_abs_g (A : E → Matrix N k ℝ) (W₀ : Matrix N k ℝ) (hW : W₀ᵀ * W₀ = 1) (z : E) :
    |((A z)ᵀ * W₀).det| ≤ Real.sqrt ((A z)ᵀ * A z).det := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (frame_le (A z) W₀ hW)

theorem vol_deriv_eq (A : E → Matrix N k ℝ) (W₀ : Matrix N k ℝ) (hW : W₀ᵀ * W₀ = 1) {z₀ : E}
    (hmax : ((A z₀)ᵀ * W₀).det ^ 2 = ((A z₀)ᵀ * A z₀).det)
    {V' g' : E →L[ℝ] ℝ}
    (hV : HasFDerivAt (fun z => Real.sqrt ((A z)ᵀ * A z).det) V' z₀)
    (hg : HasFDerivAt (fun z => ((A z)ᵀ * W₀).det) g' z₀) :
    V' = g' ∨ V' = -g' := by
  have hge := vol_ge_abs_g A W₀ hW
  have heq : Real.sqrt ((A z₀)ᵀ * A z₀).det = |((A z₀)ᵀ * W₀).det| := by
    rw [← hmax, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 ((A z₀)ᵀ * W₀).det with hpos | hneg
  · left
    have hmin : IsLocalMin (fun z => Real.sqrt ((A z)ᵀ * A z).det - ((A z)ᵀ * W₀).det) z₀ := by
      refine Filter.Eventually.of_forall (fun z => ?_)
      simp only
      rw [heq, abs_of_nonneg hpos, sub_self]
      linarith [hge z, le_abs_self ((A z)ᵀ * W₀).det]
    have := hmin.hasFDerivAt_eq_zero (hV.sub hg)
    exact sub_eq_zero.mp this
  · right
    have hmin : IsLocalMin (fun z => Real.sqrt ((A z)ᵀ * A z).det + ((A z)ᵀ * W₀).det) z₀ := by
      refine Filter.Eventually.of_forall (fun z => ?_)
      simp only
      rw [heq, abs_of_neg hneg, neg_add_cancel]
      linarith [hge z, neg_abs_le ((A z)ᵀ * W₀).det]
    have := hmin.hasFDerivAt_eq_zero (hV.add hg)
    exact eq_neg_of_add_eq_zero_left this

/-- A bound for `∂g` gives the same bound for `∂𝒱`. -/
theorem vol_deriv_bound (A : E → Matrix N k ℝ) (W₀ : Matrix N k ℝ) (hW : W₀ᵀ * W₀ = 1) {z₀ : E}
    (hmax : ((A z₀)ᵀ * W₀).det ^ 2 = ((A z₀)ᵀ * A z₀).det)
    {V' g' : E →L[ℝ] ℝ}
    (hV : HasFDerivAt (fun z => Real.sqrt ((A z)ᵀ * A z).det) V' z₀)
    (hg : HasFDerivAt (fun z => ((A z)ᵀ * W₀).det) g' z₀) {v : E} {B : ℝ} (hB : |g' v| ≤ B) :
    |V' v| ≤ B := by
  rcases vol_deriv_eq A W₀ hW hmax hV hg with h | h
  · rw [h]; exact hB
  · rw [h, ContinuousLinearMap.neg_apply, abs_neg]; exact hB

/-- **The noise block**: `𝒜ᵗ𝒜 = BᵀB + λ²I` (the last component of `𝒜c` is `λc`) ⇒ `det(𝒜ᵗ𝒜) ≥ λ^{2k₀}`,
that is, `𝒱 ≥ λ^{k₀}`. -/
theorem vol_noise (B : Matrix N k ℝ) {lam : ℝ} (hl : lam ≠ 0) :
    (lam ^ 2) ^ Fintype.card k ≤ (Bᵀ * B + lam ^ 2 • (1 : Matrix k k ℝ)).det := by
  have hl2 : 0 < lam ^ 2 := by positivity
  have hXd : (lam ^ 2 • (1 : Matrix k k ℝ)).PosDef := PosDef.one.smul hl2
  have hYd : (Bᵀ * B + lam ^ 2 • (1 : Matrix k k ℝ)).PosDef := Matrix.PosDef.posSemidef_add (psd_gram B) hXd
  have h := det_mono hXd.posSemidef hYd.posSemidef hYd.det_pos.ne'
    (by rw [add_sub_cancel_right]; exact psd_gram B)
  rwa [det_smul, det_one, mul_one] at h

theorem vol_noise_sqrt (B : Matrix N k ℝ) {lam : ℝ} (hl : 0 < lam) :
    lam ^ Fintype.card k ≤ Real.sqrt (Bᵀ * B + lam ^ 2 • (1 : Matrix k k ℝ)).det := by
  have h := vol_noise B hl.ne'
  rw [← pow_mul, mul_comm, pow_mul] at h
  calc lam ^ Fintype.card k = Real.sqrt ((lam ^ Fintype.card k) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
    _ ≤ _ := Real.sqrt_le_sqrt h

end PaperVerify.IM8

#print axioms PaperVerify.IM8.vol_deriv_eq
#print axioms PaperVerify.IM8.vol_deriv_bound
#print axioms PaperVerify.IM8.vol_noise_sqrt
