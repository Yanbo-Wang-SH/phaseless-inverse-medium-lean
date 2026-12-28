import Mathlib

/-!
# Three ingredients of lem:cgo

* (eq:zeta), (eq:zetaid): `ζ_{1,2} = −ℓ/2 ± s b ± i T a`, `s = √(T² + k² − |ℓ|²/4)`, where `a, b` are orthogonal
  unit vectors, both perpendicular to `ℓ`, and `|ℓ| ≤ T`. Writing `ζ = X + iY`, the complex bilinear square is
  `ζ·ζ = |X|² − |Y|² + 2i X·Y`, and `ζ·ζ = k²`, `ζ₁ + ζ₂ = −ℓ`, `|ζ|² = k² + 2T²` (`zeta_identities`).
* The imaginary part of the symbol `|λ|² + 2ζ·λ` is `2T a·λ`; for `a·λ_m = m₁ + 1/2` its absolute value is
  ≥ `T` (`symbol_im_bound`).
* Fixed point: `‖P‖ ≤ 1/T`, `‖Q‖ ≤ K`, `‖g‖ ≤ K`, `K/T ≤ 1/2` ⇒ there is `r = P(g + Qr)` with `‖r‖ ≤ 2K/T`
  (`cgo_fixed_point`; in the paper, the contraction `r ↦ P_j(q_j(1+r))`, with `g = q_j` and `Q` = multiplication
  by `q_j`).
The equivalence of the space `X_a` with `H²` and the algebra property of `H²` are not treated here.
-/

open scoped RealInnerProductSpace

namespace PaperVerify.IM8

section Zeta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- (eq:zetaid). -/
theorem zeta_identities {ℓ a b : E} {T k : ℝ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    (haℓ : ⟪a, ℓ⟫ = 0) (hbℓ : ⟪b, ℓ⟫ = 0) (hℓT : ‖ℓ‖ ≤ T) :
    let s := Real.sqrt (T ^ 2 + k ^ 2 - ‖ℓ‖ ^ 2 / 4)
    let X1 := -((1 / 2 : ℝ) • ℓ) + s • b
    let X2 := -((1 / 2 : ℝ) • ℓ) - s • b
    let Y1 := T • a
    let Y2 := -(T • a)
    (‖X1‖ ^ 2 - ‖Y1‖ ^ 2 = k ^ 2 ∧ ⟪X1, Y1⟫ = 0 ∧ ‖X1‖ ^ 2 + ‖Y1‖ ^ 2 = k ^ 2 + 2 * T ^ 2) ∧
    (‖X2‖ ^ 2 - ‖Y2‖ ^ 2 = k ^ 2 ∧ ⟪X2, Y2⟫ = 0 ∧ ‖X2‖ ^ 2 + ‖Y2‖ ^ 2 = k ^ 2 + 2 * T ^ 2) ∧
    X1 + X2 = -ℓ ∧ Y1 + Y2 = 0 := by
  intro s X1 X2 Y1 Y2
  have hℓ0 : 0 ≤ ‖ℓ‖ := norm_nonneg _
  have hrad : 0 ≤ T ^ 2 + k ^ 2 - ‖ℓ‖ ^ 2 / 4 := by nlinarith [sq_nonneg k]
  have hs2 : s ^ 2 = T ^ 2 + k ^ 2 - ‖ℓ‖ ^ 2 / 4 := Real.sq_sqrt hrad
  have hbℓ' : ⟪ℓ, b⟫ = 0 := by rw [real_inner_comm]; exact hbℓ
  have hℓa : ⟪ℓ, a⟫ = 0 := by rw [real_inner_comm]; exact haℓ
  have hba : ⟪b, a⟫ = 0 := by rw [real_inner_comm]; exact hab
  have nX1 : ‖X1‖ ^ 2 = T ^ 2 + k ^ 2 := by
    simp only [X1]
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      inner_smul_left, inner_smul_right, hbℓ', hbℓ, real_inner_self_eq_norm_sq, hb, RCLike.conj_to_real]
    linear_combination hs2
  have nX2 : ‖X2‖ ^ 2 = T ^ 2 + k ^ 2 := by
    simp only [X2]
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right,
      inner_smul_left, inner_smul_right, hbℓ', hbℓ, real_inner_self_eq_norm_sq, hb, RCLike.conj_to_real]
    linear_combination hs2
  have nY1 : ‖Y1‖ ^ 2 = T ^ 2 := by
    simp only [Y1]; rw [norm_smul, mul_pow, ha, Real.norm_eq_abs, sq_abs]; ring
  have nY2 : ‖Y2‖ ^ 2 = T ^ 2 := by
    simp only [Y2]; rw [norm_neg, norm_smul, mul_pow, ha, Real.norm_eq_abs, sq_abs]; ring
  have iX1 : ⟪X1, Y1⟫ = 0 := by
    simp only [X1, Y1, inner_add_left, inner_neg_left, inner_smul_left, inner_smul_right, hℓa,
      hba]
    simp
  have iX2 : ⟪X2, Y2⟫ = 0 := by
    simp only [X2, Y2, inner_sub_left, inner_neg_left, inner_neg_right, inner_smul_left,
      inner_smul_right, hℓa, hba]
    simp
  refine ⟨⟨by rw [nX1, nY1]; ring, iX1, by rw [nX1, nY1]; ring⟩,
    ⟨by rw [nX2, nY2]; ring, iX2, by rw [nX2, nY2]; ring⟩, ?_, ?_⟩
  · simp only [X1, X2]
    rw [show (-((1 / 2 : ℝ) • ℓ) + s • b) + (-((1 / 2 : ℝ) • ℓ) - s • b) =
      -(((1 / 2 : ℝ) + 1 / 2) • ℓ) by rw [add_smul]; abel]
    norm_num
  · simp only [Y1, Y2]; abel

end Zeta

/-- Imaginary part of the symbol: `|2T(m + 1/2)| ≥ T`. -/
theorem symbol_im_bound {T : ℝ} (hT : 0 ≤ T) (m : ℤ) : T ≤ |2 * T * ((m : ℝ) + 1 / 2)| := by
  have h : 1 ≤ |2 * (m : ℝ) + 1| := by
    have : (1 : ℤ) ≤ |2 * m + 1| := by
      rcases le_or_gt 0 m with hm | hm
      · rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_neg (by omega)]; omega
    exact_mod_cast this
  rw [show 2 * T * ((m : ℝ) + 1 / 2) = T * (2 * m + 1) by ring, abs_mul, abs_of_nonneg hT]
  nlinarith

section Fixed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Fixed point (contraction mapping). -/
theorem cgo_fixed_point (P Q : X →L[ℂ] X) (g : X) {T K : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    (hP : ‖P‖ ≤ 1 / T) (hQ : ‖Q‖ ≤ K) (hg : ‖g‖ ≤ K) (hKT : K / T ≤ 1 / 2) :
    ∃ r : X, r = P (g + Q r) ∧ ‖r‖ ≤ 2 * K / T := by
  have hPQ : ‖P * Q‖ < 1 := by
    calc ‖P * Q‖ ≤ ‖P‖ * ‖Q‖ := norm_mul_le _ _
      _ ≤ 1 / T * K := mul_le_mul hP hQ (norm_nonneg _) (by positivity)
      _ = K / T := by ring
      _ < 1 := by linarith
  have hu : IsUnit (1 - P * Q) := ⟨Units.oneSub (P * Q) hPQ, rfl⟩
  set r := Ring.inverse (1 - P * Q) (P g) with hr
  have heq : r - P (Q r) = P g := by
    have := congrArg (fun S : X →L[ℂ] X => S (P g)) (Ring.mul_inverse_cancel _ hu)
    simpa using this
  have hfix : r = P (g + Q r) := by
    rw [map_add]; linear_combination (norm := abel) heq
  refine ⟨r, hfix, ?_⟩
  have hb : ‖r‖ ≤ 1 / T * (K + K * ‖r‖) := by
    calc ‖r‖ = ‖P (g + Q r)‖ := by rw [← hfix]
      _ ≤ ‖P‖ * ‖g + Q r‖ := P.le_opNorm _
      _ ≤ 1 / T * (K + K * ‖r‖) := by
          refine mul_le_mul hP ?_ (norm_nonneg _) (by positivity)
          refine (norm_add_le _ _).trans (add_le_add hg ?_)
          exact (Q.le_opNorm r).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))
  have hr0 := norm_nonneg r
  have h1 : ‖r‖ ≤ K / T + K / T * ‖r‖ := by
    calc ‖r‖ ≤ 1 / T * (K + K * ‖r‖) := hb
      _ = K / T + K / T * ‖r‖ := by ring
  have h2 : K / T * ‖r‖ ≤ 1 / 2 * ‖r‖ := mul_le_mul_of_nonneg_right hKT hr0
  have h3 : ‖r‖ ≤ 2 * (K / T) := by linarith
  calc ‖r‖ ≤ 2 * (K / T) := h3
    _ = 2 * K / T := by ring

end Fixed

end PaperVerify.IM8

#print axioms PaperVerify.IM8.zeta_identities
#print axioms PaperVerify.IM8.symbol_im_bound
#print axioms PaperVerify.IM8.cgo_fixed_point
