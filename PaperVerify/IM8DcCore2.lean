import PaperVerify.IM8DcCore
import PaperVerify.IM8Contract
import PaperVerify.IM8Isolate
import PaperVerify.IM8Quad
import PaperVerify.IM8TrStep2

/-!
# The finite-dimensional core of lem:decay

Complex matrices are written by real and imaginary parts: `C = A + iQ`, `𝒮̇[f] = S1r + iS1i`,
`½𝒮̈[f] = S2r + iS2i`, `Ċ = C1r + iC1i`, `½Re C̈ = C2r`.
`p1, p2` are the first and second order coefficients of `P(τ) = Re(𝒮C𝒮ᵗ)`. **`decay_core`**: the elimination,
the control of the imaginary part and the second variation in the paper's proof.
-/

open Matrix
open scoped Matrix.Norms.Frobenius

namespace PaperVerify.IM8

variable {d r : Type*} [Fintype d] [Fintype r]

/-- First order coefficient. -/
def p1 (S A Q S1r S1i C1r : Matrix d d ℝ) : Matrix d d ℝ := (S1r * A - S1i * Q) * Sᵀ + S * C1r * Sᵀ + S * (A * S1rᵀ - Q * S1iᵀ)
/-- Second order coefficient (`½P̈`). -/
def p2 (S A Q S1r S1i C1r C1i S2r S2i C2r : Matrix d d ℝ) : Matrix d d ℝ :=
  (S2r * A - S2i * Q) * Sᵀ + S * C2r * Sᵀ + S * (A * S2rᵀ - Q * S2iᵀ) + (S1r * C1r - S1i * C1i) * Sᵀ + S * (C1r * S1rᵀ - C1i * S1iᵀ) +
    ((S1r * A - S1i * Q) * S1rᵀ - (S1r * Q + S1i * A) * S1iᵀ)

def lo (io : r → d) (M : Matrix d d ℝ) : Matrix r d ℝ := M.submatrix io id

theorem lo_mul (io : r → d) (M N : Matrix d d ℝ) : lo io (M * N) = lo io M * N := by ext i j; rfl
theorem lo_add (io : r → d) (M N : Matrix d d ℝ) : lo io (M + N) = lo io M + lo io N := rfl
theorem lo_sub (io : r → d) (M N : Matrix d d ℝ) : lo io (M - N) = lo io M - lo io N := rfl

theorem lo_norm {io : r → d} (hio : Function.Injective io) (M : Matrix d d ℝ) : ‖lo io M‖ ≤ ‖M‖ := by
  classical
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [fsn, fsn, fs, fs]
  have : ∑ i, ∑ j, lo io M i j ^ 2 = ∑ i ∈ Finset.univ.image io, ∑ j, M i j ^ 2 := by
    rw [Finset.sum_image fun a _ b _ h => hio h]; rfl
  rw [this]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => Finset.sum_nonneg fun j _ => sq_nonneg _

theorem dot_mul_le {p q : Type*} [Fintype p] [Fintype q] (M : Matrix p q ℝ) (a : p → ℝ) (v : q → ℝ) : |a ⬝ᵥ (M *ᵥ v)| ≤ ‖M‖ * nm a * nm v := by
  have h : a ⬝ᵥ (M *ᵥ v) = trace (M * vecMulVec v a) := by
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  rw [h]
  refine (tr_le _ _).trans ?_
  have h2 : ‖vecMulVec v a‖ = nm v * nm a := by
    refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (nm_nonneg _) (nm_nonneg _))).mp ?_
    rw [vmv_norm, mul_pow, nm_sq, nm_sq]
  rw [h2]; exact le_of_eq (by ring)

theorem two_small {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) (h : 2 * x ^ 2 + 2 * y ^ 2 ≤ c * Real.sqrt (x ^ 2 + y ^ 2)) : x ≤ c ∧ y ≤ c := by
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (x ^ 2 + y ^ 2) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have hs2 : s ^ 2 = x ^ 2 + y ^ 2 := by rw [hs]; exact Real.sq_sqrt (by positivity)
  rw [← hs] at h
  have hsc : s ≤ c := by
    rcases hs0.eq_or_lt with h0 | h0
    · rw [← h0]; exact hc
    · refine le_of_mul_le_mul_right ?_ h0; nlinarith
  exact ⟨(le_of_sq_le_sq (by rw [hs2]; nlinarith) hs0).trans hsc, (le_of_sq_le_sq (by rw [hs2]; nlinarith) hs0).trans hsc⟩

set_option maxHeartbeats 800000 in
theorem decay_core [Nonempty r] {V : Type*} [NormedAddCommGroup V] {io : r → d} (hio : Function.Injective io) {k0 : ℕ}
    (S A Q : Matrix d d ℝ) (B : Matrix d r ℝ) (hA : Aᵀ = A) (hQ : Qᵀ = Q) (T0 : (Fin k0 → ℝ) →ₗ[ℝ] Matrix d d ℝ) (hT0 : ∀ c, (T0 c)ᵀ = T0 c)
    (S1r S1i C1r C1i S2r S2i C2r : V → Matrix d d ℝ) (c1 c2 : V → Fin k0 → ℝ) (hC1 : ∀ f, C1r f = T0 (c1 f)) (hC2 : ∀ f, C2r f = T0 (c2 f))
    {Λ1 N1 E E6 Y m : ℝ} (hΛ0 : 0 < Λ1) (hN0 : 0 ≤ N1) (hE : 1 ≤ E) (hE6 : 0 < E6) (hY : 0 ≤ Y) (hm : (Fintype.card r : ℝ) ≤ m)
    (b1 : ∀ f, ‖p1 S A Q (S1r f) (S1i f) (C1r f)‖ ≤ Λ1 * ‖f‖)
    (b2 : ∀ f, ‖p2 S A Q (S1r f) (S1i f) (C1r f) (C1i f) (S2r f) (S2i f) (C2r f)‖ ≤ Λ1 * ‖f‖ ^ 2)
    (b3 : ∀ f, ‖S1r f‖ ≤ N1 * ‖f‖) (b4 : ∀ f, ‖S1i f‖ ≤ N1 * ‖f‖) (b5 : ∀ f, ‖S2r f‖ ≤ N1 * ‖f‖ ^ 2) (b6 : ∀ f, ‖S2i f‖ ≤ N1 * ‖f‖ ^ 2)
    (R : V → Matrix r d ℝ) (W : V → Matrix d d ℝ) (hW : ∀ f, (W f)ᵀ = W f) (hR : ∀ f, lo io (S1r f) = R f) (hBW : ∀ f, lo io (S1i f) = Bᵀ * W f)
    (hlo : ∀ x, (E ^ 2)⁻¹ * (x ⬝ᵥ x) ≤ (B *ᵥ x) ⬝ᵥ (B *ᵥ x)) (hhi : ∀ x, (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ E ^ 2 * (x ⬝ᵥ x))
    (hright : ∀ D : Matrix r d ℝ, ∀ H : Matrix d r ℝ, ∃ f, R f = D ∧ (∀ H' : Matrix d r ℝ, trace (W f * ((1 / 2 : ℝ) • (H' * Bᵀ + (H' * Bᵀ)ᵀ))) =
        trace (((1 / 2 : ℝ) • (H * Bᵀ + (H * Bᵀ)ᵀ)) * ((1 / 2 : ℝ) • (H' * Bᵀ + (H' * Bᵀ)ᵀ)))) ∧
        ‖f‖ ≤ E6 * Real.sqrt (‖D‖ ^ 2 + ‖(1 / 2 : ℝ) • (H * Bᵀ + (H * Bᵀ)ᵀ)‖ ^ 2))
    (hright0 : ∀ D : Matrix r d ℝ, ∃ f, R f = D ∧ Bᵀ * W f = 0 ∧ ‖f‖ ≤ E6 * ‖D‖)
    (hk : 24 * k0 < Fintype.card r ^ 2)
    {a : d → ℝ} (ha : nm a = 1) (hya : nm (Sᵀ *ᵥ a) ≤ Y) :
    |a ⬝ᵥ ((S * A * Sᵀ) *ᵥ a)| ≤ m * (Λ1 * (E6 * Y) ^ 2 + 2 * (N1 * (E6 * Y) ^ 2 * (26 * E ^ 3 * (E6 * Λ1))) +
      2 * (Λ1 * (E6 * Y) + N1 * (E6 * Y) * (26 * E ^ 3 * (E6 * Λ1)))) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X, X = lo io S := ⟨_, rfl⟩
  have hXt : ∀ M : Matrix d d ℝ, (lo io M)ᵀ = Mᵀ.submatrix id io := fun M => rfl
  -- `Φ`
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Matrix r r ℝ →ₗ[ℝ] (Fin k0 → ℝ), ∀ Λ j, Φ Λ j = trace (Λ * (X * T0 (Pi.single j 1) * Xᵀ)) :=
    ⟨{ toFun := fun Λ j => trace (Λ * (X * T0 (Pi.single j 1) * Xᵀ))
       map_add' := fun Λ Λ' => by funext j; simp [Matrix.add_mul]
       map_smul' := fun c Λ => by funext j; simp }, fun _ _ => rfl⟩
  have hΦ0 : ∀ Λ, Φ Λ = 0 → ∀ c, trace (Λ * (X * T0 c * Xᵀ)) = 0 := by
    intro Λ h c
    have h1 : T0 c = ∑ j, c j • T0 (Pi.single j 1) := by
      conv_lhs => rw [show c = ∑ j, c j • (Pi.single j (1 : ℝ) : Fin k0 → ℝ) by funext i; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]; simp only [map_smul]
    rw [h1, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, trace_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, ← hΦ, h]; simp
  have hlolo : ∀ M : Matrix d d ℝ, ‖M.submatrix io io‖ ≤ ‖M‖ := by
    intro M
    have h1 := lo_norm hio M
    have h2 := lo_norm hio (Mᵀ)
    refine le_trans ?_ (lo_norm hio M)
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [fsn, fsn, fs, fs]
    refine Finset.sum_le_sum fun i _ => ?_
    have : ∑ j, M.submatrix io io i j ^ 2 = ∑ j ∈ Finset.univ.image io, lo io M i j ^ 2 := by rw [Finset.sum_image fun a _ b _ h => hio h]; rfl
    rw [this]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => sq_nonneg _
  -- first variation
  have first : ∀ Λ : Matrix r r ℝ, Λᵀ = Λ → Φ Λ = 0 → ‖A * Xᵀ * Λ‖ ≤ E6 * Λ1 * ‖Λ‖ ∧ ‖(1 / 2 : ℝ) • (Q * Xᵀ * Λ * Bᵀ + (Q * Xᵀ * Λ * Bᵀ)ᵀ)‖ ≤ E6 * Λ1 * ‖Λ‖ := by
    intro Λ hΛ hΛΦ
    obtain ⟨f, f1, f2, f3⟩ := hright (A * Xᵀ * Λ)ᵀ (-(Q * Xᵀ * Λ))
    obtain ⟨G, hG⟩ : ∃ G, G = (1 / 2 : ℝ) • (Q * Xᵀ * Λ * Bᵀ + (Q * Xᵀ * Λ * Bᵀ)ᵀ) := ⟨_, rfl⟩
    have hGn : (1 / 2 : ℝ) • (-(Q * Xᵀ * Λ) * Bᵀ + (-(Q * Xᵀ * Λ) * Bᵀ)ᵀ) = -G := by
      erw [hG, Matrix.neg_mul, transpose_neg, ← neg_add, smul_neg]
    rw [hGn, norm_neg, nT] at f3
    have f2' := f2 (Q * Xᵀ * Λ)
    rw [hGn, ← hG] at f2'
    have h1 : (p1 S A Q (S1r f) (S1i f) (C1r f)).submatrix io io = ((R f * A * Xᵀ - Bᵀ * W f * Q * Xᵀ) + (X * A * (R f)ᵀ - X * Q * W f * B)) + X * T0 (c1 f) * Xᵀ := by
      have e1 : (p1 S A Q (S1r f) (S1i f) (C1r f)).submatrix io io = (lo io (S1r f) * A - lo io (S1i f) * Q) * (lo io S)ᵀ + lo io S * C1r f * (lo io S)ᵀ +
          lo io S * (A * (lo io (S1r f))ᵀ - Q * (lo io (S1i f))ᵀ) := by ext i j; rfl
      rw [e1, hR, hBW, ← hX, hC1, transpose_mul, transpose_transpose, hW]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    have h2 : trace (Λ * (p1 S A Q (S1r f) (S1i f) (C1r f)).submatrix io io) = 2 * trace (R f * A * Xᵀ * Λ) - 2 * trace (W f * G) := by
      rw [h1, Matrix.mul_add, trace_add, hΦ0 Λ hΛΦ, add_zero, contracted_derivative Λ A Q (W f) X (R f) B hΛ hA hQ (hW f), ← hG]
    have h3 : trace (R f * A * Xᵀ * Λ) = ‖A * Xᵀ * Λ‖ ^ 2 := by
      rw [f1, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc A, fsn, fs, trace, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [diag, Matrix.mul_apply]; exact Finset.sum_congr rfl fun i _ => by rw [transpose_apply, sq]
    have hGs : Gᵀ = G := by rw [hG, transpose_smul, transpose_add, transpose_transpose, add_comm]
    have h4 : trace (W f * G) = -‖G‖ ^ 2 := by
      rw [f2', Matrix.neg_mul, trace_neg, fsn, fs]; congr 1
      rw [trace]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [diag, Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ => ?_
      have : G j i = G i j := by conv_lhs => rw [← hGs]
                                 rfl
      rw [this, sq]
    rw [h3, h4] at h2
    have h5 := tr_le Λ ((p1 S A Q (S1r f) (S1i f) (C1r f)).submatrix io io)
    rw [h2] at h5
    have h6 := (le_abs_self _).trans h5
    have h7 : ‖Λ‖ * ‖(p1 S A Q (S1r f) (S1i f) (C1r f)).submatrix io io‖ ≤ ‖Λ‖ * (Λ1 * (E6 * Real.sqrt (‖A * Xᵀ * Λ‖ ^ 2 + ‖G‖ ^ 2))) := by
      gcongr; exact (hlolo _).trans ((b1 f).trans (by gcongr))
    rw [← hG]
    exact two_small (norm_nonneg _) (norm_nonneg _) (by positivity) (by
      calc _ = 2 * ‖A * Xᵀ * Λ‖ ^ 2 - 2 * -‖G‖ ^ 2 := by ring
        _ ≤ _ := h6.trans h7
        _ = _ := by ring)
  have hrd : Fintype.card r ≤ Fintype.card d := Fintype.card_le_of_injective io hio
  obtain ⟨Λ, l1, l2, l3, l4⟩ := pick_low hrd B (Q * Xᵀ) hE (by positivity : 0 < E6 * Λ1) hlo hhi Φ hk fun Λ a1 a2 => (first Λ a1 a2).2
  have l5 := (first Λ l1 l2).1
  rw [l3, mul_one] at l5
  obtain ⟨M1, hM1⟩ : ∃ M1, M1 = 25 * E ^ 3 * (E6 * Λ1) := ⟨_, rfl⟩
  have hE3 : 1 ≤ E ^ 3 := one_le_pow₀ hE
  have hM10 : 0 ≤ M1 := by rw [hM1]; positivity
  have l5' : ‖A * Xᵀ * Λ‖ ≤ E ^ 3 * (E6 * Λ1) := l5.trans (le_mul_of_one_le_left (by positivity) hE3)
  rw [← hM1] at l4
  have hsum : ‖A * Xᵀ * Λ‖ + ‖Q * Xᵀ * Λ‖ ≤ 26 * E ^ 3 * (E6 * Λ1) := by rw [hM1] at l4; linarith
  obtain ⟨M2, hM2⟩ : ∃ M2, M2 = 26 * E ^ 3 * (E6 * Λ1) := ⟨_, rfl⟩
  rw [← hM2] at hsum ⊢
  have hM20 : 0 ≤ M2 := by rw [hM2]; positivity
  -- rank-one direction
  obtain ⟨v0, hv1, hv2⟩ := exists_unit_quad_ge Λ l1 (by have := fsn Λ; rw [l3] at this; rw [fs] at this; linarith)
  have hv0 : nm v0 = 1 := by
    have := nm_sq v0; rw [hv1] at this
    exact (pow_eq_one_iff_of_nonneg (nm_nonneg _) (by norm_num)).mp this
  obtain ⟨y, hy⟩ : ∃ y, y = a ᵥ* S := ⟨_, rfl⟩
  have hyY : nm y ≤ Y := by rw [hy, ← mulVec_transpose]; exact hya
  obtain ⟨f, f1, f2, f3⟩ := hright0 (vecMulVec v0 y)
  have hf : ‖f‖ ≤ E6 * Y := by
    refine f3.trans ?_
    have : ‖vecMulVec v0 y‖ = nm y := by
      refine (sq_eq_sq₀ (norm_nonneg _) (nm_nonneg _)).mp ?_
      rw [vmv_norm, hv1, one_mul, nm_sq]
    rw [this]; gcongr
  obtain ⟨W', hW'⟩ : ∃ W', W' = vecMulVec v0 y := ⟨_, rfl⟩
  rw [← hW'] at f1
  have hlr : lo io (S1r f) = W' := by rw [hR, f1]
  have hli : lo io (S1i f) = 0 := by rw [hBW, f2]
  obtain ⟨J, hJ⟩ : ∃ J, J = C1r f * Xᵀ + A * W'ᵀ := ⟨_, rfl⟩
  -- `SJΛ`
  have hSJ : S * J * Λ = (p1 S A Q (S1r f) (S1i f) (C1r f)).submatrix id io * Λ - S1r f * (A * Xᵀ * Λ) + S1i f * (Q * Xᵀ * Λ) := by
    have e1 : (p1 S A Q (S1r f) (S1i f) (C1r f)).submatrix id io = (S1r f * A - S1i f * Q) * (lo io S)ᵀ + S * C1r f * (lo io S)ᵀ +
        S * (A * (lo io (S1r f))ᵀ - Q * (lo io (S1i f))ᵀ) := by ext i j; rfl
    rw [e1, hlr, hli, ← hX, hJ, transpose_zero, Matrix.mul_zero, sub_zero]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
  have hidio : ‖(p1 S A Q (S1r f) (S1i f) (C1r f)).submatrix id io‖ ≤ Λ1 * ‖f‖ := by
    have h1 := lo_norm hio (p1 S A Q (S1r f) (S1i f) (C1r f))ᵀ
    have h2 : ‖(p1 S A Q (S1r f) (S1i f) (C1r f)).submatrix id io‖ = ‖lo io (p1 S A Q (S1r f) (S1i f) (C1r f))ᵀ‖ := by rw [← nT]; rfl
    rw [h2]; exact h1.trans (by rw [nT]; exact b1 f)
  have hmul : ∀ {p q l : Type} [Fintype p] [Fintype q] [Fintype l] (M : Matrix p q ℝ) (N : Matrix q l ℝ), ‖M * N‖ ≤ ‖M‖ * ‖N‖ :=
    fun M N => Matrix.frobenius_norm_mul M N
  have hF0 := norm_nonneg f
  have hSJn : ‖S * J * Λ‖ ≤ Λ1 * ‖f‖ + N1 * ‖f‖ * M2 := by
    rw [hSJ]
    have g1 : ‖(p1 S A Q (S1r f) (S1i f) (C1r f)).submatrix id io * Λ‖ ≤ Λ1 * ‖f‖ := by
      refine (Matrix.frobenius_norm_mul _ _).trans ?_; rw [l3, mul_one]; exact hidio
    have g2 : ‖S1r f * (A * Xᵀ * Λ)‖ ≤ N1 * ‖f‖ * ‖A * Xᵀ * Λ‖ := (Matrix.frobenius_norm_mul _ _).trans (by have := b3 f; gcongr)
    have g3 : ‖S1i f * (Q * Xᵀ * Λ)‖ ≤ N1 * ‖f‖ * ‖Q * Xᵀ * Λ‖ := (Matrix.frobenius_norm_mul _ _).trans (by have := b4 f; gcongr)
    have g4 := norm_add_le ((p1 S A Q (S1r f) (S1i f) (C1r f)).submatrix id io * Λ - S1r f * (A * Xᵀ * Λ)) (S1i f * (Q * Xᵀ * Λ))
    have g5 := norm_sub_le ((p1 S A Q (S1r f) (S1i f) (C1r f)).submatrix id io * Λ) (S1r f * (A * Xᵀ * Λ))
    have g6 : N1 * ‖f‖ * (‖A * Xᵀ * Λ‖ + ‖Q * Xᵀ * Λ‖) ≤ N1 * ‖f‖ * M2 := by gcongr
    linarith
  -- second order
  obtain ⟨X2, hX2⟩ : ∃ X2, X2 = lo io (S2r f) := ⟨_, rfl⟩
  obtain ⟨Y2, hY2⟩ : ∃ Y2, Y2 = lo io (S2i f) := ⟨_, rfl⟩
  have hsec : (2 : ℝ) • (p2 S A Q (S1r f) (S1i f) (C1r f) (C1i f) (S2r f) (S2i f) (C2r f)).submatrix io io =
      (((2 : ℝ) • X2) * A - ((2 : ℝ) • Y2) * Q) * Xᵀ + X * (A * ((2 : ℝ) • X2)ᵀ - Q * ((2 : ℝ) • Y2)ᵀ) + (2 : ℝ) • (W' * C1r f * Xᵀ) +
        (2 : ℝ) • (X * C1r f * W'ᵀ) + (2 : ℝ) • (W' * A * W'ᵀ) + X * T0 ((2 : ℝ) • c2 f) * Xᵀ := by
    have e1 : (p2 S A Q (S1r f) (S1i f) (C1r f) (C1i f) (S2r f) (S2i f) (C2r f)).submatrix io io =
        (lo io (S2r f) * A - lo io (S2i f) * Q) * (lo io S)ᵀ + lo io S * C2r f * (lo io S)ᵀ + lo io S * (A * (lo io (S2r f))ᵀ - Q * (lo io (S2i f))ᵀ) +
          (lo io (S1r f) * C1r f - lo io (S1i f) * C1i f) * (lo io S)ᵀ + lo io S * (C1r f * (lo io (S1r f))ᵀ - C1i f * (lo io (S1i f))ᵀ) +
          ((lo io (S1r f) * A - lo io (S1i f) * Q) * (lo io (S1r f))ᵀ - (lo io (S1r f) * Q + lo io (S1i f) * A) * (lo io (S1i f))ᵀ) := by ext i j; rfl
    rw [e1, hlr, hli, ← hX, ← hX2, ← hY2, hC2, map_smul]
    simp only [transpose_zero, Matrix.mul_zero, Matrix.zero_mul, sub_zero, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      smul_add, smul_sub, Matrix.mul_assoc]
    abel
  have hC1s : (C1r f)ᵀ = C1r f := by rw [hC1, hT0]
  have h1 := second_variation Λ A Q (C1r f) (T0 ((2 : ℝ) • c2 f)) X W' ((2 : ℝ) • X2) ((2 : ℝ) • Y2) l1 hA hQ hC1s (hΦ0 Λ l2 _)
  rw [← hsec, ← hJ] at h1
  have hyA : (y ⬝ᵥ (A *ᵥ y)) = a ⬝ᵥ ((S * A * Sᵀ) *ᵥ a) := by rw [hy]; exact quad_transmitted S A a
  have h2 : trace (Λ * (W' * A * W'ᵀ)) = (v0 ⬝ᵥ (Λ *ᵥ v0)) * (y ⬝ᵥ (A *ᵥ y)) := by rw [hW']; exact rank_one_term Λ A v0 y
  have h3 : trace (Λ * (W' * J)) = a ⬝ᵥ ((S * J * Λ) *ᵥ v0) := by rw [← Matrix.mul_assoc, hW', hy]; exact rank_one_pair Λ J S v0 a
  have h4 : trace (Λ * ((((2 : ℝ) • X2) * A - ((2 : ℝ) • Y2) * Q) * Xᵀ)) = 2 * (trace (X2 * (A * Xᵀ * Λ)) - trace (Y2 * (Q * Xᵀ * Λ))) := by
    rw [trace_mul_comm]
    simp only [Matrix.smul_mul, Matrix.sub_mul, trace_sub, trace_smul, smul_eq_mul, Matrix.mul_assoc]; ring
  rw [h2, h3, h4] at h1
  obtain ⟨T, hT⟩ : ∃ T, T = trace (Λ * (2 : ℝ) • (p2 S A Q (S1r f) (S1i f) (C1r f) (C1i f) (S2r f) (S2i f) (C2r f)).submatrix io io) := ⟨_, rfl⟩
  rw [← hT] at h1
  have hTb : |T| ≤ 2 * (Λ1 * ‖f‖ ^ 2) := by
    rw [hT, Matrix.mul_smul, trace_smul, smul_eq_mul, abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((tr_le _ _).trans ?_) (by norm_num)
    rw [l3, one_mul]; exact (hlolo _).trans (b2 f)
  have hE1 : |2 * (trace (X2 * (A * Xᵀ * Λ)) - trace (Y2 * (Q * Xᵀ * Λ)))| ≤ 2 * (N1 * ‖f‖ ^ 2 * M2) := by
    rw [abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by norm_num)
    have g1 : |trace (X2 * (A * Xᵀ * Λ))| ≤ N1 * ‖f‖ ^ 2 * ‖A * Xᵀ * Λ‖ := by
      refine (tr_le X2 (A * Xᵀ * Λ)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [hX2]; exact (lo_norm hio _).trans (b5 f)
    have g2 : |trace (Y2 * (Q * Xᵀ * Λ))| ≤ N1 * ‖f‖ ^ 2 * ‖Q * Xᵀ * Λ‖ := by
      refine (tr_le Y2 (Q * Xᵀ * Λ)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [hY2]; exact (lo_norm hio _).trans (b6 f)
    have g6 : N1 * ‖f‖ ^ 2 * (‖A * Xᵀ * Λ‖ + ‖Q * Xᵀ * Λ‖) ≤ N1 * ‖f‖ ^ 2 * M2 := by gcongr
    linarith
  have hE2 : |a ⬝ᵥ ((S * J * Λ) *ᵥ v0)| ≤ Λ1 * ‖f‖ + N1 * ‖f‖ * M2 := by
    refine (dot_mul_le _ _ _).trans ?_
    rw [ha, hv0, mul_one, mul_one]; exact hSJn
  obtain ⟨q, hq⟩ : ∃ q, q = v0 ⬝ᵥ (Λ *ᵥ v0) := ⟨_, rfl⟩
  rw [← hq] at h1 hv2
  have hm1 : 1 ≤ m := le_trans (by exact_mod_cast Fintype.card_pos) hm
  have hm0 : 0 < m := by linarith
  have hqm : 1 / m ≤ |q| := by
    refine le_of_sq_le_sq ?_ (abs_nonneg _)
    rw [sq_abs, div_pow, one_pow, div_le_iff₀ (by positivity)]
    have : (Fintype.card r : ℝ) * q ^ 2 ≤ m * q ^ 2 := by gcongr
    have : m * q ^ 2 ≤ m ^ 2 * q ^ 2 := by gcongr; nlinarith
    linarith
  have h1' : T = 2 * (2 * (trace (X2 * (A * Xᵀ * Λ)) - trace (Y2 * (Q * Xᵀ * Λ)))) + 4 * (a ⬝ᵥ ((S * J * Λ) *ᵥ v0)) - 2 * q * (y ⬝ᵥ (A *ᵥ y)) := by
    rw [h1]; ring
  have h5 := isolate_quadratic (by positivity : 0 < 1 / m) hqm h1'
  rw [← hyA]
  refine h5.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have hfs : ‖f‖ ^ 2 ≤ (E6 * Y) ^ 2 := by gcongr
  have k1 : Λ1 * ‖f‖ ^ 2 ≤ Λ1 * (E6 * Y) ^ 2 := by gcongr
  have k2 : N1 * ‖f‖ ^ 2 * M2 ≤ N1 * (E6 * Y) ^ 2 * M2 := by gcongr
  have k3 : Λ1 * ‖f‖ + N1 * ‖f‖ * M2 ≤ Λ1 * (E6 * Y) + N1 * (E6 * Y) * M2 := by gcongr
  have e : m * (Λ1 * (E6 * Y) ^ 2 + 2 * (N1 * (E6 * Y) ^ 2 * M2) + 2 * (Λ1 * (E6 * Y) + N1 * (E6 * Y) * M2)) * (2 * (1 / m)) =
      2 * (Λ1 * (E6 * Y) ^ 2 + 2 * (N1 * (E6 * Y) ^ 2 * M2) + 2 * (Λ1 * (E6 * Y) + N1 * (E6 * Y) * M2)) := by field_simp
  rw [e]; linarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.decay_core
