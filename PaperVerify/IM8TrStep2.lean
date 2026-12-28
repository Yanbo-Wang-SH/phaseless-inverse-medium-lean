import PaperVerify.IM8LeftInv
import PaperVerify.IM8TraceRow
import PaperVerify.IM8SkewKill
import PaperVerify.IM8E3

/-!
# lem:trace, Step 2: a common skew-symmetric matrix

`nm v = √(v·v)`; `Op M c`: `nm(Mv) ≤ c nm v`.
* `local_skew`: if `σ²|g|² ≤ Σ_w(B(w)·g)²` and `|A(z)·B(w)+B(z)·A(w)| ≤ η` on a set of nodes, there is a
  skew-symmetric `K` with `A(z) = KᵗB(z) + O(...)`;
* `skew_diff`: difference of the two `K` when two patches overlap;
* **`skew_global`**: summation along a chain gives one `K₀` for the whole sphere. All bounds are linear in `η`.
-/

open Matrix Finset

namespace PaperVerify.IM8

variable {p r : Type*} [Fintype p] [Fintype r] [DecidableEq p] [DecidableEq r]

noncomputable def nm {p : Type*} [Fintype p] (v : p → ℝ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ p)‖

section
variable {p : Type*} [Fintype p]
theorem nm_nonneg (v : p → ℝ) : 0 ≤ nm v := norm_nonneg _
theorem nm_sq (v : p → ℝ) : nm v ^ 2 = v ⬝ᵥ v := by
  rw [nm, EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
theorem nm_add (v w : p → ℝ) : nm (v + w) ≤ nm v + nm w := norm_add_le _ _
theorem nm_sub (v w : p → ℝ) : nm (v - w) ≤ nm v + nm w := norm_sub_le _ _
theorem nm_smul (c : ℝ) (v : p → ℝ) : nm (c • v) = |c| * nm v := by
  rw [nm, WithLp.toLp_smul, norm_smul]; rfl
theorem dot_le (v w : p → ℝ) : |v ⬝ᵥ w| ≤ nm v * nm w := by
  have h := abs_real_inner_le_norm (WithLp.toLp 2 v : EuclideanSpace ℝ p) (WithLp.toLp 2 w)
  have e : inner ℝ (WithLp.toLp 2 v : EuclideanSpace ℝ p) (WithLp.toLp 2 w) = v ⬝ᵥ w := by
    rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
  rwa [e] at h
theorem nm_le_of_abs {v : p → ℝ} {η : ℝ} (hη : 0 ≤ η) (h : ∀ i, |v i| ≤ η) : nm v ≤ Fintype.card p * η := by
  have h1 : nm v ^ 2 ≤ (Fintype.card p * η) ^ 2 := by
    rw [nm_sq]
    calc v ⬝ᵥ v ≤ ∑ _i : p, η ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← sq, ← sq_abs]; have := h i; gcongr
      _ = Fintype.card p * η ^ 2 := by simp
      _ ≤ (Fintype.card p : ℝ) ^ 2 * η ^ 2 := by
          gcongr
          rcases Nat.eq_zero_or_pos (Fintype.card p) with h0 | h0
          · simp [h0]
          · exact_mod_cast Nat.le_self_pow two_ne_zero _
      _ = _ := by ring
  exact (sq_le_sq₀ (nm_nonneg _) (by positivity)).mp h1
end

theorem dot_transpose (M : Matrix r p ℝ) (x : r → ℝ) (y : p → ℝ) : x ⬝ᵥ (M *ᵥ y) = (Mᵀ *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

theorem nm_transpose {M : Matrix r p ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ v, nm (M *ᵥ v) ≤ c * nm v) (y : r → ℝ) :
    nm (Mᵀ *ᵥ y) ≤ c * nm y := by
  have h1 : nm (Mᵀ *ᵥ y) ^ 2 ≤ nm y * (c * nm (Mᵀ *ᵥ y)) := by
    rw [nm_sq, ← dot_transpose]
    exact (le_abs_self _).trans ((dot_le _ _).trans (mul_le_mul_of_nonneg_left (h _) (nm_nonneg _)))
  rcases (nm_nonneg (Mᵀ *ᵥ y)).eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_nonneg hc (nm_nonneg _)
  · have : nm (Mᵀ *ᵥ y) * nm (Mᵀ *ᵥ y) ≤ c * nm y * nm (Mᵀ *ᵥ y) := by nlinarith
    exact le_of_mul_le_mul_right this h0

theorem nm_entries {M : Matrix r r ℝ} {η : ℝ} (hη : 0 ≤ η) (h : ∀ i j, |M i j| ≤ η) (v : r → ℝ) :
    nm (M *ᵥ v) ≤ (Fintype.card r : ℝ) ^ 2 * η * nm v := by
  have h1 : ∀ i, |(M *ᵥ v) i| ≤ Fintype.card r * η * nm v := by
    intro i
    refine (dot_le (M i) v).trans ?_
    exact mul_le_mul_of_nonneg_right (nm_le_of_abs hη (h i)) (nm_nonneg _)
  refine (nm_le_of_abs (by have := nm_nonneg v; positivity) h1).trans (le_of_eq (by ring))

/-- Error in the local conclusion. -/
noncomputable def E0 (G σ β η : ℝ) : ℝ := σ⁻¹ * G ^ 2 * η * (1 + σ⁻¹ * β)

theorem local_skew {X : Type*} (𝒢 : Finset X) (Z : Set X) (A B : X → p → ℝ) {σ β η G : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (hG1 : 1 ≤ G)
    (hG : (𝒢.card : ℝ) ≤ G) (hsub : ∀ w ∈ 𝒢, w ∈ Z) (hlo : ∀ g : p → ℝ, σ ^ 2 * (g ⬝ᵥ g) ≤ ∑ w ∈ 𝒢, (B w ⬝ᵥ g) ^ 2)
    (hS : ∀ z ∈ Z, ∀ w ∈ 𝒢, |A z ⬝ᵥ B w + B z ⬝ᵥ A w| ≤ η) (hβ : ∀ z ∈ Z, nm (B z) ≤ β) :
    ∃ K : Matrix p p ℝ, Kᵀ = -K ∧ ∀ z ∈ Z, nm (A z - Kᵀ *ᵥ B z) ≤ E0 G σ β η := by
  classical
  set A0 : Matrix 𝒢 p ℝ := Matrix.of fun w i => A w.1 i with hA0
  set B0 : Matrix 𝒢 p ℝ := Matrix.of fun w i => B w.1 i with hB0
  have hBv : ∀ g : p → ℝ, (B0 *ᵥ g) ⬝ᵥ (B0 *ᵥ g) = ∑ w ∈ 𝒢, (B w ⬝ᵥ g) ^ 2 := by
    intro g
    rw [← Finset.sum_coe_sort 𝒢 (fun w => (B w ⬝ᵥ g) ^ 2)]
    simp only [dotProduct, sq]; rfl
  obtain ⟨hD1, hD2⟩ := left_inverse_of_lower B0 hσ (fun g => by rw [hBv]; exact hlo g)
  set D : Matrix p 𝒢 ℝ := (B0ᵀ * B0)⁻¹ * B0ᵀ
  have hDn : ∀ y, nm (D *ᵥ y) ≤ σ⁻¹ * nm y := by
    intro y
    have h := hD2 y
    rw [← nm_sq, ← nm_sq, ← mul_pow] at h
    have h2 := (sq_le_sq₀ (mul_nonneg hσ.le (nm_nonneg _)) (nm_nonneg _)).mp h
    rwa [le_inv_mul_iff₀ hσ]
  have hDt := nm_transpose (inv_nonneg.mpr hσ.le) hDn
  have hcard : (Fintype.card 𝒢 : ℝ) ≤ G := by rw [Fintype.card_coe]; exact hG
  refine ⟨(1 / 2 : ℝ) • (D * A0 - (D * A0)ᵀ), ?_, fun z hz => ?_⟩
  · rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose, ← smul_neg, neg_sub]
  · have h := trace_row A0 B0 D hD1 (A z) (B z)
    have e : A z - ((1 / 2 : ℝ) • (D * A0 - (D * A0)ᵀ))ᵀ *ᵥ B z =
        D *ᵥ (B0 *ᵥ A z + A0 *ᵥ B z) - ((1 / 2 : ℝ) • (D * A0 + (D * A0)ᵀ)) *ᵥ B z := by
      nth_rewrite 1 [h]; abel
    rw [e]
    have t1 : nm (D *ᵥ (B0 *ᵥ A z + A0 *ᵥ B z)) ≤ σ⁻¹ * (G * η) := by
      refine (hDn _).trans ?_
      gcongr
      refine (nm_le_of_abs hη fun w => ?_).trans (by gcongr)
      have h1 := hS z hz w.1 w.2
      have e2 : (B0 *ᵥ A z + A0 *ᵥ B z) w = A z ⬝ᵥ B w.1 + B z ⬝ᵥ A w.1 := by
        rw [dotProduct_comm (A z), dotProduct_comm (B z)]; rfl
      rw [e2]; exact h1
    -- symmetric part
    set Q : Matrix 𝒢 𝒢 ℝ := A0 * B0ᵀ + B0 * A0ᵀ
    have hsym : D * A0 + (D * A0)ᵀ = D * Q * Dᵀ := by
      have h1 : B0ᵀ * Dᵀ = 1 := by rw [← Matrix.transpose_mul, hD1, Matrix.transpose_one]
      calc D * A0 + (D * A0)ᵀ = D * A0 * (B0ᵀ * Dᵀ) + (D * B0) * (A0ᵀ * Dᵀ) := by
            rw [h1, hD1, Matrix.mul_one, Matrix.one_mul, Matrix.transpose_mul]
        _ = _ := by simp only [Q, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    have hQ : ∀ i j, |Q i j| ≤ η := by
      intro i j
      have h1 := hS i.1 (hsub _ i.2) j.1 j.2
      exact h1
    have t2 : nm (((1 / 2 : ℝ) • (D * A0 + (D * A0)ᵀ)) *ᵥ B z) ≤ 1 / 2 * (σ⁻¹ * (G ^ 2 * η * (σ⁻¹ * β))) := by
      rw [Matrix.smul_mulVec, nm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hsym, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      gcongr
      refine (hDn _).trans ?_
      gcongr
      refine (nm_entries hη hQ _).trans ?_
      have h2 := (hDt (B z)).trans (mul_le_mul_of_nonneg_left (hβ z hz) (inv_nonneg.mpr hσ.le))
      have h20 := nm_nonneg (Dᵀ *ᵥ B z)
      gcongr
    have hβ0 : 0 ≤ β := (nm_nonneg _).trans (hβ z hz)
    refine (nm_sub _ _).trans ((add_le_add t1 t2).trans ?_)
    have hσi : 0 < σ⁻¹ := inv_pos.mpr hσ
    have h3 : G * η ≤ G ^ 2 * η := by gcongr; nlinarith
    unfold E0
    have h4 : 0 ≤ σ⁻¹ * (G ^ 2 * η * (σ⁻¹ * β)) := by positivity
    have h5 := mul_le_mul_of_nonneg_left h3 hσi.le
    nlinarith

theorem skew_diff {X : Type*} (𝒢 : Finset X) (B : X → p → ℝ) {σ e G : ℝ} (hσ : 0 < σ) (he : 0 ≤ e) (hG1 : 1 ≤ G)
    (hG : (𝒢.card : ℝ) ≤ G) (hlo : ∀ g : p → ℝ, σ ^ 2 * (g ⬝ᵥ g) ≤ ∑ w ∈ 𝒢, (B w ⬝ᵥ g) ^ 2) (A : X → p → ℝ)
    (K K' : Matrix p p ℝ) (h1 : ∀ w ∈ 𝒢, nm (A w - Kᵀ *ᵥ B w) ≤ e) (h2 : ∀ w ∈ 𝒢, nm (A w - K'ᵀ *ᵥ B w) ≤ e) (u : p → ℝ) :
    nm ((K - K') *ᵥ u) ≤ σ⁻¹ * (G * (2 * e)) * nm u := by
  have h3 := hlo ((K - K') *ᵥ u)
  have h4 : ∀ w ∈ 𝒢, (B w ⬝ᵥ ((K - K') *ᵥ u)) ^ 2 ≤ (2 * e * nm u) ^ 2 := by
    intro w hw
    have e1 : B w ⬝ᵥ ((K - K') *ᵥ u) = ((A w - K'ᵀ *ᵥ B w) - (A w - Kᵀ *ᵥ B w)) ⬝ᵥ u := by
      rw [dot_transpose, Matrix.transpose_sub, Matrix.sub_mulVec]; congr 1; abel
    have e2 : |B w ⬝ᵥ ((K - K') *ᵥ u)| ≤ 2 * e * nm u := by
      rw [e1]
      refine (dot_le _ _).trans ?_
      have := (nm_sub (A w - K'ᵀ *ᵥ B w) (A w - Kᵀ *ᵥ B w)).trans (add_le_add (h2 w hw) (h1 w hw))
      have h5 := nm_nonneg u
      gcongr; linarith
    rw [← sq_abs]; gcongr
  have h5 := h3.trans (Finset.sum_le_card_nsmul _ _ _ h4)
  rw [nsmul_eq_mul, ← nm_sq, ← mul_pow] at h5
  have h6 : (𝒢.card : ℝ) * (2 * e * nm u) ^ 2 ≤ (G * (2 * e) * nm u) ^ 2 := by
    calc _ ≤ G * (2 * e * nm u) ^ 2 := by gcongr
      _ ≤ G ^ 2 * (2 * e * nm u) ^ 2 := by gcongr; nlinarith
      _ = _ := by ring
  have hu := nm_nonneg u
  have h7 := (sq_le_sq₀ (mul_nonneg hσ.le (nm_nonneg _)) (by positivity)).mp (h5.trans h6)
  rw [mul_assoc, le_inv_mul_iff₀ hσ]; exact h7

/-- **Global skew-symmetric matrix**. -/
theorem skew_global {X Y : Type*} (Z Zs : Y → Set X) (A B : X → p → ℝ) {σ β η G : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (hG1 : 1 ≤ G) (hβ0 : 0 ≤ β)
    (hβ : ∀ y, ∀ z ∈ Z y, nm (B z) ≤ β) (hZs : ∀ y, Zs y ⊆ Z y)
    (hnode : ∀ y, ∃ 𝒢 : Finset X, (∀ w ∈ 𝒢, w ∈ Zs y) ∧ (𝒢.card : ℝ) ≤ G ∧ ∀ g : p → ℝ, σ ^ 2 * (g ⬝ᵥ g) ≤ ∑ w ∈ 𝒢, (B w ⬝ᵥ g) ^ 2)
    (hS : ∀ y, ∀ z ∈ Z y, ∀ w ∈ Zs y, |A z ⬝ᵥ B w + B z ⬝ᵥ A w| ≤ η) (y0 : Y) (M : ℕ)
    (hchain : ∀ y, ∃ c : ℕ → Y, c 0 = y0 ∧ c M = y ∧ ∀ i, Zs (c i) ⊆ Z (c (i + 1))) :
    ∃ K : Matrix p p ℝ, Kᵀ = -K ∧ ∀ y, ∀ z ∈ Z y,
      nm (A z - Kᵀ *ᵥ B z) ≤ E0 G σ β η + M * (σ⁻¹ * (G * (2 * E0 G σ β η))) * β := by
  have hloc : ∀ y, ∃ K : Matrix p p ℝ, Kᵀ = -K ∧ ∀ z ∈ Z y, nm (A z - Kᵀ *ᵥ B z) ≤ E0 G σ β η := by
    intro y
    obtain ⟨𝒢, g1, g2, g3⟩ := hnode y
    exact local_skew 𝒢 (Z y) A B hσ hη hG1 g2 (fun w hw => hZs y (g1 w hw)) g3 (fun z hz w hw => hS y z hz w (g1 w hw)) (hβ y)
  choose K hK1 hK2 using hloc
  have hE : 0 ≤ E0 G σ β η := by unfold E0; have := inv_pos.mpr hσ; positivity
  refine ⟨K y0, hK1 y0, fun y z hz => ?_⟩
  obtain ⟨c, c0, cM, hc⟩ := hchain y
  set τ := σ⁻¹ * (G * (2 * E0 G σ β η)) with hτ
  have hτ0 : 0 ≤ τ := by have := inv_pos.mpr hσ; positivity
  have hstep : ∀ i u, nm ((K (c (i + 1)) - K (c i)) *ᵥ u) ≤ τ * nm u := by
    intro i u
    obtain ⟨𝒢, g1, g2, g3⟩ := hnode (c i)
    exact skew_diff 𝒢 B hσ hE hG1 g2 g3 A _ _ (fun w hw => hK2 _ w (hc i (g1 w hw))) (fun w hw => hK2 _ w (hZs _ (g1 w hw))) u
  have htel : ∀ i u, nm ((K (c i) - K (c 0)) *ᵥ u) ≤ i * τ * nm u := by
    intro i u
    induction i with
    | zero => simp [nm]
    | succ i ih =>
        have e : (K (c (i + 1)) - K (c 0)) *ᵥ u = (K (c (i + 1)) - K (c i)) *ᵥ u + (K (c i) - K (c 0)) *ᵥ u := by
          rw [← Matrix.add_mulVec]; congr 1; abel
        rw [e]
        refine (nm_add _ _).trans ((add_le_add (hstep i u) ih).trans (le_of_eq ?_))
        push_cast; ring
  have h1 := nm_transpose (M := K (c M) - K (c 0)) (by positivity : 0 ≤ (M : ℝ) * τ) (htel M) (B z)
  rw [cM, c0] at h1
  have e : A z - (K y0)ᵀ *ᵥ B z = (A z - (K y)ᵀ *ᵥ B z) + (K y - K y0)ᵀ *ᵥ B z := by
    rw [Matrix.transpose_sub, Matrix.sub_mulVec]; abel
  rw [e]
  refine (nm_add _ _).trans (add_le_add (hK2 y z hz) (h1.trans ?_))
  have := hβ y z hz
  gcongr

end PaperVerify.IM8

#print axioms PaperVerify.IM8.skew_global
