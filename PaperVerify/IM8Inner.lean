import Mathlib

/-!
# Some elementary estimates in lem:inner

* `hs_lower`: if `‖Tx‖ ≥ c‖x‖` for all `x`, then `‖TPTᵗ‖_HS ≥ c²‖P‖_HS` (Step 4, in squared form:
  `c⁴‖P‖² ≤ ‖TPTᵗ‖²`).
* `add_pow_le_two_pow`: `(x+y)^a ≤ 2^a(x^a + y^a)` (Step 3, `(|j|+|u|)^a/a! ≤ 2^a(…)`).
* `pow_le_factorial_mul_exp`: `N^a/a! ≤ e^N` (also Step 3).
* `moment_sum`: `∑_{u<M} u^b e^{−σu} ≤ b!(2/σ)^b/(1−e^{−σ/2})` (also Step 3: the one-sided form of
  `∑_u |u|^b e^{−σ|u|} ≤ C_σ^{b+1} b!`; multiply by 2 for the two-sided sum).
-/

open Matrix Real Finset

namespace PaperVerify.IM8

section HS
variable {m k : Type*} [Fintype m] [Fintype k]

/-- Sum of squares of the matrix entries (square of the Frobenius norm). -/
def fs {p q : Type*} [Fintype p] [Fintype q] (M : Matrix p q ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

theorem fs_transpose {p q : Type*} [Fintype p] [Fintype q] (M : Matrix p q ℝ) : fs Mᵀ = fs M := by
  simp only [fs, transpose_apply]; exact Finset.sum_comm

theorem fs_mul_ge {q : Type*} [Fintype q] (T : Matrix m k ℝ) {κ : ℝ}
    (hT : ∀ x : k → ℝ, κ * (x ⬝ᵥ x) ≤ (T *ᵥ x) ⬝ᵥ (T *ᵥ x)) (M : Matrix k q ℝ) :
    κ * fs M ≤ fs (T * M) := by
  simp only [fs]
  rw [Finset.sum_comm (f := fun i j => (T * M) i j ^ 2), Finset.sum_comm (f := fun i j => M i j ^ 2),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := hT (fun l => M l j)
  have e1 : ∀ i, (T * M) i j = (T *ᵥ fun l => M l j) i := fun i => by
    simp [Matrix.mul_apply, mulVec, dotProduct]
  simp only [dotProduct] at h
  simp only [e1, sq]
  exact h

theorem hs_lower (T : Matrix m k ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hT : ∀ x : k → ℝ, κ * (x ⬝ᵥ x) ≤ (T *ᵥ x) ⬝ᵥ (T *ᵥ x)) (P : Matrix k k ℝ) :
    κ ^ 2 * fs P ≤ fs (T * P * Tᵀ) := by
  have h1 : κ * fs (P * Tᵀ) ≤ fs (T * (P * Tᵀ)) := fs_mul_ge T hT _
  have h2 : κ * fs Pᵀ ≤ fs (T * Pᵀ) := fs_mul_ge T hT _
  have e : fs (P * Tᵀ) = fs (T * Pᵀ) := by
    rw [← fs_transpose (P * Tᵀ), transpose_mul, transpose_transpose]
  rw [fs_transpose] at h2
  rw [Matrix.mul_assoc]
  calc κ ^ 2 * fs P = κ * (κ * fs P) := by ring
    _ ≤ κ * fs (T * Pᵀ) := mul_le_mul_of_nonneg_left h2 hκ
    _ = κ * fs (P * Tᵀ) := by rw [e]
    _ ≤ fs (T * (P * Tᵀ)) := h1

end HS

theorem add_pow_le_two_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (a : ℕ) :
    (x + y) ^ a ≤ 2 ^ a * (x ^ a + y ^ a) := by
  have hm : x + y ≤ 2 * max x y := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hmax : (max x y) ^ a ≤ x ^ a + y ^ a := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg hx a]
    · rw [max_eq_left h]; linarith [pow_nonneg hy a]
  calc (x + y) ^ a ≤ (2 * max x y) ^ a := pow_le_pow_left₀ (by positivity) hm a
    _ = 2 ^ a * (max x y) ^ a := mul_pow _ _ _
    _ ≤ 2 ^ a * (x ^ a + y ^ a) := mul_le_mul_of_nonneg_left hmax (by positivity)

theorem pow_le_factorial_mul_exp {N : ℝ} (hN : 0 ≤ N) (a : ℕ) :
    N ^ a / (a.factorial : ℝ) ≤ exp N := Real.pow_div_factorial_le_exp N hN a

theorem moment_sum {σ : ℝ} (hσ : 0 < σ) (b M : ℕ) :
    ∑ u ∈ range M, (u : ℝ) ^ b * exp (-(σ * u)) ≤
      (b.factorial : ℝ) * (2 / σ) ^ b / (1 - exp (-(σ / 2))) := by
  set q := exp (-(σ / 2)) with hq
  have hq0 : 0 < q := exp_pos _
  have hq1 : q < 1 := by rw [hq]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have term : ∀ u : ℕ, (u : ℝ) ^ b * exp (-(σ * u)) ≤ (b.factorial : ℝ) * (2 / σ) ^ b * q ^ u := by
    intro u
    have hx : 0 ≤ σ * u / 2 := by positivity
    have h1 := Real.pow_div_factorial_le_exp _ hx b
    have hf : (0 : ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
    rw [div_le_iff₀ hf] at h1
    have hu : (u : ℝ) ^ b = (2 / σ) ^ b * (σ * u / 2) ^ b := by
      rw [← mul_pow]; congr 1; field_simp
    have hqu : q ^ u = exp (σ * u / 2) * exp (-(σ * u)) := by
      rw [hq, ← Real.exp_nat_mul, ← exp_add]; congr 1; ring
    rw [hu, hqu]
    have he : 0 ≤ exp (-(σ * u)) := (exp_pos _).le
    have h2 : 0 ≤ (2 / σ) ^ b := by positivity
    calc (2 / σ) ^ b * (σ * ↑u / 2) ^ b * exp (-(σ * ↑u))
        ≤ (2 / σ) ^ b * (exp (σ * ↑u / 2) * (b.factorial : ℝ)) * exp (-(σ * ↑u)) := by
          gcongr
      _ = (b.factorial : ℝ) * (2 / σ) ^ b * (exp (σ * ↑u / 2) * exp (-(σ * ↑u))) := by ring
  have geo : ∑ u ∈ range M, q ^ u ≤ 1 / (1 - q) := by
    have h1q : 0 < 1 - q := by linarith
    rw [geom_sum_eq hq1.ne]
    rw [show (q ^ M - 1) / (q - 1) = (1 - q ^ M) / (1 - q) by
      rw [← neg_sub 1 (q ^ M), ← neg_sub 1 q, neg_div_neg_eq]]
    gcongr
    linarith [pow_pos hq0 M]
  calc ∑ u ∈ range M, (u : ℝ) ^ b * exp (-(σ * u))
      ≤ ∑ u ∈ range M, (b.factorial : ℝ) * (2 / σ) ^ b * q ^ u := sum_le_sum fun u _ => term u
    _ = (b.factorial : ℝ) * (2 / σ) ^ b * ∑ u ∈ range M, q ^ u := by rw [mul_sum]
    _ ≤ (b.factorial : ℝ) * (2 / σ) ^ b * (1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left geo (by positivity)
    _ = (b.factorial : ℝ) * (2 / σ) ^ b / (1 - q) := by ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.hs_lower
#print axioms PaperVerify.IM8.add_pow_le_two_pow
#print axioms PaperVerify.IM8.moment_sum
