import Mathlib

/-!
# Higher derivatives of `g^N`: each derivative costs only one factor `N`

* **`pow_deriv_bound`**: `‖g(x)‖ ≤ 1`, `‖D^j g(x)‖ ≤ B` (`j ≤ s`) ⇒ `‖D^k(g^N)(x)‖ ≤ C N^k` (`k ≤ s`),
  with `C` depending only on `B, s`;
* **`mul_pow_deriv_bound`**: after multiplication by `ψ` (`‖D^jψ(x)‖ ≤ A`), `‖D^k(ψ g^N)(x)‖ ≤ 2^s A C N^k`
  (`N ≥ 1`).
With `g = (x₁+ix₂)/ρ` this is the statement in lem:size that each angular derivative of the cosine costs a
factor `N`; no chain rule in cylindrical coordinates is needed.
-/

open scoped ContDiff

namespace PaperVerify.IM8

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pow_deriv_bound {B : ℝ} (hB : 0 ≤ B) (s : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : E → ℂ), ContDiff ℝ ∞ g → ∀ x, ‖g x‖ ≤ 1 →
      (∀ j ≤ s, ‖iteratedFDeriv ℝ j g x‖ ≤ B) →
      ∀ k ≤ s, ∀ N : ℕ, ‖iteratedFDeriv ℝ k (fun y => g y ^ N) x‖ ≤ C * (N : ℝ) ^ k := by
  induction s with
  | zero =>
    refine ⟨1, le_rfl, fun g _ x h1 _ k hk N => ?_⟩
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    rw [norm_iteratedFDeriv_zero, norm_pow, pow_zero, mul_one]
    exact pow_le_one₀ (norm_nonneg _) h1
  | succ s ih =>
    obtain ⟨C, hC1, hC⟩ := ih
    refine ⟨max C (2 ^ s * (C * B)), le_max_of_le_left hC1, fun g hg x h1 hb k hk N => ?_⟩
    have hCg := hC g hg x h1 fun j hj => hb j (hj.trans (Nat.le_succ s))
    rcases Nat.lt_or_ge k (s + 1) with hks | hks
    · exact (hCg k (Nat.lt_succ_iff.mp hks) N).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    obtain rfl : k = s + 1 := le_antisymm hk hks
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have : (fun y => g y ^ 0) = fun _ => (1 : ℂ) := by funext y; simp
      rw [this, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero s)]; simp
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hfd : fderiv ℝ (fun y => g y ^ N) =
        (N : ℝ) • fun y => g y ^ (N - 1) • fderiv ℝ g y := by
      funext y
      have hgy : HasFDerivAt g (fderiv ℝ g y) y :=
        (hg.differentiable (by simp)).differentiableAt.hasFDerivAt
      rw [(hgy.pow N).fderiv]
      ext v
      simp [mul_assoc]
    have hsm1 : ContDiff ℝ ∞ (fun y => g y ^ (N - 1)) := hg.pow _
    have hsm2 : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
    have hsm : ContDiff ℝ s (fun y => g y ^ (N - 1) • fderiv ℝ g y) :=
      (hsm1.smul hsm2).of_le (by exact_mod_cast le_top)
    have hcs : iteratedFDeriv ℝ s ((N : ℝ) • fun y => g y ^ (N - 1) • fderiv ℝ g y) x =
        (N : ℝ) • iteratedFDeriv ℝ s (fun y => g y ^ (N - 1) • fderiv ℝ g y) x :=
      iteratedFDeriv_const_smul_apply hsm.contDiffAt
    rw [← norm_iteratedFDeriv_fderiv, hfd, hcs, norm_smul, Real.norm_natCast]
    have hle := norm_iteratedFDeriv_smul_le hsm1 hsm2 x (n := s) (by exact_mod_cast le_top)
    have hterm : ∀ i ∈ Finset.range (s + 1),
        (s.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => g y ^ (N - 1)) x‖ *
          ‖iteratedFDeriv ℝ (s - i) (fderiv ℝ g) x‖ ≤ (s.choose i : ℝ) * (C * B * (N : ℝ) ^ s) := by
      intro i hi
      have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have a1 : ‖iteratedFDeriv ℝ i (fun y => g y ^ (N - 1)) x‖ ≤ C * (N : ℝ) ^ s := by
        refine (hCg i his (N - 1)).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        calc ((N - 1 : ℕ) : ℝ) ^ i ≤ (N : ℝ) ^ i :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le N 1) i
          _ ≤ (N : ℝ) ^ s := pow_le_pow_right₀ hN1 his
      have a2 : ‖iteratedFDeriv ℝ (s - i) (fderiv ℝ g) x‖ ≤ B := by
        rw [norm_iteratedFDeriv_fderiv]; exact hb _ (by omega)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc _ ≤ C * (N : ℝ) ^ s * B :=
            mul_le_mul a1 a2 (norm_nonneg _) (by have : 0 ≤ C := by linarith
                                                 positivity)
        _ = C * B * (N : ℝ) ^ s := by ring
    have hsum : ∑ i ∈ Finset.range (s + 1), (s.choose i : ℝ) = 2 ^ s := by
      exact_mod_cast Nat.sum_range_choose s
    calc (N : ℝ) * ‖iteratedFDeriv ℝ s (fun y => g y ^ (N - 1) • fderiv ℝ g y) x‖
        ≤ N * ∑ i ∈ Finset.range (s + 1), (s.choose i : ℝ) * (C * B * (N : ℝ) ^ s) :=
          mul_le_mul_of_nonneg_left (hle.trans (Finset.sum_le_sum hterm)) (Nat.cast_nonneg _)
      _ = 2 ^ s * (C * B) * (N : ℝ) ^ (s + 1) := by rw [← Finset.sum_mul, hsum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem mul_pow_deriv_bound {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ g : E → ℂ), ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ g → ∀ x, ‖g x‖ ≤ 1 →
      (∀ j ≤ s, ‖iteratedFDeriv ℝ j ψ x‖ ≤ A) → (∀ j ≤ s, ‖iteratedFDeriv ℝ j g x‖ ≤ B) →
      ∀ k ≤ s, ∀ N : ℕ, 1 ≤ N →
        ‖iteratedFDeriv ℝ k (fun y => ψ y * g y ^ N) x‖ ≤ C * (N : ℝ) ^ s := by
  obtain ⟨C, hC1, hC⟩ := pow_deriv_bound (E := E) hB s
  have hC0 : 0 ≤ C := by linarith
  refine ⟨2 ^ s * (A * C), by positivity, fun ψ g hψ hg x h1 ha hb k hk N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine (norm_iteratedFDeriv_mul_le hψ (hg.pow N) x (n := k) (by exact_mod_cast le_top)).trans ?_
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ x‖ *
        ‖iteratedFDeriv ℝ (k - i) (fun y => g y ^ N) x‖ ≤ (k.choose i : ℝ) * (A * C * (N : ℝ) ^ s) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have b2 : ‖iteratedFDeriv ℝ (k - i) (fun y => g y ^ N) x‖ ≤ C * (N : ℝ) ^ s :=
      (hC g hg x h1 hb (k - i) (by omega) N).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 (by omega)) hC0)
    calc _ ≤ A * (C * (N : ℝ) ^ s) := mul_le_mul (ha i (hik.trans hk)) b2 (norm_nonneg _) hA
      _ = _ := by ring
  have hsum : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = 2 ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  calc _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (A * C * (N : ℝ) ^ s) :=
        Finset.sum_le_sum hterm
    _ = 2 ^ k * (A * C * (N : ℝ) ^ s) := by rw [← Finset.sum_mul, hsum]
    _ ≤ 2 ^ s * (A * C * (N : ℝ) ^ s) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
    _ = _ := by ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.pow_deriv_bound
#print axioms PaperVerify.IM8.mul_pow_deriv_bound
