import Mathlib

/-!
# The Fourier argument for injectivity of I − VQ in lem:analytic (after the Rellich lemma)

`w = e^{−τx₁}v` satisfies `[Δ + 2τ∂₁ + τ² + k²]w = −qw`; in the exponential basis with frequencies
`ξ = (π/a)(m + e₁/2)` the multiplier is `−|ξ|² + 2iτξ₁ + τ² + k²`.
* `multiplier_im`: the absolute value of its imaginary part is `2τ|ξ₁| ≥ πτ/a` (`m₁ ∈ ℤ`).
* `parseval_vanish`: if `|σ_n| ≥ c` for every frequency, `σ_n ŵ_n = f_n`, `∑|f_n|² ≤ K²∑|ŵ_n|²`
  (`‖qw‖ ≤ ‖q‖_∞‖w‖`) and `c > K`, then `ŵ = 0`. With `c = πτ/a`, `K = ‖q‖_∞` and `τ` large this gives `v = 0`,
  as in the paper.
-/

namespace PaperVerify.IM8

theorem multiplier_im {a τ k : ℝ} (ha : 0 < a) (hτ : 0 ≤ τ) (m1 : ℤ) (ξsq : ℝ) :
    Real.pi * τ / a ≤
      |(((-ξsq + τ ^ 2 + k ^ 2 : ℝ) : ℂ) + 2 * Complex.I * τ * (Real.pi / a * (m1 + 1 / 2) : ℝ)).im| := by
  have him : (((-ξsq + τ ^ 2 + k ^ 2 : ℝ) : ℂ) + 2 * Complex.I * τ * (Real.pi / a * (m1 + 1 / 2) : ℝ)).im
      = 2 * τ * (Real.pi / a * (m1 + 1 / 2)) := by
    rw [Complex.add_im, Complex.ofReal_im, zero_add]
    simp [Complex.mul_im]
  rw [him, abs_mul (2 * τ), abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * τ), abs_mul,
    abs_of_pos (by positivity : 0 < Real.pi / a)]
  have hm : (1 / 2 : ℝ) ≤ |(m1 : ℝ) + 1 / 2| := by
    rcases le_or_gt 0 m1 with h | h
    · rw [abs_of_pos (by have : (0:ℝ) ≤ m1 := by exact_mod_cast h
                         linarith)]
      have : (0:ℝ) ≤ m1 := by exact_mod_cast h
      linarith
    · have : (m1 : ℝ) ≤ -1 := by exact_mod_cast (show m1 ≤ -1 by omega)
      rw [abs_of_neg (by linarith)]; linarith
  have : Real.pi * τ / a = 2 * τ * (Real.pi / a * (1 / 2)) := by ring
  rw [this]
  gcongr

theorem parseval_vanish {ι : Type*} (s : Finset ι) (σ w f : ι → ℂ) {c K : ℝ} (hK : 0 ≤ K)
    (hcK : K < c) (hσ : ∀ n ∈ s, c ≤ ‖σ n‖) (heq : ∀ n ∈ s, σ n * w n = f n)
    (hf : ∑ n ∈ s, ‖f n‖ ^ 2 ≤ K ^ 2 * ∑ n ∈ s, ‖w n‖ ^ 2) :
    ∀ n ∈ s, w n = 0 := by
  have hc0 : 0 < c := lt_of_le_of_lt hK hcK
  have hlow : c ^ 2 * ∑ n ∈ s, ‖w n‖ ^ 2 ≤ ∑ n ∈ s, ‖f n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [← heq n hn, norm_mul, mul_pow]
    gcongr
    exact hσ n hn
  have hS0 : 0 ≤ ∑ n ∈ s, ‖w n‖ ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
  have hS : ∑ n ∈ s, ‖w n‖ ^ 2 = 0 := by
    have h2 : c ^ 2 * ∑ n ∈ s, ‖w n‖ ^ 2 ≤ K ^ 2 * ∑ n ∈ s, ‖w n‖ ^ 2 := hlow.trans hf
    have hKc : K ^ 2 < c ^ 2 := by nlinarith
    nlinarith
  intro n hn
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun n _ => sq_nonneg ‖w n‖)).mp hS n hn
  exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)

/-- Version with infinitely many frequencies (ℓ² sums). -/
theorem parseval_vanish' {ι : Type*} (σ w f : ι → ℂ) {c K : ℝ} (hK : 0 ≤ K)
    (hcK : K < c) (hσ : ∀ n, c ≤ ‖σ n‖) (heq : ∀ n, σ n * w n = f n)
    (hws : Summable fun n => ‖w n‖ ^ 2) (hfs : Summable fun n => ‖f n‖ ^ 2)
    (hf : ∑' n, ‖f n‖ ^ 2 ≤ K ^ 2 * ∑' n, ‖w n‖ ^ 2) :
    ∀ n, w n = 0 := by
  have hc0 : 0 < c := lt_of_le_of_lt hK hcK
  have hlow : c ^ 2 * ∑' n, ‖w n‖ ^ 2 ≤ ∑' n, ‖f n‖ ^ 2 := by
    rw [← tsum_mul_left]
    refine hws.mul_left _ |>.tsum_le_tsum (fun n => ?_) hfs
    rw [← heq n, norm_mul, mul_pow]
    gcongr
    exact hσ n
  have hS0 : 0 ≤ ∑' n, ‖w n‖ ^ 2 := tsum_nonneg fun n => sq_nonneg _
  have hS : ∑' n, ‖w n‖ ^ 2 = 0 := by
    have h2 := hlow.trans hf
    have hKc : K ^ 2 < c ^ 2 := by nlinarith
    nlinarith
  intro n
  have h1 : ‖w n‖ ^ 2 ≤ ∑' m, ‖w m‖ ^ 2 := hws.le_tsum n (fun m _ => sq_nonneg _)
  rw [hS] at h1
  have hn : ‖w n‖ ^ 2 = 0 := le_antisymm h1 (sq_nonneg _)
  exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hn)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.multiplier_im
#print axioms PaperVerify.IM8.parseval_vanish
#print axioms PaperVerify.IM8.parseval_vanish'
