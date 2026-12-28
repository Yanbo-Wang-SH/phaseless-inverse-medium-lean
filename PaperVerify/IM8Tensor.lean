import Mathlib

/-!
# th:sample, Step 2: tensor Chebyshev–Gauss quadrature

The one-dimensional case is Mathlib's `Polynomial.Chebyshev.integral_eq_sumZeroes` (exact for degree < 2n).
It is extended here to any finite number of coordinates: for a multivariate polynomial `P` of degree < 2n in each
variable, `∫ P d(measureT^{⊗ι}) = (π/n)^{|ι|} ∑_{grid} P`, with grid coordinates `cos((2j+1)π/(2n))`, `0 ≤ j < n`.
`measureT` has density `1/√(1−u²)`; multiplied by `1/π` it is the probability measure of the paper, and the nodes
are the `cos((2j−1)π/(2n))`, `1 ≤ j ≤ n`, of the paper.
-/

open MeasureTheory Polynomial.Chebyshev Real Finset

namespace PaperVerify.IM8

/-- One-dimensional Chebyshev nodes. -/
noncomputable def chebNode (n : ℕ) (j : Fin n) : ℝ := cos ((2 * (j : ℕ) + 1) / (2 * n) * π)

instance : IsFiniteMeasure measureT := by
  have h := integrable_measureT (f := fun _ => (1 : ℝ)) continuousOn_const
  rcases (integrable_const_iff.mp h) with h1 | h1
  · exact absurd h1 one_ne_zero
  · exact h1

theorem sumZeroes_eq_fin (n : ℕ) (P : Polynomial ℝ) :
    sumZeroes n P = π / n * ∑ j : Fin n, P.eval (chebNode n j) := by
  rw [sumZeroes, ← Fin.sum_univ_eq_sum_range (fun i => P.eval (cos ((2 * i + 1) / (2 * n) * π)))]
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem tensor_product {n : ℕ} (hn : n ≠ 0) (P : ι → Polynomial ℝ)
    (hP : ∀ i, (P i).degree < 2 * n) :
    ∫ x, ∏ i, (P i).eval (x i) ∂(Measure.pi fun _ : ι => measureT) =
      (π / n) ^ Fintype.card ι * ∑ g : ι → Fin n, ∏ i, (P i).eval (chebNode n (g i)) := by
  rw [integral_fintype_prod_eq_prod (fun i (t : ℝ) => (P i).eval t)]
  simp_rw [integral_eq_sumZeroes hn (hP _), sumZeroes_eq_fin]
  rw [prod_mul_distrib, prod_const, Finset.card_univ, Finset.prod_univ_sum]
  rfl

theorem tensor_gauss {n : ℕ} (hn : n ≠ 0) (P : MvPolynomial ι ℝ)
    (hP : ∀ m ∈ P.support, ∀ i, m i < 2 * n) :
    ∫ x, MvPolynomial.eval x P ∂(Measure.pi fun _ : ι => measureT) =
      (π / n) ^ Fintype.card ι * ∑ g : ι → Fin n, MvPolynomial.eval (fun i => chebNode n (g i)) P := by
  have hmono : ∀ m ∈ P.support,
      ∫ x, ∏ i, (x i) ^ (m i) ∂(Measure.pi fun _ : ι => measureT) =
        (π / n) ^ Fintype.card ι * ∑ g : ι → Fin n, ∏ i, (chebNode n (g i)) ^ (m i) := by
    intro m hm
    have h := tensor_product hn (fun i => Polynomial.X ^ (m i)) (fun i => by
      rw [Polynomial.degree_X_pow]; exact_mod_cast hP m hm i)
    simpa using h
  have hint : ∀ d ∈ P.support, Integrable (fun x : ι → ℝ => P.coeff d * ∏ i, x i ^ d i)
      (Measure.pi fun _ : ι => measureT) := fun d _ =>
    (Integrable.fintype_prod (f := fun i (t : ℝ) => t ^ d i)
      (fun i => integrable_measureT (by fun_prop))).const_mul _
  have rhs : (π / n) ^ Fintype.card ι * ∑ g : ι → Fin n, ∑ d ∈ P.support,
        P.coeff d * ∏ i, chebNode n (g i) ^ d i =
      ∑ d ∈ P.support, P.coeff d * ((π / n) ^ Fintype.card ι *
        ∑ g : ι → Fin n, ∏ i, chebNode n (g i) ^ d i) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  simp_rw [MvPolynomial.eval_eq']
  rw [integral_finsetSum _ hint, rhs]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [integral_const_mul, hmono d hd]

end PaperVerify.IM8

#print axioms PaperVerify.IM8.tensor_product
#print axioms PaperVerify.IM8.tensor_gauss
