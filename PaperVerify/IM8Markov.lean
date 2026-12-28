import Mathlib

/-!
# General part of lem:diff: the Markov inequality for polynomials (constants of polynomial size)

The proof of `lem:diff` applies the polynomial Markov inequality twice.
Here the part independent of the specific matrices is proved: if a real polynomial of degree ≤ n satisfies
`|P| ≤ K` on the interval `[α, β]`, then on the same interval `|P'| ≤ K·(4n²/(β−α))` and
`|P''| ≤ K·(4n²/(β−α))²` (endpoints included). The constant is not optimal (the optimal one is `2n²/(β−α)`);
the paper only needs a loss of polynomial size.

Proof: at the endpoint, `P'(1) ≤ T_n'(1) = n²` comes from Mathlib's extremal property of Chebyshev polynomials
(`Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one`, k = 1);
at interior points an affine change of variables pulls `[-1, x]` or `[x, 1]` back to `[-1, 1]`.

* `markov_end`: `|u·P'(u+v)| ≤ K n²` if `|P(us+v)| ≤ K` (`s ∈ [-1,1]`);
* `markov_unit`: `|P'| ≤ 2Kn²` on `[-1,1]`;
* `markov_interval`, `markov_interval_two`: first and second derivatives on a general interval.
-/

open Polynomial

namespace PaperVerify.IM8

lemma markov_one {P : ℝ[X]} {n : ℕ} (hdeg : P.natDegree ≤ n) {K : ℝ} (hK : 0 < K)
    (hb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ K) :
    |(derivative P).eval 1| ≤ K * (n : ℝ) ^ 2 := by
  have key : ∀ Q : ℝ[X], Q.natDegree ≤ n → (∀ x ∈ Set.Icc (-1 : ℝ) 1, |Q.eval x| ≤ 1) →
      (derivative Q).eval 1 ≤ (n : ℝ) ^ 2 := by
    intro Q hQ hQb
    have := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 1) (le_refl (1 : ℝ))
      (degree_le_of_natDegree_le hQ) hQb
    simp only [Function.iterate_one] at this
    rw [Chebyshev.derivative_T_eval_one] at this
    simpa using this
  have hKi : 0 < K⁻¹ := inv_pos.2 hK
  have b1 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(C K⁻¹ * P).eval x| ≤ 1 := by
    intro x hx
    rw [eval_mul, eval_C, abs_mul, abs_of_pos hKi]
    calc K⁻¹ * |P.eval x| ≤ K⁻¹ * K := mul_le_mul_of_nonneg_left (hb x hx) hKi.le
      _ = 1 := inv_mul_cancel₀ hK.ne'
  have b2 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(C (-K⁻¹) * P).eval x| ≤ 1 := by
    intro x hx
    rw [eval_mul, eval_C, abs_mul, abs_neg, abs_of_pos hKi]
    calc K⁻¹ * |P.eval x| ≤ K⁻¹ * K := mul_le_mul_of_nonneg_left (hb x hx) hKi.le
      _ = 1 := inv_mul_cancel₀ hK.ne'
  have u1 := key _ ((natDegree_C_mul_le _ _).trans hdeg) b1
  have u2 := key _ ((natDegree_C_mul_le _ _).trans hdeg) b2
  rw [derivative_C_mul, eval_mul, eval_C] at u1 u2
  have v1 := mul_le_mul_of_nonneg_left u1 hK.le
  have v2 := mul_le_mul_of_nonneg_left u2 hK.le
  have e1 : K * (K⁻¹ * (derivative P).eval 1) = (derivative P).eval 1 := by field_simp
  have e2 : K * (-K⁻¹ * (derivative P).eval 1) = -(derivative P).eval 1 := by field_simp
  rw [e1] at v1; rw [e2] at v2
  rw [abs_le]; constructor <;> linarith

lemma markov_end {P : ℝ[X]} {n : ℕ} (hdeg : P.natDegree ≤ n) {K : ℝ} (hK : 0 < K) (u v : ℝ)
    (hb : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |P.eval (u * s + v)| ≤ K) :
    |u * (derivative P).eval (u + v)| ≤ K * (n : ℝ) ^ 2 := by
  have hd : (P.comp (C u * X + C v)).natDegree ≤ n := by
    refine natDegree_comp_le.trans ?_
    calc P.natDegree * (C u * X + C v).natDegree ≤ P.natDegree * 1 :=
          Nat.mul_le_mul_left _ natDegree_linear_le
      _ ≤ n := by rw [mul_one]; exact hdeg
  have hb' : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |(P.comp (C u * X + C v)).eval s| ≤ K := by
    intro s hs
    rw [eval_comp]
    simpa using hb s hs
  have := markov_one hd hK hb'
  rw [derivative_comp] at this
  simpa using this

/-- Markov inequality on `[-1,1]` with constant `2n²`. -/
theorem markov_unit {P : ℝ[X]} {n : ℕ} (hdeg : P.natDegree ≤ n) {K : ℝ} (hK : 0 < K)
    (hb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ K) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(derivative P).eval x| ≤ 2 * K * (n : ℝ) ^ 2 := by
  obtain ⟨hx1, hx2⟩ := hx
  have hn : 0 ≤ K * (n : ℝ) ^ 2 := by positivity
  by_cases h0 : 0 ≤ x
  · have h := markov_end hdeg hK ((x + 1) / 2) ((x - 1) / 2) (fun s hs => hb _ (by
      obtain ⟨s1, s2⟩ := hs
      constructor <;> nlinarith))
    rw [show (x + 1) / 2 + (x - 1) / 2 = x by ring, abs_mul,
      abs_of_pos (show 0 < (x + 1) / 2 by linarith)] at h
    have ha := abs_nonneg ((derivative P).eval x)
    nlinarith
  · rw [not_le] at h0
    have h := markov_end hdeg hK ((x - 1) / 2) ((x + 1) / 2) (fun s hs => hb _ (by
      obtain ⟨s1, s2⟩ := hs
      constructor <;> nlinarith))
    rw [show (x - 1) / 2 + (x + 1) / 2 = x by ring, abs_mul,
      abs_of_neg (show (x - 1) / 2 < 0 by linarith)] at h
    have ha := abs_nonneg ((derivative P).eval x)
    nlinarith

/-- Markov inequality on a general interval (first derivative). -/
theorem markov_interval {P : ℝ[X]} {n : ℕ} (hdeg : P.natDegree ≤ n) {K : ℝ} (hK : 0 < K)
    {α β : ℝ} (hαβ : α < β) (hb : ∀ x ∈ Set.Icc α β, |P.eval x| ≤ K) {x : ℝ}
    (hx : x ∈ Set.Icc α β) :
    |(derivative P).eval x| ≤ K * (4 * (n : ℝ) ^ 2 / (β - α)) := by
  have hu : 0 < (β - α) / 2 := by linarith
  have hd : (P.comp (C ((β - α) / 2) * X + C ((α + β) / 2))).natDegree ≤ n := by
    refine natDegree_comp_le.trans ?_
    calc P.natDegree * (C ((β - α) / 2) * X + C ((α + β) / 2)).natDegree ≤ P.natDegree * 1 :=
          Nat.mul_le_mul_left _ natDegree_linear_le
      _ ≤ n := by rw [mul_one]; exact hdeg
  have hb' : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      |(P.comp (C ((β - α) / 2) * X + C ((α + β) / 2))).eval s| ≤ K := by
    intro s hs
    rw [eval_comp]
    have : (C ((β - α) / 2) * X + C ((α + β) / 2) : ℝ[X]).eval s =
        (β - α) / 2 * s + (α + β) / 2 := by simp
    rw [this]
    obtain ⟨s1, s2⟩ := hs
    exact hb _ ⟨by nlinarith, by nlinarith⟩
  obtain ⟨x1, x2⟩ := hx
  have hs : (2 * x - α - β) / (β - α) ∈ Set.Icc (-1 : ℝ) 1 := by
    have hpos : 0 < β - α := by linarith
    constructor
    · rw [le_div_iff₀ hpos]; linarith
    · rw [div_le_iff₀ hpos]; linarith
  have h := markov_unit hd hK hb' hs
  rw [derivative_comp, eval_mul, eval_comp] at h
  have e1 : (derivative (C ((β - α) / 2) * X + C ((α + β) / 2) : ℝ[X])).eval
      ((2 * x - α - β) / (β - α)) = (β - α) / 2 := by simp
  have e2 : (C ((β - α) / 2) * X + C ((α + β) / 2) : ℝ[X]).eval
      ((2 * x - α - β) / (β - α)) = x := by
    have hpos : β - α ≠ 0 := by linarith
    simp only [eval_add, eval_mul, eval_C, eval_X]
    field_simp
    ring
  rw [e1, e2, abs_mul, abs_of_pos hu] at h
  have hpos : 0 < β - α := by linarith
  have e3 : K * (4 * (n : ℝ) ^ 2 / (β - α)) = 2 * K * (n : ℝ) ^ 2 / ((β - α) / 2) := by
    field_simp; ring
  rw [e3, le_div_iff₀ hu]
  linarith

/-- Second derivative on a general interval. -/
theorem markov_interval_two {P : ℝ[X]} {n : ℕ} (hdeg : P.natDegree ≤ n) {K : ℝ} (hK : 0 < K)
    {α β : ℝ} (hαβ : α < β) (hb : ∀ x ∈ Set.Icc α β, |P.eval x| ≤ K) {x : ℝ}
    (hx : x ∈ Set.Icc α β) :
    |(derivative (derivative P)).eval x| ≤ K * (4 * (n : ℝ) ^ 2 / (β - α)) ^ 2 := by
  have hpos : 0 < β - α := by linarith
  by_cases hn : n = 0
  · subst hn
    have hP : derivative P = 0 := by
      rw [eq_C_of_natDegree_le_zero hdeg]; simp
    rw [hP]; simp
  · have hq : 0 < 4 * (n : ℝ) ^ 2 / (β - α) := by
      have : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      positivity
    have hd' : (derivative P).natDegree ≤ n :=
      (natDegree_derivative_le P).trans ((Nat.sub_le _ _).trans hdeg)
    have h := markov_interval hd' (mul_pos hK hq) hαβ
      (fun y hy => markov_interval hdeg hK hαβ hb hy) hx
    calc _ ≤ K * (4 * (n : ℝ) ^ 2 / (β - α)) * (4 * (n : ℝ) ^ 2 / (β - α)) := h
      _ = _ := by ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.markov_interval
#print axioms PaperVerify.IM8.markov_interval_two
