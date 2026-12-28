import PaperVerify.IM8FmHarm

/-!
# `#WI n ≤ (n+1)²`

The paper takes `d = (n+1)²` (`d_l = 2l+1`). The bound `d_l ≤ (l+1)³` alone gives only `#WI n ≤ (n+1)⁴`.
The total is bounded here directly, without the dimension formula for spherical harmonics:
`{res(p_{l,i}) : l ≤ n}` is orthonormal in `L²(σ)` and consists of restrictions to `S²` of polynomials of degree `≤ n`;
on `S²` (`z² = 1 − x² − y²`) these restrictions lie in the span of
`x^a y^b z^c` (`c ≤ 1`, `a + b + c ≤ n`), and there are exactly `(n+1)²` such monomials.
The lower bound in cor:sources uses `2𝔰·#WI n ≤ 2n⁴`.
-/

open MeasureTheory MvPolynomial Module Submodule Set
open PaperVerify.IM3

namespace PaperVerify.IM8

/-- Reduced monomials on the sphere, indexed by `Fin (n+1) × Fin (n+1)`: `x^i y^j` if `i + j ≤ n`, and
`x^{n−i} y^{n−j} z` otherwise. -/
noncomputable def redMono (n : ℕ) (ij : Fin (n + 1) × Fin (n + 1)) : S2 → ℝ :=
  fun x => if (ij.1 : ℕ) + ij.2 ≤ n then ((x : E3) 0) ^ (ij.1 : ℕ) * ((x : E3) 1) ^ (ij.2 : ℕ)
    else ((x : E3) 0) ^ (n - ij.1) * ((x : E3) 1) ^ (n - ij.2) * (x : E3) 2

theorem sph_eq (x : S2) : ((x : E3) 0) ^ 2 + ((x : E3) 1) ^ 2 + ((x : E3) 2) ^ 2 = 1 := by
  have h1 : ‖(x : E3)‖ = 1 := by simpa using x.2
  have h2 : ‖(x : E3)‖ ^ 2 = ∑ i, ‖(x : E3) i‖ ^ 2 := EuclideanSpace.norm_sq_eq _
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, h1] at h2
  linarith

/-- The monomial `x^a y^b z^c` on `S²`. -/
noncomputable def mf (a b c : ℕ) : S2 → ℝ := fun x => ((x : E3) 0) ^ a * ((x : E3) 1) ^ b * ((x : E3) 2) ^ c

theorem mf_mem (n : ℕ) : ∀ c a b : ℕ, a + b + c ≤ n → mf a b c ∈ span ℝ (range (redMono n)) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro a b hab
    match c, ih, hab with
    | 0, _, hab =>
      refine subset_span ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), ?_⟩
      funext x
      simp only [redMono, mf]
      rw [if_pos (by omega)]; ring
    | 1, _, hab =>
      refine subset_span ⟨(⟨n - a, by omega⟩, ⟨n - b, by omega⟩), ?_⟩
      funext x
      simp only [redMono, mf]
      rw [if_neg (by omega)]
      have e1 : n - (n - a) = a := by omega
      have e2 : n - (n - b) = b := by omega
      rw [e1, e2]; ring
    | c + 2, ih, hab =>
      have e : mf a b (c + 2) = mf a b c - mf (a + 2) b c - mf a (b + 2) c := by
        funext x
        have hs := sph_eq x
        simp only [mf, Pi.sub_apply]
        have : ((x : E3) 2) ^ (c + 2) = ((x : E3) 2) ^ c * (1 - ((x : E3) 0) ^ 2 - ((x : E3) 1) ^ 2) := by
          rw [pow_add]; congr 1; linarith
        rw [this]; ring
      rw [e]
      exact sub_mem (sub_mem (ih c (by omega) a b (by omega)) (ih c (by omega) (a + 2) b (by omega)))
        (ih c (by omega) a (b + 2) (by omega))

theorem Pspan_red (n : ℕ) : Pspan n ≤ span ℝ (range (redMono n)) := by
  refine span_le.mpr ?_
  rintro _ ⟨P, hP, rfl⟩
  have heq : polyFun P = ∑ d ∈ P.support, P.coeff d • mf (d 0) (d 1) (d 2) := by
    funext x
    simp only [polyFun, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mf]
    rw [eval_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.prod_univ_three, mul_assoc]
  rw [heq]
  refine sum_mem fun d hd => smul_mem _ _ (mf_mem n _ _ _ ?_)
  have h1 := le_totalDegree hd
  have h2 : d.sum (fun _ e => e) = d 0 + d 1 + d 2 := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
  omega

theorem Pspan_mono' {l n : ℕ} (h : l ≤ n) : Pspan l ≤ Pspan n :=
  span_mono (by rintro f ⟨P, hP, rfl⟩; exact ⟨P, hP.trans h, rfl⟩)

/-- **`#WI n ≤ (n+1)²`**. -/
theorem WI_card2 (n : ℕ) : Fintype.card (WI n) ≤ (n + 1) ^ 2 := by
  classical
  let Y : WI n → S2 → ℝ := fun a => res (ph a.1 a.2)
  have hY : ∀ a, MB (Y a) := fun a => cont_MB (SHm_cont _ _ ⟨_, ph_SH _ _, rfl⟩)
  have hli : LinearIndependent ℝ Y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hfun : (fun x => (∑ i, g i • Y i) x * Y j x) = fun x => ∑ i, g i * (Y i x * Y j x) := by
      funext x; simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
    have h0 : ∫ x, (∑ i, g i • Y i) x * Y j x ∂sigma2 = 0 := by rw [hg]; simp
    rw [hfun, integral_finsetSum _ (fun i _ => ((hY i).mul (hY j)).integrable.const_mul (g i))] at h0
    simp_rw [integral_const_mul] at h0
    have hO : ∀ i, ∫ x, Y i x * Y j x ∂sigma2 = if i = j then 1 else 0 := fun i => ph_ON' i j
    simp_rw [hO] at h0
    simpa using h0
  have hle : span ℝ (range Y) ≤ span ℝ (range (redMono n)) := by
    refine span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    exact Pspan_red n (Pspan_mono' (Nat.lt_succ_iff.mp a.1.2) (hom_poly (ph_SH a.1 a.2).1))
  have h1 := finrank_span_eq_card hli
  haveI : Module.Finite ℝ (span ℝ (range (redMono n))) := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have h2 := Submodule.finrank_mono hle
  have h3 := finrank_range_le_card (R := ℝ) (redMono n)
  rw [Fintype.card_prod, Fintype.card_fin] at h3
  calc Fintype.card (WI n) = finrank ℝ (span ℝ (range Y)) := h1.symm
    _ ≤ _ := h2
    _ ≤ (n + 1) * (n + 1) := h3
    _ = (n + 1) ^ 2 := by ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.WI_card2
