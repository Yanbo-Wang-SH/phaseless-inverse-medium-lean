import PaperVerify.IM8SphArea

/-!
# Upper bound for the dimension of spaces of spherical harmonics, and an unconditional supremum bound

* `on_linIndep`: orthonormal in `L²(σ)` ⇒ linearly independent;
* `Pspan_le_mono`: restrictions of polynomials of degree `≤ l` lie in the span of the monomials `∏ xᵢ^{eᵢ}`
  (`eᵢ ≤ l`);
* **`card_le`**: an orthonormal family in `Hl l` has `n ≤ (l+1)³` elements;
* **`Y_sup_bound`**: `|Yᵢ(x)| ≤ √((l+1)³/(4π))`, with no hypothesis on the dimension
  (the bound `√((2l+1)/(4π))` of the paper uses the dimension `2l+1`; the paper only needs a bound polynomial
  in `l`).
-/

open MeasureTheory MvPolynomial Module
open scoped Real

namespace PaperVerify.IM8

theorem on_linIndep {n : ℕ} {Y : Fin n → S2 → ℝ} (hY : ∀ i, MB (Y i)) (hON : ON sigma2 Y) :
    LinearIndependent ℝ Y := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hON' : ∀ a b, ∫ x, Y a x * Y b x ∂sigma2 = (1 : Matrix (Fin n) (Fin n) ℝ) a b := hON
  have hfun : (fun x => (∑ i, g i • Y i) x * Y j x) = fun x => ∑ i, g i * (Y i x * Y j x) := by
    funext x; simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
  have h0 : ∫ x, (∑ i, g i • Y i) x * Y j x ∂sigma2 = 0 := by rw [hg]; simp
  rw [hfun, integral_finsetSum _ (fun i _ => ((hY i).mul (hY j)).integrable.const_mul (g i))] at h0
  simp_rw [integral_const_mul, hON', Matrix.one_apply] at h0
  simpa using h0

/-- Monomial functions, `eᵢ ≤ l`. -/
noncomputable def monoFun (l : ℕ) (e : Fin 3 → Fin (l + 1)) : S2 → ℝ :=
  fun x => ∏ i, ((x : E3) i) ^ (e i : ℕ)

theorem polyFun_mem (l : ℕ) (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ l) :
    polyFun P ∈ Submodule.span ℝ (Set.range (monoFun l)) := by
  have heq : polyFun P = ∑ d ∈ P.support, P.coeff d • fun x : S2 => ∏ i, ((x : E3) i) ^ d i := by
    funext x
    simp only [polyFun, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact eval_eq' _ P
  rw [heq]
  refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hdi : ∀ i, d i < l + 1 := by
    intro i
    have h1 := le_totalDegree hd
    have h2 : d i ≤ d.sum (fun _ e => e) := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      exact Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  exact ⟨fun i => ⟨d i, hdi i⟩, rfl⟩

theorem Pspan_le_mono (l : ℕ) : Pspan l ≤ Submodule.span ℝ (Set.range (monoFun l)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨P, hP, rfl⟩
  exact polyFun_mem l P hP

/-- **Upper bound for the number of elements**. -/
theorem card_le (l : ℕ) {n : ℕ} (Y : Fin n → S2 → ℝ) (hON : ON sigma2 Y)
    (hspan : Submodule.span ℝ (Set.range Y) = Hl l) : n ≤ (l + 1) ^ 3 := by
  have hY : ∀ i, MB (Y i) := fun i =>
    cont_MB (Hl_cont l (Y i) (hspan ▸ Submodule.subset_span ⟨i, rfl⟩))
  have hli := on_linIndep hY hON
  have hle : Submodule.span ℝ (Set.range Y) ≤ Submodule.span ℝ (Set.range (monoFun l)) := by
    rw [hspan]
    exact fun f hf => Pspan_le_mono l hf.1
  have h1 := finrank_span_eq_card hli
  haveI : Module.Finite ℝ (Submodule.span ℝ (Set.range (monoFun l))) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have h2 := Submodule.finrank_mono hle
  have h3 := finrank_range_le_card (R := ℝ) (monoFun l)
  simp only [Fintype.card_fin] at h1
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h3
  calc n = finrank ℝ (Submodule.span ℝ (Set.range Y)) := h1.symm
    _ ≤ finrank ℝ (Submodule.span ℝ (Set.range (monoFun l))) := h2
    _ ≤ (l + 1) ^ 3 := h3

/-- **Supremum bound for spherical harmonics (no dimension hypothesis)**. -/
theorem Y_sup_bound (l : ℕ) {n : ℕ} (Y : Fin n → S2 → ℝ) (hON : ON sigma2 Y)
    (hspan : Submodule.span ℝ (Set.range Y) = Hl l) (i : Fin n) (x : S2) :
    |Y i x| ≤ Real.sqrt (((l : ℝ) + 1) ^ 3 / (4 * π)) := by
  refine ((spherical_addition_4pi l Y hON hspan x).2 i).trans (Real.sqrt_le_sqrt ?_)
  have := card_le l Y hON hspan
  have h : (n : ℝ) ≤ ((l : ℝ) + 1) ^ 3 := by exact_mod_cast this
  exact div_le_div_of_nonneg_right h (by positivity)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.on_linIndep
#print axioms PaperVerify.IM8.card_le
#print axioms PaperVerify.IM8.Y_sup_bound
