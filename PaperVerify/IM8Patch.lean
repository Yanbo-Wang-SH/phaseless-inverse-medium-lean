import PaperVerify.IM8Hermite
import PaperVerify.IM8Nodal

/-!
# One-dimensional core of Step 1 of lem:patch: from a measurable set to a point

lem:patch, Step 1: `f` is holomorphic and bounded (by `M`) on `|w| ≤ 4D`, and `|f| ≤ ε` on a subset `S` of
`[0, D]` of length ≥ `a`. Interpolating at `m+1` points of `S` with spacing ≥ `a/(4m)` gives
`|f(0)| ≤ ε (8eD/a)^m + M·3^{-m-1}`.

* `exists_separated`: greedy choice of points (`S` need not be measurable; outer measure is used);
* `nodal_factor_sep`: node factor `(2e·A/(σ m))^m` for ordered nodes with spacing ≥ σ;
* `patch_step`: the estimate above.

The covering, the charts, the choice of direction by integration in polar coordinates, and the propagation between
boxes (Step 2) are not treated in this file.
-/

open Polynomial Metric Finset MeasureTheory

namespace PaperVerify.IM8

/-- Greedy choice of points: if the outer measure of `S ∩ [t,∞)` is greater than `m τ` and `σ < τ`, there are `m+1`
points with successive gaps ≥ σ. -/
lemma exists_separated {σ τ : ℝ} (hσ : 0 < σ) (hστ : σ < τ) (m : ℕ) :
    ∀ (S : Set ℝ) (t : ℝ), ENNReal.ofReal (m * τ) < volume (S ∩ Set.Ici t) →
      ∃ x : ℕ → ℝ, (∀ j ≤ m, x j ∈ S ∧ t ≤ x j) ∧ ∀ j < m, x j + σ ≤ x (j + 1) := by
  induction m with
  | zero =>
    intro S t h
    have hne : (S ∩ Set.Ici t).Nonempty := by
      by_contra hc
      rw [Set.not_nonempty_iff_eq_empty] at hc
      rw [hc, measure_empty] at h
      exact not_lt_zero h
    obtain ⟨y, hyS, hyt⟩ := hne
    exact ⟨fun _ => y, fun j _ => ⟨hyS, hyt⟩, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ m ih =>
    intro S t h
    have hτ : 0 < τ := hσ.trans hστ
    have hne : (S ∩ Set.Ici t).Nonempty := by
      by_contra hc
      rw [Set.not_nonempty_iff_eq_empty] at hc
      rw [hc, measure_empty] at h
      exact not_lt_zero h
    have hbdd : BddBelow (S ∩ Set.Ici t) := ⟨t, fun y hy => hy.2⟩
    obtain ⟨x0, hx0, hx0lt⟩ := exists_lt_of_csInf_lt hne
      (show sInf (S ∩ Set.Ici t) < sInf (S ∩ Set.Ici t) + (τ - σ) by linarith)
    have hsub : S ∩ Set.Ici t ⊆ (S ∩ Set.Ici (x0 + σ)) ∪
        Set.Ico (sInf (S ∩ Set.Ici t)) (x0 + σ) := by
      intro y hy
      by_cases hyx : x0 + σ ≤ y
      · exact Or.inl ⟨hy.1, hyx⟩
      · exact Or.inr ⟨csInf_le hbdd hy, not_le.1 hyx⟩
    have hmeas : volume (S ∩ Set.Ici t) ≤
        volume (S ∩ Set.Ici (x0 + σ)) + ENNReal.ofReal τ := by
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      gcongr
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hsplit : ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * τ) =
        ENNReal.ofReal (m * τ) + ENNReal.ofReal τ := by
      rw [← ENNReal.ofReal_add (by positivity) hτ.le]; congr 1; push_cast; ring
    rw [hsplit] at h
    have h' : ENNReal.ofReal (m * τ) < volume (S ∩ Set.Ici (x0 + σ)) := by
      have := lt_of_lt_of_le h hmeas
      exact (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).1 this
    obtain ⟨x, hx1, hx2⟩ := ih S (x0 + σ) h'
    refine ⟨fun j => Nat.casesOn j x0 (fun j => x j), ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => exact ⟨hx0.1, hx0.2⟩
      | succ j =>
        have := hx1 j (Nat.le_of_succ_le_succ hj)
        have ht0 : t ≤ x0 := hx0.2
        refine ⟨this.1, ?_⟩
        show t ≤ x j
        linarith [this.2]
    · intro j hj
      cases j with
      | zero => exact (hx1 0 (Nat.zero_le _)).2
      | succ j => exact hx2 j (Nat.lt_of_succ_lt_succ hj)

lemma sep_ge {v : ℕ → ℝ} {σ : ℝ} {m : ℕ} (hsep : ∀ j < m, v j + σ ≤ v (j + 1)) (i : ℕ) :
    ∀ j, i ≤ j → j ≤ m → σ * ((j : ℝ) - i) ≤ v j - v i := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => intro _; simp
  | succ j hij ih =>
    intro hjm
    have h1 := ih (Nat.le_of_succ_le hjm)
    have h2 := hsep j (Nat.lt_of_succ_le hjm)
    push_cast
    linarith

lemma sep_abs {v : ℕ → ℝ} {σ : ℝ} {m : ℕ} (hsep : ∀ j < m, v j + σ ≤ v (j + 1))
    {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) : σ * |(j : ℝ) - i| ≤ |v j - v i| := by
  rcases le_total i j with h | h
  · have h1 := sep_ge hsep i j h hj
    have h2 : (0 : ℝ) ≤ (j : ℝ) - i := by
      have : (i : ℝ) ≤ j := by exact_mod_cast h
      linarith
    rw [abs_of_nonneg h2]
    exact h1.trans (le_abs_self _)
  · have h1 := sep_ge hsep j i h hi
    have h2 : (j : ℝ) - i ≤ 0 := by
      have : (j : ℝ) ≤ i := by exact_mod_cast h
      linarith
    rw [abs_of_nonpos h2]
    have : v i - v j ≤ |v j - v i| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith

/-- Node factor for ordered real nodes with spacing ≥ σ. -/
theorem nodal_factor_sep {m : ℕ} (hm : 1 ≤ m) {v : ℕ → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hsep : ∀ j < m, v j + σ ≤ v (j + 1)) {x : ℂ} {A : ℝ}
    (hA : ∀ j ∈ range (m + 1), ‖x - (v j : ℂ)‖ ≤ A) :
    ∑ j ∈ range (m + 1), ‖(Lagrange.basis (range (m + 1)) (fun j => (v j : ℂ)) j).eval x‖ ≤
      (2 * Real.exp 1 * A / (σ * m)) ^ m := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by simp))
  have hterm : ∀ j ∈ range (m + 1),
      ‖(Lagrange.basis (range (m + 1)) (fun j => (v j : ℂ)) j).eval x‖ ≤
        (A / σ) ^ m * ((j.factorial : ℝ) * ((m - j).factorial : ℝ))⁻¹ := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [Lagrange.basis, eval_prod, norm_prod]
    have hcard : #((range (m + 1)).erase j) = m := by
      rw [Finset.card_erase_of_mem hj, Finset.card_range]; rfl
    have hle : ∏ i ∈ (range (m + 1)).erase j,
        ‖(Lagrange.basisDivisor ((v j : ℝ) : ℂ) ((v i : ℝ) : ℂ)).eval x‖ ≤
        ∏ i ∈ (range (m + 1)).erase j, (A / σ) * |(j : ℝ) - i|⁻¹ := by
      gcongr with i hi
      have hne : i ≠ j := Finset.ne_of_mem_erase hi
      have hi' : i ∈ range (m + 1) := Finset.mem_of_mem_erase hi
      have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi')
      have habs : 0 < |(j : ℝ) - i| := abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast hne.symm))
      have hd := sep_abs hsep him hjm
      have hdpos : 0 < σ * |(j : ℝ) - i| := mul_pos hσ habs
      rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, norm_mul, norm_inv,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      calc |v j - v i|⁻¹ * ‖x - (v i : ℂ)‖
          ≤ (σ * |(j : ℝ) - i|)⁻¹ * A :=
            mul_le_mul (inv_anti₀ hdpos hd) (hA i hi') (norm_nonneg _) (by positivity)
        _ = A / σ * |(j : ℝ) - i|⁻¹ := by field_simp
    refine hle.trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, Finset.prod_inv_distrib,
      prod_abs_sub hjm]
  calc ∑ j ∈ range (m + 1), ‖(Lagrange.basis (range (m + 1)) (fun j => (v j : ℂ)) j).eval x‖
      ≤ ∑ j ∈ range (m + 1), (A / σ) ^ m * ((j.factorial : ℝ) * ((m - j).factorial : ℝ))⁻¹ :=
        Finset.sum_le_sum hterm
    _ = (A / σ) ^ m * (2 ^ m / (m.factorial : ℝ)) := by
        rw [← Finset.mul_sum, sum_inv_factorial]
    _ = (2 * A / (σ * m)) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) := by
        rw [div_pow, div_pow, mul_pow, mul_pow]; field_simp
    _ ≤ (2 * A / (σ * m)) ^ m * Real.exp 1 ^ m :=
        mul_le_mul_of_nonneg_left (pow_self_div_factorial_le m) (by positivity)
    _ = (2 * Real.exp 1 * A / (σ * m)) ^ m := by rw [← mul_pow]; congr 1; ring

/-- **One-dimensional estimate in Step 1 of lem:patch**. -/
theorem patch_step {f : ℂ → ℂ} {D a M ε : ℝ} (hD : 0 < D) (ha : 0 < a)
    (hf : DiffContOnCl ℂ f (ball (0 : ℂ) (4 * D)))
    (hM : ∀ z ∈ sphere (0 : ℂ) (4 * D), ‖f z‖ ≤ M) {S : Set ℝ} (hS : S ⊆ Set.Icc 0 D)
    (hvol : ENNReal.ofReal a ≤ volume S) (hε : ∀ t ∈ S, ‖f (t : ℂ)‖ ≤ ε) {m : ℕ}
    (hm : 1 ≤ m) :
    ‖f 0‖ ≤ ε * (8 * Real.exp 1 * D / a) ^ m + M * (1 / 3 : ℝ) ^ (m + 1) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hσ : 0 < a / (4 * m) := by positivity
  have hστ : a / (4 * m) < a / (2 * m) := by
    apply div_lt_div_of_pos_left ha (by positivity); linarith
  have hS0 : S ∩ Set.Ici 0 = S := Set.inter_eq_left.2 fun y hy => (hS hy).1
  have hlt : ENNReal.ofReal (m * (a / (2 * m))) < volume (S ∩ Set.Ici 0) := by
    rw [hS0]
    refine lt_of_lt_of_le ?_ hvol
    rw [ENNReal.ofReal_lt_ofReal_iff ha]
    have : (m : ℝ) * (a / (2 * m)) = a / 2 := by field_simp
    rw [this]; linarith
  obtain ⟨v, hv1, hv2⟩ := exists_separated hσ hστ m S 0 hlt
  have hvD : ∀ j ∈ range (m + 1), 0 ≤ v j ∧ v j ≤ D := fun j hj =>
    hS (hv1 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).1
  have hinj : Set.InjOn (fun j => (v j : ℂ)) (range (m + 1) : Finset ℕ) := by
    intro i hi j hj hij
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h1 : v i = v j := Complex.ofReal_injective hij
    have h2 := sep_abs hv2 hi' hj'
    rw [h1, sub_self, abs_zero] at h2
    have h3 : |(j : ℝ) - i| ≤ 0 := by
      by_contra hc
      rw [not_le] at hc
      have := mul_pos hσ hc
      linarith
    have h4 : (j : ℝ) - i = 0 := abs_eq_zero.1 (le_antisymm h3 (abs_nonneg _))
    have h5 : (j : ℝ) = i := by linarith
    exact_mod_cast h5.symm
  have hA : ∀ j ∈ range (m + 1), ‖(0 : ℂ) - (v j : ℂ)‖ ≤ D := by
    intro j hj
    rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hvD j hj).1]
    exact (hvD j hj).2
  have hval : ∀ j ∈ range (m + 1), ‖f (v j : ℂ)‖ ≤ ε := fun j hj =>
    hε _ (hv1 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).1
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hval 0 (by simp))
  -- bound for the interpolation polynomial at 0
  have hP : ‖(Lagrange.interpolate (range (m + 1)) (fun j => (v j : ℂ))
      (fun j => f (v j : ℂ))).eval 0‖ ≤ ε * (8 * Real.exp 1 * D / a) ^ m := by
    rw [Lagrange.interpolate_apply, eval_finsetSum]
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∑ j ∈ range (m + 1),
        ‖(C (f (v j : ℂ)) * Lagrange.basis (range (m + 1)) (fun j => (v j : ℂ)) j).eval 0‖ ≤
        ∑ j ∈ range (m + 1),
          ε * ‖(Lagrange.basis (range (m + 1)) (fun j => (v j : ℂ)) j).eval 0‖ :=
      Finset.sum_le_sum fun j hj => by
        rw [eval_mul, eval_C, norm_mul]
        exact mul_le_mul_of_nonneg_right (hval j hj) (norm_nonneg _)
    rw [← Finset.mul_sum] at h1
    have h2 := nodal_factor_sep hm hσ hv2 hA
    have e : (2 * Real.exp 1 * D / (a / (4 * m) * m)) ^ m = (8 * Real.exp 1 * D / a) ^ m := by
      congr 1; field_simp; ring
    rw [e] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hε0)
  -- remainder
  have hR := hermite_remainder (s := range (m + 1)) (v := fun j => (v j : ℂ)) hinj
    ⟨0, by simp⟩ (show (0 : ℝ) < 4 * D by linarith) hf (x := (0 : ℂ))
    (M := M) (A := D) (ρn := 3 * D) (ρx := 4 * D) (by linarith) (by linarith) hM
    (fun z hz j hj => by
      rw [mem_sphere_zero_iff_norm] at hz
      have := norm_sub_norm_le z (v j : ℂ)
      rw [Complex.norm_real (v j), Real.norm_eq_abs, abs_of_nonneg (hvD j hj).1] at this
      linarith [(hvD j hj).2])
    (fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      rw [sub_zero, hz])
    (fun j hj => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hvD j hj).1]
      linarith [(hvD j hj).2])
    (by rw [norm_zero]; linarith) hA
  rw [Finset.card_range] at hR
  have e2 : 4 * D * M * D ^ (m + 1) / ((3 * D) ^ (m + 1) * (4 * D)) =
      M * (1 / 3 : ℝ) ^ (m + 1) := by
    rw [mul_pow, div_pow, one_pow]
    have hp : D ^ (m + 1) ≠ 0 := pow_ne_zero _ hD.ne'
    field_simp
  rw [e2] at hR
  have htri := norm_sub_norm_le (f 0)
    ((Lagrange.interpolate (range (m + 1)) (fun j => (v j : ℂ))
      (fun j => f (v j : ℂ))).eval 0)
  linarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.exists_separated
#print axioms PaperVerify.IM8.patch_step
