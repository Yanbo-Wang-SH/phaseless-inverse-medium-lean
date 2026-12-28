import PaperVerify.IM8Prop

/-!
# lem:patch, Step 2: coordinatewise propagation within a box

In lem:patch, Step 2, `H` extends from a real-analytic coordinate box to a common complex product neighborhood
with a uniform bound. To pass from an interior sub-box to the whole closed box, lem:prop is applied to the four
coordinates in turn, keeping the other coordinates real. Each step retains a positive power of the small quantity
from the previous step.

Here this is proved in arbitrary dimension `n`: if `f` is holomorphic on `Ω = ∏_i J_i^ρ`
(`J_i^ρ = nbhd (A i) (B i) ρ`), `‖f‖ ≤ 1`, and `‖f‖ ≤ ε` on the real sub-box `∏ [a i, b i]`, then
`‖f‖ ≤ C ε^β` on the real box `∏ [A i, B i]`, where `C > 0` and `β > 0` depend only on `A, B, a, b, ρ`.
-/

open Complex

namespace PaperVerify.IM8

variable {n : ℕ}

/-- Complex product neighborhood. -/
def polyNbhd (A B : Fin n → ℝ) (ρ : ℝ) : Set (Fin n → ℂ) := {z | ∀ i, z i ∈ nbhd (A i) (B i) ρ}

/-- Complexification of a real point. -/
def cpx (x : Fin n → ℝ) : Fin n → ℂ := fun i => (x i : ℂ)

/-- The box at step `k`: the first `k` coordinates lie in the large intervals, the others in the small ones. -/
def stepBox (A B a b : Fin n → ℝ) (k : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin n, ((i : ℕ) < k → x i ∈ Set.Icc (A i) (B i)) ∧
    (k ≤ (i : ℕ) → x i ∈ Set.Icc (a i) (b i))}

lemma real_mem_nbhd {A B ρ t : ℝ} (hρ : 0 < ρ) (ht : t ∈ Set.Icc A B) : (t : ℂ) ∈ nbhd A B ρ :=
  ⟨t, ht, by simpa using hρ⟩

lemma differentiable_slice (v : Fin n → ℂ) (j : Fin n) :
    Differentiable ℂ (fun w : ℂ => fun i => if i = j then w else v i) := by
  rw [differentiable_pi]
  intro i
  by_cases h : i = j
  · simp only [h, if_true]; exact differentiable_id
  · simp only [h, if_false]; exact differentiable_const _

theorem patch_multi {A B a b : Fin n → ℝ} {ρ : ℝ} (hAa : ∀ i, A i ≤ a i)
    (hab : ∀ i, a i < b i) (hbB : ∀ i, b i ≤ B i) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∃ β : ℝ, 0 < β ∧
      ∀ (f : (Fin n → ℂ) → ℂ) (ε : ℝ), 0 ≤ ε →
        DifferentiableOn ℂ f (polyNbhd A B ρ) → (∀ z ∈ polyNbhd A B ρ, ‖f z‖ ≤ 1) →
        (∀ x : Fin n → ℝ, (∀ i, x i ∈ Set.Icc (a i) (b i)) → ‖f (cpx x)‖ ≤ ε) →
        ∀ x : Fin n → ℝ, (∀ i, x i ∈ Set.Icc (A i) (B i)) → ‖f (cpx x)‖ ≤ C * ε ^ β := by
  -- induction on k
  have key : ∀ k : ℕ, k ≤ n → ∃ C : ℝ, 0 < C ∧ ∃ β : ℝ, 0 < β ∧
      ∀ (f : (Fin n → ℂ) → ℂ) (ε : ℝ), 0 ≤ ε →
        DifferentiableOn ℂ f (polyNbhd A B ρ) → (∀ z ∈ polyNbhd A B ρ, ‖f z‖ ≤ 1) →
        (∀ x : Fin n → ℝ, (∀ i, x i ∈ Set.Icc (a i) (b i)) → ‖f (cpx x)‖ ≤ ε) →
        ∀ x ∈ stepBox A B a b k, ‖f (cpx x)‖ ≤ C * ε ^ β := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨1, one_pos, 1, one_pos, fun f ε hε _ _ hsmall x hx => ?_⟩
      rw [Real.rpow_one, one_mul]
      exact hsmall x fun i => (hx i).2 (Nat.zero_le _)
    | succ k ih =>
      intro hk
      obtain ⟨C, hC, β, hβ, hP⟩ := ih (Nat.le_of_succ_le hk)
      have hkn : k < n := hk
      obtain ⟨C1, hC1, β1, hβ1, _, hprop⟩ :=
        lem_prop (hAa ⟨k, hkn⟩) (hab ⟨k, hkn⟩) (hbB ⟨k, hkn⟩) hρ
      refine ⟨C1 * C ^ β1, mul_pos hC1 (Real.rpow_pos_of_pos hC _), β * β1, mul_pos hβ hβ1,
        fun f ε hε hf hb hsmall x hx => ?_⟩
      set j : Fin n := ⟨k, hkn⟩ with hj
      -- one-dimensional slice
      set v : Fin n → ℂ := cpx x with hv
      set g : ℂ → ℂ := fun w => f (fun i => if i = j then w else v i) with hg
      have hmaps : ∀ w ∈ nbhd (A j) (B j) ρ,
          (fun i => if i = j then w else v i) ∈ polyNbhd A B ρ := by
        intro w hw i
        by_cases hij : i = j
        · simp only [hij, if_true]; exact hw
        · simp only [hij, if_false, hv, cpx]
          refine real_mem_nbhd hρ ?_
          have hi := hx i
          by_cases hik : (i : ℕ) < k
          · exact hi.1 (Nat.lt_succ_of_lt hik)
          · have hik' : k < (i : ℕ) := by
              rcases lt_or_eq_of_le (not_lt.1 hik) with h | h
              · exact h
              · exact absurd (Fin.ext h.symm) hij
            have := hi.2 hik'
            exact ⟨(hAa i).trans this.1, this.2.trans (hbB i)⟩
      have hgd : DifferentiableOn ℂ g (nbhd (A j) (B j) ρ) :=
        hf.comp (differentiable_slice v j).differentiableOn hmaps
      have hgb : ∀ w ∈ nbhd (A j) (B j) ρ, ‖g w‖ ≤ 1 := fun w hw => hb _ (hmaps w hw)
      have hslice : ∀ t : ℝ, (fun i => if i = j then (t : ℂ) else v i) =
          cpx (Function.update x j t) := by
        intro t; funext i
        by_cases hij : i = j
        · subst hij; simp [cpx]
        · simp [cpx, hij, hv, Function.update_of_ne hij]
      have hgI : ∀ t ∈ Set.Icc (a j) (b j), ‖g (t : ℂ)‖ ≤ C * ε ^ β := by
        intro t ht
        simp only [hg]
        rw [hslice t]
        refine hP f ε hε hf hb hsmall _ fun i => ⟨fun hik => ?_, fun hik => ?_⟩
        · by_cases hij : i = j
          · exact absurd hik (by rw [hij]; exact lt_irrefl k)
          · rw [Function.update_of_ne hij]
            exact (hx i).1 (Nat.lt_succ_of_lt hik)
        · by_cases hij : i = j
          · subst hij; rw [Function.update_self]; exact ht
          · rw [Function.update_of_ne hij]
            have hik' : k < (i : ℕ) := by
              rcases lt_or_eq_of_le hik with h | h
              · exact h
              · exact absurd (Fin.ext h.symm) hij
            exact (hx i).2 hik'
      have hxj : x j ∈ Set.Icc (A j) (B j) := (hx j).1 (Nat.lt_succ_self k)
      have h := hprop g 1 (C * ε ^ β) hgd hgb hgI (x j) hxj
      have hgx : g (x j : ℂ) = f (cpx x) := by
        simp only [hg]
        congr 1; funext i
        by_cases hij : i = j
        · subst hij; simp [hv, cpx]
        · simp only [hij, if_false, hv]
      rw [hgx, Real.one_rpow, mul_one,
        Real.mul_rpow hC.le (Real.rpow_nonneg hε _), ← Real.rpow_mul hε] at h
      calc ‖f (cpx x)‖ ≤ C1 * (C ^ β1 * ε ^ (β * β1)) := h
        _ = C1 * C ^ β1 * ε ^ (β * β1) := by ring
  obtain ⟨C, hC, β, hβ, hP⟩ := key n le_rfl
  exact ⟨C, hC, β, hβ, fun f ε hε hf hb hsmall x hx =>
    hP f ε hε hf hb hsmall x fun i => ⟨fun _ => hx i, fun h => absurd i.2 (not_lt.2 h)⟩⟩

end PaperVerify.IM8

#print axioms PaperVerify.IM8.patch_multi
