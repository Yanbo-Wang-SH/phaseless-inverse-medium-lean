import PaperVerify.IM8PatchMulti

/-!
# lem:patch, step 2, and th:phase, step 3: propagation along a chain of boxes

In the paper, a path in `X` from the initial box to any point of `E` is covered by a finite chain of coordinate
boxes with overlapping interiors; in each overlap a smaller closed box in the next chart is chosen, and
propagation along the chain gives the bound on a neighbourhood of the endpoint.

The abstract form here (a chain of boxes in one coordinate system): boxes `[A_k, B_k]` (`k = 0..K`), each with an
inner sub-box `[a_k, b_k]`, such that the next sub-box `[a_{k+1}, b_{k+1}]` is contained in the current box
`[A_k, B_k]`; `f` is holomorphic with `|f| ≤ 1` on each `∏ J^ρ`. If `|f| ≤ ε` on `[a_0, b_0]`, then
`|f| ≤ C ε^β` on `[A_K, B_K]`, where `C, β > 0` depend only on the boxes (`chain_propagate`).
Changes of variables between different charts are not treated in this file.

Also included is the uniformity at the end of lem:sign (`uniform_pos`): a continuous, everywhere positive
function on a compact set has a positive lower bound.
-/

namespace PaperVerify.IM8

variable {n : ℕ}

/-- A real box. -/
def rbox (a b : Fin n → ℝ) : Set (Fin n → ℝ) := {x | ∀ i, x i ∈ Set.Icc (a i) (b i)}

theorem chain_propagate (K : ℕ) (A B a b : ℕ → Fin n → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : ∀ k ≤ K, ∀ i, A k i ≤ a k i ∧ a k i < b k i ∧ b k i ≤ B k i)
    (hnext : ∀ k < K, ∀ i, A k i ≤ a (k + 1) i ∧ b (k + 1) i ≤ B k i) :
    ∃ C : ℝ, 0 < C ∧ ∃ β : ℝ, 0 < β ∧
      ∀ (f : (Fin n → ℂ) → ℂ) (ε : ℝ), 0 ≤ ε →
        (∀ k ≤ K, DifferentiableOn ℂ f (polyNbhd (A k) (B k) ρ) ∧
          ∀ z ∈ polyNbhd (A k) (B k) ρ, ‖f z‖ ≤ 1) →
        (∀ x ∈ rbox (a 0) (b 0), ‖f (cpx x)‖ ≤ ε) →
        ∀ x ∈ rbox (A K) (B K), ‖f (cpx x)‖ ≤ C * ε ^ β := by
  induction K with
  | zero =>
    obtain ⟨C, hC, β, hβ, h⟩ := patch_multi (A := A 0) (B := B 0) (a := a 0) (b := b 0)
      (fun i => (hsub 0 le_rfl i).1) (fun i => (hsub 0 le_rfl i).2.1)
      (fun i => (hsub 0 le_rfl i).2.2) hρ
    refine ⟨C, hC, β, hβ, fun f ε hε hf hsmall x hx => ?_⟩
    obtain ⟨hd, hb⟩ := hf 0 le_rfl
    exact h f ε hε hd hb (fun y hy => hsmall y hy) x hx
  | succ K ih =>
    obtain ⟨C, hC, β, hβ, hP⟩ := ih (fun k hk => hsub k (Nat.le_succ_of_le hk))
      (fun k hk => hnext k (Nat.lt_succ_of_lt hk))
    obtain ⟨C1, hC1, β1, hβ1, h1⟩ := patch_multi (A := A (K + 1)) (B := B (K + 1))
      (a := a (K + 1)) (b := b (K + 1))
      (fun i => (hsub (K + 1) le_rfl i).1) (fun i => (hsub (K + 1) le_rfl i).2.1)
      (fun i => (hsub (K + 1) le_rfl i).2.2) hρ
    refine ⟨C1 * C ^ β1, mul_pos hC1 (Real.rpow_pos_of_pos hC _), β * β1, mul_pos hβ hβ1,
      fun f ε hε hf hsmall x hx => ?_⟩
    have hprev := hP f ε hε (fun k hk => hf k (Nat.le_succ_of_le hk)) hsmall
    have hmid : ∀ y ∈ rbox (a (K + 1)) (b (K + 1)), ‖f (cpx y)‖ ≤ C * ε ^ β := by
      intro y hy
      refine hprev y fun i => ⟨?_, ?_⟩
      · exact (hnext K (Nat.lt_succ_self K) i).1.trans (hy i).1
      · exact (hy i).2.trans (hnext K (Nat.lt_succ_self K) i).2
    obtain ⟨hd, hb⟩ := hf (K + 1) le_rfl
    have hε' : 0 ≤ C * ε ^ β := mul_nonneg hC.le (Real.rpow_nonneg hε _)
    have h := h1 f (C * ε ^ β) hε' hd hb hmid x hx
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hε _), ← Real.rpow_mul hε] at h
    calc ‖f (cpx x)‖ ≤ C1 * (C ^ β1 * ε ^ (β * β1)) := h
      _ = C1 * C ^ β1 * ε ^ (β * β1) := by ring

/-- End of lem:sign: a continuous, everywhere positive function on a compact set has a positive lower bound. -/
theorem uniform_pos {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    (hne : S.Nonempty) {b : X → ℝ} (hb : ContinuousOn b S) (hpos : ∀ x ∈ S, 0 < b x) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ x ∈ S, c0 ≤ b x := by
  obtain ⟨x0, hx0, hmin⟩ := hS.exists_isMinOn hne hb
  exact ⟨b x0, hpos x0 hx0, fun x hx => hmin hx⟩

end PaperVerify.IM8

#print axioms PaperVerify.IM8.chain_propagate
#print axioms PaperVerify.IM8.uniform_pos
