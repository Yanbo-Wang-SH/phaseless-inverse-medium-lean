import PaperVerify.IM8StData
import PaperVerify.IM8TrMain

/-!
# steerlem, Steps 3 and 4: the hypotheses of lem:trace

* `row_abs`: the smaller of `4·16n⁴Ω_l e^{C₀LL}e^{135lδ/R}` and `e^{135lδ/R}` is `≤ e^{C₁(1+l₀+log n)}`;
* `rot`: the orthogonal matrix `Q` assembled from orthonormal bases of `𝓑 = ran B` and `𝓑ᗮ`;
* **`trace_hyp`**: the family `[U₀O, Θ₀ | U₀O^⊥]` satisfies `TraceHyp`.
-/

open MeasureTheory Metric Set Matrix
open PaperVerify.IM3 PaperVerify.PDE

namespace PaperVerify.IM8

theorem xlogx_bd (c : ℝ) (hc : 0 ≤ c) {x : ℝ} (hx : 1 ≤ x) : c * x - 1 / 2 * (x * Real.log x) ≤ c * Real.exp (2 * c) := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  by_cases h : Real.log x ≤ 2 * c
  · have h1 : x ≤ Real.exp (2 * c) := by rwa [← Real.log_le_iff_le_exp (by linarith)]
    have h2 : 0 ≤ x * Real.log x := by positivity
    have h3 : c * x ≤ c * Real.exp (2 * c) := by gcongr
    linarith
  · push_neg at h
    have h1 : 2 * c * x ≤ Real.log x * x := by gcongr
    have h2 : 0 ≤ c * Real.exp (2 * c) := by positivity
    linarith

theorem row_abs {c C₀ e : ℝ} (hc : 0 ≤ c) (hC₀ : 1 ≤ C₀) (he : 0 ≤ e) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (n l0 l : ℕ), 2 ≤ n → ∀ ρ Ω : ℝ, 0 ≤ ρ → ρ ≤ 1 →
    Ω ≤ Real.exp (-2 * l * Real.log (l + 1) + c * (l + 1)) → ρ ≤ 64 * (n : ℝ) ^ 4 * Ω * Real.exp (C₀ * LL n l0) →
    ρ * Real.exp (e * l) ≤ Real.exp (C₁ * (1 + l0 + Real.log n)) := by
  obtain ⟨c', hc'⟩ : ∃ c', c' = c + e := ⟨_, rfl⟩
  have hc'0 : 0 ≤ c' := by rw [hc']; positivity
  obtain ⟨X, hX⟩ : ∃ X, X = c' * Real.exp (2 * c') := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  refine ⟨X + 9 + C₀ + 4 * e * C₀, by positivity, fun n l0 l hn ρ Ω hρ0 hρ1 hΩ hρ => ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl0 : (0 : ℝ) ≤ l0 := l0.cast_nonneg
  have hl : (0 : ℝ) ≤ l := l.cast_nonneg
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Real.log n := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; exact Real.log_nonneg (by linarith)
  rw [← hΛ]
  by_cases hA : (l : ℝ) + 1 ≤ 2 * C₀ * (l0 + 2)
  · calc ρ * Real.exp (e * l) ≤ 1 * Real.exp (e * l) := by gcongr
      _ = Real.exp (e * l) := one_mul _
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have h1 : e * l ≤ e * (2 * C₀ * (l0 + 2)) := by gcongr; linarith
          have h2 : e * (2 * C₀ * (l0 + 2)) ≤ 4 * e * C₀ * (1 + l0 + Λ) := by
            have : 0 ≤ e * C₀ := by positivity
            have a1 : e * (2 * C₀ * ((l0 : ℝ) + 2)) = e * C₀ * (2 * l0 + 4) := by ring
            have a2 : 4 * e * C₀ * (1 + l0 + Λ) = e * C₀ * (4 + 4 * l0 + 4 * Λ) := by ring
            rw [a1, a2]; nlinarith
          have h3 : 0 ≤ (X + 9 + C₀) * (1 + l0 + Λ) := by positivity
          linarith
  · push_neg at hA
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (l : ℝ) + 1 := ⟨_, rfl⟩
    have hy1 : 2 * C₀ * (l0 + 2) < y := by rw [hy]; exact hA
    have hC2 : (l0 : ℝ) + 2 ≤ C₀ * (l0 + 2) := le_mul_of_one_le_left (by positivity) hC₀
    have hy4 : 4 ≤ y := by linarith
    have hly : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    have h64 : (64 : ℝ) * (n : ℝ) ^ 4 ≤ Real.exp (5 + 4 * Λ) := by
      rw [Real.exp_add]
      have a1 : Real.exp (4 * Λ) = (n : ℝ) ^ 4 := by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, hΛ, Real.exp_log hn0]
      have a2 : (64 : ℝ) ≤ Real.exp 5 := by
        have : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]; have := Real.exp_one_gt_d9
        calc (64 : ℝ) ≤ 2.7 ^ 5 := by norm_num
          _ ≤ Real.exp 1 ^ 5 := by gcongr; linarith
      rw [a1]; gcongr
    have hΩ' : Ω ≤ Real.exp (-2 * l * Real.log y + c * y) := by rw [hy]; exact hΩ
    rcases le_or_gt 0 Ω with hΩ0 | hΩ0
    swap
    · have h0 : ρ ≤ 0 := hρ.trans (by
        have h64 : (0 : ℝ) ≤ 64 * (n : ℝ) ^ 4 := by positivity
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h64 hΩ0.le) (Real.exp_pos _).le)
      rw [le_antisymm h0 hρ0, zero_mul]; exact (Real.exp_pos _).le
    calc ρ * Real.exp (e * l) ≤ 64 * (n : ℝ) ^ 4 * Ω * Real.exp (C₀ * LL n l0) * Real.exp (e * l) := by gcongr
      _ ≤ Real.exp (5 + 4 * Λ) * Real.exp (-2 * l * Real.log y + c * y) * Real.exp (C₀ * LL n l0) * Real.exp (e * l) := by
          gcongr <;> first | assumption | positivity | linarith
      _ = Real.exp (5 + 4 * Λ + (-2 * l * Real.log y + c * y) + C₀ * LL n l0 + e * l) := by simp only [Real.exp_add]
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have b1 : C₀ * LL n l0 ≤ 1 / 2 * (y * Real.log y) + C₀ * Λ := by
            have h1 : Real.log ((l0 : ℝ) + 2) ≤ Real.log y := Real.log_le_log (by linarith) (by linarith)
            have h2 : 0 ≤ Real.log ((l0 : ℝ) + 2) := Real.log_nonneg (by linarith)
            have h3 : C₀ * (((l0 : ℝ) + 1) * Real.log ((l0 : ℝ) + 2)) ≤ 1 / 2 * y * Real.log y := by
              calc _ = (C₀ * ((l0 : ℝ) + 1)) * Real.log ((l0 : ℝ) + 2) := by ring
                _ ≤ (1 / 2 * y) * Real.log y := mul_le_mul (by nlinarith) h1 h2 (by linarith)
                _ = 1 / 2 * y * Real.log y := by ring
            rw [LL, mul_add, ← hΛ]; linarith
          have b2 : y * Real.log y ≤ 2 * l * Real.log y := by
            have : y ≤ 2 * l := by linarith
            gcongr
          have b3 := xlogx_bd c' hc'0 (x := y) (by linarith)
          rw [← hX] at b3
          have b4 : c * y + e * l ≤ c' * y := by rw [hc', add_mul]; have : e * l ≤ e * y := by gcongr; linarith
                                                 linarith
          have b5 : 0 ≤ 4 * e * C₀ * (1 + l0 + Λ) := by positivity
          have b6 : 0 ≤ X * (l0 + Λ) := by positivity
          have b7 : 0 ≤ C₀ * (1 + l0) := by positivity
          have e1 : (X + 9 + C₀ + 4 * e * C₀) * (1 + l0 + Λ) = X + X * (l0 + Λ) + 9 * (1 + l0 + Λ) + (C₀ * Λ + C₀ * (1 + l0)) + 4 * e * C₀ * (1 + l0 + Λ) := by ring
          rw [e1]; linarith

theorem card_eq_ite {J : Type} [Fintype J] [DecidableEq J] (j j' : J) :
    (Finset.univ.filter (fun x => j' = x ∧ j = x)).card = if j = j' then 1 else 0 := by
  by_cases h : j = j'
  · subst h; simp [Finset.filter_eq]
  · rw [if_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x - ⟨h1, h2⟩; exact h (h2.trans h1.symm)

/-- The orthogonal matrix assembled from bases of a subspace and of its orthogonal complement. -/
theorem rot {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J] (V : Submodule ℝ (EuclideanSpace ℝ ι)) :
    ∃ (f g : ℕ) (Q : Matrix (ι ⊕ J) ((Fin f ⊕ J) ⊕ Fin g) ℝ), f + g = Fintype.card ι ∧ Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
      (∀ i, ∃ o ∈ V, ‖o‖ = 1 ∧ (∀ a, Q (Sum.inl a) (Sum.inl (Sum.inl i)) = o a) ∧ ∀ j, Q (Sum.inr j) (Sum.inl (Sum.inl i)) = 0) ∧
      (∀ j, (∀ a, Q (Sum.inl a) (Sum.inl (Sum.inr j)) = 0) ∧ ∀ j', Q (Sum.inr j') (Sum.inl (Sum.inr j)) = if j' = j then 1 else 0) ∧
      ∀ i, ∃ o ∈ Vᗮ, ‖o‖ = 1 ∧ (∀ a, Q (Sum.inl a) (Sum.inr i) = o a) ∧ ∀ j, Q (Sum.inr j) (Sum.inr i) = 0 := by
  obtain ⟨u, hu⟩ : ∃ u, u = stdOrthonormalBasis ℝ V := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = stdOrthonormalBasis ℝ Vᗮ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (ι ⊕ J) ((Fin (Module.finrank ℝ V) ⊕ J) ⊕ Fin (Module.finrank ℝ Vᗮ)) ℝ,
    Q = Matrix.of fun x y => Sum.elim (fun a => Sum.elim (Sum.elim (fun i => (u i).1 a) fun _ => 0) (fun i => (w i).1 a) y)
      (fun j' => Sum.elim (Sum.elim (fun _ => 0) fun j => if j' = j then 1 else 0) (fun _ => 0) y) x := ⟨_, rfl⟩
  have dotE : ∀ x y : EuclideanSpace ℝ ι, ∑ a, x a * y a = inner ℝ x y := fun x y => by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun a _ => by simp [mul_comm]
  have huu : ∀ i j, inner ℝ (u i).1 (u j).1 = if i = j then (1 : ℝ) else 0 := fun i j => by
    have := orthonormal_iff_ite.mp u.orthonormal i j; rwa [Submodule.coe_inner] at this
  have hww : ∀ i j, inner ℝ (w i).1 (w j).1 = if i = j then (1 : ℝ) else 0 := fun i j => by
    have := orthonormal_iff_ite.mp w.orthonormal i j; rwa [Submodule.coe_inner] at this
  have huw : ∀ i j, inner ℝ (u i).1 (w j).1 = (0 : ℝ) := fun i j => (w j).2 _ (u i).2
  have hwu : ∀ i j, inner ℝ (w j).1 (u i).1 = (0 : ℝ) := fun i j => by rw [real_inner_comm]; exact huw i j
  have h1 : Qᵀ * Q = 1 := by
    ext x y
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [transpose_apply, hQ, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    rcases x with (i | j) | i <;> rcases y with (i' | j') | i' <;>
      simp [dotE, huu, hww, huw, hwu, Matrix.one_apply, ← ite_and, eq_comm, card_eq_ite, Nat.cast_ite]
  have hfr := V.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace] at hfr
  refine ⟨_, _, Q, hfr, h1, ?_, fun i => ⟨(u i).1, (u i).2, ?_, fun a => by rw [hQ]; rfl, fun j => by rw [hQ]; rfl⟩, fun j => ⟨fun a => by rw [hQ]; rfl, fun j' => by rw [hQ]; rfl⟩,
    fun i => ⟨(w i).1, (w i).2, ?_, fun a => by rw [hQ]; rfl, fun j => by rw [hQ]; rfl⟩⟩
  · exact (Matrix.mul_eq_one_comm_of_card_eq _ _ ℝ (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)).mp h1
  · have := huu i i; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this
  · have := hww i i; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this

/-- The tubular domain obtained from `HExt`. -/
theorem HExt.tube {R δ M : ℝ} {f : E3 → ℂ} {F : (Fin 3 → ℂ) → ℂ} (h : HExt (Sc R) δ 0 M f F) {ρ : ℝ} (h1 : R / 2 ≤ ρ) (h2 : ρ ≤ R) :
    Tube F ρ δ M := by
  rintro z ⟨x, hx, hz⟩
  have hxS : x ∈ Sc R := ⟨by rw [hx]; exact h1, by rw [hx]; exact h2⟩
  have hz' : ‖z - embC x‖ < δ := hz
  have hm : z ∈ Eeta (Sc R) δ := by
    simp only [Eeta, mem_iUnion, mem_ball, dist_eq_norm]; exact ⟨x, hxS, hz'⟩
  refine ⟨(h.df z hm).differentiableAt ((Eeta_open _ _).mem_nhds hm), ?_⟩
  have := h.bd δ le_rfl x hxS z hz'
  rwa [zero_mul, Real.exp_zero, mul_one] at this

namespace FM
variable {F : FM} {n l0 : ℕ} {K Kb : XR F.R →L[ℂ] XR F.R}

/-- `ran B`. -/
noncomputable def ranB (K Kb : XR F.R →L[ℂ] XR F.R) : Submodule ℝ (EuclideanSpace ℝ (WI n)) :=
  LinearMap.range (Matrix.toEuclideanLin (BB (n := n) (l0 := l0) K Kb))

/-- Row bound for unit vectors in `ran B`. -/
theorem ranB_row (hn : 1 ≤ n) (hK : F.CG * ‖K‖ ≤ 1 / 2) (hKb : F.CG * ‖Kb‖ ≤ 1 / 2) {σ : ℝ} (hσ : 0 < σ)
    (hlo : ∀ h : JJ n l0 → ℝ, σ * nm h ≤ nm (BB (n := n) K Kb *ᵥ h)) {o : EuclideanSpace ℝ (WI n)} (ho : o ∈ ranB (l0 := l0) K Kb) (ho1 : ‖o‖ = 1) (a : WI n) :
    |o a| ≤ 1 ∧ |o a| ≤ 64 * (n : ℝ) ^ 4 * F.Om a.1 * σ⁻¹ := by
  refine ⟨by have := PiLp.norm_apply_le o a; rw [ho1] at this; exact this, ?_⟩
  obtain ⟨h, rfl⟩ := ho
  obtain ⟨g, hg⟩ : ∃ g : JJ n l0 → ℝ, g = WithLp.ofLp h := ⟨_, rfl⟩
  have e : ∀ a, (Matrix.toEuclideanLin (BB (n := n) (l0 := l0) K Kb) h) a = (BB (n := n) K Kb *ᵥ g) a := fun a => by rw [hg]; rfl
  have h1 : nm (BB (n := n) K Kb *ᵥ g) = 1 := by rw [← ho1, hg]; rfl
  have h2 := hlo g
  rw [h1] at h2
  have h3 : nm g ≤ σ⁻¹ := by rw [← one_div, le_div_iff₀ hσ]; linarith
  rw [e]
  refine (dot_le _ g).trans ?_
  have hO := (F.Om_pos (a.1 : ℕ)).le
  have h4 : nm (fun j => BB (n := n) (l0 := l0) K Kb a j) ≤ 16 * (n : ℝ) ^ 4 * (4 * F.Om a.1) := by
    refine (nm_le_of_abs (by positivity) fun j => B_up hK hKb a j).trans ?_
    have : (Fintype.card (JJ n l0) : ℝ) ≤ 16 * (n : ℝ) ^ 4 := le_trans (by exact_mod_cast Fintype.card_subtype_le _) (card_WI hn)
    gcongr
  calc _ ≤ (16 * (n : ℝ) ^ 4 * (4 * F.Om a.1)) * σ⁻¹ := mul_le_mul h4 h3 (nm_nonneg _) (by positivity)
    _ = _ := by ring

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.row_abs
#print axioms PaperVerify.IM8.rot
#print axioms PaperVerify.IM8.FM.ranB_row
