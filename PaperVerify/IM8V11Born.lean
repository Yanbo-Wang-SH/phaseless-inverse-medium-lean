import PaperVerify.IM8BnCor
import PaperVerify.IM8PmFinal

/-!
# The nonlinear part and the ratio in cor:born

`ε = e^{-L}`.
* `cor_born_nonlin`: there are `A₁, C` such that for `A ≥ A₁` there are `c_A, L_A` with the following for `L ≥ L_A`:
  some list of at most `CL⁴` distinct point pairs in `U` gives `ℜ_t ≤ AL^{-(s-t)}` for both nonlinear data maps;
  any list (repeated pairs allowed) that reaches `AL^{-(s-t)}` for one of the data maps has
  `m ≥ c_A L⁴/(log L)⁸`. This follows from `th_rate` and does not use Borsuk–Ulam.
* `cor_born_ratio`: at the same accuracy, the ratio of the number of points needed in the nonlinear problem to that
  in the linearized problem is `≥ c'_A L/(log L)⁸` (the linearized part uses `cor_born_lin`, whose lower bound
  uses Borsuk–Ulam).
-/

open MeasureTheory Metric Set Filter
open scoped Real Topology ENNReal

namespace PaperVerify.IM8

namespace Setup
variable {S : Setup} {σ : Measure S.Γ}

/-- **cor:born, nonlinear part**. -/
theorem cor_born_nonlin (X : S.ExtR) (hσ : SurfDens σ) {U : Set (S.Γ × S.Γ)} (hU : MeasurableSet U)
    (hUX : U ⊆ OffDiag S.Γ) (hUpos : 0 < (σ.prod σ) U) (h0 : (0 : E3) ∈ interior S.K) {n : ℕ} (hn : S.s = n)
    (hM : 0 < S.M) {t : ℝ} (ht : 0 ≤ t) (hts : t < S.s) :
    ∃ A1 C : ℝ, 0 < A1 ∧ 0 < C ∧ ∀ A : ℝ, A1 ≤ A → ∃ cA LA : ℝ, 0 < cA ∧ ∀ L : ℝ, LA ≤ L →
      (∃ m : ℕ, (m : ℝ) ≤ C * L ^ 4 ∧ ∃ z : Fin m → S.Γ × S.Γ, Function.Injective z ∧ (∀ i, z i ∈ U) ∧
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dMZ z) 0) (Real.sqrt m * Real.exp (-L)) ≤
          ENNReal.ofReal (A * L ^ (-(S.s - t))) ∧
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dCZ z) 0) (Real.sqrt m * Real.exp (-L)) ≤
          ENNReal.ofReal (A * L ^ (-(S.s - t)))) ∧
      ∀ (m : ℕ) (z : Fin m → S.Γ × S.Γ),
        (minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dMZ z) 0) (Real.sqrt m * Real.exp (-L)) ≤
            ENNReal.ofReal (A * L ^ (-(S.s - t))) ∨
          minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dCZ z) 0) (Real.sqrt m * Real.exp (-L)) ≤
            ENNReal.ofReal (A * L ^ (-(S.s - t)))) →
        cA * L ^ 4 / Real.log L ^ 8 ≤ m := by
  obtain ⟨hnec, A₀, C, hA₀, hC, hsuf, -⟩ := th_rate X hσ hU hUX hUpos h0 hn hM ht hts
  refine ⟨A₀, C, hA₀, hC, fun A hA => ?_⟩
  obtain ⟨c, L₀, hc, H⟩ := hnec A (hA₀.trans_le hA)
  refine ⟨c, max L₀ 1, hc, fun L hL => ⟨?_, fun m z h => ?_⟩⟩
  · have hL1 : (1 : ℝ) ≤ L := (le_max_right _ _).trans hL
    obtain ⟨m, hm, z, z1, z2, r1, r2⟩ := hsuf L hL1
    have hmono : ENNReal.ofReal (A₀ * L ^ (-(S.s - t))) ≤ ENNReal.ofReal (A * L ^ (-(S.s - t))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg (by linarith) _))
    exact ⟨m, hm, z, z1, z2, r1.trans hmono, r2.trans hmono⟩
  · have hL0 : L₀ ≤ L := (le_max_left _ _).trans hL
    rcases h with h | h
    · exact (H L hL0 m z).1 h
    · exact (H L hL0 m z).2 h

/-- **cor:born, ratio**: for `L ≥ L_A` some list of `≤ 2L³` points for the linearized data (distinct points in `U`)
reaches the accuracy `AL^{-(s-t)}`, and any nonlinear list reaching the same accuracy is at least
`c'_A L/(log L)⁸` times as long. -/
theorem cor_born_ratio (hBU : BorsukUlam) (X : S.ExtR) (hσ : SurfDens σ) {U : Set (S.Γ × S.Γ)} (hU : MeasurableSet U)
    (hUX : U ⊆ OffDiag S.Γ) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hUμ : ENNReal.ofReal μ₀ ≤ (σ.prod σ) U)
    (h0 : (0 : E3) ∈ interior S.K) {n : ℕ} (hn : S.s = n) (hM : 0 < S.M) {t : ℝ} (ht : 0 ≤ t) (hts : t < S.s) :
    ∃ A1 : ℝ, 0 < A1 ∧ ∀ A : ℝ, A1 ≤ A → ∃ c' LA : ℝ, 0 < c' ∧ ∀ L : ℝ, LA ≤ L →
      ∃ m' : ℕ, 1 ≤ m' ∧ ∃ z' : Fin m' → S.Γ × S.Γ, Function.Injective z' ∧ (∀ i, z' i ∈ U) ∧
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (bwZ z') 0) (Real.sqrt m' * Real.exp (-L)) ≤
          ENNReal.ofReal (A * L ^ (-(S.s - t))) ∧
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (bmZ z') 0) (Real.sqrt m' * Real.exp (-L)) ≤
          ENNReal.ofReal (A * L ^ (-(S.s - t))) ∧
        ∀ (m : ℕ) (z : Fin m → S.Γ × S.Γ),
          (minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dMZ z) 0) (Real.sqrt m * Real.exp (-L)) ≤
              ENNReal.ofReal (A * L ^ (-(S.s - t))) ∨
            minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dCZ z) 0) (Real.sqrt m * Real.exp (-L)) ≤
              ENNReal.ofReal (A * L ^ (-(S.s - t)))) →
          c' * (L / Real.log L ^ 8) * m' ≤ m := by
  have hUpos : 0 < (σ.prod σ) U := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hμ₀) hUμ
  have hne : S.KP.Nonempty := by
    obtain ⟨qp, _, h1, _⟩ := examples_KP h0 hn hM
    exact ⟨qp 0, (h1 0).1⟩
  obtain ⟨B1, hB1, HL⟩ := cor_born_lin hBU X hσ hμ₀ hne h0 hn hM ht hts
  obtain ⟨A2, C, hA2, hC, HN⟩ := cor_born_nonlin X hσ hU hUX hUpos h0 hn hM ht hts
  refine ⟨max B1 A2, lt_max_of_lt_left hB1, fun A hA => ?_⟩
  obtain ⟨cL, hcL, HLA⟩ := HL A ((le_max_left _ _).trans hA)
  obtain ⟨cN, LN, hcN, HNA⟩ := HN A ((le_max_right _ _).trans hA)
  refine ⟨cN / 2, max LN 1, by positivity, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨m', hm', hm'2, z', z1, z2, r1, r2⟩ := (HLA L hL1).1 U hU hUX hUμ
  refine ⟨m', hm', z', z1, z2, r1, r2, fun m z h => ?_⟩
  have h1 := (HNA L ((le_max_left _ _).trans hL)).2 m z h
  have hL0 : 0 < L := by linarith
  calc cN / 2 * (L / Real.log L ^ 8) * m' ≤ cN / 2 * (L / Real.log L ^ 8) * (2 * L ^ 3) := by gcongr
    _ = cN * L ^ 4 / Real.log L ^ 8 := by ring
    _ ≤ m := h1

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.cor_born_nonlin
#print axioms PaperVerify.IM8.Setup.cor_born_ratio
