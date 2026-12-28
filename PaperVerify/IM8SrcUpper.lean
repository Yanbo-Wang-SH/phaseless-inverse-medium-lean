import PaperVerify.IM8SmpProd
import PaperVerify.IM8SmpLower

/-!
# The upper bound in cor:sources

If `U` contains an open patch, then `R_t^{src}(𝔰,ε) ≤ C_t max{L^{-a}, 𝔰^{-a/2}}`, and the same holds with
receivers in place of sources. Proof: take the product list of th:sample with `p = ⌊𝔰^{1/2}⌋`.

**`Setup.sources_upper`**: `V ⊆ Γ²∖Δ` is open with positive measure (the open patch in `U`); for all `𝔰 ≥ 1` and
`0 ≤ ε ≤ e^{-1}` there is a list of pairs in `V` with at most `𝔰` distinct sources and at most `𝔰` distinct
receivers, for which the error of both data maps is `≤ C max{𝔰^{-a/2}, L_ε^{-a}}`.
-/

open MeasureTheory Metric Set Filter
open scoped Real Topology ENNReal

namespace PaperVerify.IM8

namespace Setup
variable {S : Setup} {σ : Measure S.Γ}

theorem sources_upper (X : S.ExtR) (hσ : SurfDens σ) {V : Set (S.Γ × S.Γ)} (hV : IsOpen V)
    (hVX : V ⊆ OffDiag S.Γ) (hVpos : 0 < (σ.prod σ) V) (hne : S.KP.Nonempty) {t : ℝ} (ht : 0 ≤ t)
    (hts : t < S.s) :
    ∃ C : ℝ, 0 < C ∧ ∀ 𝔰 : ℕ, 1 ≤ 𝔰 → ∀ ε : ℝ, 0 ≤ ε → ε ≤ Real.exp (-1) →
      ∃ (m : ℕ) (z : Fin m → S.Γ × S.Γ), (∀ i, z i ∈ V) ∧
        (Finset.univ.image fun i => (z i).2).card ≤ 𝔰 ∧ (Finset.univ.image fun i => (z i).1).card ≤ 𝔰 ∧
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dMZ z) 0) (Real.sqrt m * ε) ≤
          ENNReal.ofReal (C * max ((𝔰 : ℝ) ^ (-(S.s - t) / 2)) (Real.log (1 / ε) ^ (-(S.s - t)))) ∧
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dCZ z) 0) (Real.sqrt m * ε) ≤
          ENNReal.ofReal (C * max ((𝔰 : ℝ) ^ (-(S.s - t) / 2)) (Real.log (1 / ε) ^ (-(S.s - t)))) := by
  classical
  obtain ⟨C, hC, hprod⟩ := smp_prod X hσ hV hVX hVpos hne ht hts
  set a := S.s - t
  have ha : 0 < a := by simp only [a]; linarith
  refine ⟨C * 2 ^ a, by positivity, fun 𝔰 h𝔰 ε hε hε1 => ?_⟩
  have h𝔰r : (1 : ℝ) ≤ 𝔰 := by exact_mod_cast h𝔰
  set y := Real.sqrt 𝔰
  have hy1 : 1 ≤ y := by simp only [y]; rw [Real.one_le_sqrt]; exact h𝔰r
  set n := ⌊y⌋₊
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hy1)
  have hny : (n : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hny2 : y / 2 ≤ n := by
    have h1 := Nat.lt_floor_add_one y
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have hn2 : n * n ≤ 𝔰 := by
    have h1 : (n : ℝ) * n ≤ 𝔰 := by
      have := mul_le_mul hny hny (Nat.cast_nonneg _) (by linarith)
      simp only [y] at this; rwa [Real.mul_self_sqrt (by linarith)] at this
    exact_mod_cast h1
  obtain ⟨s, r, hs, hr, hsr, hrisk⟩ := hprod n hn1
  set m := n ^ 4
  have hcard : Fintype.card ((Fin n × Fin n) × (Fin n × Fin n)) = m := by
    simp [Fintype.card_prod, m]; ring
  let e : Fin m ≃ (Fin n × Fin n) × (Fin n × Fin n) := (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨h1, h2⟩ := hrisk m rfl e ε hε hε1
  set z : Fin m → S.Γ × S.Γ := fun i => (s (e i).1, r (e i).2)
  -- the rate
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hm : (m : ℝ) ^ (-a / 4) ≤ 2 ^ a * (𝔰 : ℝ) ^ (-a / 2) := by
    have e1 : (m : ℝ) ^ (-a / 4) = (n : ℝ) ^ (-a) := by
      simp only [m]; push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; ring_nf
    have e2 : (𝔰 : ℝ) ^ (-a / 2) = y ^ (-a) := by
      simp only [y]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; ring_nf
    rw [e1, e2]
    have e3 : (y / 2) ^ (-a) = 2 ^ a * y ^ (-a) := by
      rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul]; ring
    rw [← e3]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hny2 (by linarith)
  have hL0 : 0 ≤ Real.log (1 / ε) ^ (-a) := by
    rcases hε.eq_or_lt with e0 | e0
    · rw [← e0, div_zero, Real.log_zero, Real.zero_rpow (by linarith)]
    · refine Real.rpow_nonneg ?_ _
      rw [one_div, Real.log_inv, neg_nonneg]
      exact Real.log_nonpos e0.le (hε1.trans (Real.exp_le_one_iff.mpr (by norm_num)))
  have hmax : C * max ((m : ℝ) ^ (-a / 4)) (Real.log (1 / ε) ^ (-a)) ≤
      C * 2 ^ a * max ((𝔰 : ℝ) ^ (-a / 2)) (Real.log (1 / ε) ^ (-a)) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    have h2a : 1 ≤ (2 : ℝ) ^ a := Real.one_le_rpow (by norm_num) ha.le
    refine max_le (hm.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))) ?_
    calc Real.log (1 / ε) ^ (-a) ≤ 1 * max ((𝔰 : ℝ) ^ (-a / 2)) (Real.log (1 / ε) ^ (-a)) := by
          rw [one_mul]; exact le_max_right _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right h2a (le_max_of_le_right hL0)
  have hle := ENNReal.ofReal_le_ofReal hmax
  refine ⟨m, z, fun i => hsr _ _, ?_, ?_, h1.trans hle, h2.trans hle⟩
  · calc (Finset.univ.image fun i => (z i).2).card ≤ (Finset.univ.image r).card := by
          refine Finset.card_le_card fun x hx => ?_
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_image.mpr ⟨(e i).2, Finset.mem_univ _, rfl⟩
      _ ≤ Fintype.card (Fin n × Fin n) := Finset.card_image_le.trans (by simp)
      _ ≤ 𝔰 := by simp; exact hn2
  · calc (Finset.univ.image fun i => (z i).1).card ≤ (Finset.univ.image s).card := by
          refine Finset.card_le_card fun x hx => ?_
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_image.mpr ⟨(e i).1, Finset.mem_univ _, rfl⟩
      _ ≤ Fintype.card (Fin n × Fin n) := Finset.card_image_le.trans (by simp)
      _ ≤ 𝔰 := by simp; exact hn2

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.sources_upper
