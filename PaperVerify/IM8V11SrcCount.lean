import PaperVerify.IM8V11SrcLow

/-!
# cor:sources: the number of positions needed

In the paper: for fixed `A > 0` and large `L`, the accuracy `AL^{-a}` requires at least
`(c_t/A)^{2/a} L²/(log L)⁴` distinct positions at each end.

**`sources_count`**: `c` is the constant of `sources_lower`. For each `A > 0` there is `L₁` such that for `L ≥ L₁`
any list with risk `≤ A L^{-a}` has at least `(c/A)^{2/a} L²/(log L)⁴` distinct sources and at least as many
distinct receivers.
-/

open MeasureTheory Metric Set Filter Topology
open scoped Real ENNReal

namespace PaperVerify.IM8
namespace Setup

/-- Numerical core. -/
theorem count_core {c A a L b : ℝ} {𝔰 : ℕ} (hc : 0 < c) (hA : 0 < A) (ha : 0 < a) (hL : 3 ≤ L)
    (hb : b = (c / A) ^ (1 / a)) (hlog : Real.log L ^ 3 < b * L)
    (h : c * (max (Real.sqrt 𝔰) (Real.log L) * Real.log L ^ 2) ^ (-a) ≤ A * L ^ (-a)) :
    Real.log L < Real.sqrt 𝔰 ∧ (b * L / Real.log L ^ 2) ^ 2 ≤ 𝔰 := by
  have hL0 : 0 < L := by linarith
  have hlL : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]; have := Real.exp_one_lt_d9; linarith
  have hb0 : 0 < b := by rw [hb]; positivity
  set M := max (Real.sqrt 𝔰) (Real.log L) with hM
  have hM1 : Real.log L ≤ M := le_max_right _ _
  have hX : 0 < M * Real.log L ^ 2 := by positivity
  -- `bL ≤ M log²L`
  have h1 : (M * Real.log L ^ 2) ^ (-a) ≤ (b * L) ^ (-a) := by
    have e : (b * L) ^ (-a) = A / c * L ^ (-a) := by
      rw [Real.mul_rpow hb0.le hL0.le, hb, ← Real.rpow_mul (by positivity), show 1 / a * -a = -1 by field_simp,
        Real.rpow_neg_one, inv_div]
    rw [e, div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]; exact h
  have h2 : b * L ≤ M * Real.log L ^ 2 := (Real.rpow_le_rpow_iff_of_neg hX (by positivity) (by linarith)).mp h1
  have h3 : Real.log L < Real.sqrt 𝔰 := by
    by_contra hh
    push_neg at hh
    have : M = Real.log L := max_eq_right hh
    rw [this] at h2
    have : Real.log L * Real.log L ^ 2 = Real.log L ^ 3 := by ring
    linarith
  have hMs : M = Real.sqrt 𝔰 := max_eq_left h3.le
  rw [hMs] at h2
  refine ⟨h3, ?_⟩
  have hl2 : 0 < Real.log L ^ 2 := by positivity
  have h4 : b * L / Real.log L ^ 2 ≤ Real.sqrt 𝔰 := by rw [div_le_iff₀ hl2]; exact h2
  calc (b * L / Real.log L ^ 2) ^ 2 ≤ Real.sqrt 𝔰 ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    _ = 𝔰 := Real.sq_sqrt (Nat.cast_nonneg _)

theorem count_form {c A a L : ℝ} (hc : 0 < c) (hA : 0 < A) (hL : 1 < L) :
    ((c / A) ^ (1 / a) * L / Real.log L ^ 2) ^ 2 = (c / A) ^ (2 / a) * L ^ 2 / Real.log L ^ 4 := by
  have e : ((c / A) ^ (1 / a)) ^ ((2 : ℕ) : ℝ) = (c / A) ^ (2 / a) := by
    rw [← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  rw [div_pow, mul_pow, ← Real.rpow_natCast ((c / A) ^ (1 / a)) 2, e, ← pow_mul]

set_option maxHeartbeats 1000000 in
/-- **The number of positions needed**. -/
theorem sources_count (S : Setup) (h0 : (0 : E3) ∈ interior S.K) {σ : ℕ} (hσ : S.s = σ) (hM : 0 < S.M) {t : ℝ} (ht0 : 0 ≤ t)
    (hts : t < S.s) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 < A → ∃ L₁ : ℝ, ∀ L ≥ L₁, ∀ (m : ℕ) (z : Fin m → S.Γ × S.Γ),
      ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (dat : S.KK → Y), (∀ q1 q2, ‖dat q1 - dat q2‖ ≤ ‖dCZ z q1 - dCZ z q2‖) →
      minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) dat 0) (Real.sqrt m * Real.exp (-L)) ≤
        ENNReal.ofReal (A * L ^ (-(S.s - t))) →
      (c / A) ^ (2 / (S.s - t)) * L ^ 2 / Real.log L ^ 4 ≤ ((Finset.univ.image fun i => (z i).2).card : ℝ) ∧
      (c / A) ^ (2 / (S.s - t)) * L ^ 2 / Real.log L ^ 4 ≤ ((Finset.univ.image fun i => (z i).1).card : ℝ) := by
  classical
  obtain ⟨c, L₀, hc, H⟩ := sources_lower S h0 hσ hM ht0 hts
  obtain ⟨a, ha⟩ : ∃ a, a = S.s - t := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; linarith
  rw [← ha] at H ⊢
  refine ⟨c, hc, fun A hA => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (c / A) ^ (1 / a) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have hlo := (Real.isLittleO_pow_log_id_atTop (n := 3)).bound (half_pos hb0)
  obtain ⟨L₂, hL₂⟩ := Filter.eventually_atTop.mp hlo
  refine ⟨max (max L₀ 3) L₂, fun L hL m z Y _ _ dat hdat hR => ?_⟩
  have l0 : L₀ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have l3 : 3 ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have l2 : L₂ ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hlL : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]; have := Real.exp_one_lt_d9; linarith
  have hlog : Real.log L ^ 3 < b * L := by
    have h := hL₂ L l2
    simp only [id] at h
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hL0.le] at h
    nlinarith
  have hform := count_form (a := a) hc hA (by linarith : (1 : ℝ) < L)
  rw [← hb] at hform
  -- for the given count `N` and the corresponding disjunct
  have key : ∀ N : ℕ, (∀ 𝔰 : ℕ, 1 ≤ 𝔰 → N ≤ 𝔰 →
      ENNReal.ofReal (c * max (L ^ (-a)) ((max (Real.sqrt 𝔰) (Real.log L) * Real.log L ^ 2) ^ (-a))) ≤
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) dat 0) (Real.sqrt m * Real.exp (-L))) →
      (c / A) ^ (2 / a) * L ^ 2 / Real.log L ^ 4 ≤ (N : ℝ) := by
    intro N HN
    have h𝔰 := HN (max N 1) (le_max_right _ _) (le_max_left _ _)
    have h1 := h𝔰.trans hR
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have h2 : c * (max (Real.sqrt (max N 1 : ℕ)) (Real.log L) * Real.log L ^ 2) ^ (-a) ≤ A * L ^ (-a) :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le).trans h1
    obtain ⟨h3, h4⟩ := count_core hc hA ha0 l3 hb hlog h2
    rw [hform] at h4
    by_cases hN : 1 ≤ N
    · rwa [max_eq_left hN] at h4
    · exfalso
      have : max N 1 = 1 := max_eq_right (by omega)
      rw [this] at h3
      simp at h3
      linarith
  exact ⟨key _ fun 𝔰 h𝔰 hN => H L l0 𝔰 h𝔰 m z (Or.inl hN) dat hdat,
    key _ fun 𝔰 h𝔰 hN => H L l0 𝔰 h𝔰 m z (Or.inr hN) dat hdat⟩

end Setup
end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.sources_count
