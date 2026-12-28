import Mathlib

/-!
# Abstract derivation of cor:minimax and cor:mod

* cor:minimax: `½ ω(2ε) ≤ 𝔑_t(ε) ≤ ω(2ε)`. The proof uses that for every `y` the residual has a minimizer
  `q_y ∈ 𝒦` (in the paper this follows from the compactness of `𝒦` and lem:analytic); here this is the
  hypothesis `hmin`.
* Proof of cor:mod: from th:upper (hypothesis `hU`) and the two families of examples of th:lower (hypotheses
  `hsep`, `hdat`) we derive `c [log(1/ε)]^{-(s−t)} ≤ ω(ε) ≤ C [log(1/ε)]^{-(s−t)}`.

The parameter space is `H` (the paper's `H^t`), the data space `Y` (`L²(U)`), the data map `A`; `ω` and the risk
take values in `ℝ≥0∞`, which avoids default values for empty or unbounded sets.
-/

open scoped ENNReal

namespace PaperVerify.IM8

variable {H Y : Type*} [NormedAddCommGroup H] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Modulus of the inverse `ω(δ) = sup{‖q₁ − q₂‖ : q₁, q₂ ∈ 𝒦, ‖A q₁ − A q₂‖ ≤ δ}`. -/
noncomputable def invMod (K : Set H) (A : H → Y) (δ : ℝ) : ℝ≥0∞ :=
  ⨆ (q1 ∈ K) (q2 ∈ K) (_ : ‖A q1 - A q2‖ ≤ δ), ENNReal.ofReal ‖q1 - q2‖

/-- Minimax risk `inf_R sup_{q ∈ 𝒦, ‖e‖ ≤ ε} ‖R(A q + e) − q‖`. -/
noncomputable def minimaxRisk (K : Set H) (A : H → Y) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (R : Y → H), ⨆ (q ∈ K) (e : Y) (_ : ‖e‖ ≤ ε), ENNReal.ofReal ‖R (A q + e) - q‖

lemma le_invMod {K : Set H} {A : H → Y} {δ : ℝ} {q1 q2 : H} (h1 : q1 ∈ K) (h2 : q2 ∈ K)
    (hd : ‖A q1 - A q2‖ ≤ δ) : ENNReal.ofReal ‖q1 - q2‖ ≤ invMod K A δ :=
  le_iSup₂_of_le q1 h1 (le_iSup₂_of_le q2 h2 (le_iSup_of_le hd le_rfl))

/-- Upper bound: the minimal residual rule. -/
theorem risk_le_invMod (K : Set H) (A : H → Y) (ε : ℝ)
    (hmin : ∀ y : Y, ∃ qy ∈ K, ∀ v ∈ K, ‖A qy - y‖ ≤ ‖A v - y‖) :
    minimaxRisk K A ε ≤ invMod K A (2 * ε) := by
  choose R hRK hRmin using hmin
  refine iInf_le_of_le R ?_
  refine iSup₂_le fun q hq => iSup₂_le fun e he => ?_
  have h1 := hRmin (A q + e) q hq
  rw [show A q - (A q + e) = -e by abel, norm_neg] at h1
  have h2 : ‖A (R (A q + e)) - A q‖ ≤ 2 * ε := by
    have := norm_sub_le_norm_sub_add_norm_sub (A (R (A q + e))) (A q + e) (A q)
    rw [show A q + e - A q = e by abel] at this
    linarith
  exact le_invMod (hRK _) hq h2

/-- Lower bound: midpoint of the data. -/
theorem half_invMod_le_risk (K : Set H) (A : H → Y) (ε : ℝ) :
    invMod K A (2 * ε) / 2 ≤ minimaxRisk K A ε := by
  refine le_iInf fun R => ?_
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
  refine iSup₂_le fun q1 hq1 => iSup₂_le fun q2 hq2 => iSup_le fun hd => ?_
  set S := ⨆ (q ∈ K) (e : Y) (_ : ‖e‖ ≤ ε), ENNReal.ofReal ‖R (A q + e) - q‖ with hS
  have hy : A q1 + (1 / 2 : ℝ) • (A q2 - A q1) = A q2 + (1 / 2 : ℝ) • (A q1 - A q2) := by
    module
  have hn1 : ‖(1 / 2 : ℝ) • (A q2 - A q1)‖ ≤ ε := by
    rw [norm_smul, norm_sub_rev, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
  have hn2 : ‖(1 / 2 : ℝ) • (A q1 - A q2)‖ ≤ ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
  have b1 : ENNReal.ofReal ‖R (A q1 + (1 / 2 : ℝ) • (A q2 - A q1)) - q1‖ ≤ S :=
    le_iSup₂_of_le q1 hq1 (le_iSup₂_of_le _ hn1 le_rfl)
  have b2 : ENNReal.ofReal ‖R (A q1 + (1 / 2 : ℝ) • (A q2 - A q1)) - q2‖ ≤ S := by
    rw [hy]; exact le_iSup₂_of_le q2 hq2 (le_iSup₂_of_le _ hn2 le_rfl)
  set z := R (A q1 + (1 / 2 : ℝ) • (A q2 - A q1))
  have htri : ‖q1 - q2‖ ≤ ‖z - q1‖ + ‖z - q2‖ := by
    have := norm_sub_le (z - q2) (z - q1)
    rw [show z - q2 - (z - q1) = q1 - q2 by abel] at this
    linarith
  calc ENNReal.ofReal ‖q1 - q2‖ ≤ ENNReal.ofReal (‖z - q1‖ + ‖z - q2‖) :=
        ENNReal.ofReal_le_ofReal htri
    _ ≤ ENNReal.ofReal ‖z - q1‖ + ENNReal.ofReal ‖z - q2‖ := ENNReal.ofReal_add_le
    _ ≤ S + S := add_le_add b1 b2
    _ = S * 2 := by rw [mul_two]

/-- **cor:minimax (conditional version)**: `½ ω(2ε) ≤ 𝔑(ε) ≤ ω(2ε)`. -/
theorem cor_minimax_cond (K : Set H) (A : H → Y) (ε : ℝ)
    (hmin : ∀ y : Y, ∃ qy ∈ K, ∀ v ∈ K, ‖A qy - y‖ ≤ ‖A v - y‖) :
    invMod K A (2 * ε) / 2 ≤ minimaxRisk K A ε ∧ minimaxRisk K A ε ≤ invMod K A (2 * ε) :=
  ⟨half_invMod_le_risk K A ε, risk_le_invMod K A ε hmin⟩

/-- **Derivation of cor:mod (conditional version)**: the two-sided estimate from the upper bound (th:upper) and
the two families of examples (th:lower). -/
theorem cor_mod_cond (K : Set H) (A : H → Y) {p Cu cl Cl b : ℝ} (hp : 0 < p) (hCu : 0 ≤ Cu)
    (hcl : 0 < cl) (hb : 0 < b)
    (hU : ∀ q1 ∈ K, ∀ q2 ∈ K, (‖A q1 - A q2‖ = 0 → q1 = q2) ∧
      (0 < ‖A q1 - A q2‖ → ‖q1 - q2‖ ≤ Cu * (Real.log (3 + ‖A q1 - A q2‖⁻¹)) ^ (-p)))
    (qp qm : ℕ → H) (hK : ∀ N, qp N ∈ K ∧ qm N ∈ K)
    (hsep : ∀ N : ℕ, 1 ≤ N → cl * (N : ℝ) ^ (-p) ≤ ‖qp N - qm N‖)
    (hdat : ∀ N : ℕ, ‖A (qp N) - A (qm N)‖ ≤ Cl * Real.exp (-(b * N))) :
    ∃ c' C' ε0 : ℝ, 0 < c' ∧ 0 < ε0 ∧ ε0 < 1 ∧ ∀ ε, 0 < ε → ε < ε0 →
      ENNReal.ofReal (c' * (Real.log (1 / ε)) ^ (-p)) ≤ invMod K A ε ∧
      invMod K A ε ≤ ENNReal.ofReal (C' * (Real.log (1 / ε)) ^ (-p)) := by
  set Cl' := max Cl 1 with hCl'
  have hCl'1 : 1 ≤ Cl' := le_max_right _ _
  have hCl'0 : 0 < Cl' := by linarith
  have hlogC : 0 ≤ Real.log Cl' := Real.log_nonneg hCl'1
  set κ := 2 / b + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨cl * κ ^ (-p), Cu, Real.exp (-(1 + Real.log Cl')),
    mul_pos hcl (Real.rpow_pos_of_pos hκ0 _), Real.exp_pos _,
    Real.exp_lt_one_iff.2 (by linarith), fun ε hε hε0 => ⟨?_, ?_⟩⟩
  · -- lower bound
    set L := Real.log (1 / ε) with hL
    have hLbig : 1 + Real.log Cl' < L := by
      rw [hL, one_div, Real.log_inv, lt_neg]
      calc Real.log ε < Real.log (Real.exp (-(1 + Real.log Cl'))) := Real.log_lt_log hε hε0
        _ = -(1 + Real.log Cl') := Real.log_exp _
    have hL1 : 1 ≤ L := by linarith
    set x := (Real.log Cl' + L) / b with hx
    have hx0 : 0 < x := by positivity
    set N := ⌈x⌉₊ with hN
    have hNx : x ≤ N := Nat.le_ceil x
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 hx0))
    have hNlt : (N : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
    have hdata : ‖A (qp N) - A (qm N)‖ ≤ ε := by
      refine (hdat N).trans ?_
      have h1 : Real.exp (-(b * N)) ≤ Real.exp (-(b * x)) :=
        Real.exp_le_exp.2 (by nlinarith)
      have h2 : Cl * Real.exp (-(b * N)) ≤ Cl' * Real.exp (-(b * x)) :=
        mul_le_mul (le_max_left _ _) h1 (Real.exp_pos _).le hCl'0.le
      have h3 : Cl' * Real.exp (-(b * x)) = ε := by
        rw [hx, mul_div_cancel₀ _ hb.ne', neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hCl'0,
          hL, Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
        field_simp
      linarith
    have hNle : (N : ℝ) ≤ κ * L := by
      have : x + 1 ≤ κ * L := by
        rw [hx, hκ]
        have hb' : (Real.log Cl' + L) / b ≤ 2 * L / b :=
          div_le_div_of_nonneg_right (by linarith) hb.le
        have : 2 * L / b = 2 / b * L := by ring
        nlinarith
      linarith
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hpow : (κ * L) ^ (-p) ≤ (N : ℝ) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos hNpos hNle (by linarith)
    have hsepN := hsep N hN1
    have heq : cl * κ ^ (-p) * L ^ (-p) = cl * (κ * L) ^ (-p) := by
      rw [Real.mul_rpow hκ0.le (by linarith)]; ring
    calc ENNReal.ofReal (cl * κ ^ (-p) * L ^ (-p)) ≤ ENNReal.ofReal ‖qp N - qm N‖ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [heq]
          exact (mul_le_mul_of_nonneg_left hpow hcl.le).trans hsepN
      _ ≤ invMod K A ε := le_invMod (hK N).1 (hK N).2 hdata
  · -- upper bound
    have hε1 : ε < 1 := hε0.trans (Real.exp_lt_one_iff.2 (by linarith))
    have hLpos : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hε |>.2 hε1)
    refine iSup₂_le fun q1 hq1 => iSup₂_le fun q2 hq2 => iSup_le fun hd => ?_
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨h0, hpos⟩ := hU q1 hq1 q2 hq2
    rcases (norm_nonneg (A q1 - A q2)).eq_or_lt with hz | hz
    · rw [h0 hz.symm, sub_self, norm_zero]
      exact mul_nonneg hCu (Real.rpow_nonneg hLpos.le _)
    · refine (hpos hz).trans (mul_le_mul_of_nonneg_left ?_ hCu)
      refine Real.rpow_le_rpow_of_nonpos hLpos ?_ (by linarith)
      refine Real.log_le_log (by rw [one_div]; positivity) ?_
      rw [one_div]
      have : ε⁻¹ ≤ ‖A q1 - A q2‖⁻¹ := inv_anti₀ hz hd
      linarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.cor_minimax_cond
#print axioms PaperVerify.IM8.cor_mod_cond
