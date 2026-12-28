import PaperVerify.IM8BnFinal

/-!
# The linearized part of cor:born

`ε = e^{-L}`. For the linearized maps:
* upper bound: a list of `m = ⌈L³⌉` distinct points of `U` gives `ℜ_t(Z,ε) ≤ A L^{-(s-t)}` (`A ≥ A₁`);
* lower bound: if a list of `m ≥ 1` points satisfies `ℜ_t(Z,ε) ≤ A L^{-(s-t)}`, then `m ≥ c_A L³`.
That is, `c_A L³ ≤ m_{Ȧ}(A,L) ≤ C L³`. The bounds `L⁴/(log L)⁸ ≲ m_𝒜 ≲ L⁴` for the nonlinear maps are
`Setup.cor_born_nonlin` in `IM8V11Born.lean`.
-/

open MeasureTheory Metric Set Filter
open scoped Real Topology ENNReal BoundedContinuousFunction

namespace PaperVerify.IM8

namespace Setup
variable {S : Setup} {σ : Measure S.Γ}

theorem log_inv_exp (L : ℝ) : Real.log (1 / Real.exp (-L)) = L := by
  rw [one_div, Real.log_inv, Real.log_exp, neg_neg]

/-- **cor:born, linearized part** (the lower bound on `m` uses Borsuk–Ulam, as in th:born). -/
theorem cor_born_lin (hBU : BorsukUlam) (X : S.ExtR) (hσ : SurfDens σ) {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hne : S.KP.Nonempty) (h0 : (0 : E3) ∈ interior S.K) {n : ℕ} (hn : S.s = n) (hM : 0 < S.M)
    {t : ℝ} (ht : 0 ≤ t) (hts : t < S.s) :
    ∃ A1 : ℝ, 0 < A1 ∧ ∀ A : ℝ, A1 ≤ A → ∃ cA : ℝ, 0 < cA ∧ ∀ L : ℝ, 1 ≤ L →
      (∀ U : Set (S.Γ × S.Γ), MeasurableSet U → U ⊆ OffDiag S.Γ → ENNReal.ofReal μ₀ ≤ (σ.prod σ) U →
        ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ 2 * L ^ 3 ∧ ∃ z : Fin m → S.Γ × S.Γ, Function.Injective z ∧
          (∀ i, z i ∈ U) ∧
          minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (bwZ z) 0)
              (Real.sqrt m * Real.exp (-L)) ≤ ENNReal.ofReal (A * L ^ (-(S.s - t))) ∧
          minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (bmZ z) 0)
              (Real.sqrt m * Real.exp (-L)) ≤ ENNReal.ofReal (A * L ^ (-(S.s - t)))) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ z : Fin m → S.Γ × S.Γ,
        (minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (bwZ z) 0)
              (Real.sqrt m * Real.exp (-L)) ≤ ENNReal.ofReal (A * L ^ (-(S.s - t))) ∨
          minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (bmZ z) 0)
              (Real.sqrt m * Real.exp (-L)) ≤ ENNReal.ofReal (A * L ^ (-(S.s - t)))) →
        cA * L ^ 3 ≤ m) := by
  obtain ⟨c, C, hc, hC, hlow, -⟩ := th_born hBU X hσ hμ₀ hne h0 hn hM ht hts
  obtain ⟨C1, hC1, hup⟩ := born_upper X hσ hμ₀ hne ht hts
  set a := S.s - t
  have ha : 0 < a := by simp only [a]; linarith
  refine ⟨C1, hC1, fun A hA => ⟨(c / A) ^ (3 / a), Real.rpow_pos_of_pos (div_pos hc (hC1.trans_le hA)) _,
    fun L hL => ⟨fun U hU hUX hμ => ?_, fun m hm z hz => ?_⟩⟩⟩
  · have hL0 : 0 < L := by linarith
    have hε1 : Real.exp (-L) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    set m := ⌈L ^ 3⌉₊
    have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
    have hmL : L ^ 3 ≤ m := Nat.le_ceil _
    have hm2 : (m : ℝ) ≤ 2 * L ^ 3 := by have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ L ^ 3); linarith
    obtain ⟨z, hzi, hzU, h1, h2⟩ := hup U hU hUX hμ m hm1 (Real.exp (-L)) (Real.exp_pos _).le hε1
    rw [log_inv_exp] at h1 h2
    have hmax : max ((m : ℝ) ^ (-a / 3)) (L ^ (-a)) = L ^ (-a) := by
      refine max_eq_right ?_
      have e : L ^ (-a) = (L ^ 3) ^ (-a / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; push_cast; ring_nf
      rw [e]; exact Real.rpow_le_rpow_of_nonpos (pow_pos hL0 3) hmL (by linarith)
    rw [hmax] at h1 h2
    have hle : ENNReal.ofReal (C1 * L ^ (-a)) ≤ ENNReal.ofReal (A * L ^ (-a)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hL0.le _))
    exact ⟨m, hm1, hm2, z, hzi, hzU, h1.trans hle, h2.trans hle⟩
  · have hL0 : 0 < L := by linarith
    have hApos : 0 < A := hC1.trans_le hA
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm
    obtain ⟨l1, l2⟩ := hlow m hm z (Real.exp (-L)) (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith))
    rw [log_inv_exp] at l1 l2
    have key : c * (m : ℝ) ^ (-a / 3) ≤ A * L ^ (-a) := by
      have hr : ∀ r : ℝ≥0∞, ENNReal.ofReal (c * max ((m : ℝ) ^ (-a / 3)) (L ^ (-a))) ≤ r →
          r ≤ ENNReal.ofReal (A * L ^ (-a)) → c * (m : ℝ) ^ (-a / 3) ≤ A * L ^ (-a) := by
        intro r h1 h2
        have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (h1.trans h2)
        exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hc.le).trans h3
      rcases hz with h | h
      · exact hr _ l1 h
      · exact hr _ l2 h
    -- `m^{a/3} ≥ (c/A) L^a`
    have h1 : (c / A) * L ^ a ≤ (m : ℝ) ^ (a / 3) := by
      have e1 : (m : ℝ) ^ (-a / 3) = ((m : ℝ) ^ (a / 3))⁻¹ := by
        rw [← Real.rpow_neg hmr.le]; ring_nf
      have e2 : L ^ (-a) = (L ^ a)⁻¹ := Real.rpow_neg hL0.le _
      rw [e1, e2] at key
      have hm3 : 0 < (m : ℝ) ^ (a / 3) := Real.rpow_pos_of_pos hmr _
      have hLa : 0 < L ^ a := Real.rpow_pos_of_pos hL0 _
      rw [div_mul_eq_mul_div, div_le_iff₀ hApos]
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hm3 hLa] at key
      linarith
    have hcA : 0 < c / A := div_pos hc hApos
    have h2 := Real.rpow_le_rpow (mul_pos hcA (Real.rpow_pos_of_pos hL0 _)).le h1
      (div_nonneg (by norm_num) ha.le : (0 : ℝ) ≤ 3 / a)
    rw [Real.mul_rpow hcA.le (Real.rpow_nonneg hL0.le _), ← Real.rpow_mul hL0.le, ← Real.rpow_mul hmr.le]
      at h2
    have e3 : a * (3 / a) = 3 := by field_simp [ha.ne']
    have e4 : a / 3 * (3 / a) = 1 := by field_simp [ha.ne']
    rw [e3, e4, Real.rpow_one] at h2
    have e5 : L ^ (3 : ℝ) = L ^ 3 := by exact_mod_cast Real.rpow_natCast L 3
    rwa [e5] at h2

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.cor_born_lin
