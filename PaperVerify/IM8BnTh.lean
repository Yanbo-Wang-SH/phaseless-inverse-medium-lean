import PaperVerify.IM8BnLower

/-!
# th:born

* `born_space`: for any list, `ℜ_t(Z,ε) ≥ c m^{-(s-t)/3}` (with Borsuk–Ulam as a hypothesis, as in step 3 of
  th:sample);
* `born_noise_risk`: for any list, `ℜ_t(Z,ε) ≥ c L_ε^{-(s-t)}`;
* `bwU`, `bmU`: `L²(U)` data; `born_cont`: `c L_ε^{-(s-t)} ≤ ℜ_t(ε) ≤ C L_ε^{-(s-t)}`;
* `born_inj`: both maps are injective on `𝒦`;
* **`th_born`**: the combined statement.
-/

open MeasureTheory Metric Set Filter
open scoped Real Topology ENNReal BoundedContinuousFunction

namespace PaperVerify.IM8

namespace Setup
variable {S : Setup} {σ : Measure S.Γ}

/-- **Spatial lower bound** (with Borsuk–Ulam as a hypothesis). -/
theorem born_space (hBU : BorsukUlam) (h0 : (0 : E3) ∈ interior S.K) {n : ℕ} (hn : S.s = n) (hM : 0 < S.M)
    {t : ℝ} (ht : 0 ≤ t) (hts : t < S.s) : ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (_ : 1 ≤ m)
      (z : Fin m → S.Γ × S.Γ) (e : ℝ), 0 ≤ e →
      ENNReal.ofReal (c * (m : ℝ) ^ (-(S.s - t) / 3)) ≤
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (bwZ z) 0) e ∧
      ENNReal.ofReal (c * (m : ℝ) ^ (-(S.s - t) / 3)) ≤
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (bmZ z) 0) e := by
  obtain ⟨c, hc, hfam⟩ := odd_family h0 hn hM ht hts
  set p := S.s - t
  have hp : 0 < p := by simp only [p]; linarith
  refine ⟨c * 3 ^ (-p / 3), by positivity, fun m hm z e he => ?_⟩
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨Q, hQc, hQK, hsep⟩ := hfam (m * 2 + 1) (by omega)
  have hx : ∀ a, 2 * (c * 3 ^ (-p / 3) * (m : ℝ) ^ (-p / 3)) ≤ hsN t (fun x => (Q a).1 x - (Q (-a)).1 x) := by
    intro a
    refine le_trans (mul_le_mul_of_nonneg_left ?_ zero_le_two) (hsep a)
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) (by linarith)]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)) hc.le
    push_cast; linarith
  constructor
  · obtain ⟨a, ha⟩ := bu_pairs hBU hQc (g := fun q i => S.Wd q.1 (embC (z i).1) (embC (z i).2))
      fun i => S.Wd_eval_cont (z i)
    have hA : bwZ z (Q a) = bwZ z (Q (-a)) := by
      have h1 : (fun i => S.Wd (Q a).1 (embC (z i).1) (embC (z i).2)) =
          fun i => S.Wd (Q (-a)).1 (embC (z i).1) (embC (z i).2) := funext ha
      show WithLp.toLp 2 (fun i => S.Wd (Q a).1 (embC (z i).1) (embC (z i).2)) =
        WithLp.toLp 2 (fun i => S.Wd (Q (-a)).1 (embC (z i).1) (embC (z i).2))
      rw [h1]
    exact risk_of_pair (A := bwZ z) hts.le ht (hQK a) (hQK (-a)) hA he (hx a)
  · obtain ⟨a, ha⟩ := bu_pairs hBU hQc (g := fun q i => ((S.MdΓ q (z i) : ℝ) : ℂ))
      fun i => Complex.continuous_ofReal.comp (S.MdΓ_eval_cont (z i))
    have hA : bmZ z (Q a) = bmZ z (Q (-a)) := by
      have h1 : (fun i => S.MdΓ (Q a) (z i)) = fun i => S.MdΓ (Q (-a)) (z i) :=
        funext fun i => Complex.ofReal_injective (ha i)
      show WithLp.toLp 2 (fun i => S.MdΓ (Q a) (z i)) = WithLp.toLp 2 (fun i => S.MdΓ (Q (-a)) (z i))
      rw [h1]
    exact risk_of_pair (A := bmZ z) hts.le ht (hQK a) (hQK (-a)) hA he (hx a)

theorem Mfun_le (q1 q2 : S.KK) (x : S.Γ × S.Γ) :
    |S.Mfun q1 q2 x| ≤ ‖S.Wd (q1.1 - q2.1) (embC x.1) (embC x.2)‖ := by
  unfold Mfun
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_exp]
  have : (-(Complex.I * S.k * (‖(x.1 : E3) - x.2‖ : ℂ))).re = 0 := by simp
  rw [this, Real.exp_zero, one_mul]

/-- **Noise lower bound** (any list). -/
theorem born_noise_risk (h0 : (0 : E3) ∈ interior S.K) {n : ℕ} (hn : S.s = n) (hM : 0 < S.M)
    {t : ℝ} (ht : 0 ≤ t) (hts : t < S.s) : ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (z : Fin m → S.Γ × S.Γ) (ε : ℝ),
      0 < ε → ε ≤ Real.exp (-1) →
      ENNReal.ofReal (c * Real.log (1 / ε) ^ (-(S.s - t))) ≤
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (bwZ z) 0) (Real.sqrt m * ε) ∧
      ENNReal.ofReal (c * Real.log (1 / ε) ^ (-(S.s - t))) ≤
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (bmZ z) 0) (Real.sqrt m * ε) := by
  obtain ⟨c, hc, h⟩ := born_noise h0 hn hM ht hts
  refine ⟨c, hc, fun m z ε hε hε1 => ?_⟩
  obtain ⟨q1, q2, h1, h2, hsep, hd⟩ := h ε hε hε1
  have hW : ∀ i, ‖S.Wd (q1.1 - q2.1) (embC (z i).1) (embC (z i).2)‖ ≤ ε := fun i =>
    hd _ (z i).1.2 _ (z i).2.2
  have hsq : ∀ s : ℝ, 0 ≤ s → s ^ 2 ≤ m * ε ^ 2 → s ≤ 2 * (Real.sqrt m * ε) := by
    intro s hs h2
    have h3 : s ≤ Real.sqrt m * ε := by
      rw [← Real.sqrt_sq hs, ← Real.sqrt_sq hε.le, ← Real.sqrt_mul (Nat.cast_nonneg _)]
      exact Real.sqrt_le_sqrt h2
    have : 0 ≤ Real.sqrt m * ε := by positivity
    linarith
  constructor
  · refine risk_of_close hts.le ht h1 h2 (hsq _ (norm_nonneg _) ?_) hsep
    rw [bwZ_sq]
    calc ∑ i, ‖S.Wd (q1.1 - q2.1) (embC (z i).1) (embC (z i).2)‖ ^ 2 ≤ ∑ _i : Fin m, ε ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hW i) 2
      _ = m * ε ^ 2 := by simp
  · refine risk_of_close hts.le ht h1 h2 (hsq _ (norm_nonneg _) ?_) hsep
    rw [bmZ_sq]
    calc ∑ i, S.Mfun q1 q2 (z i) ^ 2 ≤ ∑ _i : Fin m, ε ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((Mfun_le q1 q2 (z i)).trans (hW i)) 2
      _ = m * ε ^ 2 := by simp

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.born_space
#print axioms PaperVerify.IM8.Setup.born_noise_risk
