import Mathlib

/-!
# The final derivation of th:upper (conditional version)

As in the proof of th:upper in the paper: from (eq:trunc) `‖p‖ ≤ C e^{C₁T} d + C T^{−s}` (`T ≥ T₁`),
`d ≤ C δ^θ` (th:phase and (eq:transfer)) and the a priori bound `‖p‖ ≤ 2M`, take `T = θ log(1/δ)/(2C₁)`;
since `z^s e^{−θz/2}` is bounded on `z ≥ 1`, `‖p‖_{L²} ≤ C [log(3 + δ^{−1})]^{−s}`.

* `rpow_le_exp`: `z^s ≤ (s/a)^s e^{az}` (`z ≥ 0`);
* `upper_from_trunc`: the derivation above, without the final `H^t` interpolation.
-/

namespace PaperVerify.IM8

lemma rpow_le_exp {s a z : ℝ} (hs : 0 < s) (ha : 0 < a) (hz : 0 ≤ z) :
    z ^ s ≤ (s / a) ^ s * Real.exp (a * z) := by
  have hw : 0 ≤ a * z / s := by positivity
  have h1 : a * z / s ≤ Real.exp (a * z / s) := by
    have := Real.add_one_le_exp (a * z / s); linarith
  have h2 : (a * z / s) ^ s ≤ Real.exp (a * z / s) ^ s := Real.rpow_le_rpow hw h1 hs.le
  rw [← Real.exp_mul, div_mul_cancel₀ _ hs.ne'] at h2
  have h3 : z = s / a * (a * z / s) := by field_simp
  calc z ^ s = (s / a * (a * z / s)) ^ s := by rw [← h3]
    _ = (s / a) ^ s * (a * z / s) ^ s := Real.mul_rpow (by positivity) hw
    _ ≤ (s / a) ^ s * Real.exp (a * z) := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **Derivation of th:upper**: truncation estimate + data estimate + a priori bound ⇒ logarithmic stability. -/
theorem upper_from_trunc {C C1 T1 θ s Cd Mp : ℝ} (hC : 0 ≤ C) (hC1 : 0 < C1) (hT1 : 0 < T1)
    (hθ : 0 < θ) (hs : 0 < s) (hCd : 0 ≤ Cd) (hMp : 0 ≤ Mp) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ δ x d : ℝ, 0 < δ → δ ≤ 1 →
      (∀ T, T1 ≤ T → x ≤ C * Real.exp (C1 * T) * d + C * T ^ (-s)) →
      d ≤ Cd * δ ^ θ → x ≤ Mp →
      x ≤ C' * (Real.log (3 + δ⁻¹)) ^ (-s) := by
  set δ0 := min (Real.exp (-3)) (Real.exp (-(2 * C1 * T1 / θ))) with hδ0
  have hδ0pos : 0 < δ0 := lt_min (Real.exp_pos _) (Real.exp_pos _)
  set Λ0 := Real.log (3 + δ0⁻¹) with hΛ0
  have hΛ0pos : 0 < Λ0 := Real.log_pos (by have := inv_pos.2 hδ0pos; linarith)
  set K := C * Cd * (2 * s / θ) ^ s + C * (θ / (2 * C1)) ^ (-s) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max (K * 2 ^ s) (Mp * Λ0 ^ s) + 1, by positivity, ?_⟩
  intro δ x d hδ hδ1 htr hd hxM
  have hlog3 : 0 < Real.log (3 + δ⁻¹) := Real.log_pos (by have := inv_pos.2 hδ; linarith)
  have hRpos : 0 < (Real.log (3 + δ⁻¹)) ^ (-s) := Real.rpow_pos_of_pos hlog3 _
  rcases le_or_gt δ δ0 with hsmall | hbig
  · -- small δ
    set L := Real.log δ⁻¹ with hL
    have hδL : δ = Real.exp (-L) := by rw [hL, Real.log_inv, neg_neg, Real.exp_log hδ]
    have hL3 : 3 ≤ L := by
      have : δ ≤ Real.exp (-3) := hsmall.trans (min_le_left _ _)
      rw [hδL, Real.exp_le_exp] at this; linarith
    have hLT : 2 * C1 * T1 / θ ≤ L := by
      have : δ ≤ Real.exp (-(2 * C1 * T1 / θ)) := hsmall.trans (min_le_right _ _)
      rw [hδL, Real.exp_le_exp] at this; linarith
    have hL0 : 0 < L := by linarith
    set T := θ * L / (2 * C1) with hTdef
    have hT : T1 ≤ T := by
      rw [hTdef, le_div_iff₀ (by positivity)]
      rw [div_le_iff₀ hθ] at hLT; linarith
    have hTpos : 0 < T := by positivity
    have hx := htr T hT
    -- first term
    have hexp : Real.exp (C1 * T) = Real.exp (θ * L / 2) := by
      congr 1; rw [hTdef]; field_simp
    have hδθ : δ ^ θ = Real.exp (-(θ * L)) := by
      rw [hδL, ← Real.exp_mul]; congr 1; ring
    have hfirst : C * Real.exp (C1 * T) * d ≤ C * Cd * Real.exp (-(θ / 2 * L)) := by
      have h1 : C * Real.exp (C1 * T) * d ≤ C * Real.exp (C1 * T) * (Cd * δ ^ θ) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      have h3 : Real.exp (θ * L / 2) * Real.exp (-(θ * L)) = Real.exp (-(θ / 2 * L)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : C * Real.exp (C1 * T) * (Cd * δ ^ θ) = C * Cd * Real.exp (-(θ / 2 * L)) := by
        rw [hexp, hδθ, ← h3]; ring
      linarith
    have hdecay : Real.exp (-(θ / 2 * L)) ≤ (2 * s / θ) ^ s * L ^ (-s) := by
      have h := rpow_le_exp hs (by positivity : 0 < θ / 2) hL0.le
      rw [show s / (θ / 2) = 2 * s / θ by rw [div_div_eq_mul_div]; ring] at h
      have hLs : 0 < L ^ s := Real.rpow_pos_of_pos hL0 _
      have he : 0 < Real.exp (θ / 2 * L) := Real.exp_pos _
      rw [Real.rpow_neg hL0.le, Real.exp_neg, inv_le_iff_one_le_mul₀ he]
      have hone : L ^ s * (L ^ s)⁻¹ = 1 := mul_inv_cancel₀ hLs.ne'
      calc (1 : ℝ) = L ^ s * (L ^ s)⁻¹ := hone.symm
        _ ≤ (2 * s / θ) ^ s * Real.exp (θ / 2 * L) * (L ^ s)⁻¹ :=
            mul_le_mul_of_nonneg_right h (inv_nonneg.2 hLs.le)
        _ = (2 * s / θ) ^ s * (L ^ s)⁻¹ * Real.exp (θ / 2 * L) := by ring
    -- second term
    have hsecond : C * T ^ (-s) = C * (θ / (2 * C1)) ^ (-s) * L ^ (-s) := by
      rw [hTdef, show θ * L / (2 * C1) = θ / (2 * C1) * L by ring,
        Real.mul_rpow (by positivity) hL0.le]; ring
    have hxL : x ≤ K * L ^ (-s) := by
      have h1 : C * Cd * Real.exp (-(θ / 2 * L)) ≤ C * Cd * ((2 * s / θ) ^ s * L ^ (-s)) :=
        mul_le_mul_of_nonneg_left hdecay (by positivity)
      rw [hK]
      nlinarith [hfirst, hsecond, h1]
    -- pass to log(3 + 1/δ)
    have hcmp : Real.log (3 + δ⁻¹) ≤ 2 * L := by
      have h1 : 3 + δ⁻¹ ≤ 4 * δ⁻¹ := by
        have : 1 ≤ δ⁻¹ := one_le_inv₀ hδ |>.2 hδ1
        linarith
      have h2 : Real.log (3 + δ⁻¹) ≤ Real.log (4 * δ⁻¹) :=
        Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by norm_num) (inv_pos.2 hδ).ne', ← hL] at h2
      have h4 : Real.log 4 ≤ 3 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
      linarith
    have hpow : L ^ (-s) ≤ 2 ^ s * (Real.log (3 + δ⁻¹)) ^ (-s) := by
      have h1 : (2 * L) ^ (-s) ≤ (Real.log (3 + δ⁻¹)) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos hlog3 hcmp (by linarith)
      rw [Real.mul_rpow (by norm_num) hL0.le] at h1
      have h2 : (2 : ℝ) ^ s * (2 : ℝ) ^ (-s) = 1 := by
        rw [← Real.rpow_add (by norm_num)]; simp
      have h2s : 0 < (2 : ℝ) ^ s := by positivity
      calc L ^ (-s) = 2 ^ s * (2 ^ (-s) * L ^ (-s)) := by rw [← mul_assoc, h2, one_mul]
        _ ≤ 2 ^ s * (Real.log (3 + δ⁻¹)) ^ (-s) := mul_le_mul_of_nonneg_left h1 h2s.le
    calc x ≤ K * L ^ (-s) := hxL
      _ ≤ K * (2 ^ s * (Real.log (3 + δ⁻¹)) ^ (-s)) := mul_le_mul_of_nonneg_left hpow hK0
      _ = K * 2 ^ s * (Real.log (3 + δ⁻¹)) ^ (-s) := by ring
      _ ≤ (max (K * 2 ^ s) (Mp * Λ0 ^ s) + 1) * (Real.log (3 + δ⁻¹)) ^ (-s) :=
          mul_le_mul_of_nonneg_right (by have := le_max_left (K * 2 ^ s) (Mp * Λ0 ^ s); linarith)
            hRpos.le
  · -- large δ: a priori bound
    have hle : Real.log (3 + δ⁻¹) ≤ Λ0 := by
      refine Real.log_le_log (by have := inv_pos.2 hδ; linarith) ?_
      have : δ⁻¹ ≤ δ0⁻¹ := inv_anti₀ hδ0pos hbig.le
      linarith
    have h1 : (Real.log (3 + δ⁻¹)) ^ s ≤ Λ0 ^ s := Real.rpow_le_rpow hlog3.le hle hs.le
    have h2 : 1 ≤ Λ0 ^ s * (Real.log (3 + δ⁻¹)) ^ (-s) := by
      rw [Real.rpow_neg hlog3.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hlog3 _),
        one_mul]
      exact h1
    calc x ≤ Mp := hxM
      _ ≤ Mp * (Λ0 ^ s * (Real.log (3 + δ⁻¹)) ^ (-s)) := le_mul_of_one_le_right hMp h2
      _ = Mp * Λ0 ^ s * (Real.log (3 + δ⁻¹)) ^ (-s) := by ring
      _ ≤ (max (K * 2 ^ s) (Mp * Λ0 ^ s) + 1) * (Real.log (3 + δ⁻¹)) ^ (-s) :=
          mul_le_mul_of_nonneg_right
            (by have := le_max_right (K * 2 ^ s) (Mp * Λ0 ^ s); linarith) hRpos.le

end PaperVerify.IM8

#print axioms PaperVerify.IM8.rpow_le_exp
#print axioms PaperVerify.IM8.upper_from_trunc
