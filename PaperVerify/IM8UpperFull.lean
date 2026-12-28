import PaperVerify.IM8Upper

/-!
# Conditional versions of th:upper and th:unique

Combines `upper_from_trunc` of `IM8Upper.lean` with the `H^t` interpolation:
* `th_upper_cond`: let `x₀ = ‖p‖_{L²}`, `x_s = ‖p‖_{H^s} ≤ 2M`, `x_t = ‖p‖_{H^t}`, with
  the interpolation `x_t ≤ x₀^{1−t/s} x_s^{t/s}` (the square root of `IM8Interp.interp_Ht`),
  (eq:trunc) `x₀ ≤ C e^{C₁T} d + C T^{−s}` (`T ≥ T₁`), `d ≤ C_d δ^θ` and `x₀ ≤ M_p`;
  then `x_t ≤ C_t [log(3 + δ^{−1})]^{−(s−t)}` (`0 < δ ≤ 1`).
* `th_unique_cond`: when `d = 0`, (eq:trunc) gives `x₀ ≤ C T^{−s}` for all large `T`, hence `x₀ = 0`.
-/

open Filter Topology

namespace PaperVerify.IM8

theorem th_upper_cond {C C1 T1 θ s Cd Mp M t : ℝ} (hC : 0 ≤ C) (hC1 : 0 < C1) (hT1 : 0 < T1)
    (hθ : 0 < θ) (hs : 0 < s) (hCd : 0 ≤ Cd) (hMp : 0 ≤ Mp) (hM : 0 ≤ M) (ht0 : 0 ≤ t)
    (hts : t < s) :
    ∃ Ct : ℝ, 0 < Ct ∧ ∀ δ x0 xs xt d : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ x0 → 0 ≤ xs → xs ≤ 2 * M →
      xt ≤ x0 ^ (1 - t / s) * xs ^ (t / s) →
      (∀ T, T1 ≤ T → x0 ≤ C * Real.exp (C1 * T) * d + C * T ^ (-s)) →
      d ≤ Cd * δ ^ θ → x0 ≤ Mp →
      xt ≤ Ct * (Real.log (3 + δ⁻¹)) ^ (-(s - t)) := by
  obtain ⟨C', hC', hup⟩ := upper_from_trunc hC hC1 hT1 hθ hs hCd hMp
  have he1 : 0 ≤ 1 - t / s := by rw [sub_nonneg, div_le_one hs]; exact hts.le
  have he2 : 0 ≤ t / s := div_nonneg ht0 hs.le
  refine ⟨C' ^ (1 - t / s) * (2 * M) ^ (t / s) + 1, by positivity, ?_⟩
  intro δ x0 xs xt d hδ hδ1 hx0 hxs hxsM hint htr hd hxM
  have hL : 0 < Real.log (3 + δ⁻¹) := Real.log_pos (by have := inv_pos.2 hδ; linarith)
  set L := Real.log (3 + δ⁻¹) with hLdef
  have hx0b : x0 ≤ C' * L ^ (-s) := hup δ x0 d hδ hδ1 htr hd hxM
  have h1 : x0 ^ (1 - t / s) ≤ (C' * L ^ (-s)) ^ (1 - t / s) :=
    Real.rpow_le_rpow hx0 hx0b he1
  have h2 : xs ^ (t / s) ≤ (2 * M) ^ (t / s) := Real.rpow_le_rpow hxs hxsM he2
  have hLpow : (C' * L ^ (-s)) ^ (1 - t / s) = C' ^ (1 - t / s) * L ^ (-(s - t)) := by
    rw [Real.mul_rpow hC'.le (Real.rpow_nonneg hL.le _), ← Real.rpow_mul hL.le]
    congr 2; field_simp
  have hRpos : 0 < L ^ (-(s - t)) := Real.rpow_pos_of_pos hL _
  calc xt ≤ x0 ^ (1 - t / s) * xs ^ (t / s) := hint
    _ ≤ (C' * L ^ (-s)) ^ (1 - t / s) * (2 * M) ^ (t / s) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hxs _) (Real.rpow_nonneg (by positivity) _)
    _ = C' ^ (1 - t / s) * (2 * M) ^ (t / s) * L ^ (-(s - t)) := by rw [hLpow]; ring
    _ ≤ (C' ^ (1 - t / s) * (2 * M) ^ (t / s) + 1) * L ^ (-(s - t)) :=
        mul_le_mul_of_nonneg_right (by linarith) hRpos.le

theorem th_unique_cond {C T1 s x0 : ℝ} (hs : 0 < s) (hx0 : 0 ≤ x0)
    (htr : ∀ T, T1 ≤ T → x0 ≤ C * T ^ (-s)) : x0 = 0 := by
  have hlim : Tendsto (fun T : ℝ => C * T ^ (-s)) atTop (𝓝 (C * 0)) :=
    (tendsto_rpow_neg_atTop hs).const_mul C
  rw [mul_zero] at hlim
  have hle : x0 ≤ 0 := ge_of_tendsto hlim (eventually_atTop.2 ⟨T1, htr⟩)
  linarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.th_upper_cond
#print axioms PaperVerify.IM8.th_unique_cond
