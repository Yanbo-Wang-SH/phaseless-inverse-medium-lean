import Mathlib

/-!
# lem:inner, Step 3: retaining only the first half of the derivatives

`J ≥ N ≥ 1`, `2a ≤ N` ⇒ `(1+J/N)^a [(N/J)^N + (N/J)^{2N}] ≤ 2^{N+1} (N/J)^{N−a}`, and `N − a ≥ N/2`;
this is the error bound `E₁₃C₁^N (N/|j|)^{N/2}` for `0 ≤ a ≤ N/2` in the paper.
-/

namespace PaperVerify.IM8

theorem half_deriv {N a : ℕ} {J : ℝ} (hN : 1 ≤ N) (hJN : (N : ℝ) ≤ J) (ha : 2 * a ≤ N) :
    (1 + J / N) ^ a * ((N / J) ^ N + (N / J) ^ (2 * N)) ≤ 2 ^ (N + 1) * (N / J) ^ (N - a) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hJ : 0 < J := lt_of_lt_of_le hNr hJN
  set q := (N : ℝ) / J with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by rw [hq, div_le_one hJ]; exact hJN
  have hJq : J / N = q⁻¹ := by rw [hq, inv_div]
  have hq0' : 0 < q := by positivity
  have h1 : 1 + J / N ≤ 2 * q⁻¹ := by
    rw [hJq]; have : 1 ≤ q⁻¹ := one_le_inv₀ hq0' |>.mpr hq1; linarith
  have h2 : (N / J) ^ N + (N / J) ^ (2 * N) ≤ 2 * q ^ N := by
    rw [← hq]
    have : q ^ (2 * N) ≤ q ^ N := pow_le_pow_of_le_one hq0 hq1 (by omega)
    linarith
  have haN : a ≤ N := by omega
  calc (1 + J / N) ^ a * ((N / J) ^ N + (N / J) ^ (2 * N))
      ≤ (2 * q⁻¹) ^ a * (2 * q ^ N) := by
        gcongr
    _ = 2 ^ (a + 1) * (q⁻¹ ^ a * q ^ N) := by ring
    _ = 2 ^ (a + 1) * q ^ (N - a) := by
        congr 1
        rw [show N = (N - a) + a by omega, pow_add, inv_pow]
        rw [show N - a + a - a = N - a by omega]
        field_simp
    _ ≤ 2 ^ (N + 1) * q ^ (N - a) := by
        gcongr <;> first | norm_num | omega

end PaperVerify.IM8

#print axioms PaperVerify.IM8.half_deriv
