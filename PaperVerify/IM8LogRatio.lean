import Mathlib

/-!
# th:rate: `lim log m_A(L)/log L = 4`

If `cL⁴/(log L)⁸ ≤ m(L) ≤ CL⁴` for large `L` (`c, C > 0`; these are (eq:necessary) and the upper bound
`m_{A₀}(L) ≤ CL⁴`), then `log m(L)/log L → 4`.
-/

open Real Filter Topology

namespace PaperVerify.IM8

theorem log_ratio_four {m : ℝ → ℝ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hlow : ∀ᶠ L in atTop, c * L ^ 4 / log L ^ 8 ≤ m L) (hup : ∀ᶠ L in atTop, m L ≤ C * L ^ 4) :
    Tendsto (fun L => log (m L) / log L) atTop (𝓝 4) := by
  have hlogL := tendsto_log_atTop
  have hcL : Tendsto (fun L => log c / log L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlogL
  have hCL : Tendsto (fun L => log C / log L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlogL
  have hll : Tendsto (fun L => log (log L) / log L) atTop (𝓝 0) := by
    have := (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hlogL
    refine this.congr' (Eventually.of_forall fun L => ?_)
    simp
  have hU : Tendsto (fun L => log C / log L + 4) atTop (𝓝 4) := by simpa using hCL.add_const 4
  have hLo : Tendsto (fun L => 4 + log c / log L - 8 * (log (log L) / log L)) atTop (𝓝 4) := by
    have := (hcL.const_add 4).sub (hll.const_mul 8)
    simpa using this
  have hbig : ∀ᶠ L in atTop, exp 1 < L := eventually_gt_atTop _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hU ?_ ?_
  · filter_upwards [hlow, hbig] with L hL he
    have hL0 : 0 < L := lt_trans (exp_pos 1) he
    have hlog1 : 1 < log L := by rw [lt_log_iff_exp_lt hL0]; exact he
    have hlogpos : 0 < log L := by linarith
    have hden : 0 < log L ^ 8 := by positivity
    have hq : 0 < c * L ^ 4 / log L ^ 8 := by positivity
    have hmlog := log_le_log hq hL
    rw [log_div (by positivity) hden.ne', log_mul hc.ne' (by positivity), log_pow, log_pow] at hmlog
    rw [le_div_iff₀ hlogpos]
    have e : (4 + log c / log L - 8 * (log (log L) / log L)) * log L =
        log c + 4 * log L - 8 * log (log L) := by field_simp; ring
    rw [e]; push_cast at hmlog; linarith
  · filter_upwards [hup, hlow, hbig] with L hU' hL hle
    have hL0 : 0 < L := lt_trans (exp_pos 1) hle
    have hlog1 : 1 < log L := by rw [lt_log_iff_exp_lt hL0]; exact hle
    have hlogpos : 0 < log L := by linarith
    have hq : 0 < c * L ^ 4 / log L ^ 8 := by positivity
    have hm : 0 < m L := lt_of_lt_of_le hq hL
    have hmlog := log_le_log hm hU'
    rw [log_mul hC.ne' (by positivity), log_pow] at hmlog
    rw [div_le_iff₀ hlogpos]
    have e : (log C / log L + 4) * log L = log C + 4 * log L := by field_simp
    rw [e]; push_cast at hmlog; linarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.log_ratio_four
