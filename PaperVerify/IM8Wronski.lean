import Mathlib

/-!
# steerlem, Step 2: `|(u/w)′| = 1/(k r² |j_l(kR)y_l(kR)| w²)`

In the paper `u(r) = j_l(kr)/j_l(kR)`, `w(r) = y_l(kr)/y_l(kR)`, and the Wronskian `j_l y_l′ − j_l′ y_l = x^{−2}`
(DLMF 10.50.1) gives `|(u/w)′(r)| = 1/(k r² |j_l(kR)y_l(kR)| |w(r)|²)`. This identity is verified here with the
Wronskian as a hypothesis.
-/

namespace PaperVerify.IM8

theorem quot_deriv_wronskian {J Y J' Y' : ℝ → ℝ} {k r J0 Y0 : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hJ0 : J0 ≠ 0) (hY0 : Y0 ≠ 0) (hYx : Y (k * r) ≠ 0)
    (hJd : HasDerivAt J (J' (k * r)) (k * r)) (hYd : HasDerivAt Y (Y' (k * r)) (k * r))
    (hW : J (k * r) * Y' (k * r) - J' (k * r) * Y (k * r) = ((k * r) ^ 2)⁻¹) :
    HasDerivAt (fun s => (J (k * s) / J0) / (Y (k * s) / Y0))
      (-(1 / (k * r ^ 2 * (J0 * Y0) * (Y (k * r) / Y0) ^ 2))) r := by
  have hu : HasDerivAt (fun s => J (k * s) / J0) (J' (k * r) * k / J0) r := by
    have := hJd.comp r ((hasDerivAt_id r).const_mul k)
    simpa [Function.comp_def, mul_comm] using this.div_const J0
  have hw : HasDerivAt (fun s => Y (k * s) / Y0) (Y' (k * r) * k / Y0) r := by
    have := hYd.comp r ((hasDerivAt_id r).const_mul k)
    simpa [Function.comp_def, mul_comm] using this.div_const Y0
  have hwr : Y (k * r) / Y0 ≠ 0 := div_ne_zero hYx hY0
  convert hu.div hw hwr using 1
  have hkr : k * r ≠ 0 := by positivity
  rw [show J' (k * r) = (J (k * r) * Y' (k * r) - ((k * r) ^ 2)⁻¹) / Y (k * r) from
    eq_div_of_mul_eq hYx (by linarith [hW])]
  field_simp
  ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.quot_deriv_wronskian
