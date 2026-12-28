import PaperVerify.IM8SphBesselY
import PaperVerify.IM8Wronski

/-!
# steerlem, Step 2: the formula for `(u/w)′` with the concrete `j_l, y_l`

`IM8Wronski.quot_deriv_wronskian` has the Wronskian as a hypothesis; it is removed here by `wronski`:
for `u(r) = j_l(kr)/j_l(kR)`, `w(r) = y_l(kr)/y_l(kR)`, `(u/w)′ = −1/(k r² j_l(kR) y_l(kR) w²)`.
-/

namespace PaperVerify.IM8

theorem quot_deriv_jy (l : ℕ) {k r R : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hJ0 : sbj l (k * R) ≠ 0) (hY0 : sby l (k * R) ≠ 0) (hYx : sby l (k * r) ≠ 0) :
    HasDerivAt (fun s => (sbj l (k * s) / sbj l (k * R)) / (sby l (k * s) / sby l (k * R)))
      (-(1 / (k * r ^ 2 * (sbj l (k * R) * sby l (k * R)) * (sby l (k * r) / sby l (k * R)) ^ 2))) r := by
  have hx : k * r ≠ 0 := (mul_pos hk hr).ne'
  exact quot_deriv_wronskian (J' := fun s => (l : ℝ) / s * sbj l s - sbj (l + 1) s)
    (Y' := fun s => (l : ℝ) / s * sby l s - sby (l + 1) s) hk hr hJ0 hY0 hYx
    (sbj_hasDerivAt l hx) (sby_hasDerivAt l hx) (wronski l hx)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.quot_deriv_jy
