import PaperVerify.IM8RegWave
import PaperVerify.IM8SbjComplex

/-!
# Complex extension of the regular waves `j_l(k|x|)Y(x̂)` and its bound on polydisks in angular coordinates

* `gRad l k s = Σ_n c_n k^{l+2n} s^n`, `sbjC_factor`: `j_l(kz) = z^l · g_l(z²)` (complex `z`);
* `wave_real`: `Σξ_i² = 1` ⇒ `j_l(kρ)P(ξ) = g_l((ρξ)·(ρξ)) · P(ρξ)` (`P` homogeneous of degree `l`),
  so `x ↦ g_l(x·x)P(x)` is an extension of the regular wave `j_l(k|x|)Y(x̂)` (`Y = P|_{S²}`);
* **`wave_sphere_bound`**: `|Y| ≤ S_Y` at real angular coordinates of the unit sphere ⇒
  `|g_l(φ·φ)P(φ)| ≤ |j_l(kr)| · S_Y · e^{l(|Im α|+|Im β|)}`, where `φ = φ(α,β)` are the complex angular coordinates
  of radius `r`. This is the bound for regular waves used in steerlem, Step 3, and lem:trace, Step 1
  (`S_Y = √((2l+1)/4π)` comes from the addition theorem and is a hypothesis here).
-/

open Complex

namespace PaperVerify.IM8

noncomputable def gRad (l : ℕ) (k : ℝ) (s : ℂ) : ℂ :=
  ∑' n, (cK l n : ℂ) * (k : ℂ) ^ (l + 2 * n) * s ^ n

theorem sbjC_factor (l : ℕ) (k : ℝ) (z : ℂ) :
    sbjC l ((k : ℂ) * z) = z ^ l * gRad l k (z ^ 2) := by
  unfold sbjC gRad
  rw [← tsum_mul_left]
  congr 1; funext n
  rw [mul_pow, pow_add z, pow_mul]; ring

theorem wave_real (l : ℕ) (k : ℝ) (P : MvPolynomial (Fin 3) ℂ) (hP : P.IsHomogeneous l)
    (ξ : Fin 3 → ℂ) (hξ : ∑ i, ξ i * ξ i = 1) (ρ : ℂ) :
    sbjC l ((k : ℂ) * ρ) * MvPolynomial.eval ξ P =
      gRad l k (∑ i, (ρ • ξ) i * (ρ • ξ) i) * MvPolynomial.eval (ρ • ξ) P := by
  have hs : ∑ i, (ρ • ξ) i * (ρ • ξ) i = ρ ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul]
    calc ∑ i, ρ * ξ i * (ρ * ξ i) = ρ ^ 2 * ∑ i, ξ i * ξ i := by
          rw [Finset.mul_sum]; congr 1; funext i; ring
      _ = ρ ^ 2 := by rw [hξ, mul_one]
  rw [hs, hP.eval_smul, sbjC_factor]; ring

theorem ang_smul (u v w : Fin 3 → ℝ) (r : ℝ) (p : ℂ × ℂ) :
    ang u v w r p = (r : ℂ) • ang u v w 1 p := by
  funext i; simp only [ang, Pi.smul_apply, smul_eq_mul]; push_cast; ring

/-- **Bound for regular waves at complex angular coordinates**. -/
theorem wave_sphere_bound (u v w : Fin 3 → ℝ)
    (hu : ∑ i, u i * u i = 1) (hv : ∑ i, v i * v i = 1) (hw : ∑ i, w i * w i = 1)
    (huv : ∑ i, u i * v i = 0) (huw : ∑ i, u i * w i = 0) (hvw : ∑ i, v i * w i = 0)
    (l : ℕ) (k r : ℝ) (P : MvPolynomial (Fin 3) ℂ) (hP : P.IsHomogeneous l)
    (hPd : P.totalDegree ≤ l) {SY : ℝ}
    (hY : ∀ x y : ℝ, ‖MvPolynomial.eval (ang u v w 1 ((x : ℂ), (y : ℂ))) P‖ ≤ SY) (p : ℂ × ℂ) :
    ‖gRad l k (∑ i, ang u v w r p i * ang u v w r p i) * MvPolynomial.eval (ang u v w r p) P‖ ≤
      ‖sbjC l ((k : ℂ) * r)‖ * (SY * Real.exp (l * (|p.1.im| + |p.2.im|))) := by
  have hS : ∀ x y : ℝ, ‖MvPolynomial.eval (ang u v w r ((x : ℂ), (y : ℂ))) P‖ ≤ |r| ^ l * SY := by
    intro x y
    rw [ang_smul, hP.eval_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hY x y) (by positivity)
  have h := wave_bound u v w r hu hv hw huv huw hvw (gRad l k) P hPd hS p
  refine h.trans (le_of_eq ?_)
  rw [sbjC_factor, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  push_cast; ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.sbjC_factor
#print axioms PaperVerify.IM8.wave_real
#print axioms PaperVerify.IM8.wave_sphere_bound
