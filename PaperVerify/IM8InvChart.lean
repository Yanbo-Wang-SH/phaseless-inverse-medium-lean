import PaperVerify.IM8ColBound

/-!
# Inverse of the complex spherical angle coordinates (steerlem, Step 3: the inverse chart on a uniform neighborhood)

`u, v, w` is an orthonormal basis of `ℝ³`, `z ∈ ℂ³`, `z_u = Σ zᵢuᵢ` etc. (complex bilinear).
* `frame_complete`: `z = z_u u + z_v v + z_w w` (`OᵀO = I` follows from `OOᵀ = I`);
* `angle_of`: `exp(iθ) = e`, `θ = −i log e` ⇒ `cos θ = (e+e⁻¹)/2`, `sin θ = (e−e⁻¹)/(2i)`, `Im θ = −log‖e‖`;
* **`inv_chart`**: `ρ² = z·z`, `s = z_w/ρ`, `c² = 1 − s²`, `c + is ≠ 0`, `e = (z_u + i z_v)/(ρc) ≠ 0` ⇒
  `z = ρ·φ(α, β)`, `α = −i log e`, `β = −i log(c + is)`, and `|Im α| = |log‖e‖|`, `|Im β| = |log‖c+is‖|`;
* `log_norm_small`: `‖x − 1‖ ≤ 1/2` ⇒ `|log‖x‖| ≤ 2‖x − 1‖`.
Hence, when `z` is close to the real sphere (`e` and `c + is` close to 1), the imaginary parts of the angle
coordinates are controlled by `e − 1` and `c + is − 1`.
-/

open Complex

namespace PaperVerify.IM8

/-- Complex bilinear pairing. -/
def cdot (z : Fin 3 → ℂ) (u : Fin 3 → ℝ) : ℂ := ∑ i, z i * u i

theorem frame_complete (u v w : Fin 3 → ℝ)
    (hu : ∑ i, u i * u i = 1) (hv : ∑ i, v i * v i = 1) (hw : ∑ i, w i * w i = 1)
    (huv : ∑ i, u i * v i = 0) (huw : ∑ i, u i * w i = 0) (hvw : ∑ i, v i * w i = 0)
    (z : Fin 3 → ℂ) (i : Fin 3) :
    z i = cdot z u * u i + cdot z v * v i + cdot z w * w i := by
  set O : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![u, v, w]
  have hvu : ∑ i, v i * u i = 0 := by rw [← huv]; congr 1; funext i; ring
  have hwu : ∑ i, w i * u i = 0 := by rw [← huw]; congr 1; funext i; ring
  have hwv : ∑ i, w i * v i = 0 := by rw [← hvw]; congr 1; funext i; ring
  have hOO : O * O.transpose = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, O, Matrix.of_apply]
    fin_cases a <;> fin_cases b <;> simp [hu, hv, hw, huv, huw, hvw, hvu, hwu, hwv]
  have hOtO : O.transpose * O = 1 := mul_eq_one_comm.mp hOO
  have hij : ∀ j, u i * u j + v i * v j + w i * w j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    intro j
    rw [← hOtO]
    simp [Matrix.mul_apply, Matrix.transpose_apply, O, Fin.sum_univ_three]
  have : z i = ∑ j, ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j : ℂ) * z j := by
    simp [Matrix.one_apply, apply_ite, ite_mul]
  rw [this]
  simp_rw [← hij]
  simp only [cdot, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

theorem angle_of {e : ℂ} (he : e ≠ 0) :
    Complex.cos (-I * log e) = (e + e⁻¹) / 2 ∧ Complex.sin (-I * log e) = (e - e⁻¹) / (2 * I) ∧
      (-I * log e).im = -Real.log ‖e‖ := by
  have h1 : -I * log e * I = log e := by ring_nf; rw [I_sq]; ring
  have h2 : -(-I * log e) * I = -log e := by ring_nf; rw [I_sq]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.cos, h1, h2, exp_log he, exp_neg, exp_log he]
  · rw [Complex.sin, h2, h1, exp_neg, exp_log he]
    field_simp
    ring_nf; rw [I_sq]; ring
  · simp [log_re]

theorem log_norm_small {x : ℂ} (hx : ‖x - 1‖ ≤ 1 / 2) : |Real.log ‖x‖| ≤ 2 * ‖x - 1‖ := by
  have h1 : |‖x‖ - 1| ≤ ‖x - 1‖ := by
    have := abs_norm_sub_norm_le x 1; simpa using this
  have hxpos : 1 / 2 ≤ ‖x‖ := by
    have := (abs_le.mp h1).1; linarith
  have hpos : 0 < ‖x‖ := by linarith
  rw [abs_le]; constructor
  · -- log t ≥ 1 − 1/t ≥ −2|t−1|
    have := Real.one_sub_inv_le_log_of_pos hpos
    have h3 : 1 - ‖x‖⁻¹ = (‖x‖ - 1) / ‖x‖ := by field_simp
    have h4 : -(2 * ‖x - 1‖) ≤ (‖x‖ - 1) / ‖x‖ := by
      rw [le_div_iff₀ hpos]
      have := (abs_le.mp h1).1
      nlinarith [norm_nonneg (x - 1)]
    linarith
  · have := Real.log_le_sub_one_of_pos hpos
    have := (abs_le.mp h1).2
    nlinarith [norm_nonneg (x - 1)]

/-- **The inverse chart**. -/
theorem inv_chart (u v w : Fin 3 → ℝ)
    (hu : ∑ i, u i * u i = 1) (hv : ∑ i, v i * v i = 1) (hw : ∑ i, w i * w i = 1)
    (huv : ∑ i, u i * v i = 0) (huw : ∑ i, u i * w i = 0) (hvw : ∑ i, v i * w i = 0)
    (z : Fin 3 → ℂ) {ρ s c e : ℂ} (hρ : ρ ≠ 0) (hρz : ρ ^ 2 = ∑ i, z i * z i)
    (hs : s = cdot z w / ρ) (hc : c ^ 2 = 1 - s ^ 2) (hc0 : c ≠ 0) (hcs : c + I * s ≠ 0)
    (he : e = (cdot z u + I * cdot z v) / (ρ * c)) (he0 : e ≠ 0) :
    z = ρ • ang u v w 1 (-I * log e, -I * log (c + I * s)) ∧
      |(-I * log e).im| = |Real.log ‖e‖| ∧ |(-I * log (c + I * s)).im| = |Real.log ‖c + I * s‖| := by
  obtain ⟨ca, sa, ima⟩ := angle_of he0
  obtain ⟨cb, sb, imb⟩ := angle_of hcs
  refine ⟨?_, by rw [ima, abs_neg], by rw [imb, abs_neg]⟩
  -- (c+is)⁻¹ = c − is
  have hinvb : (c + I * s)⁻¹ = c - I * s := by
    apply inv_eq_of_mul_eq_one_right
    have : (c + I * s) * (c - I * s) = c ^ 2 + s ^ 2 := by ring_nf; rw [I_sq]; ring
    rw [this, hc]; ring
  have hcosb : Complex.cos (-I * log (c + I * s)) = c := by rw [cb, hinvb]; ring
  have hsinb : Complex.sin (-I * log (c + I * s)) = s := by
    rw [sb, hinvb]; field_simp; ring
  -- expansion of z·z
  have hzz : ∑ i, z i * z i = cdot z u ^ 2 + cdot z v ^ 2 + cdot z w ^ 2 := by
    have hfc := frame_complete u v w hu hv hw huv huw hvw z
    have hu' : (∑ i, (u i : ℂ) * u i) = 1 := by exact_mod_cast hu
    have hv' : (∑ i, (v i : ℂ) * v i) = 1 := by exact_mod_cast hv
    have hw' : (∑ i, (w i : ℂ) * w i) = 1 := by exact_mod_cast hw
    have huv' : (∑ i, (u i : ℂ) * v i) = 0 := by exact_mod_cast huv
    have huw' : (∑ i, (u i : ℂ) * w i) = 0 := by exact_mod_cast huw
    have hvw' : (∑ i, (v i : ℂ) * w i) = 0 := by exact_mod_cast hvw
    simp only [Fin.sum_univ_three] at hu' hv' hw' huv' huw' hvw' ⊢
    rw [hfc 0, hfc 1, hfc 2]
    set a := cdot z u; set b := cdot z v; set d := cdot z w
    linear_combination (a ^ 2) * hu' + (b ^ 2) * hv' + (d ^ 2) * hw' + (2 * a * b) * huv'
      + (2 * a * d) * huw' + (2 * b * d) * hvw'
  -- e⁻¹
  have hprod : (cdot z u + I * cdot z v) * (cdot z u - I * cdot z v) = (ρ * c) ^ 2 := by
    have : (cdot z u + I * cdot z v) * (cdot z u - I * cdot z v) = cdot z u ^ 2 + cdot z v ^ 2 := by
      ring_nf; rw [I_sq]; ring
    rw [this, mul_pow, hc, hs]
    field_simp
    rw [hρz, hzz]; ring
  have hρc : ρ * c ≠ 0 := mul_ne_zero hρ hc0
  have hinve : e⁻¹ = (cdot z u - I * cdot z v) / (ρ * c) := by
    apply inv_eq_of_mul_eq_one_right
    rw [he, div_mul_div_comm, hprod, ← sq, div_self (pow_ne_zero 2 hρc)]
  funext i
  simp only [ang, Pi.smul_apply, smul_eq_mul, ofReal_one, one_mul]
  rw [ca, sa, hcosb, hsinb, hinve, he, frame_complete u v w hu hv hw huv huw hvw z i, hs]
  field_simp
  ring_nf

end PaperVerify.IM8

#print axioms PaperVerify.IM8.frame_complete
#print axioms PaperVerify.IM8.log_norm_small
#print axioms PaperVerify.IM8.inv_chart
