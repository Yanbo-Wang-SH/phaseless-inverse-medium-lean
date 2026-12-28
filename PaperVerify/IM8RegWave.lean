import PaperVerify.IM8TrigPoly
import PaperVerify.IM8AngChart

/-!
# Bounds for regular waves on a polydisc in angular coordinates (steerlem, Step 3; lem:trace, Step 1)

* **`ang_poly_bound`**: for a polynomial `P` of total degree `≤ l`, in the angular coordinates of
  `IM8AngChart.ang`, `|P(φ(α,β))| ≤ sup_real|P∘φ| · e^{l|Im α|} · e^{l|Im β|}`;
* `ang_dot`: `u, v, w` orthonormal ⇒ `φ(α,β)·φ(α,β) = r²` (also for complex `α, β`);
* **`wave_bound`**: a function of the form `W(x) = G(x·x)·P(x)` satisfies
  `|W(φ(α,β))| ≤ |G(r²)| · sup_real|P∘φ| · e^{l(|Im α|+|Im β|)}`.
  Here `j_l(k|x|)Y_{lm}(x̂) = g_l(x·x)·P_{lm}(x)`, where `P_{lm}` is the homogeneous harmonic polynomial
  corresponding to `r^lY_{lm}` and `g_l(ρ²) = j_l(kρ)/ρ^l` is an even entire function.
-/

open Complex

namespace PaperVerify.IM8

theorem TP_ang_alpha (u v w : Fin 3 → ℝ) (r : ℝ) (β : ℂ) (i : Fin 3) :
    TP 1 (fun α => ang u v w r (α, β) i) := by
  have h := TP_add (TP_add (TP_smul ((r : ℂ) * Complex.cos β * u i) TP_cos)
    (TP_smul ((r : ℂ) * Complex.cos β * v i) TP_sin))
    (TP_mono (Nat.zero_le 1) (TP_const ((r : ℂ) * Complex.sin β * w i)))
  exact TP_congr (fun α => by simp only [ang]; ring) h

theorem TP_ang_beta (u v w : Fin 3 → ℝ) (r : ℝ) (α : ℂ) (i : Fin 3) :
    TP 1 (fun β => ang u v w r (α, β) i) := by
  have h := TP_add (TP_smul ((r : ℂ) * (Complex.cos α * u i + Complex.sin α * v i)) TP_cos)
    (TP_smul ((r : ℂ) * w i) TP_sin)
  exact TP_congr (fun β => by simp only [ang]; ring) h

theorem ang_poly_bound (u v w : Fin 3 → ℝ) (r : ℝ) (P : MvPolynomial (Fin 3) ℂ) {l : ℕ}
    (hP : P.totalDegree ≤ l) {S : ℝ}
    (hS : ∀ x y : ℝ, ‖MvPolynomial.eval (ang u v w r ((x : ℂ), (y : ℂ))) P‖ ≤ S) (p : ℂ × ℂ) :
    ‖MvPolynomial.eval (ang u v w r p) P‖ ≤
      S * Real.exp (l * |p.1.im|) * Real.exp (l * |p.2.im|) := by
  obtain ⟨α, β⟩ := p
  have step1 : ∀ y : ℝ, ∀ α : ℂ,
      ‖MvPolynomial.eval (ang u v w r (α, (y : ℂ))) P‖ ≤ S * Real.exp (l * |α.im|) := by
    intro y α
    have hT := TP_eval P hP (fun i α => ang u v w r (α, (y : ℂ)) i)
      (fun i => TP_ang_alpha u v w r y i)
    exact trig_bound' hT (fun x => hS x y) α
  have hT := TP_eval P hP (fun i β => ang u v w r (α, β) i) (fun i => TP_ang_beta u v w r α i)
  exact trig_bound' hT (fun y => step1 y α) β

theorem ang_dot (u v w : Fin 3 → ℝ) (r : ℝ)
    (hu : ∑ i, u i * u i = 1) (hv : ∑ i, v i * v i = 1) (hw : ∑ i, w i * w i = 1)
    (huv : ∑ i, u i * v i = 0) (huw : ∑ i, u i * w i = 0) (hvw : ∑ i, v i * w i = 0)
    (p : ℂ × ℂ) : ∑ i, ang u v w r p i * ang u v w r p i = (r : ℂ) ^ 2 := by
  obtain ⟨α, β⟩ := p
  simp only [Fin.sum_univ_three] at hu hv hw huv huw hvw ⊢
  have hu' : (u 0 : ℂ) * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := by exact_mod_cast hu
  have hv' : (v 0 : ℂ) * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by exact_mod_cast hv
  have hw' : (w 0 : ℂ) * w 0 + w 1 * w 1 + w 2 * w 2 = 1 := by exact_mod_cast hw
  have huv' : (u 0 : ℂ) * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by exact_mod_cast huv
  have huw' : (u 0 : ℂ) * w 0 + u 1 * w 1 + u 2 * w 2 = 0 := by exact_mod_cast huw
  have hvw' : (v 0 : ℂ) * w 0 + v 1 * w 1 + v 2 * w 2 = 0 := by exact_mod_cast hvw
  have sa := Complex.sin_sq_add_cos_sq α
  have sb := Complex.sin_sq_add_cos_sq β
  simp only [ang]
  set ca := Complex.cos α; set sα := Complex.sin α
  set cb := Complex.cos β; set sβ := Complex.sin β
  linear_combination ((r : ℂ) ^ 2 * cb ^ 2 * ca ^ 2) * hu' + ((r : ℂ) ^ 2 * cb ^ 2 * 2 * ca * sα) * huv'
    + ((r : ℂ) ^ 2 * cb ^ 2 * sα ^ 2) * hv' + ((r : ℂ) ^ 2 * 2 * sβ * cb * ca) * huw'
    + ((r : ℂ) ^ 2 * 2 * sβ * cb * sα) * hvw' + ((r : ℂ) ^ 2 * sβ ^ 2) * hw'
    + ((r : ℂ) ^ 2 * cb ^ 2) * sa + ((r : ℂ) ^ 2) * sb

/-- **Angular bound for regular waves**: `W(x) = G(x·x)P(x)`. -/
theorem wave_bound (u v w : Fin 3 → ℝ) (r : ℝ)
    (hu : ∑ i, u i * u i = 1) (hv : ∑ i, v i * v i = 1) (hw : ∑ i, w i * w i = 1)
    (huv : ∑ i, u i * v i = 0) (huw : ∑ i, u i * w i = 0) (hvw : ∑ i, v i * w i = 0)
    (G : ℂ → ℂ) (P : MvPolynomial (Fin 3) ℂ) {l : ℕ} (hP : P.totalDegree ≤ l) {S : ℝ}
    (hS : ∀ x y : ℝ, ‖MvPolynomial.eval (ang u v w r ((x : ℂ), (y : ℂ))) P‖ ≤ S) (p : ℂ × ℂ) :
    ‖G (∑ i, ang u v w r p i * ang u v w r p i) * MvPolynomial.eval (ang u v w r p) P‖ ≤
      ‖G ((r : ℂ) ^ 2)‖ * (S * Real.exp (l * (|p.1.im| + |p.2.im|))) := by
  rw [ang_dot u v w r hu hv hw huv huw hvw p, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [mul_add, Real.exp_add, ← mul_assoc]
  exact ang_poly_bound u v w r P hP hS p

end PaperVerify.IM8

#print axioms PaperVerify.IM8.ang_poly_bound
#print axioms PaperVerify.IM8.ang_dot
#print axioms PaperVerify.IM8.wave_bound
